"""Find a comparison tree for lengths (9,15) or (7,12) and print its Lean certificate.

Use --seven to select the smaller input and --check to compare the certificate
with the corresponding Lean file. The target depths are from Smith and Lang,
Values of the merging function and algorithm design as a game, §5.1 (1994).
The search uses no external tables or trees.
"""

from argparse import ArgumentParser
from functools import cache
from math import comb
from pathlib import Path


BEGIN = "/- Decisions for the rank intervals. -/"


def normalize(box):
    """Remove columns that precede every key in this block."""
    offset = box[0][0]
    return tuple((a - offset, b - offset) for a, b in box) if offset else box


def reverse(box):
    n = box[-1][1]
    return tuple((n - b, n - a) for a, b in reversed(box))


def branch(box, i, j):
    """Query whether at least j keys precede the A key in zero-based row i."""
    yes = box[:i] + tuple((max(a, j), b) for a, b in box[i:])
    no = tuple((a, min(b, j - 1)) for a, b in box[:i + 1]) + box[i + 1:]
    return yes, no


def separation(box):
    return next((i for i in range(1, len(box)) if box[i - 1][1] <= box[i][0]), None)


@cache
def outputs(box):
    """Count weakly increasing rank sequences by summing over the next rank."""
    n = box[-1][1]
    suffix = [1] * (n + 1)
    for a, b in reversed(box):
        total = 0
        for j in range(n, -1, -1):
            if a <= j <= b:
                total += suffix[j]
            suffix[j] = total
    return suffix[0]


@cache
def lower_bound(box):
    """Prune by counting outputs in the box and in independent subrectangles.

    A chain of disjoint rectangles permits a sum of rounded lower bounds.
    dp[i][u] maximizes this sum within the first i rows up to column u.
    """
    n = box[-1][1]
    dp = [[0] * (n + 1)]
    for i, (start, _) in enumerate(box):
        row = dp[-1].copy()
        for first in range(i + 1):
            height = i - first + 1
            stop = box[first][1]
            for t in range(start, stop):
                for u in range(t + 1, stop + 1):
                    depth = (comb(height + u - t, height) - 1).bit_length()
                    row[u] = max(row[u], dp[first][t] + depth)
        for u in range(1, n + 1):
            row[u] = max(row[u], row[u - 1])
        dp.append(row)
    return max(dp[-1][-1], (outputs(box) - 1).bit_length())


def search(root, budget):
    best = {}

    @cache
    def find(box, k):
        if lower_bound(box) > k:
            return False
        if box in best and best[box][0] <= k:
            return True
        m, n = len(box), box[-1][1]
        if n == 0:
            best[box] = 0, "fixed"
            return True
        cut = separation(box)
        if cut is not None:
            left, right = box[:cut], normalize(box[cut:])
            for h in range(lower_bound(left), k - lower_bound(right) + 1):
                if find(left, h) and find(right, k - h):
                    best[box] = best[left][0] + best[right][0], ("split", cut)
                    return True
            return False
        if m + n - 1 <= k:
            best[box] = m + n - 1, "tape"
            return True
        mirror = reverse(box)
        if mirror in best and best[mirror][0] <= k:
            best[box] = best[mirror][0], "reverse"
            return True
        if mirror < box:
            if find(mirror, k):
                best[box] = best[mirror][0], "reverse"
                return True
            return False

        # Restrict the search to balanced queries. Failure gives no lower bound.
        choices = []
        for i, (a, b) in enumerate(box):
            for j in range(a + 1, b + 1):
                yes, no = map(normalize, branch(box, i, j))
                if lower_bound(yes) < k and lower_bound(no) < k:
                    choices.append((max(outputs(yes), outputs(no)), i, j, yes, no))
        for _, i, j, yes, no in sorted(choices)[:3]:
            if find(yes, k - 1) and find(no, k - 1):
                best[box] = 1 + max(best[yes][0], best[no][0]), (i, j)
                return True
        return False

    if not find(root, budget):
        raise RuntimeError("No tree found within the search width")

    # Turn each reflected decision back into a query or split in the given box.
    for box, (k, step) in list(best.items()):
        if isinstance(step, str):
            continue
        mirror = reverse(box)
        m, n = len(box), box[-1][1]
        if mirror in best:
            height, decision = best[mirror]
            if height < k or (height == k and decision != "reverse"):
                continue
        i, j = step
        best[mirror] = k, ("split", m - j) if i == "split" else (m - i - 1, n + 1 - j)
    return best


def certificate(m, n, budget, end):
    box = ((0, n),) * m
    best = search(box, budget)
    lines = [BEGIN]

    @cache
    def visit(box):
        if box[-1][1] == 0:
            return 0, f"(point {len(box)})"
        step = best.get(box, (None, "tape"))[1]
        if isinstance(step, str):
            # Expand the ordinary head comparison into the same primitive rules.
            cut = separation(box)
            step = ("split", cut) if cut is not None else (0, 1)
        i, j = step
        if i == "split":
            left, right = box[:j], box[j:]
        else:
            left, right = branch(box, i, j)

        def descend(child):
            k, name = visit(normalize(child))
            offset = child[0][0]
            return k, (f"(move {offset} {name})" if offset else name)

        x, first = descend(left)
        y, second = descend(right)
        intervals = "[" + ", ".join(f"({a},{b})" for a, b in box) + "]"
        if i == "split":
            k, term = x + y, "combine"
        else:
            k, term = 1 + max(x, y), f"ask {intervals} {i} {j - 1}"
        name = f"node{visit.cache_info().currsize}"
        lines.append(f"private theorem {name} : Cert {intervals} {k} :=")
        lines.append(f"  {term} {first} {second}")
        return k, name

    k, root = visit(box)
    if k != budget:
        raise RuntimeError(f"Unexpected depth {k}")
    lines.extend(["", f"theorem upper : CanMerge {m} {n} {k} := solve {root}", "", end])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare against the Lean file")
    parser.add_argument("--seven", action="store_true", help="search for the depth-17 tree")
    args = parser.parse_args()
    module, m, n, budget = ("Seven", 7, 12, 17) if args.seven else ("Nine", 9, 15, 22)
    end = f"end TapeMerge.{module}"
    cert = certificate(m, n, budget, end)
    if args.check:
        path = Path(__file__).resolve().parents[1] / "TapeMerge" / f"{module}.lean"
        text = path.read_text(encoding="utf-8")
        if text[text.index(BEGIN):text.index(end) + len(end)] != cert:
            raise SystemExit(f"Certificate mismatch in TapeMerge/{module}.lean")
    else:
        print(cert)
