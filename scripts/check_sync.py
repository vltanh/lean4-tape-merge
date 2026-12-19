#!/usr/bin/env python3
"""Check the shared definitions, theorem statements, audit imports and source archive."""

import json
import re
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "TapeMerge"
PAL = ROOT / "Palomar"
PAPER = ROOT / "docs/paper"


def match(left, right, what):
    if left != right:
        raise SystemExit(f"Mismatch in {what}")


def between(path, start, end):
    return path.read_text().split(start, 1)[1].split(end, 1)[0]


def normalize(text):
    return " ".join(text.split())


def statements(path):
    rows = re.findall(r"^theorem (\w+)\s+(.*?) :=\n", path.read_text(), re.M | re.S)
    if not rows:
        raise SystemExit(f"No statements in {path}")
    return [(f"TapeMerge.Palomar.{name}", normalize(body)) for name, body in rows]


def check_package():
    challenge = PAL / "Challenge.lean"
    solution = PAL / "Solution.lean"
    model = between(LIB / "Defs.lean", "namespace TapeMerge\n", "end TapeMerge")
    endpoints = between(LIB / "Endpoints.lean", "namespace TapeMerge\n", "end TapeMerge")
    rate = between(LIB / "Rate.lean", "open Filter Topology Set\n", "theorem M_optimum")
    match(normalize(between(challenge, "namespace TapeMerge\n", "end TapeMerge")),
          normalize(model + endpoints + rate), "definitions")
    decls = statements(challenge)
    match(decls, statements(solution), "theorem statements")
    names = [name for name, _ in decls]
    config = json.loads((PAL / "comparator.json").read_text())
    match(config["theorem_names"], names, "Comparator targets")
    match(config["challenge_module"], "Palomar.Challenge", "challenge module")
    match(config["solution_module"], "Palomar.Solution", "solution module")
    match(config["permitted_axioms"], ["propext", "Classical.choice", "Quot.sound"], "axiom list")
    match(config["enable_nanoda"], True, "second kernel")
    metadata = (PAL / "formalization.yaml").read_text()
    match(re.findall(r"^      lean: (\S+)$", metadata, re.M), names, "metadata alignment")
    audit = (ROOT / "scripts/Audit.lean").read_text()
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in LIB.rglob("*.lean")}
    match(set(re.findall(r"^import all (\S+)$", audit, re.M)),
          modules | {"TapeMerge", "Palomar.Solution"}, "audit coverage")
    for p in [*LIB.rglob("*.lean"), ROOT / "TapeMerge.lean", solution]:
        code = re.sub(r"/-.*?-/|--[^\n]*", "", p.read_text(), flags=re.S)
        if re.search(r"\b(sorry|sorryAx|native_decide|admit|axiom)\b", code):
            raise SystemExit(f"Check proof in {p}")
    print("Definitions, statements, Comparator, metadata and audit imports agree.")


def check_dependencies():
    """Keep the result map aligned with the declarations visited by the audit."""
    tex = "\n".join(p.read_text() for p in PAPER.glob("*.tex"))
    labels = set(re.findall(
        r"\\begin\{(?:theorem|corollary|prop|lemma)\}(?:\[[^]]*\])?\\label\{([^}]+)\}", tex))
    labels.add("assisted")
    guide = (ROOT / "docs/proofs.md").read_text()
    expected = {}
    for label, printed, lean in re.findall(
            r"^\| (\w+) \| [^|]+ \| ([a-z, ]+) \| ([a-z, ]+) \|", guide, re.M):
        for cell in (printed, lean):
            if cell != "none" and not set(cell.split(", ")) <= labels:
                raise SystemExit(f"Unknown proof dependency for {label}")
        expected[label] = set() if lean == "none" else set(lean.split(", "))
    match(set(expected), labels, "manuscript labels")
    data = ROOT / ".lake/route_deps.tsv"
    if not data.is_file():
        raise SystemExit("Run lake env lean scripts/Audit.lean first")
    rows = [line.split("\t") for line in data.read_text().splitlines()]
    names = {name: label for label, name, _, _ in rows}
    recorded = re.findall(r'\("([a-z]+)", ``([.\w]+)\)', (ROOT / "scripts/Audit.lean").read_text())
    match(names, {name: label for label, name in recorded}, "audited declarations")
    actual = {}
    for label, _, _, uses in rows:
        actual.setdefault(label, set()).update(names[n] for n in uses.split(",") if n)
    match(actual, expected, "Lean proof dependencies")
    print("The result map agrees with the dependencies of the Lean proofs.")


def check_archive():
    with ZipFile(PAPER / "tape_merge_sources.zip") as z:
        sources = [*PAPER.glob("*.tex"), PAPER / "tables.pdf"]
        match(sorted(z.namelist()), sorted(p.name for p in sources), "archive paths")
        for p in sources:
            match(z.read(p.name), p.read_bytes(), p.name)
    print("The manuscript archive matches the sources.")


if __name__ == "__main__":
    check_package()
    check_dependencies()
    check_archive()
