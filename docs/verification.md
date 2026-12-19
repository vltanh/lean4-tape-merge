# Verification

Use the [pinned Lean toolchain](../lean-toolchain) through Elan and the [Lake manifest](../lake-manifest.json). The arithmetic checks require Python 3.10 or later, Bash, GNU coreutils, `cmp`, XZ and a C++17 compiler named `g++`. Comparator uses Bubblewrap on Linux. The paper has [separate TeX instructions](paper/README.md).

## Local checks

From the repository root, use a filesystem with space for the Mathlib cache and the exported kernel environments. A fresh build checks the finite deductions in dependency order.

```sh
mkdir -p "$HOME/.local/state/agent-scratch/tape-merge"
export TMPDIR="$HOME/.local/state/agent-scratch/tape-merge"
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
bash scripts/check.sh
lake env lake comparator --config=Palomar/comparator.json
```

| Check | Scope |
| --- | --- |
| [Lake targets](../lakefile.toml) | Compile the library, the independent statements and the solution. The placeholders in [Challenge](../Palomar/Challenge.lean) mark the targets for comparison. The solution imports the library separately. |
| [Axiom audit](../scripts/Audit.lean) | Traverse the imported declarations of the project, including private helpers and generated proofs. Reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`. |
| [Synchronization](../scripts/check_sync.py) | Compare shared definitions and target types, check the configured names against the metadata, cover the library with audit imports, verify the [proof dependencies](proofs.md), and compare the archive to the TeX inputs. |
| [Arithmetic checks](../scripts/check.sh) | Check the search sources with the C++ compiler, verify the paired deductions and suffix tests, regenerate and compare the child indices, reproduce the finite comparison trees, and check the Appendix C certificates and weights. Generated data go to fresh scratch directories. |
| [Comparator](../Palomar/comparator.json) | Compare the independent statements with the proofs and check the solution using NanoDa and Lean's kernel. |

[Lean CI](../.github/workflows/lean.yml) contains the build and paper jobs. The [mechanical preflight](../.github/workflows/palomar-preflight.yml) runs on manual dispatch against a published commit. The project files are [Palomar/comparator.json](../Palomar/comparator.json) and [Palomar/formalization.yaml](../Palomar/formalization.yaml).

## What the kernel checks

The [score](../TapeMerge/Defs.lean) quantifies over every tree that distinguishes the public possibilities. It asks for a private witness whose path costs at least the stated score. At a shared cut, the proof fixes a private witness on one side and leaves public possibilities on the other. The [splitting proof](../TapeMerge/Split.lean) justifies the addition of the scores.

A [state](../TapeMerge/State.lean) records lengths, left and right endpoint triples and a lower bound on future comparisons. A triple contains a private bit and the ranks of a public comparison measured from that end. A zero column means no public mark. In the [tables](../TapeMerge/Tables/), a line of `merge_table` has the form

```text
id m n leftBit leftRow leftCol rightBit rightRow rightCol score rule arguments
```

| Rule | Arguments | Meaning |
| --- | --- | --- |
| 0 | none | A pure word witnesses the target. |
| 1 | orientation | Alternation gives the score. |
| 2 | reference | Reverse a proved state. |
| 3 | left and right references | Use a voluntary move. A zero right reference indicates a single child. |
| 4 | groups of `stop low1 low2 high1 high2` | Each group covers rows through `stop` with a low and a high answer. |

For example, `1020 6 8 0 0 0 0 2 1 13 3 640 87` uses the indicated child claims to force 13 comparisons after $A_5<B_8$. Its [proof term](../TapeMerge/Replay.lean) applies the voluntary rule. Numerical side conditions are proofs by reflexivity at `true`. The kernel reduces the tests in [Finite](../TapeMerge/Finite.lean), so a wrong score, invalid move or uncovered row cannot be accepted by the elaborator alone. The [grid rules](../TapeMerge/Grid.lean) combine individual scores into windows. A negative grid reference uses reversal.

The [induction](../TapeMerge/Main.lean) proves the selected affine families for $m\ge26$. For $19n-31m<-110$ the proof reduces to shorter problems. The boundary covers $26\le m\le55$. At larger lengths the short rows extend through $i=27$ from either end. Interior cuts have $x=i$ or $i-1$ and $-114\le19y-31x\le171$. The [rounding proof](../TapeMerge/Interior.lean) checks that the allowed heights cover all columns. The [block argument](../TapeMerge/Blocks.lean) extends the savings estimate to unbounded lengths.

## Independent computations

The files in [research](../research/README.md) support the printed arguments. The C++ and Python checks use the same finite data. They do not serve as premises of Lean theorems. The Lean induction uses a sufficient subfamily of the affine constraints. The printed sequence of reductions in §§3–5 and the numbering of the printed tables differ from the Lean deductions.

To reproduce the upper bounds at $(7,12)$ and $(9,15)$, run

```sh
python3 scripts/nine.py --seven --check
python3 scripts/nine.py --check
```

The search partitions boxes of rank intervals and reuses translated subproblems. [Seven](../TapeMerge/Seven.lean) and [Nine](../TapeMerge/Nine.lean) prove the resulting bounds by constructing comparison trees. The matching lower bounds come from [the savings theorem](../TapeMerge/Main.lean).
