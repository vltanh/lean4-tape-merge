# Tape merge through 31/19 with every case printed

[proof.pdf](proof.pdf) contains the argument and the complete case tables. It covers the full rounded endpoint of Theorem 1 in [the earlier paper](../hand/extension.pdf). The separate savings estimate beyond optimality remains in that paper.

## Reading the proof

| Pages | Content |
| --- | --- |
| 1–3 | The result, public ambiguity, shared cuts and comparison accounting |
| 4–5 | The eight endpoint labels and the reductions to a narrow range of lengths |
| 6–7 | Hand proof for every interior comparison, with seven cases for all 126 ordered families |
| 8 | All 18 boundary rows for the original problem when $m\ge37$, plus a worked exception at $(26,43)$ |
| 9–10 | How to check the auxiliary states and the short rows, including the cutoff at 36 |
| 11–12 | The 71 families and their small corrections |
| 13–19 | The 408 boundary replies |
| 20–22 | Assignment of replies to rows |
| 23–43 | The 1,247 exceptional rows |
| 44–171 | The 5,112 auxiliary states, indexed by the shorter-list parameter $m$ |

For a concrete check, follow row 8 on page 8. At $(26,43)$ the exception on page 23 directs the reader to the last entry on page 171. The new fact moves to the right end of a $(20,32)$ prefix. Its entry is under $m=20$ in the PDF bookmarks. The smaller suffix uses the family BF1 on page 11.

The proof is computer-assisted. The tables contain the witnesses themselves, so a reviewer can check them with pencil and paper using the rules on pages 2–10. The full finite enumeration has been checked by program. No claim of manual verification of every line, external review or Lean formalization is made.

## Replaying the arithmetic

From the repository root run

~~~sh
python3 paper/replay.py
~~~

This requires Python 3.10 or later, with assertions enabled. The only input is [ledger.txt](ledger.txt), the plain text version of the five printed tables. No earlier certificates, search programs, solvers or third-party packages are used. The checker tests the published choices directly. It checks the two extra endpoints $(18,30)$ and $(21,35)$ as auxiliary states.

The checker implements the cut and strengthening rules. Its finite lookups use all inductive claims at once. This is justified by the strict order on page 4. A split always reduces total length in each child. Keeping an answer without splitting always increases the number of recorded facts. The program checks the arithmetic behind the proof, leaving the validity of the adversary and the induction to the mathematical argument.

## Rebuilding the PDF

The optional typesetting step uses XeLaTeX with the fonts specified in [proof.tex](proof.tex), plus Python with PyMuPDF and ReportLab. From the repository root run

~~~sh
mkdir -p build
xelatex -halt-on-error -output-directory=build paper/proof.tex
python3 paper/typeset.py build/proof.pdf
~~~

The second command attaches the case tables and bookmarks and verifies that every printed table token round-trips through PDF text extraction. It writes the combined document to `paper/proof.pdf`.
