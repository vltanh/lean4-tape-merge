# Tape merge through a length ratio of 13/8

[Complete manuscript](tape_merge_13_8.pdf) · [Main argument](proof.tex) · [Finite deductions](deductions.txt)

For two sorted lists of distinct keys, every deterministic comparison algorithm has worst-case cost at least $m+n-1$ when $1\le m\le n$ and $8n\le13m$. Tape merge attains that bound. For $m\ge15$ the proof gives the additional allowance $8n\le13m+4$.

The manuscript uses a simultaneous induction and a long, explicit proof by cases. A computer found and checked the cases. All cuts and references are printed so they can be followed without running a program. The finite analysis is substantial. There has been no independent manual audit or Lean verification.

## Reading guide

| PDF pages | Printed section | What to check |
| --- | --- | --- |
| 1–4 | Part I, §§1–4 | Endpoint weights, reductions with spare slack and the two roundings |
| 5–8 | Part I, §§5–8 | Exceptional replies, suffix bounds and the inverse test for omissions |
| 9–11 | Part I, §§9–11 | Notation, elementary scores, order of induction and conclusion |
| 12 | Regular and Special | Prefix references for all small rows |
| 13–19 | Short | Reasons for 6,141 short bounds. A dash skips a length |
| 20–21 | Gains | The possible cuts grouped by new near type and slack gain, through gain 11 |
| 22–23 | Index | Each of the 75 skipped lengths and every use requiring a replacement |
| 24–29 | Escape | The 210 replacement rows |
| 30–167 | Lines | The 2,539 numbered deductions. PDF bookmarks give the first and last number on each page |
| 168–177 | Companion | The proof of the elementary facts used in Part I, reproduced from [the shorter paper](../manuscript/tape_merge.pdf) |

For a first example, read the $TB$ reply on page 8 and follow replacement 1 on page 24 to line 1834. For an answer retained without a split, see line 118 and its use of lines 116 and 117, explained on page 10.

## Optional arithmetic check

From this directory run

~~~sh
python3 check.py
~~~

This reads the printed deductions in plain text. It checks the citations, endpoints and public facts, row coverage, exceptional cuts, omissions, replacements and induction order for the finite derivations. It has no score database and performs no strategy search. It takes the elementary facts and the unbounded argument from Part I as given. It checks the transcription of the endpoint and cut tables in the script. It does not parse the LaTeX.

The expected counts are 2,539 numbered deductions, 6,141 short bounds, 75 omissions, 210 replacement rows, 212 omitted suffix uses and 52,491 citation checks. The last count includes repeated uses. The option `--index` prints the inverse index.

## Typesetting

Use XeLaTeX with the fonts listed in the [companion guide](../manuscript/README.md), Python 3, ReportLab and PyMuPDF 1.26.6. Run the following in this directory. The last step assembles both parts and the companion into one file.

~~~sh
xelatex -halt-on-error proof.tex
xelatex -halt-on-error proof.tex
python3 print_proof.py
~~~
