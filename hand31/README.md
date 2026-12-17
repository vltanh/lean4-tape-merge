# Tape merge through a length ratio of 31/19

[Extension, 13 pages](proof31.pdf) · [Complete proof with the earlier bounds, 190 pages](tape_merge_31_19.pdf) · [XeLaTeX source](proof31.tex)

For two increasing lists of distinct keys of lengths $1\le m\le n$, the deterministic comparison complexity of merging is

$$M(m,n)=m+n-1\quad\text{if}\quad 19n\le31m.$$

For $m\ge15$ the argument allows $19n\le31m+8$. For example, at $m=95$ it covers $n=155$ and forces 249 comparisons. The previous $8n\le13m+4$ bound reaches $n=154$.

## What the extension uses

The proof starts from the [endpoint inequalities for 13/8](../hand13/README.md), denoted by [A]. The theorem for two free lists alone would be insufficient. The extra inequalities control what remains after the adversary has already answered a comparison or privately committed to the first or last key.

The identity $8\cdot31-19\cdot13=1$ turns the slack in the new inequality and the excess over the old one into an exact formula for $m$. It limits how short either remaining list can be. Five uses of missing bounds survive. They all occur in row 3, with the same two alternative cuts.

All local deductions are available in the combined PDF. The proof uses neither the older 31/19 calculation nor a database of optimal merging costs. Computer searches helped find the cases, and software checked their arithmetic. Verifying the full argument by hand requires substantial casework. Independent review and Lean formalization remain open.

## Reading the combined PDF

| PDF pages | Contents |
| --- | --- |
| 1–3 | The theorem, 71 endpoint and deficit combinations up to reversal, and their translation into [A] |
| 4–6 | Two rounded cuts, special replies, and the length inequalities |
| 7–8 | Exclusion of missing suffixes and the uniform row 3 repair |
| 9 | Small prefixes and the end of the induction |
| 10–13 | The 127 special rows, with source references and slack gains |
| 14–24 | [A], main induction and notation |
| 25–43 | [A], short bounds, gains, index, and replacement rows |
| 44–180 | [A], numbered deductions 1 through 2539 |
| 181–190 | Elementary bounds, including the proof through 8/5 |

On page 8, start with the example $(19,37)$ and the right mark $P$. The low cut cites lines 9 and 2432. The high cut uses the elementary $(3,5)$ bound and the $DP$ endpoint inequality in [A]. The bookmarks identify each range of line numbers.

## Optional check

Run the following from the repository root with Python 3.9 or later.

~~~sh
python3 hand31/check31.py
~~~

The script reads [cuts.txt](cuts.txt) and imports the [13/8 checker](../hand13/check.py). It checks the earlier finite deductions, the translation of the 71 families, the 39 omitted short claims, the 127 special rows, both rounded replies through row 37, and the five replacements. Beyond the special and short rows the rounding losses repeat with period 19, and the length inequalities in the paper apply for all rows. The script checks a transcription of the mathematical argument. It takes the elementary facts as given and does not parse TeX or prove the unbounded induction.

The standalone source contains the printed tables. Run XeLaTeX twice on `proof31.tex` with Liberation Serif, Lato, and Latin Modern Math installed. The complete PDF appends [A](../hand13/tape_merge_13_8.pdf) unchanged in content.
