# Tape merge through a length ratio of 31/19

[Extension](proof31.pdf) · [Combined proof](tape_merge_31_19.pdf) · [XeLaTeX source](proof31.tex)

For two increasing lists of distinct keys of lengths $1\le m\le n$, the deterministic comparison complexity of merging is

$$M(m,n)=m+n-1\quad\text{if}\quad 19n\le31m.$$

For $m\ge15$ the argument allows $19n\le31m+8$. For example, at $m=95$ it covers $n=155$ and forces 249 comparisons. The $8n\le13m+4$ bound reaches $n=154$.

## What the extension uses

The proof starts from the [endpoint inequalities for 13/8](../hand13/README.md), denoted by [A]. The theorem for two free lists alone would be insufficient. The extra inequalities control what remains after the adversary has already answered a comparison or privately committed to the first or last key.

The identity $8\cdot31-19\cdot13=1$ turns the slack at slope $31/19$ and the excess at slope $13/8$ into an exact formula for $m$. It limits how short either remaining list can be. Five uses of missing bounds survive. They all occur in row 3, with the same two alternative cuts.

The combined PDF contains the local deductions and the endpoint arguments they use.

## Reading the combined PDF

| PDF pages | Contents |
| --- | --- |
| 1–3 | The theorem, endpoint and deficit combinations up to reversal, and their translation into [A] |
| 4–6 | Two rounded cuts, special replies, and the length inequalities |
| 7–8 | Exclusion of missing suffixes and the uniform row 3 repair |
| 9 | Small prefixes and the end of the induction |
| 10–13 | The special rows, with source references and slack gains |
| 14–24 | [A], main induction and notation |
| 25–43 | [A], short bounds, gains, index, and replacement rows |
| 44–180 | [A], numbered deductions |
| 181–190 | Elementary bounds, including the proof through 8/5 |

On page 8, start with the example $(19,37)$ and the right mark $P$. The low cut cites lines 9 and 2432. The high cut uses the elementary $(3,5)$ bound and the $DP$ endpoint inequality in [A]. The bookmarks identify each range of line numbers.

## Optional check

Run the following from the `research/` directory with Python 3.9 or later.

~~~sh
python3 hand31/check31.py
~~~

The script reads [cuts.txt](cuts.txt) and imports the [13/8 checker](../hand13/check.py). It checks the family translation, omitted claims, special rows, rounded replies and replacements. Beyond the short and special rows the rounding losses repeat with period 19.

The standalone source contains the printed tables. Run XeLaTeX twice on `proof31.tex` with Liberation Serif, Lato, and Latin Modern Math installed. The complete PDF appends [A](../hand13/tape_merge_13_8.pdf) unchanged in content.
