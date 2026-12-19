# A shorter proof of tape merge optimality through 31/19

[Complete paper](tape_merge_short.pdf) · [Row references](references.txt) · [Tables](tables.txt)

For two increasing lists of distinct keys, every deterministic comparison algorithm has worst-case cost at least $m+n-1$ whenever $1\le m\le n$ and $19n\le31m$. Comparing the heads attains this bound. The same proof permits $19n\le31m+8$ for $m\ge15$.

## Deductions

* **Whole intervals.** A voluntary removal of one outer $B$ reduces the second length and the deficit by one. It can discharge a private endpoint requirement at the same time. Erasing marks permits the use of unmarked intervals. The *Frontier* table gives additional bounds for the upper tail.
* **Four cuts.** For one public fact $A_r>B_s$, cut just before $A_r$. Put $s$ or $s+1$ unshared $B$ keys on the left, optionally sharing the next key. The cut implies the fact, so both pieces can use unmarked bounds when their deficits fit.
* **Rectangles.** An adversary that can afford $A_i>B_j$ can use that strategy after answering $A_p>B_q$ for every $p\ge i$ and $q\le j$. The reversed inequalities work for the other answer. Line 1731 illustrates the rectangle argument.

The row arguments refer to pairs of cuts by letter. Each side of a marked state supplies its own reading order.

## Reading guide

Page numbers below count from the start of the file. The PDF bookmarks identify the original printed page numbers and ranges of numbered lines.

| PDF pages | Material |
| --- | --- |
| 1–13 | Extension to 31/19 from the endpoint inequalities of [A] |
| 14–21 | [A], induction and inverse test through 13/8 |
| 22–25 | [A], interval proof, elementary facts, four cuts, rectangle argument and closure |
| 26–29 | Prefix references, unmarked ranges, frontier and short upper tail |
| 30–36 | Gains, inverse index and replacement rows |
| 37–38 | Shared pairs of cuts, indexed by row and letter |
| 39–40 | Additional replies for rows with gaps |
| 41–59 | Numbered deductions, ordered by total length |
| 60–69 | Elementary proof through 8/5 |

For a short audit, start on page 22 with $FP$ at $m=11$. Then read page 24 and find line 1731 in *Lines*. Its string is `ADZnn/`. Read positions 1 through 5 from the left, then use symmetry. The last two positions both have cuts $3*9$ and $7*16$. They leave columns 9 through 16, covered by the three replies in *Inside*. The [reference sheet](references.txt) lists the bounds for each side.

## Verification and reproduction

The finite arithmetic can be checked against the printed cases.

From the `research/` directory run

~~~sh
python3 short/check.py
~~~

This checks the reduced finite deductions and runs the [extension checker](../hand31/check31.py) against the reduced bounds. It uses [tables.txt](tables.txt) and [cuts.txt](../hand31/cuts.txt). The earlier 13/8 appendix and its checker are unnecessary. The script checks a transcription of the mathematics. The elementary bounds and the unbounded inductions are proved in the paper and are assumed by the finite check.

To typeset from this directory, use XeLaTeX with Liberation Serif, Lato and Latin Modern Math, Python 3, ReportLab and PyMuPDF. The final step appends the [elementary paper](../manuscript/tape_merge.pdf).

~~~sh
xelatex -halt-on-error endpoint.tex
xelatex -halt-on-error endpoint.tex
xelatex -halt-on-error extension.tex
xelatex -halt-on-error extension.tex
python3 references.py
python3 print_proof.py
~~~
