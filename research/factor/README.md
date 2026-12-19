# Tape merge through 31/19 with paired sequences of cuts

[Complete proof](tape_merge_paired.pdf) · [Child bounds and their uses](references.txt) · [Reversed rows](reversals.txt) · [Tables](tables.txt)

Let $M(m,n)$ be the minimum worst-case number of comparisons for deterministically merging two increasing lists of distinct keys. The result is

$$M(m,n)=m+n-1\qquad(1\le m\le n,\quad 19n\le31m).$$

For $m\ge15$ the same conclusion holds under $19n\le31m+8$. The extension to $31/19$ uses the endpoint bounds in the second paper, denoted by [A].

## The main reduction

Suppose the public information is $A_r>B_s$. Split the **rows** at $r$. Orient rows $1,\ldots,r-1$ from the left and the other rows from the right. Each side reads an initial segment of a word, a sequence of pairs of cuts.

On the left, a prefix with $x\le r-1$ stops before $A_r$. On the right, a prefix with $x\le m-r+1$ and $y\le n-s$ stops before $B_s$ when read from that end. In both cases the marked comparison either follows from the cut or stays in the remainder. **Every prefix is unmarked.** Its proof therefore depends only on the cut and the outer private bit.

A word specifies the cuts at successive rows. Its initial segments can be reused for every pair of lengths that meets the child bounds.

## Child bounds and missing suffixes

At equal lengths a smaller deficit, stronger private restrictions and stronger public facts suffice, allowing reversal. Part I of the [reference sheet](references.txt) gives a proof source for each maximal request. Part II maps each use to a request implying it.

The inverse test keeps the maximal pairs of first length and slack at each possible suffix end. The [reversal sheet](reversals.txt) lists the rows answered from the opposite end. The remaining rows are in *Escape*.

## Reading the PDF

Page numbers here count from the start of the file. The bookmarks retain the section and line ranges of the individual papers.

| PDF pages | Material |
| --- | --- |
| 1–13 | Extension to 31/19 |
| 14–21 | [A], endpoint induction and inverse test |
| 22–25 | [A], intervals, elementary facts, word lemma and closure |
| 26–28 | Prefixes, unmarked ranges, frontier and short claims |
| 29–31 | Inverse test and replacement rows |
| 32–34 | Patterns and words |
| 35–36 | Additional replies for direct rows |
| 37–41 | Pairs, with one word number for each side |
| 42–48 | Other lines, including voluntary cuts and direct rows |
| 49–58 | Elementary proof through 8/5 |

For a short audit, start with line 7 on page 37. It has lengths $3,5$, mark $(3,2)$ and word 1 at both ends. Read the first two letters on the left and just the first on the right, giving `BA` and `B`. Position 1 with letter B uses $0/1$ and $1*1$. Position 2 with letter A uses $1*4$ and $2*3$. The six residual bounds are worked out on page 24. For the inverse test, try $FF,17,28$ at row 8 on page 21.

## Verification

The programs check the printed deductions. The [Lean proof](../../TapeMerge/Main.lean) uses the affine induction in Appendix C of the [article](../../docs/paper/main.pdf).

From the `research/` directory run

~~~sh
python3 factor/check.py
python3 factor/references.py
~~~

The first command checks the tables and runs the [extension checker](../hand31/check31.py) on these bounds. It needs [cuts.txt](../hand31/cuts.txt) for the special rows. The second command reconstructs the two optional audit sheets. Neither program proves the unbounded inductions or the elementary lemmas, which are given in the papers.

To typeset from this directory use XeLaTeX with Liberation Serif, Lato and Latin Modern Math, followed by Python with ReportLab and PyMuPDF. The final step appends the [elementary paper](../manuscript/tape_merge.pdf).

~~~sh
xelatex -halt-on-error endpoint.tex
xelatex -halt-on-error endpoint.tex
xelatex -halt-on-error extension.tex
xelatex -halt-on-error extension.tex
python3 print_proof.py
~~~
