# Tape merge through 31/19

The [manuscript](proof.pdf) and the [finite deductions](cases.pdf) together give the proof by cases. Both use the same notation. For distinct keys in two sorted lists the claim is

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

The manuscript gives the slightly stronger rounded bound on page 1. It treats deterministic algorithms that may choose arbitrary comparisons adaptively.

## Scope

The unbounded induction is a hand argument for all 126 oriented families. The 105 boundary rules, their fixed child proofs, the 96 weight comparisons and all 71 family definitions appear in Part I. Its finite hypotheses are the listed family claims through first length 36 and twelve explicit small states. Two additional states give the rounded endpoint improvements at 18 and 21.

The finite base remains computer-assisted. Its choices were found and checked by computer. Part II displays the deductions so a reader can check the implications on paper without running a search or trusting an external certificate. There has been no independent manual verification of every line or Lean verification. The research claim remains subject to review.

## Reading path

| Part | Pages | Argument |
|---|---:|---|
| I | 1–5 | Statement, public and private constraints, gluing, induction and length reductions |
| I | 6–7 | Rounding lemma and seven inequalities for interior rows |
| I | 8–10 | All boundary rows for first length at least 37 |
| I | 11–13 | Monotonicity, isolated corrections and worked finite deductions |
| I | 14–19 | Corrections, special moves, weight differences and fixed child references |
| I | 20–21 | Family weights and caps |
| I | 22 | Printed index to individual deductions |
| II | 1–5 | Notation and 408 rules |
| II | 6–68 | 2,268 row calculations, with lower bounds, slack and exceptions |
| II | 69–103 | 1,247 exceptional rows |
| II | 104–357 | 3,105 auxiliary states |

A useful path through the difficult case is Part I, sections 6.2 and 7.1–7.2, then Part II, pages 6, 69 and 357. At the query comparing the eighth and twelfth keys in lengths 26 and 43, E0003 uses the reversal of A3105. Its two children guarantee 51 and 16 further comparisons. Counting the query gives 68.

## Reproducing the checks

Run the following from the repository root with Python 3.10 or later. The arithmetic check uses the standard library and the two plain text files only.

~~~sh
python3 derivation/deduce.py
~~~

[deduce.py](deduce.py) checks [moves.txt](moves.txt) and [tables.txt](tables.txt). It also cross-checks the monotone reduction against direct interval tests. [book.py](book.py) supplies the explicit references and score sums. With ReportLab and PyMuPDF installed, the following commands typeset Part II and check both rendered documents.

~~~sh
python3 derivation/printbook.py
python3 derivation/audit_pdf.py
~~~

The PDF audit compares printed data to the proof sources, checks the numbered references and adds the 25,240 displayed score sums again. It shares the underlying rules with the arithmetic check. Neither program checks the prose arguments.

Part I is self-contained [XeLaTeX source](proof.tex). Build it with XeLaTeX twice in this directory using Liberation Serif, Lato, Latin Modern Mono and Latin Modern Math. If repaginating Part II, update the printed index and page references in Part I.
