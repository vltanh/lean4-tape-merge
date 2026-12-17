# Tape merge beyond the golden ratio

For two sorted lists of distinct keys, let $M(m,n)$ be the optimal deterministic worst-case comparison count. The [computer-assisted proof](paired/paired_merge.pdf) gives

$$M(m,n)=m+n-1\qquad (1\le m\le n\le 13m/8).$$

This exceeds the golden-ratio asymptotic proposed for the optimality threshold in [Li, Sun and Zhang, pp. 51:2–51:3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains open.

- [Proof and sources](paired/paired_merge.tex)
- [Certificate format, verification and reproduction](paired/README.md)
- [Primary verifier](paired/check.cpp) and [second implementation](paired/audit.cpp)

The finite checks have passed. The mathematical argument awaits external review and has no Lean formalization yet.
