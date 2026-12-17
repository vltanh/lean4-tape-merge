# When is tape merge optimal?

[Read the ten-page hand proof](manuscript/tape_merge.pdf) · [LaTeX source](manuscript/tape_merge.tex) · [Guide to the proof](manuscript/README.md)

Let $M(m,n)$ be the fewest comparisons needed in the deterministic worst case to merge two sorted lists of distinct keys. An algorithm may compare any pair adaptively. Tape merge compares the two current heads and uses at most $m+n-1$ comparisons.

## Main manuscript

**Theorem 1.** For all positive integers $m\le n$,

$$5n\le 8m+2 \quad\Longrightarrow\quad M(m,n)=m+n-1.$$

This increases the sufficient ratio from $38/25$ in [Li, Sun and Zhang, ISAAC 2016, Theorem 1](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) to $8/5$. For example, lists of lengths 100 and 160 require 259 comparisons in the worst case.

The proof uses six endpoint bounds up to symmetry. At a handful of queries, the adversary answers inside a small piece and keeps track of that public answer. One key example is that a merge of lengths 6 and 8 can still require 13 comparisons after the algorithm learns $A_5 < B_8$.

**Corollary 5.** For $m\le n\le 13m/6$, write $S=m+n-1-M(m,n)$. When $5n-8m>2$, let $5n-8m=17h+r$ with $0\le r<17$. Then

$$S\le 2h+1+[r\ge13],\qquad M(m,2m)\ge\lceil47m/17\rceil-2.$$

The bracket is 1 when its condition holds and 0 otherwise. The bound at $2m$ holds for every positive $m$.

Computer experiments helped discover the weights and cuts. The manuscript proves every required small case directly. It can be read independently of all code, data and companion papers.

## Companion result beyond the golden ratio

The [longer proof](derivation/proof.pdf) and its [finite deductions](derivation/cases.pdf) give the stronger, **computer-assisted** claim

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

The distinction matters because $8/5 < (1+\sqrt{5})/2 < 31/19$. Only the second argument crosses the golden ratio. It would rule out the deterministic asymptotic for the optimality threshold formulated on pp. 51:2–51:3 of [Li, Sun and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains undetermined here.

Part I gives the induction for first length at least 37 on pages 6–10. Part II records the finite base, including 1,247 exceptional rows and 3,105 auxiliary states. The [verification guide](derivation/README.md) describes the checks and the page index. To rerun the arithmetic checks for this companion only, use the following command from the repository root.

~~~sh
python3 derivation/deduce.py
~~~

## Earlier versions and additional bounds

- [Savings estimate through 77/36](hand/extension.pdf) and [verification instructions](hand/README.md). The computer-assisted bound is $S\le\max(0,\lceil8(19n-31m-5)/347\rceil)$ for $m\le n\le77m/36$. The constant 5 can be replaced by 11 for $m\ge16$.
- [Compact proof through 31/19](paper/proof.pdf) and [table replay](paper/README.md).
- [Original result through 13/8](paired/paired_merge.pdf) and [finite certificate](paired/README.md).

These are research manuscripts. Independent review and Lean formalization remain open.
