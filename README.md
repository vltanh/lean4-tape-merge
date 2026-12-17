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

## Extension by one key

[One more key in the tape merge bound](manuscript/one_more_key.pdf) gives $5n\le8m+3$ with $(9,15)$ excluded. This covers the full $31/19$ interval through $m=26$. The first pair it misses in that interval is $(27,44)$. A search supplied the cuts for the six short bounds. The supplement prints all 146 deductions so that they can be checked from the manuscripts alone.

## A smaller reduction through 13/8

[The seven-page reduction](manuscript/reduction.pdf) uses 13 endpoint types. For any fixed types and first length in the initial range, at most one second length needs checking. Two adjacent roundings handle the interior rows. The implication from 898 short score bounds to the unrestricted ratio $13/8$ is proved by hand. The short bounds are still computer-assisted. [The recurrence and verification instructions](manuscript/README.md#additional-manuscripts) need no precomputed scores.

## Companion result beyond the golden ratio

The [longer proof](derivation/proof.pdf) and its [finite deductions](derivation/cases.pdf) give the stronger, **computer-assisted** claim

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

The distinction matters because $8/5 < (1+\sqrt{5})/2 < 31/19$. The uniform results crossing the golden ratio still use computation for short merges. It would rule out the deterministic asymptotic for the optimality threshold formulated on pp. 51:2–51:3 of [Li, Sun and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains undetermined here.

Part I gives the induction for first length at least 37 on pages 6–10. Part II records the finite base, including 1,247 exceptional rows and 3,105 auxiliary states. The [verification guide](derivation/README.md) describes the checks and the page index. To rerun the arithmetic checks for this companion only, use the following command from the repository root.

~~~sh
python3 derivation/deduce.py
~~~

## Earlier versions and additional bounds

- [Savings estimate through 77/36](hand/extension.pdf) and [verification instructions](hand/README.md). The computer-assisted bound is $S\le\max(0,\lceil8(19n-31m-5)/347\rceil)$ for $m\le n\le77m/36$. The constant 5 can be replaced by 11 for $m\ge16$.
- [Compact proof through 31/19](paper/proof.pdf) and [table replay](paper/README.md).
- [Original result through 13/8](paired/paired_merge.pdf) and [finite certificate](paired/README.md).

These are research manuscripts. Independent review and Lean formalization remain open.
