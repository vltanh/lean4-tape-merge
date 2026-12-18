# When is tape merge optimal?

**Current paper** · [The worst-case optimality of tape merge beyond the golden ratio](ams/tape_merge.pdf) · [Reading and verification guide](ams/README.md) · [XeLaTeX sources](ams/tape_merge_sources.zip)

The AMS article combines the three inductions and their finite deductions. It answers the deterministic golden-ratio conjecture as stated by [Li, Sun, and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). For $1\le m\le n$,

$$19n\le31m+5\quad\Longrightarrow\quad M(m,n)=m+n-1.$$

For $m\ge15$ the intercept increases to 8. The exact threshold remains open. Sections 6 and 7 give a bound at ratio two, distinguish three threshold questions, and describe the limits of the proof method. Appendix C records stronger results that require separate computer verification.

## Earlier versions of the proof

[Complete proof through 31/19, 58 pages](factor/tape_merge_paired.pdf) · [Reading guide](factor/README.md) · [Child bounds](factor/references.txt) · [Reversed rows](factor/reversals.txt) · [13-page extension](hand31/proof31.pdf)

[Complete 13/8 manuscript](hand13/tape_merge_13_8.pdf) · [Guide to the cases](hand13/README.md) · [Ten-page 8/5 proof](manuscript/tape_merge.pdf) · [LaTeX source](manuscript/tape_merge.tex) · [Guide to the proof](manuscript/README.md)

Let $M(m,n)$ be the fewest comparisons needed in the deterministic worst case to merge two sorted lists of distinct keys. An algorithm may compare any pair adaptively. Tape merge compares the two current heads and uses at most $m+n-1$ comparisons.

## Tape merge through 31/19

The [13-page extension](hand31/proof31.pdf) gives

$$M(m,n)=m+n-1 \qquad (1\le m\le n,\quad 19n\le31m).$$

For $m\ge15$ the argument gives $19n\le31m+8$. The key identity $8\cdot31-19\cdot13=1$ limits the possible lengths of an instance beyond the earlier endpoint bounds. Just five uses of unavailable short suffixes survive the length and slack tests. Two cuts in row 3 cover all five.

The [58-page proof](factor/tape_merge_paired.pdf) groups rows by which side of a known comparison they lie on. This leaves every prefix in the grouped rows unmarked. A collection of 97 sequences reuses 177 prefix bounds across 942 claims. Reading from the opposite end also eliminates 60 of the 210 replacement rows. The [guide](factor/README.md) explains the reductions and the optional arithmetic checks.

The finite appendix now takes 23 pages. The [69-page proof](short/tape_merge_short.pdf) and the [original 190-page proof](hand31/tape_merge_31_19.pdf) remain available.

Computer searches helped discover the proof and software checked the finite deductions. The complete argument can be followed on paper, with substantial casework. Independent review remains open.

## A proof by cases through 13/8

The [complete manuscript](hand13/tape_merge_13_8.pdf) gives

$$M(m,n)=m+n-1 \qquad (1\le m\le n,\quad 8n\le13m).$$

For $m\ge15$ the same argument allows $8n\le13m+4$. In particular $13/8>(1+\sqrt{5})/2$ since $13^2-13\cdot8-8^2=1$.

The 11-page induction uses two rounded cuts and 13 endpoint types. The 156-page appendix supplies the short arguments explicitly, including 210 replacement rows and 2,539 numbered deductions. The final ten pages reproduce the elementary results used in the induction. A computer found and checked the cases. The printed deductions can be checked on paper. The [guide](hand13/README.md) gives page ranges and an optional arithmetic check.

## Shorter hand proof through 8/5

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

## Earlier reduction through 13/8

[The seven-page reduction](manuscript/reduction.pdf) uses 13 endpoint types. For any fixed types and first length in the initial range, at most one second length needs checking. Two adjacent roundings handle the interior rows. The implication from 898 short score bounds to the unrestricted ratio $13/8$ is proved by hand. This earlier approach uses a computer to prove the short bounds. The new proof above bypasses that recurrence. [The recurrence and verification instructions](manuscript/README.md#additional-manuscripts) need no precomputed scores.

## Earlier computer-assisted proof through 31/19

The [longer proof](derivation/proof.pdf) and its [finite deductions](derivation/cases.pdf) give an earlier **computer-assisted** proof of the same ratio

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

Either of the ratios $13/8$ and $31/19$ would rule out the deterministic asymptotic for the optimality threshold formulated on pp. 51:2–51:3 of [Li, Sun and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains undetermined here.

Part I gives the induction for first length at least 37 on pages 6–10. Part II records the finite base, including 1,247 exceptional rows and 3,105 auxiliary states. The [verification guide](derivation/README.md) describes the checks and the page index. To rerun the arithmetic checks for this companion only, use the following command from the repository root.

~~~sh
python3 derivation/deduce.py
~~~

## Earlier versions and additional bounds

- [Savings estimate through 77/36](hand/extension.pdf) and [verification instructions](hand/README.md). The computer-assisted bound is $S\le\max(0,\lceil8(19n-31m-5)/347\rceil)$ for $m\le n\le77m/36$. The constant 5 can be replaced by 11 for $m\ge16$.
- [Compact proof through 31/19](paper/proof.pdf) and [table replay](paper/README.md).
- [Original result through 13/8](paired/paired_merge.pdf) and [finite certificate](paired/README.md).

These are research manuscripts. Independent review and Lean formalization remain open.
