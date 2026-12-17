# Tape merge beyond the golden ratio

For sorted lists of distinct keys, let $M(m,n)$ be the optimal deterministic worst-case comparison count. The [proof by cases](derivation/README.md) gives

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

The ratio $31/19\approx1.63158$ exceeds the golden ratio. This contradicts the deterministic asymptotic for the optimality threshold stated by [Li, Sun and Zhang, pp. 51:2–51:3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains open.

The [earlier extension](hand/extension.pdf) also bounds the largest possible saving over tape merge. For all $1\le m\le n\le 77m/36$,

$$m+n-1-M(m,n)\le \max\left(0,\left\lceil\frac{8(19n-31m-5)}{347}\right\rceil\right).$$

The constant 5 can be replaced by 11 for $m\ge16$. At the outer ratio this gives $M(36t,77t)\ge105t-1$ for every positive integer $t$.

## Read and verify

Start with [Part I, the manuscript](derivation/proof.pdf) and [Part II, the finite deductions](derivation/cases.pdf). Pages 6–10 of Part I give the hand induction for all sizes with first length at least 37. Pages 11–13 reduce the finite base to explicit cases. The printed index to Part II is on page 22.

The finite base was generated and checked by computer. Part II gives the child references and score sums for 1,247 exceptional rows and 3,105 auxiliary states. See the [reading guide](derivation/README.md) for the verification scope and page index. Run the arithmetic checks from the repository root with

~~~sh
python3 derivation/deduce.py
~~~

## Earlier proofs and the savings estimate

- [Earlier compact proof with tables](paper/proof.pdf) and [replay instructions](paper/README.md)
- [Original 13/8 proof](paired/paired_merge.pdf) and [finite certificate](paired/README.md)
- [31/19 proof](hand/extension.pdf), [source](hand/extension.tex) and [verification details](hand/README.md)

Run the checks for the original proof and extension from the repository root with

~~~sh
bash hand/verify.sh
~~~

The proofs remain computer-assisted for finite cases. External review and Lean formalization remain open.
