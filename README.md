# Tape merge beyond the golden ratio

For sorted lists of distinct keys, let $M(m,n)$ be the optimal deterministic worst-case comparison count. The [proof with all cases printed](paper/proof.pdf) gives

$$M(m,n)=m+n-1 \qquad (1\le m\le n\le 31m/19).$$

The ratio $31/19\approx1.63158$ exceeds the golden ratio. This contradicts the deterministic asymptotic for the optimality threshold stated by [Li, Sun and Zhang, pp. 51:2–51:3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). The exact threshold remains open.

The [earlier extension](hand/extension.pdf) also bounds the largest possible saving over tape merge. For all $1\le m\le n\le 77m/36$,

$$m+n-1-M(m,n)\le \max\left(0,\left\lceil\frac{8(19n-31m-5)}{347}\right\rceil\right).$$

The constant 5 can be replaced by 11 for $m\ge16$. At the outer ratio this gives $M(36t,77t)\ge105t-1$ for every positive integer $t$.

## Read and verify

The [self-contained proof](paper/proof.pdf) gives a hand argument for every interior comparison on pages 6–7. Page 8 treats the original problem's first 18 rows at large lengths. The remaining finite cases are printed on pages 11–171. Replay them using only Python and the [plain text tables](paper/ledger.txt) with

~~~sh
python3 paper/replay.py
~~~

See the [reading guide](paper/README.md) for worked examples and verification scope.

## Earlier proofs and the savings estimate

- [Original 13/8 proof](paired/paired_merge.pdf) and [finite certificate](paired/README.md)
- [31/19 proof](hand/extension.pdf), [source](hand/extension.tex) and [verification details](hand/README.md)

Run the checks for these earlier proofs from the repository root with

~~~sh
bash hand/verify.sh
~~~

Both approaches remain computer-assisted for finite cases. External review and Lean formalization remain open.
