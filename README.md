# The worst-case optimality of tape merge beyond the golden ratio, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-tape-merge/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-tape-merge/actions/workflows/lean.yml?query=branch%3Amain)

How unequal can two sorted lists be before looking ahead saves a comparison? Tape merge compares the current heads and takes the smaller key. For lists of distinct keys of lengths $1\le m\le n$, its worst case costs $m+n-1$ comparisons. Even a deterministic algorithm free to compare any pair adaptively needs that many when

$$
19n\le 31m+5 \qquad\text{or}\qquad m\ge 15 \ \text{ and }\ 19n\le 31m+8.
$$

Let $\alpha(m)$ be the largest $n\ge m$ for which tape merge is optimal. The bound gives

$$
\liminf_{m\to\infty}\frac{\alpha(m)}m \ \ge\ \frac{31}{19} \ >\ \frac{13}{8} \ >\ \frac{1+\sqrt5}{2}.
$$

This rules out the deterministic golden-ratio prediction stated by [Li, Sun and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). Whether $\alpha(m)/m$ converges remains open.

[Manuscript (PDF)](docs/paper/main.pdf) · [Manuscript source](docs/paper/) · [Results](docs/results.md) · [Prior work](docs/prior-work.md)

![At m equal to 95 the sufficient bounds reach n equal to 144, 152, 154 and 155.](docs/figures/endpoints.svg)

*For $m=95$, the $31/19$ bound reaches $n=155$. Every correct tree needs at least 249 comparisons on some input. Each dot marks the reach of a sufficient condition. The last optimal length could be larger.*

## Definitions

An interleaving is determined by the number $w_i$ of keys from list $B$ preceding each $A_i$. These ranks form a nondecreasing sequence in $[0,n]$. A comparison asks whether $j\le w_i$. At a leaf of a correct tree all remaining inputs agree on every rank. Write $M(m,n)$ for the minimum worst-case depth.

[Rank words and trees](TapeMerge/Defs.lean) · [Realization by distinct keys](TapeMerge/Words.lean) · [Minimum and limiting rate](TapeMerge/Rate.lean)

## Results

[Challenge](Palomar/Challenge.lean) states the results independently. [Solution](Palomar/Solution.lean) proves them in the namespace `TapeMerge.Palomar`. The [result map](docs/results.md) gives hypotheses, formulas, source locations and supporting lemmas.

| Declaration | Statement |
| --- | --- |
| `affine`, `affine_large`, `ray` | The $31/19$ bounds above give $M(19t,31t)=50t-1$ for $t\ge1$. |
| `last_exists`, `golden` | The last optimal length exists for every positive $m$. Its ratio cannot tend to the golden ratio. |
| `elementary`, `one_extra`, `exception` | Tape merge is optimal through $5n\le8m+3$ except at $(9,15)$, where $M=22$. |
| `crossing`, `crossing_large` | Optimality holds for $8n\le13m$, or $8n\le13m+4$ when $m\ge15$. |
| `endpoint_eight`, `endpoint_nineteen` | The [integer endpoints](TapeMerge/Endpoints.lean) include the small-length corrections in Appendix C. |
| `counting`, `gap`, `blocks` | Counting interleavings gives a lower bound. The gap above their logarithm grows linearly on $8/5\le n/m\le2$. Block merging supplies upper bounds. |
| `elementary_savings`, `linear_savings`, `certificate_savings` | Explicit bounds on $m+n-1-M(m,n)$ extend beyond the optimality interval. |
| `twice`, `outer`, `double_example` | In particular $\mu(2)\ge985/347$ and $M(1000,2000)\ge2837$. |
| `limit`, `shape`, `at_two` | The limiting rate $\mu(r)$ is continuous, nondecreasing and concave. It equals $1+r$ on a closed interval $[1,\lambda]$. |
| `first_saving`, `threshold_chain` | The infimum $\rho_0$ of ratios with a saving lies in $[31/19,5/3]$. The limiting lower and upper ratios of $\alpha(m)$ lie between $\rho_0$ and $\lambda\le2$. |
| `rounding`, `last_merge`, `examples`, `seven` | The span criterion determines when adjacent cuts cover a row. Applications include the last merge in a run schedule and exact finite costs. |

## Proof outline

An adversary can promise privately that a particular list supplies the first or last key. The algorithm sees only the comparisons it has made. When adjacent subproblems share a pivot, private promises let the adversary combine their lower bounds without revealing the pivot's position.

A comparison can also stay inside a smaller problem as a public constraint. The induction keeps track of these constraints, the private endpoints and how many comparisons a bound falls short of $m+n-1$. Finite deductions handle short lists. For long lists the excess $19n-31m$ determines which cuts pay for both children.

| Argument | Lean |
| --- | --- |
| Comparison trees, tape merge and binary insertion | [Basic](TapeMerge/Basic.lean), [Threshold](TapeMerge/Threshold.lean) |
| Private endpoints, shared cuts and public answers | [Split](TapeMerge/Split.lean), [Responses](TapeMerge/Responses.lean), [Rows](TapeMerge/Rows.lean) |
| Finite deductions and induction on lengths | [Replay](TapeMerge/Replay.lean), [Band](TapeMerge/Band.lean), [Interior](TapeMerge/Interior.lean), [Main](TapeMerge/Main.lean) |
| Savings, limits, exact trees and applications | [Consequences](TapeMerge/Consequences.lean), [Rate](TapeMerge/Rate.lean), [Nine](TapeMerge/Nine.lean), [Schedule](TapeMerge/Schedule.lean) |

The paper develops successive inductions through $8/5$, $13/8$ and $31/19$. Lean proves the stronger Appendix C estimates directly and derives the affine ranges from them. The [verification guide](docs/verification.md) explains how the finite proof terms and the separate arithmetic checks work.

## Prior work

[Murphy and Paull](https://doi.org/10.7282/T33200CN) used endpoint restrictions and a shared column. [Stockmeyer and Yao](https://doi.org/10.1137/0209006) proved optimality through $\lfloor3m/2\rfloor+1$. [Li, Sun and Zhang](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) reached $38/25$ and studied the limits of an adversary that separates the queried keys. [Smith and Lang](https://rangevoting.net/WarrenSmithPages/homepage/mergepap.ps) gave a [tree at $(9,15)$](https://rangevoting.net/WarrenSmithPages/homepage/M.9.15.ps). That single saving bounds $\rho_0$ from above. It leaves the behavior of $\alpha(m)$ at large $m$ undecided.

[Prior work and search scope](docs/prior-work.md) · [Open questions](docs/results.md#open-questions)

## Verification

Lean and Mathlib are pinned at `v4.37.0-rc2`. Run from the repository root. [Prerequisites and checks](docs/verification.md)

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
TapeMerge/  comparison trees, adversaries, finite deductions and asymptotic bounds
Palomar/    Challenge, Solution, Comparator configuration and metadata
docs/       manuscript, figures, result map, prior work and verification guide
research/   companion proofs, search programs and arithmetic certificates
scripts/    axiom audit, statement checks, tree search and certificate checks
```

[Library entry point](TapeMerge.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
