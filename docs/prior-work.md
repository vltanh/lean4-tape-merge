# The comparison threshold for merging

Consider two increasing lists of distinct keys with $1\le m\le n$.
The algorithm knows the internal orders and can compare any cross-list pair,
with later queries chosen from earlier answers. Write $M(m,n)$ for the least
worst-case depth of a deterministic comparison tree that identifies every
interleaving. Comparing the current heads costs at most $m+n-1$.

The [article](paper/main.pdf) studies when **every** such tree needs
that depth. Its affine bounds $19n\le31m+5$ for all sizes and $19n\le31m+8$
for $m\ge15$ put the asymptotic lower bound above the golden ratio. A
finite upper bound in the literature is particularly close. At $(9,15)$
a tree of depth 22 saves a comparison. Its ratio is $5/3$, just $2/57$
above $31/19$.

## Which threshold?

| Question | Quantity | Evidence |
| --- | --- | --- |
| How small can the ratio be at a saving? | $\rho_0=\inf\{n/m:M(m,n)<m+n-1\}$ | The article gives $\rho_0\ge31/19$. The [Smith and Lang table](https://rangevoting.net/WarrenSmithPages/homepage/mergepap-mtable6.ps) gives $\rho_0\le5/3$. |
| How far does equality extend for each $m$? | $\alpha(m)=\max\{n\ge m:M(m,n)=m+n-1\}$ | Taking $n=\lfloor31m/19\rfloor$ in the article gives $\liminf \alpha(m)/m\ge31/19$. [Li, Sun and Zhang, Theorem 3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) give $\alpha(m)\le2m-3$ for $m\ge7$. |
| When does a positive fraction of comparisons become avoidable? | $\mu(r)=\lim_{m\to\infty,\ n/m\to r} M(m,n)/m$ | Section 6 of the article identifies a closed interval on which $\mu(r)=1+r$. [Binary merge](https://doi.org/10.1137/0201004) gives $\mu(r)\le2+r/2<1+r$ for $2<r<4$. A constant saving at $2m$ leaves the value of $\mu(2)$ undecided. |

Knuth's conjectured increment inequalities are
$M(m,n+1)\le M(m,n)+1\le M(m+1,n)$ for $m\le n$.
The left inequality would make the saving nondecreasing in $n$.
Without that inference a saving at one pair can bound $\rho_0$ while
saying little about the last equality for large $m$. The [ISAAC paper,
pp. 51:2–51:3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol064-isaac2016/LIPIcs.ISAAC.2016.51/LIPIcs.ISAAC.2016.51.pdf#page=2)
specifies deterministic algorithms and states the prediction
$\alpha(m)=\varphi m+o(m)$, with $\varphi=(1+\sqrt5)/2$. The article
addresses this precise formulation.

## Deterministic lower bounds

| Source | Result and method |
| --- | --- |
| Graham and Karp, as reported by [Knuth, *Sorting and Searching*, §5.3.2](https://www-cs-faculty.stanford.edu/~knuth/taocp.html) and [Li, Sun and Zhang](https://arxiv.org/abs/1610.03266) | For $n=m$ an alternating interleaving makes every adjacent pair indispensable. The argument covers $n=m+1$ as well. An output has at most $2m$ adjacent unlike pairs, so this argument alone runs out at $m+1$. |
| Hwang and Lin, Knuth, as credited by [Stockmeyer and Yao](https://doi.org/10.1137/0209006) | The early fixed-difference results cover $n=m+d$ with $d=2,3$ and $d=4$, respectively. |
| [Murphy and Paull, Rutgers DCS-TR-72 (1978)](https://doi.org/10.7282/T33200CN), [Information and Control (1979)](https://doi.org/10.1016/S0019-9958%2879%2990186-4) | A game on an $m\times n$ board propagates each comparison through a rectangle. The journal abstract gives the $3/2$ range. In the report, Theorem 1(a) includes $M(2k,3k+1)=5k$ for positive $k$. |
| Christen, *On the optimality of the straight merging algorithm* (1978) | [Li, Sun and Zhang](https://doi.org/10.1007/s00453-020-00690-x) credit an independent $3/2$ result. The [bibliography of Fernandez de la Vega, Kannan and Santha](https://doi.org/10.1137/0222019) identifies Montréal DIRO Publication 296. This attribution is secondary. |
| [Stockmeyer and Yao, SIAM Journal on Computing (1980)](https://doi.org/10.1137/0209006) | $M(m,m+d)=2m+d-1$ for $m\ge2d-2$, equivalently $n\le\lfloor3m/2\rfloor+1$. The additive unit matters. At $m=4$ this includes $n=7$, while $\lfloor38m/25\rfloor=6$. |
| Li, Sun and Zhang, [ISAAC (2016)](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51), [extended preprint](https://arxiv.org/abs/1610.03266), [Algorithmica (2020)](https://doi.org/10.1007/s00453-020-00690-x) | Theorem 1 of the conference paper gives equality for $25n\le38m$. The proof propagates inequalities under the shift $(25,38)$. Theorem 2 limits Knuth's disjunctive adversary at $n\ge9\lceil m/5\rceil$. This is a limit on a proof method. |

### What a cut can preserve

[Murphy and Paull’s report](https://doi.org/10.7282/T33200CN)
on pp. 5–9 includes oracles constrained by $A_1>B_1$, $A_m<B_n$, or both.
Lemmas 2 and 3 match constraints along a shared column to prevent one
subproblem from giving information about the other. These are close
precursors of private endpoint conditions and sharing a pivot.
[Smith and Lang, §§3.1 and 3.5](https://rangevoting.net/WarrenSmithPages/homepage/mergepap.ps)
encode known comparisons as rank intervals and split a position when
the intervals separate. [Li, Sun and Zhang, §7](https://arxiv.org/pdf/1610.03266#page=20)
ask about delaying the split for several queries.

The [splitting lemma](paper/elementary.tex) distinguishes a **private**
first or last key, which the adversary must keep possible, from a
**public** comparison, which every completion must respect. At a shared
cut the intended words meet at a pivot. If a child still has ambiguous
public outputs, its copy of the pivot stays in the varying word. A query
can also remain a public constraint inside that child. The [endpoint
induction](paper/endpoints.tex) budgets the resulting costs, and the
[extension](paper/extension.tex) uses $8\cdot31-19\cdot13=1$ to
locate potential failures of the shorter estimates.

## Finite upper bounds and the exception at $(9,15)$

Murphy and Paull [p. 11](https://doi.org/10.7282/T33200CN) single out
$A_5:B_8$ as the necessary opening query to save a comparison at $(9,15)$.
It is the root of the [Smith and Lang diagram](https://rangevoting.net/WarrenSmithPages/homepage/M.9.15.ps).
Their [1994 manuscript](https://rangevoting.net/WarrenSmithPages/homepage/mergepap.ps),
§§3.11, 3.12 and 5.1, describes independent computer checks and the
abbreviations in the trees. At a partition the diagram omits the subtrees.
A transposition can reuse a solved position.

| Lengths | Tape | Reported $M$ | Ratio | Source |
| --- | ---: | ---: | ---: | --- |
| $(7,12)$ | 18 | 17 | $12/7$ | [Tree](https://rangevoting.net/WarrenSmithPages/homepage/M.7.12.ps) and [ISAAC p. 51:2](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) |
| $(9,15)$ | 23 | 22 | $5/3$ | [Tree](https://rangevoting.net/WarrenSmithPages/homepage/M.9.15.ps) and [bounds table](https://rangevoting.net/WarrenSmithPages/homepage/mergepap-mtable6.ps), row 15, column 9 |
| $(10,17)$ | 26 | 25 | $17/10$ | [Tree](https://rangevoting.net/WarrenSmithPages/homepage/M.10.17.ps) and [bounds table](https://rangevoting.net/WarrenSmithPages/homepage/mergepap-mtable6.ps), row 17, column 10 |

The table's key in §2 distinguishes lower bounds from algorithms.
The [Lean certificate](../TapeMerge/Nine.lean) proves $M(9,15)\le22$
with a tree found by [a separate search](../scripts/nine.py).
Its first query compares $A_5$ and $B_8$. The [elementary savings
bound](paper/elementary.tex) gives $M(9,15)\ge22$ at $5n-8m=3$.
Within $5n\le8m+3$ the article proves equality with tape everywhere else.
Indeed, $5n=8m+3$ implies $m\equiv4\pmod5$, and from $m=14$ onward
the excess $19n-31m=(57-3m)/5$ is at most 3. The remaining pair
$(4,7)$ lies in Stockmeyer and Yao's range. At $(7,12)$ the
[same search procedure](../TapeMerge/Seven.lean) gives the upper bound 17.
The [saving estimate in Appendix C](paper/certificate.tex) supplies the
matching lower bound.

## Other lengths and algorithms

| Regime | What is known |
| --- | --- |
| Fixed $m$ | Insertion costs $\lceil\log_2(n+1)\rceil$. For $m=2$ see [Hwang and Lin (1971)](https://doi.org/10.1007/BF00289521) and [Graham (1971)](https://mathweb.ucsd.edu/~ronspubs/71_07_sorting.pdf). For $m=3$ see [Murphy's technical report (1978)](https://doi.org/10.7282/t3-24m2-c806) and [Hwang's constructive solution (1980)](https://doi.org/10.1137/0209026). [Schulte Mönting (1981)](https://doi.org/10.1016/0304-3975%2881%2990003-7) solves $m=4$ and gives tight bounds for $m=5$. [Alagar, Bui and Thanh (1983)](https://doi.org/10.1007/BF01933617) study how long a chain can be merged within a specified budget. |
| Block and insertion methods | For $b=\lfloor\log_2(n/m)\rfloor$, [Hwang and Lin (1972)](https://doi.org/10.1137/0201004) give the binary-merge bound $m(1+b)+\lfloor n/2^b\rfloor-1$. It coincides with tape's bound through $n=2m$. [Hwang and Deutsch (1973)](https://doi.org/10.1145/321738.321749) optimize over a class of insertive algorithms. |
| Large ratios | [Christen, FOCS (1978)](https://doi.org/10.1109/SFCS.1978.20) studies forward testing and backward insertion. [Li, Sun and Zhang, p. 51:3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) report $M(m,n)=\lfloor(11m+n-3)/4\rfloor$ on $5m-3\le n\le7m$. [Manacher (1979)](https://doi.org/10.1145/322139.322144) and [Thanh and Bui (1982)](https://doi.org/10.1007/BF01934409) give linear savings over binary merge at large ratios. |
| Near $2m$ | [Li, Sun and Zhang, Theorem 3](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51) give $M(m,2m-2)\le3m-4$ for $m\ge7$ and $M(m,2m+k)\le3m+\lfloor k/2\rfloor-2$ for $m\ge5$, $k\ge-1$. Together these cover the tail needed for the upper bound on $\alpha(m)$. At $m\ge10$ they give $M(m,2m)\le3m-3$. Compare §6's lower bound $\lceil583m/206\rceil-6$ and Appendix C's certificate-based $\mu(2)\ge985/347$. |

## Related models

* **Partial information.** With given relations between the chains there
  can be fewer than $\binom{m+n}{m}$ interleavings. For $N$ possible linear
  extensions, [Linial (1984)](https://doi.org/10.1137/0213049) proves an
  upper bound $\log_2 N/\log_2\varphi$ with a sharp universal multiplier.
  Here the golden ratio measures the cost relative to information.
* **Randomization.** [Fernandez de la Vega, Kannan and Santha (1993)](https://doi.org/10.1137/0222019)
  study expected cost on a worst input. With $s=(\sqrt5-1)/2$,
  [ISAAC equation (1)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol064-isaac2016/LIPIcs.ISAAC.2016.51/LIPIcs.ISAAC.2016.51.pdf#page=4)
  attributes the leading cost $sn+(1+s)m$ for $1+s\le n/m\le2+s$ to their
  algorithm. At $(19t,31t)$ this is $(19+50s)t$. The article's deterministic
  value is $50t-1$. The difference in leading coefficients is
  $31-50s=56-25\sqrt5>0$, since $56^2>5\cdot25^2$.
* **Average cost.** [Tanner (1978)](https://doi.org/10.1137/0207002)
  bounds the mean by $1.06\log_2\binom{m+n}{m}$.
  [Thanh, Alagar and Bui (1986)](https://doi.org/10.1016/0196-6774%2886%2990026-X)
  study optimal expected cost for short chains. [Fernandez de la Vega,
  Frieze and Santha (1998)](https://doi.org/10.1007/PL00009235) analyze
  the mean and concentration for binary merge at fixed ratio.
* **Searching a grid.** [Linial and Saks (1985)](https://doi.org/10.1016/0196-6774%2885%2990020-3)
  relate the problem to searching an ordered matrix, as explained on
  [ISAAC p. 51:4](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51).
  [Tseng's December 2026 preprint, version 2](https://doi.org/10.5281/zenodo.24885459)
  applies staircase search to monotone chip test outcomes.
* **A fixed merge schedule.** The Linux [list sorting implementation](https://github.com/torvalds/linux/blob/2687c848e57820651b9f69d30c4710f4219f7dbf/lib/list_sort.c#L143-L255)
  chooses pending runs by their lengths, as described in the
  [2019 schedule change](https://github.com/torvalds/linux/commit/b5c56e0cdd62979dd538e5363b06be5bdf735a09).
  Section 6 concerns the last merge of those runs. It does not give a bound
  on the whole sort or on a different schedule.

## Formal proofs and search scope

[Lean's list sorting lemmas](https://github.com/leanprover/lean4/blob/v4.37.0-rc2/src/Init/Data/List/Sort/Lemmas.lean)
describe order, permutation and stability properties of a specified algorithm.
[Sternagel's Isabelle development](https://isa-afp.org/entries/Efficient-Mergesort.html)
and its [comparison analysis](https://isa-afp.org/browser_info/current/AFP/Efficient-Mergesort/outline.pdf#page=6)
cover natural mergesort and bound the cost of merging. The minimax lower
bound quantifies over all adaptive trees, including trees that compare
keys far from the heads.

The search on 19 December 2026 covered arXiv full text, DBLP, publisher
abstracts, the Rutgers reports, [Smith's research archive, item 25](https://rangevoting.net/WarrenSmithPages/homepage/works.html),
OpenAlex citations of [Stockmeyer and Yao](https://openalex.org/W1978676087),
[the probabilistic results](https://openalex.org/W2068419198), the
[ISAAC](https://openalex.org/W2531014806) and
[Algorithmica](https://openalex.org/W3008886243) papers, and web searches
of GitHub, Palomar and the Archive of Formal Proofs. Queries included
“tape merge”, “optimality of linear merge”, “minimum comparison merging”,
“Knuth's adversary”, “golden ratio”, “38/25”, “13/8”, “31/19”, and the
article title, with searches for corrections and mechanized proofs.
The search located no independent proof of the article's affine bounds,
competing improvement at the same slope, or erratum to the article.
Citation indexes can miss unpublished work, and a search does not establish
priority.
