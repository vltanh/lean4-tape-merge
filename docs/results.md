# Results on deterministic merging

[Article](paper/main.pdf) · [Formal statements](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean) · [Proof dependencies](proofs.md) · [Prior work](prior-work.md)

The default hypotheses are $1\le m\le n$ and distinct keys. Write $M(m,n)$ for the least worst-case comparison count and $S(m,n)=m+n-1-M(m,n)$ for the saving over tape merge. Names in the tables refer to `TapeMerge.Palomar` unless a library link specifies otherwise. All divisions in Lean on natural numbers round down. For example, `(x + 346) / 347` represents $\lceil x/347\rceil$ for $x\ge0$.

## Optimality and the golden ratio

| Article | Condition or quantity | Conclusion | Declaration |
| --- | --- | --- | --- |
| §1 | $\alpha(m)=\max\{n\ge m:S(m,n)=0\}$ | Existence for every $m\ge1$ and uniqueness by [`Alpha.unique`](../TapeMerge/Threshold.lean) | `last_exists` |
| Theorem 1 | $19n\le31m+5$ | $S=0$ | `affine` |
| Theorem 1 | $m\ge15$, $19n\le31m+8$ | $S=0$ | `affine_large` |
| Corollary 2 | $m\to\infty$ | $\liminf\alpha(m)/m\ge31/19>13/8>\varphi$, excluding convergence to $\varphi$ | `golden` |
| Theorem 3 | $5n\le8m+2$ | $S=0$ | `elementary` |
| Theorem 8 | $8n\le13m$ | $S=0$ | `crossing` |
| Theorem 8 | $m\ge15$, $8n\le13m+4$ | $S=0$ | `crossing_large` |
| §6.1 | $5n\le8m+3$ | $S=0$ except for $S(9,15)=1$ | `one_extra`, `exception` |
| Appendix C | $n\le L_8(m)$ or $n\le L_{19}(m)$ | $S=0$ | `endpoint_eight`, `endpoint_nineteen` |

The [corrected endpoints](../TapeMerge/Endpoints.lean) use $[P]=1$ when $P$ holds and $0$ otherwise.

$$
L_8(m)=\left\lfloor\frac{13m+6}{8}\right\rfloor-[m\in\{7,9,10,12,15\}],
$$

$$
L_{19}(m)=\left\lfloor\frac{31m+11}{19}\right\rfloor-[m\in\{7,9,12,15\}]+[m\in\{2,18,21\}].
$$

The [comparison of endpoints](../TapeMerge/Consequences.lean) proves $L_8(m)\le L_{19}(m)$. Each formula is a lower bound on the last optimal length. None of these implications requires savings to be monotone in $n$.

## Adversary and integer cuts

| Article | Mathematical content | Lean library |
| --- | --- | --- |
| §§1 and 3.2 | Sorted keys give monotone ranks. Every valid rank word is realized by distinct keys occupying all positions. | [`valid_iff_realizable`, `Valid.positions`, `Valid.cover`](../TapeMerge/Words.lean) |
| §3.2 | Tape merge gives the upper bound. Alternating outputs force equality at $m$ and $m+1$. | [`tapeUpper`, `alternatingScore`, `alternating`](../TapeMerge/Basic.lean) |
| Lemma 4 | Scores add for adjoining pieces, including a shared $B$ at the cut. Answering a fresh comparison contributes a unit. | [`Score.split`, `Score.answer`](../TapeMerge/Split.lean), [`Score.byAnswers`](../TapeMerge/Responses.lean) |
| Lemma 5 | Free and prescribed ends obey the caps for $F,B,C$, with the exceptions for $BB$ and $CC$. | [`EndSymbol.cap`](../TapeMerge/Elementary.lean), [`endpointCaps`](../TapeMerge/Rows.lean) |
| Lemma 6 | The low and high answers cover a row in the stated range of lengths. | [`coveredRow`](../TapeMerge/Rows.lean) |
| §3.5 | At $(6,8)$ the public answer $A_5<B_8$ can leave the full cost 13. | [`Tables.s1020`](../TapeMerge/Tables/Cases00.lean), with right mark $(2,1)$ |
| Lemma 11 | For coprime positive $Q,P$, allowed intervals of width at least $P-1$ with extremes $L,U$ cover adjacent cuts for every row exactly when $U-L\ge Q+2P-1$. | [`span`](../TapeMerge/Span.lean), `rounding` |
| Appendix C | Simultaneous affine estimates imply the endpoint and saving bounds for all lengths. | [`affine`, `unmarked`, `endpoint`, `savings`](../TapeMerge/Main.lean) in `TapeMerge` |

The span condition concerns rounding. The actual cuts must satisfy the length restrictions and preserve the endpoint information. The [induction](../TapeMerge/Step.lean) handles a cut by decreasing total length and a retained answer by decreasing the number of unmarked ends.

## Savings and counting

Put $e=5n-8m$, $E=19n-31m$ and let $c=5$ for $m<16$ and $c=11$ otherwise. Write $x_+=\max(0,x)$.

| Article | Range | Bound | Declaration |
| --- | --- | --- | --- |
| §2 | $b\in\mathbb N$ | $M\le m(1+b)+\lfloor n/2^b\rfloor-1$ | `blocks` |
| §2 | All lengths | $M\ge\lceil\log_2\binom{m+n}{m}\rceil$ | `counting` |
| Corollary 7 | $6n\le13m$, $e=17h+r>2$, $0\le r<17$ | $S\le2h+1+[r\ge13]$ | `elementary_savings` |
| §3 | $8m/5\le n\le2m$ | $M-\log_2\binom{m+n}{m}\ge(47/17-\log_2(27/4))m-2$ with positive coefficient | `gap` |
| Proposition 9 | $12n\le25m$, $E>0$ | $S\le5\lfloor E/206\rfloor+5$ | `linear_savings` |
| Proposition 12 | $36n\le77m$ | $S\le\lceil8(E-c)_+/347\rceil$ | `certificate_savings` |
| Proposition 12 | $t\ge1$ | $M(36t,77t)\ge105t-1$ | `outer` |

At $n=2m$, `twice` gives $M(m,2m)\ge\lceil47m/17\rceil-2$ and $M(m,2m)\ge\lceil583m/206\rceil-6$. The [specialization of Proposition 12](../TapeMerge/Consequences.lean) gives $S(m,2m)\le\lceil8(7m-c)_+/347\rceil$ and hence $\mu(2)\ge985/347$. The [counting proof](../TapeMerge/Counting.lean) compares the cost with the real logarithm before rounding.

## Limits and thresholds

The [rate proof](../TapeMerge/Rate.lean) uses superadditivity under concatenation and monotonicity in the lengths. A finite block of sizes $p,q$ contributes $cM(p,q)$ when $c\ge0$, $cp\le1$ and $cq\le r$. The supremum over such blocks is the joint limit.

| Article | Declaration | Statement |
| --- | --- | --- |
| Proposition 10 | `limit` | $M(m,n)/m\to\mu(r)$ whenever $m\to\infty$ and $n/m\to r\ge1$. |
| Proposition 10 | `shape` | $\mu$ is continuous, nondecreasing and concave on $[1,\infty)$. The set where $\mu(r)=1+r$ is $[1,\lambda]$. |
| §6.3 | `first_saving` | For $\rho_0=\inf\{n/m:S(m,n)>0\}$ with $1\le m\le n$, $31/19\le\rho_0\le5/3$. |
| §6.3 | `threshold_chain` | $\rho_0\le\liminf\alpha(m)/m\le\limsup\alpha(m)/m\le\lambda\le2$. |
| §7 | `at_two` | $\mu(2)=3$ if and only if $\lambda=2$. |

An isolated saving bounds $\rho_0$ from above. A strictly smaller limiting rate requires a saving proportional to $m$. These distinctions matter when interpreting the finite trees of [Smith and Lang](https://rangevoting.net/WarrenSmithPages/homepage/mergepap.ps).

## Exact values and applications

| Lengths | Result | Declaration |
| --- | --- | --- |
| $(19t,31t)$, $t\ge1$ | $M=50t-1$ | `ray` |
| $(7,12)$ | $M=17$ | [`seven`](../TapeMerge/Seven.lean) |
| $(9,15)$ | $M=22$ | [`exception`](../TapeMerge/Nine.lean) |
| $(95,155)$, $(100,160)$, $(1000,1632)$ | $M=249,259,2631$ respectively | `examples` |
| $(1000,2000)$ | $M\ge2837$ | `double_example` |
| $(p,N-p)$, $p\ge16$, $2p\le N\le p+\lfloor(31p+8)/19\rfloor$ | $M=N-1$ | `last_merge` |
| $(128,208)$ and $(128,209)$ | $M=335$ and $336$ | `examples` |

When $p$ is a power of two in this range, [`Schedule.final_lengths` and `Schedule.optimal_final`](../TapeMerge/Schedule.lean) identify the final pair from the pending run lengths. The model counts comparisons at that merge. Machine pointers, stability with equal keys, total sorting costs and running time lie outside it.

## Open questions

The [questions in §7](paper/consequences.tex) concern attainment of $\rho_0$, the proposed sufficient ratio $18/11$, convergence of $\alpha(m)/m$, and whether $\lambda$ can exceed its upper limit. The adversary questions ask how many public comparisons a piece needs and whether a uniform choice of cuts can replace the marked tables. Randomized and average-cost merging have [different objectives](prior-work.md#related-models).
