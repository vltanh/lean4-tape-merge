# Proof dependencies

[Results](results.md) · [Article](paper/main.pdf) · [Verification](verification.md)

The **Paper** column lists the numbered arguments used by each proof, including citations made in running text. The **Lean** column follows proof terms through helper lemmas to the nearest mapped results. Both columns use the labels in the [TeX sources](paper/). The label `assisted` denotes the integer endpoint in Appendix C. The printed endpoint argument uses the span lemma for its rounding calculation. The Lean development specializes that calculation to $P=19$, $Q=31$ in [Interior](../TapeMerge/Interior.lean).

| Label | Result | Paper | Lean | Argument |
| --- | --- | --- | --- | --- |
| result | Theorem 1 | main, thm, glue | assisted | The paper extends the $13/8$ induction and treats small lengths separately. Lean specializes $L_{19}$. |
| threshold | Corollary 2 | result | result | Evaluate the bound at $\lfloor31m/19\rfloor$. |
| main | Theorem 3 | bounds | assisted | The free endpoint gives the elementary range in §3. Lean uses the stronger integer endpoint. |
| glue | Lemma 4 | none | none | Combine public possibilities while preserving a private witness. |
| bounds | Lemma 5 | glue, row | glue | Lean obtains the caps from the affine induction and finite windows. |
| row | Lemma 6 | glue, bounds | glue, bounds | The crossing replies use the caps for the smaller children. |
| saving | Corollary 7 | main, bounds, glue | extra, glue | The paper repeats $(6,14)$ blocks. Lean bounds the residue expression using Proposition 12 at the smaller of $n$ and $\lfloor77m/36\rfloor$, followed by monotonicity of the merge cost. |
| thm | Theorem 8 | main, glue | assisted | The paper uses the weighted induction and the elementary small cases. Lean compares $L_8$ to $L_{19}$. |
| linear | Proposition 9 | glue, saving | extra | The paper uses the $BB5$ estimate of §5.2 and the short terminal construction of Corollary 7. In Lean the stronger ceiling estimate implies the bound directly. |
| limit | Proposition 10 | glue | glue | Independent subproblems give superadditivity. Lean packs scaled finite blocks to identify the joint limit. |
| span | Lemma 11 | none | none | The extreme feasible heights give the span condition and coprimality supplies the worst row. |
| assisted | Appendix C | glue, span | glue | The interval arithmetic at slope $31/19$ is part of the induction. |
| extra | Proposition 12 | glue, assisted | glue | The endpoint and the saving estimate both use the affine bands. Lean applies the bands directly to the terminal piece. |

In the paper, Lemma 5 uses Lemma 6 at the current size. Lemma 6 invokes the bounds of Lemma 5 at strictly smaller sizes. In Lean [the simultaneous induction](../TapeMerge/Step.lean) supplies the bounds before [the crossing argument](../TapeMerge/Rows.lean) uses them.

[Audit.lean](../scripts/Audit.lean) writes the dependency table to `.lake/route_deps.tsv`. [check_sync.py](../scripts/check_sync.py) compares the mapped declarations and the resulting dependencies with this table.
