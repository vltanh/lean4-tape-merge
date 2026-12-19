# Repository guide

[Overview](../README.md) · [Result map](results.md) · [Proof dependencies](proofs.md) · [Verification](verification.md)

## Reading the proof

Start with the [formal statement](../Palomar/Challenge.lean) and [its proof](../Palomar/Solution.lean). The name `affine` in the solution is Theorem 1. In the library, `TapeMerge.affine` is the simultaneous induction that supplies the stronger endpoint. The [library entry point](../TapeMerge.lean) imports the proofs without the challenge.

| Layer | Modules in [TapeMerge](../TapeMerge/) | Purpose |
| --- | --- | --- |
| Model | [Defs](../TapeMerge/Defs.lean), [Words](../TapeMerge/Words.lean) | Interpret sorted keys as rank words and specify adaptive comparison trees. |
| Baselines | [Basic](../TapeMerge/Basic.lean), [Threshold](../TapeMerge/Threshold.lean) | Build tape and block algorithms, force comparisons by alternation and define the last equality. |
| Adversary | [Split](../TapeMerge/Split.lean), [Responses](../TapeMerge/Responses.lean), [State](../TapeMerge/State.lean) | Combine private witnesses, reverse the lists, and turn responses to fresh queries into scores. |
| Finite deductions | [Finite](../TapeMerge/Finite.lean), [Replay](../TapeMerge/Replay.lean), [Tables](../TapeMerge/Tables/), [Grid](../TapeMerge/Grid.lean) | Justify each local rule and assemble its proof terms into ranges of lengths. |
| Induction hypotheses | [Band](../TapeMerge/Band.lean), [Families](../TapeMerge/Families.lean) | Associate a minimum length gap and a bound on $19n-31m$ to each choice of ends and deficit. |
| Initial lengths | [Low](../TapeMerge/Low.lean), [LowCases](../TapeMerge/LowCases.lean), [BoundaryLeft](../TapeMerge/BoundaryLeft.lean), [Boundary](../TapeMerge/Boundary.lean) | Reduce small excesses and cover the finite boundary. |
| Inductive step | [Short](../TapeMerge/Short.lean), [Interior](../TapeMerge/Interior.lean), [Step](../TapeMerge/Step.lean), [Strategies](../TapeMerge/Strategies.lean) | Supply voluntary cuts, answers at the ends and a rounding argument for interior rows. |
| Endpoints and savings | [Endpoints](../TapeMerge/Endpoints.lean), [Blocks](../TapeMerge/Blocks.lean), [Apply](../TapeMerge/Apply.lean), [Terminals](../TapeMerge/Terminals.lean), [Main](../TapeMerge/Main.lean) | Combine the induction with the short terminal estimates and repeat shared blocks for arbitrary lengths. |
| Elementary caps | [Elementary](../TapeMerge/Elementary.lean), [ElementaryCases](../TapeMerge/ElementaryCases.lean), [Rows](../TapeMerge/Rows.lean) | Specialize the affine inequalities to the symbols and crossing replies in §3. |
| Consequences | [Rate](../TapeMerge/Rate.lean), [Consequences](../TapeMerge/Consequences.lean), [Counting](../TapeMerge/Counting.lean), [Span](../TapeMerge/Span.lean) | Derive the limiting shape, the comparison with counting and the exact span criterion. |
| Examples | [Seven](../TapeMerge/Seven.lean), [Nine](../TapeMerge/Nine.lean), [Schedule](../TapeMerge/Schedule.lean) | Verify finite upper bounds and model the final merge of a run schedule. |

## Manuscript and supporting calculations

The [article](paper/main.pdf) includes the printed argument, its tables and the certificate estimates. The [source guide](paper/README.md) explains how to compile it. The [prior-work survey](prior-work.md) separates deterministic comparison complexity from related objectives.

The [research directory](../research/README.md) groups the companion manuscripts with their inputs. The Python and C++ verifiers read these inputs independently of the Lean development. The [scripts](../scripts/) check the archive, theorem alignment, finite trees, manuscript deductions and proof dependencies.
