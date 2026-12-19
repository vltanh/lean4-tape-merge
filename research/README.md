# Companion proofs and calculations

[Main article](../docs/paper/main.pdf) · [Result map](../docs/results.md) · [Verification](../docs/verification.md)

Each directory contains a mathematical argument and its supporting material. Run `bash scripts/check.sh` from the repository root for the deductions used by the article. The individual guides describe the corresponding calculations and typesetting.

| Topic | Proof or data | Guide |
| --- | --- | --- |
| Elementary bound, extra key and reduction to short cases | [Tape merge through $8/5$](manuscript/tape_merge.pdf), [extra key](manuscript/one_more_key.pdf), [reduction](manuscript/reduction.pdf) | [manuscript](manuscript/README.md) |
| Printed endpoint induction at $13/8$ | [Proof](hand13/tape_merge_13_8.pdf), [deductions](hand13/deductions.txt) | [hand13](hand13/README.md) |
| Extension to $31/19$ | [Extension](hand31/proof31.pdf), [combined proof](hand31/tape_merge_31_19.pdf), [cuts](hand31/cuts.txt) | [hand31](hand31/README.md) |
| Interval and rectangle arguments | [Proof](short/tape_merge_short.pdf), [tables](short/tables.txt) | [short](short/README.md) |
| Paired sequences in Appendix B | [Proof](factor/tape_merge_paired.pdf), [child index](factor/references.txt), [reversals](factor/reversals.txt) | [factor](factor/README.md) |
| Auxiliary states and boundary rows | [Induction](derivation/proof.pdf), [cases](derivation/cases.pdf) | [derivation](derivation/README.md) |
| Compact tables of witnesses | [Proof](paper/proof.pdf), [ledger](paper/ledger.txt) | [paper](paper/README.md) |
| Periodic endpoint estimates | [Proof](paired/paired_merge.pdf), [labels](paired/table.txt), [search](paired/search/) | [paired](paired/README.md) |
| Affine estimates and savings | [Proof](hand/extension.pdf), [weights](hand/weights.txt) | [hand](hand/README.md) |

The Lean library has its own [proof terms for finite states](../TapeMerge/Tables/). The arithmetic programs check the companion arguments independently.
