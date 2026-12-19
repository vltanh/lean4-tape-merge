# The worst-case optimality of tape merge beyond the golden ratio

[Article](main.pdf) · [LaTeX](main.tex) · [Self-contained sources](tape_merge_sources.zip) · [Lean result map](../results.md)

At what length does tape merge stop being optimal against all deterministic comparison algorithms? Theorem 1 gives an interval long enough to rule out the deterministic golden-ratio prediction. The last optimal length can lie beyond that interval.

## Reading guide

| Part | Content |
| --- | --- |
| [§§1–2](opening.tex) | The main theorem, comparison with the conjecture and prior work |
| [§3](elementary.tex) | Public comparisons, private endpoints, shared cuts and the $8/5$ bound |
| [§4](endpoints.tex) | Crossing the golden ratio with weighted endpoint conditions |
| [§5](extension.tex) | The $31/19$ bound and the exceptional suffixes |
| [§§6–7](consequences.tex) | Savings, limits, rounding, the last merge in a linked list and open questions |
| [References](prior.tex) | Bibliography and links to the finite comparison trees |
| [Appendix A](special.tex) | Special rows for the final induction |
| [Appendix B](finite.tex) | Reading the [finite deductions](tables.pdf) |
| [Appendix C](certificate.tex) | Integer endpoints and savings through $77/36$ |

The printed proof of Theorem 1 uses §§3–5 and Appendices A and B. The [Lean proof](../../TapeMerge/Main.lean) derives the result from the affine estimates of Appendix C. The [verification guide](../verification.md) describes the correspondence.

## Typesetting

Extract the source archive or use this directory. Run XeLaTeX with the AMS classes, Latin Modern Roman, Latin Modern Roman Caps and Latin Modern Math installed.

```sh
xelatex -halt-on-error main.tex
xelatex -halt-on-error main.tex
xelatex -halt-on-error main.tex
```

The archive includes the typeset sheets. To regenerate them from [the paired sequences](../../research/factor/) in a working copy, install ReportLab and PyMuPDF and run `python3 docs/paper/appendix.py` from the repository root. The script writes `tables.pdf` and `sheets.tex` beside the manuscript.

## Checking the deductions

Run `bash scripts/check.sh` from the repository root. The [child index](../../research/factor/references.txt) gives a proof source for the child requests. The [reversal index](../../research/factor/reversals.txt) lists the rows read from the opposite end. Section $j$ of the endpoint proof in those indices corresponds to §4.$j$ in the article. The [certificate guide](../../research/hand/README.md) explains the weight calculation and the tests of the unbounded construction.
