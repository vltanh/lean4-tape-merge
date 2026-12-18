# The worst-case optimality of tape merge beyond the golden ratio

[Article](tape_merge.pdf) · [LaTeX](tape_merge.tex) · [Self-contained XeLaTeX sources](tape_merge_sources.zip)

This anonymous research draft uses the AMS article class. The question is whether the largest length $n$ for which tape merge is optimal against every deterministic comparison algorithm satisfies $\alpha(m)=\varphi m+o(m)$. Theorem 1 gives a negative answer. For sorted lists of distinct keys with $1\le m\le n$, the optimal worst-case comparison count is $m+n-1$ throughout $19n\le31m+5$, and throughout $19n\le31m+8$ for $m\ge15$. The exact asymptotic threshold is open.

## Reading the article

| Pages | Content |
| --- | --- |
| 1–4 | Conjecture, answer, contributions, and prior work |
| 4–11 | Adversary model, splitting lemma, and the elementary 8/5 proof |
| 11–20 | The 13/8 induction and the finite proof rules |
| 20–27 | The 31/19 extension and the five exceptional suffixes |
| 27–30 | Savings, asymptotic rates, rounding, the Linux example, open questions, and references |
| 31–34 | Appendix A with the special rows for 31/19 |
| 35–58 | Appendix B with a worked example and all 23 sheets for the endpoint induction |
| 59–60 | Appendix C with separate computer-assisted refinements |

The main theorem uses the proof in Sections 3–5 and Appendices A–B. Computer searches helped discover the cases. All finite deductions for this argument are printed. Checking them by hand still involves substantial work. The stronger bounds in Appendix C use the separate electronic certificates.

## Build the PDF

Extract the source archive or use this directory. Run the following commands with a current TeX Live installation including the AMS classes, XeLaTeX, Latin Modern Roman and Latin Modern Math.

~~~sh
xelatex -halt-on-error tape_merge.tex
xelatex -halt-on-error tape_merge.tex
xelatex -halt-on-error tape_merge.tex
~~~

The archive includes the typeset sheets in tables.pdf. No other repository files or Python packages are needed to compile the article. The date identifies the manuscript version. No author or affiliation has been entered.

## Check the deductions

From the repository root, run the following commands.

~~~sh
python3 factor/check.py
python3 factor/references.py
bash hand/verify.sh
~~~

The first checks the endpoint data and the 31/19 extension. The second regenerates the [child references](../factor/references.txt) and [reversals](../factor/reversals.txt). In these indices, Section j of the endpoint proof is Section 4.j of the article. The shell script verifies the distinct inputs to Appendix C. See the [endpoint guide](../factor/README.md) and [certificate guide](../hand/README.md) for the scope of each check.

To regenerate the typeset sheets from the checked data in the repository, install ReportLab and PyMuPDF and run `python3 ams/appendix.py` from the root. The builder reads the existing proof data in factor/ and hand31/. It writes tables.pdf and sheets.tex in ams/. The source archive includes the generated sheets, so this step is optional.

The checks cover finite arithmetic. Independent mathematical review and a Lean formalization remain open.
