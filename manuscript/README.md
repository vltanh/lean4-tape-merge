# Optimality of tape merge through a length ratio of 8/5

[Manuscript](tape_merge.pdf) · [Source](tape_merge.tex)

The paper is self-contained. The only initial information available to the algorithm is the order within each list. Auxiliary problems sometimes give the algorithm an extra comparison for free. They can also require that the adversary keep a particular first or last letter possible without telling the algorithm.

## Reading guide

| Pages | What to check |
| --- | --- |
| 1–2 | The distinction between public answers and private endpoints. When two pieces share a key, only one of them needs to vary to exhibit two possible merges. |
| 3–4 | Lemma 3 gives six bounds up to reversal. Equation (4) aligns the two cuts before rounding. Lemma 4 covers all columns except when a short endpoint bound intervenes. |
| 5 | Each row lists two cuts and the deficit of the prefix. The first worked example shows how to recover the two scores. |
| 6–7 | Equation (7) counts further comparisons after giving the indicated facts. In particular, the last line supplies the bound at lengths 6 and 8. |
| 8–9 | Four recurring queries and one additional query at lengths 6 and 14 require answers within a prefix. The remaining inequalities concern the lengths after removing a prefix. |
| 10 | The block of lengths 6 and 14 removes 6 and 13 keys when one key is shared. This yields the savings bound. |

For a check of the induction order, work in increasing total length. At each length establish the local claims first. A cut strictly reduces both child totals. At the same length one may forget an extra public fact or weaken a private requirement. In particular, the bound with one prescribed end at lengths 3 and 5 follows directly from the first line of (7).

## Typesetting

Run the following commands in this directory with XeLaTeX and the Liberation Serif, Lato and Latin Modern Math fonts installed.

~~~sh
xelatex -halt-on-error tape_merge.tex
xelatex -halt-on-error tape_merge.tex
~~~

These commands produce the PDF. The mathematics requires no program or auxiliary file. The separate [31/19 proof](../derivation/README.md) uses computer assistance for its finite base.
