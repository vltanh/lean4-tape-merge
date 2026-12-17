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

## Additional manuscripts

[One more key in the tape merge bound](one_more_key.pdf) ([source](one_more_key.tex)) proves the additional endpoint $5n=8m+3$ except at $(9,15)$, which the supplement leaves out. The first three pages give the induction. Pages 4–5 give the six local statements and the rules for reading the deductions. Pages 6–13 print the local cuts and references. A search was used to find and check those cuts. A reader can verify them directly from the two manuscripts.

[A finite reduction for tape merge beyond the golden ratio](reduction.pdf) ([source](reduction.tex)) proves the implication from 898 short bounds to the uniform ratio $13/8$. Section 2 states the hypotheses. The argument for larger lengths uses a single weight per end, two floor functions and 69 exceptional rows. The finite calculation in that version uses a recurrence. The [new 13/8 manuscript](../hand13/README.md) gives a different induction with all the deductions printed. The supplement is needed only for the free lengths $(4,9)$ at deficit 1, which the finite check also proves.

To check the 898 inputs without any data files, from this directory run

~~~sh
python3 short_bounds.py > bounds.txt
g++ -std=c++17 -O3 -Wall -Wextra -pedantic short_bounds.cpp -o short_bounds
./short_bounds < bounds.txt
~~~

Expected output is `898 bounds, 0 failures`. The Python program emits lengths, the left bit and mark ranks, the right bit and mark ranks, and the requested deficit. The C++ program derives sufficient deficits recursively from empty information or public answers, using only the splitting lemma and reversal. It includes tests for states in which all queries have already been settled. The verifier does not check the prose or the unbounded part of the induction. The paper is the definition of the premises.

Typeset either additional manuscript with two runs of XeLaTeX as above.
