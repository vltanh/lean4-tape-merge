# Tape merge through 31/19

Read [extension.pdf](extension.pdf) for the two-cut lemma on page 3 and the proof for unbounded comparison budgets on pages 5–6. The finite ingredients and adversary conventions are in [the companion paper](../paired/paired_merge.pdf), sections 1–5.

## Verification

From the repository root, run

~~~sh
bash hand/verify.sh
~~~

This requires Bash, XZ, GNU sha256sum, a C++17 compiler named g++, cmp and Python 3. The script unpacks the data into a temporary directory, checks hashes, and runs both companion verifiers before checking the extension and reproducing its weights. The Python audit uses only the standard library. The check needs no solver or internet connection.

The first two programs verify the companion result, including the finite data needed here. The extension has two checks of its own.

- [verify.cpp](verify.cpp) checks 1,213,790 initial inequalities and the two-interval condition for 2,048 ordered states. For 1,326 states a voluntary cut works. The remaining 722 states require 19,494 short rows, with 46 retained answers and 55 answers inside local prefixes. It also checks the finite exceptions, the three blocks and the short terminal bounds needed through $77/36$ in Theorem 2.
- [audit.py](audit.py) independently examines the extension transitions using remaining comparison counts. For each state it selects a length attaining the weight exactly and tests actual cuts for all 19 interior row residues. It also checks the savings bound directly through a shorter length of 512. The proof itself uses a rounding inequality valid for all lengths.

The two extensions share the finite inputs and the mathematical model. Neither program verifies the gluing argument or the symbolic induction in a proof assistant. External review remains open.

## Weights and reproduction

Each of the 136 lines of [weights.txt](weights.txt) has the two label indices in nondecreasing order, the minimum budget, then one weight for each budget from that minimum through seven. The label definitions are the first 46 lines of [table.txt](../paired/table.txt). The extension reads no periodic offsets. Its 16 active labels apply to large problems. The finite data still use all 46.

The flag --derive on the extension executable reconstructs the weights without reading them. It initializes candidate upper endpoints from the finite data, then repeatedly lowers any endpoint failing a short-row, voluntary-cut or two-interval requirement. The derivation is optional for the mathematics. The submitted weights are checked directly. The full script compares the reconstruction byte for byte.

For the earlier finite search see [paired/README.md](../paired/README.md). To typeset [extension.tex](extension.tex), run XeLaTeX twice with the fonts specified in that file.
