# Tape merge through 31/19

Read [extension.pdf](extension.pdf) for the two-cut lemma on page 3 and the proof for unbounded comparison budgets on pages 5–6. The finite ingredients and adversary conventions are in [the companion paper](../paired/paired_merge.pdf), sections 1–5.

## Verification

Run `bash research/hand/verify.sh` from the repository root with Bash, XZ, GNU sha256sum, g++, cmp and Python 3. The script unpacks the data in a fresh scratch directory, checks hashes, runs the companion verifiers and reproduces the weights.

[verify.cpp](verify.cpp) checks initial inequalities, voluntary cuts, short rows, retained answers, the interval condition, finite exceptions and the blocks and terminal bounds used through $77/36$.

[audit.py](audit.py) evaluates the transitions using remaining comparison counts. It chooses a length attaining each weight, tests the interior row residues and checks the savings bound through $m=512$. The [Lean induction](../../TapeMerge/Main.lean) covers arbitrary lengths.

## Weights and reproduction

Each line of [weights.txt](weights.txt) has the two label indices in nondecreasing order, the minimum budget, then one weight for each budget from that minimum through seven. The label definitions appear at the beginning of [table.txt](../paired/table.txt). The extension reads no periodic offsets. The induction for large lengths uses a subset of the finite labels.

The flag `--derive` on the extension executable reconstructs the weights without reading them. It initializes candidate upper endpoints from the finite data, then repeatedly lowers any endpoint failing a short-row, voluntary-cut or two-interval requirement. The derivation is optional for the mathematics. The submitted weights are checked directly. The full script compares the reconstruction byte for byte.

For the finite search see [paired/README.md](../paired/README.md). To typeset [extension.tex](extension.tex), run XeLaTeX twice with the fonts specified in that file.
