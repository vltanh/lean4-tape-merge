# Tape merge beyond the golden ratio

Computer-assisted research draft, 17 December 2026. Read [paired_merge.pdf](paired_merge.pdf) for the mathematical proof and references. The proof uses the three certificate files below. The search code is optional.

For deterministic merging of sorted lists of distinct keys, the draft proves M(m,n) = m+n−1 whenever 1 ≤ m ≤ n ≤ 13m/8. The stronger integer endpoint is floor((13m+6)/8), decreased by one for m in {7,9,10,12,15}.

As 13/8 exceeds the golden ratio, this contradicts the deterministic asymptotic stated on pp. 51:2–51:3 of [Li, Sun and Zhang, ISAAC 2016](https://doi.org/10.4230/LIPIcs.ISAAC.2016.51). It leaves the exact threshold and randomized questions open. The argument has not been externally reviewed or formalized in a proof assistant.

## Run the checks

From this directory, unpack the two XZ archives and run both C++17 verifiers. The checksums cover the uncompressed tables.

~~~sh
xz -dk base.dat.xz small.dat.xz
sha256sum -c SHA256SUMS
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check.cpp -o check
./check
g++ -std=c++17 -O3 -Wall -Wextra -pedantic audit.cpp -o audit
./audit
~~~

The primary verifier checks the finite obligations of the proof. The additional verifier uses direct scores, both orientations, bit sets and different representatives of the periodic cases. It shares the data and the mathematical argument. The expected outputs are in results.txt and audit.txt. Neither executable needs a network, external solver or generated build files.

For the optional Linux example run

~~~sh
python3 linux_schedule.py 336
~~~

This simulates the kernel's run lengths and identifies the final merge. It measures no execution times. The outputs for the example are in linux.txt.

## Certificate format

The two binary arrays use row-major order, last dimension varying fastest. Entries are signed 8-bit integers. Value 90 means missing and cannot justify a move. The empty word is excluded.

- small.dat has shape (28,53,2,2,987). Indices are the two lengths, two private endpoint bits and public fact code. Code zero means no answer. For a comparison at one-based ranks i,j use 1 + 2((i−1)29 + j−1) + g. The bit g is zero for A_i < B_j and one for A_i > B_j. Entries are unadjusted deficits. Only ranks inside the two lists are read.
- base.dat has shape (56,136,46,46). Indices are the lengths and ordered labels. Entries are deficits adjusted by subtracting the number of pending facts.
- table.txt starts with 46 lines, one per label, in the order private B bit, two public ranks, minimum adjusted budget, and the three parameters x,y,c of its removal cut. The remainder lists eight offsets per line for each ordered label pair a,b and each budget from h_a+h_b through 4. The budget increases fastest, then b and then a. The offsets correspond to residues 0 through 7.

The programs test candidate lower bounds by reconstructing legal moves. Their validity does not rely on computing exact intermediate game values. A failed search for a larger bound would supply no upper bound on the true optimum.

## Rebuild the certificate from scratch

The optional search uses Bash, GNU C++17, Python 3 and NumPy on a machine with 16-bit short and 32-bit int. Run

~~~sh
bash search/generate.sh
~~~

It uses a temporary directory and compares the generated files byte for byte with the supplied certificate. Allow several minutes. The commands in this script use the specific search dimensions for the draft. The search is experimental code with fixed array bounds. The verifiers are separate programs.

The search first constructs the small table with ordinary and singly constrained states. It then uses 22 possible public rank pairs and their two private bits, plus two unmarked labels. The choice 4194303 enables all 22 pairs. Finally, it initializes upper endpoints from the finite data, repeatedly lowers an endpoint if a row fails at that bound, and exports the integer tables. The independent certificate checks include extra restrictions and the low-length arguments detailed in the proof.

## Typesetting

Compile paired_merge.tex twice with XeLaTeX and the Liberation Serif, Lato, Latin Modern Mono and Latin Modern Math fonts installed. A compiled PDF is included.
