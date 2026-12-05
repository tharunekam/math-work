# Three ternary levels in an odd covering period

For $M=3^3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23=1{,}003{,}917{,}915$, choose one residue class for every divisor of $M$ greater than one. At least **341,481 residues modulo $M$ remain uncovered**. In particular $M$ cannot satisfy the repair-seed hypothesis H1, which requires $(p-2)h<\tau(M)-1=511$. The smallest fresh odd prime is 29, so at most 18 uncovered residues are allowed. The covering fraction upper bound below concerns a specified digit box within this period.

## Digit box and the first 21 classes

Write residues modulo $M$ as a product of prime-power digit coordinates by CRT. Delete one digit at every slot to exclude the class of that pure prime-power modulus. If the class is present, deleting its specified final digit suffices. In the resulting box each ternary digit has two surviving values. Rename these values 0 and 1 independently at each level. Each other prime $q$ has $d_q=q-1$ surviving values. The box contains precisely $B=8\prod_qd_q=145{,}981{,}440$ residues. For an upper estimate on coverage, replace any empty or absent mixed class with an arbitrary permitted cylinder having the same slot pattern.

First consider the 21 classes of moduli $3^e q$ for $e=1,2,3$ and $q=5,7,11,13,17,19,23$. Each class specifies one binary prefix of length $e$ and one value in coordinate $q$. For each of the eight ternary states $s$, let $k_q(s)$ count how many of the three prefixes selected for $q$ match $s$. At most $k_q(s)$ of its digits are covered. The number of box cells missed by this entire family is at least

$$
\sum_s\prod_q\bigl(d_q-k_q(s)\bigr).
$$

This lower estimate is attained for any given ternary prefix assignment by choosing three distinct $q$-digits for its three classes. All $d_q$ are at least four.

## Exact minimization on the binary tree

Let $V$ be the seven-element leaf-prime set. For subsets $A,B',X\subseteq V$ put

$$
P(A,B',X)=\prod_{q\in V}\left(d_q-\mathbf1_{q\in A}-\mathbf1_{q\in B'}-\mathbf1_{q\in X}\right).
$$

Inside one quarter of the tree, $A$ and $B'$ say whose length-one and length-two prefixes already match. $C$ consists of the length-three prefixes assigned to that quarter. Its optimal miss count is

$$
Q(A,B',C)=\min_{X\subseteq C}\bigl(P(A,B',X)+P(A,B',C\setminus X)\bigr).
$$

Inside one half, $A$ is fixed, and $B',C$ give the length-two and length-three prefixes assigned there. Both sets can be split independently between that half's two quarters, giving

$$
J(A,B',C)=\min_{X\subseteq B',\,Y\subseteq C}
\bigl(Q(A,X,Y)+Q(A,B'\setminus X,C\setminus Y)\bigr).
$$

At the root each prime has one prefix at each length. The minimum missed count is therefore
$\min_{A,B',C\subseteq V}[J(A,B',C)+J(V\setminus A,V\setminus B',V\setminus C)]$. Every choice of submasks corresponds to assignments of the prefixes and conversely. Evaluating these integer minima gives **64,515,600**. All intermediate counts are between zero and the full box size, below $2^{32}$. The largest array has $128^3$ entries.

A separate attaining assignment, listing each low-bit-first prefix as its residue modulo $2,4,8$, is
$(1,1,1),(0,0,0),(0,2,2),(1,3,3),(0,2,6),(0,3,7),(0,3,7)$ in increasing $q$ order. Directly summing the eight integer state counts for these triples reproduces the same number.

## Bounding all other classes

Charge the remaining 21 squarefree semiprimes in increasing $(d_i d_j,p_i p_j)$ order. Once these are charged, charge every remaining mixed divisor separately. They number 459. A new cylinder of exponent vector $f$ has box fraction $w(f)=\prod_i d_i^{-f_i}$ with $d_3=2$. Its new contribution above the earlier anchors is at most its own mass times the probability of missing the anchors disjoint from its prime support. Disjointness makes those anchors independent of the new cylinder.

To upper-bound this miss probability, align the distinguished digit values at every free slot. For any fixed assignment of all other slots, alignment can only decrease the number of covered values on the slot being aligned. After alignment the higher anchors $3^2q,3^3q$ are contained in $3q$. The remaining aligned constraints are pairs of first digits on free prime coordinates. Their exact miss count is the sum over independent vertex sets, with factor $d_i-1$ for each nonselected free coordinate and factor one for each selected coordinate. The script multiplies by untouched free digits and keeps integer cell counts at every step.

The 21 later semiprimes charge at most 26,624,364 cells. The 459 remaining mixed moduli charge at most 37,549,755. Subtracting from the missed cells of the initial family gives $64{,}515{,}600-26{,}624{,}364-37{,}549{,}755=341{,}481$. The box coverage upper bound is $48546653/48660480$.

## Scope and the next exponent

The nonexistence of a cover transfers to any odd period with at most eight prime divisors, the smallest prime having exponent at most three and all others having exponent one. Embed each ranked digit alphabet for the first eight odd primes into the corresponding actual alphabet, using the coordinates present. Append unused coordinates or levels as needed to form the template. A cover of the original period would cover every tuple of this template. The numerical count of 341,481 holes uses actual distinct residues for the concrete modulus $M$ above. Padded coordinates are used only for the yes-or-no transfer.

For a fourth ternary level, grouping all four levels at every leaf still leaves normalized complementary charge $44337001/97320960$. The three-level attaining assignment extends to four or more levels. Its missed fraction is at most $64515600/B=89605/202752$ after adding the new grouped classes. The fourth-level complementary charge exceeds that fraction by $1326601/97320960$. For higher levels the complementary charge is nondecreasing: each previously charged nongrouped pattern keeps its weight and disjoint-anchor estimate, and additional patterns add nonnegative contributions. These facts locate the limit of this particular additive estimate. They provide no covering example.

## Reproduction

Run **python3 layered_star_certificate.py** in a writable directory with a C++17 compiler. The script compiles layered_star.cc, invokes its exact optimizer, independently evaluates the explicit witness and complementary counts in Python, and prints the values and source SHA-256 digests recorded in layered_star_receipt.json. The computation uses exact integers and rational arithmetic. This is a restricted-period mathematical certificate for the H1 reduction, and the root remains open.

