# Rank-41 additive cubes of genuine first-wrap agreements

Any additive cube of positive singleton first-wrap agreements has **at most two circumference side lengths outside the multiples of $2^{42}$**. The sides may repeat. A proper $d$-dimensional cube, with $d\ge3$ and all $2^d$ integer corners distinct, consequently spans at least $(2^{d-2}-1)2^{42}$ circumferences. In particular every proper three-dimensional cube spans at least 4,398,046,511,104. [The physical fourteen-residue gate](RANK-41.md)

Divide circumferences by two and reduce modulo $2^{41}$. In the 14 allowed half-size residues, enumerate a root and a sorted multiset of nonzero directions. A step $h$ is permitted from a current corner set $C$ exactly when $C+h$ lies in the allowed set. The exhaustive counts are 14 roots, 182 rooted single directions, 32 rooted pairs, and zero rooted triples. Every surviving pair produces four distinct residues. An independent calculation begins with the full allowed set and repeatedly intersects with its nonzero translates. The numbers of distinct nonempty sets at depths 0, 1, 2 and 3 are 1, 28, 11 and 0. Thus for every $d\ge0$ the finite cyclic gate contains exactly
$$14+182d+64\binom d2$$
labeled rooted $d$-cubes when zero directions are included.

For the stated span, choose the $d-2$ or more directions divisible in circumference by $2^{42}$. Their subset sums are still distinct in a proper cube. They give at least $2^{d-2}$ distinct integers in one class modulo $2^{42}$. The earlier signed binary-carry argument also shows that among all the directions **at most 21 can lie outside the multiples of $2^{59}$**. Its successive additional counts above half-step valuation 40 are 1, 7, 3, 7 and 1. [Original signed carry proof](ADDITIVE-CUBES-AT-RANK-40.md)

Run `node rank41-cubes.js rank41-independent.json` to reproduce the two separate enumerations and a four-vertex witness for the finite screen. The witness describes the necessary finite gate. Existence of true positive agreement at any of those large circumferences remains undetermined.
