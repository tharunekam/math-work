# A first-moment obstruction for signed ordered pair-stars

Consider a finite linearly ordered vertex set V with N vertices. Partition its triples into components B. Give each triple e a deterministic sign t(e) in {0,1} and each component an independent uniform bit X_B. The output color of e is t(e) XOR X_B. Assume each component consists entirely of triples with the same two smallest vertices. The signs and the subpartition of each ordered pair-star are otherwise arbitrary.

A set S is compatible when all triples of any one component in S have equal deterministic signs. If S is compatible and has s≥3 vertices, its probability of being monochromatic is exactly 2^(1−b(S)), where b(S) counts the components meeting the triples of S. If S is incompatible the probability is zero.

## Focusing lemma

Define M_s recursively backwards. After s−2 vertices have been selected, two later vertices suffice. Set m_{s−2}=2. For j=s−2,s−3,…,1, set m_{j−1}=2+2^{j−1}(m_j−1). This is a sufficient integer threshold to ensure that a cell of the next partition has at least m_j vertices. Set M_s=m_0. The convenient coarse bound M_s≤s·2^{(s−2 choose 2)} holds.

In every M_s-element set, choose its least point x_1, and continue inductively from the retained future pool. Immediately after selecting the least future vertex x_j with j≤s−2, assign every remaining vertex z its vector of j−1 signs t(x_i,x_j,z), 1≤i<j. Retain the largest cell. With at least 2+2^{j−1}(m_j−1) candidates before selecting x_j, more than 2^{j−1}(m_j−1) remain, so the retained cell has at least m_j vertices. Subsequent choices stay in this cell. Choose two last vertices in increasing order. The signs on every ordered pair-star within these s vertices are constant, including the penultimate pair-star with only one extension. Every subcomponent is therefore compatible.

The coarse bound follows as well by using the simpler sufficient recurrence m_{j−1}≤1+2^{j−1}m_j and bounding every summand after expansion by 2^{(s−2 choose 2)}.

## Counting consequence

Double counting pairs S⊆U with |U|=M_s shows that the number of compatible s-sets is at least binom(N,s)/binom(M_s,s). Thus if N≥M_s, for arbitrary subpartitions,

  E[# monochromatic s-sets] ≥ (binom(N,s)/binom(M_s,s)) · 2^{1−binom(s,3)}.

For one component per ordered pair-star use 2^{1−binom(s−1,2)} in place of the last factor. In any variant with at most c components per ordered pair, the exponent can be replaced by 1−min{binom(s,3),c·binom(s−1,2)}. Since binom(N,s)/binom(M_s,s)≥(N/M_s)^s, the expectation tends to infinity along any sequence with log₂N/s²→∞. For whole ordered pair-stars this even holds when log₂N≥(1/2+ε)s² eventually. The coarser bound for arbitrary subpartitions requires only log₂N≥(2/3+ε)s².

This obstructs an expectation-less-than-one proof in the specified model. The argument leaves open an exceptional choice of component bits, as well as unordered pair-center selection and components joining different centers. Reversing the vertex order gives the same result for components subordinate to the two largest vertices.

## Source and context

The selection argument is the elementary Erdős–Rado focusing construction for colorings of triples. Its application here is to the deterministic template signs, followed by counting the independent component bits. Independent unbiased colors on all triples give the usual first-moment scale log₂N≈s²/6. For the 3-uniform pair-coloring model in the off-diagonal literature, see [Conlon et al., Section 4.1](https://homepages.math.uic.edu/~mubayi/papers/AIMOffDiagonal.pdf#page=19). Their pair-construction definition colors each triple with a function of its three pair colors and differs from the ordered component model above.
