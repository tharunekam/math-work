# Exclusion of all linear order-nine symmetries at (2187,3,27)

Conditional finite obstruction, not the registered existence theorem. It applies to a Steiner geometry on V=F_3^7 with regular translations and uniform triangle hulls of size 27. Dependencies: ../EXTENSION-112.md, ../PROJECTIVE-TRIANGLE.md, ../LINEAR-AUTOMORPHISM-OBSTRUCTION.md, ../../ClosedPlaneGeneration.md, and ../LINEAR-FIXED-PLANE-BOUND.md (2d8c8111546d15932c6cffbca63e734b362c9f4d).

Suppose T has order nine. The square-zero obstruction forces its Jordan form to have a size-seven block, so T is conjugate to I+N, N(e_i)=e_(i-1) for i=1,...,6 and N(e_0)=0. If the largest block has size at most six then T^3-I=N^3 is nonzero and square-zero. The fixed space F of T^3 is ker N^3=span(e_0,e_1,e_2). Fixed points form a closed set, and F has 27 points, so is a vector host. Its short directions form a quadrangle of size four. The restriction of T has one size-three Jordan block; it fixes exactly one projective direction <e_0>. The invariant quadrangle must be that fixed direction plus one orbit of size three. Exactly three of these unions on the thirteen directions of F are caps, by direct enumeration.

Let S be the full cap of 112 short directions. If a direction x is in ker N^6 but not F, put D=N^3. Then Dx != 0, D^2x=0, and x,Dx are independent. The orbit under T^3 consists of three collinear distinct projective directions represented by x,x+Dx,x+2Dx. Thus none can be short. All 108 shorts outside F consequently have last coordinate nonzero. Normalize that coordinate to 1. They belong to a chart of 729 points, with 81 T-orbits each of size nine. Exactly 12 orbits must be selected.

For each of the three possible caps C in F, construct the hypergraph of forbidden sets of chart orbit indices. The third chart point on the line through distinct x,y is -x-y, and its point at infinity is the direction of x-y. A forbidden set is the set of distinct orbit indices of any affine collinear triple, or of two chart points whose line meets C at infinity. These exhaust the cap conditions: the line through two C points is wholly in F, and C is already a cap. Thus exactly the independent subsets correspond to valid unions.

Two standard-library deterministic programs enumerate the hypergraphs independently. order9.py uses tuples, iterated action, first-nonzero normalization, all unordered chart pairs, and binary inclusion/exclusion with greedy conflict-clique pruning. It proves there is no independent subset of size 12. order9-independent.py uses integer ternary labels, closed binomial action, minimum-of-sign normalization, and each affine line once by its two smallest points. It checks parallel classes through C separately and computes the exact maximum by increasing-index subset enumeration with remaining-cardinality pruning. Each of the three caps gives 81 allowed vertices, 567 forbidden pairs and 5,508 minimal forbidden triples (triples containing forbidden pairs are redundant). The second program proves the exact maximum is nine and independently expands and checks each extremal witness of 85 directions. A geometry requires 12 orbits, so no order-nine linear automorphism exists.

The linear automorphism group has order dividing 27 by the fixed-plane bound and exponent dividing three by this obstruction. If it were abelian of order 27, every fixed plane H_g of a nonidentity element would be G-invariant. Its pointwise stabilizer would have order at least nine, because the local restriction image has order at most three. Two such stabilizers intersect in order at least three, so a nonidentity element fixes both planes pointwise; the fixed-space classification forces those planes equal. Thus all nonidentity elements would fix the same plane pointwise, contradicting the kernel bound of nine. Together with the independently published ../kernel9-cap/README.md nonabelian obstruction, this reduces the possible order of the linear group to a divisor of nine.

## Local execution receipt

Python 3.13.5, exact original executed sources. Commands: python order9.py > order9.log; python order9-independent.py > order9-independent.log. Both exit codes zero.

SHA-256:
9dc5ab149b26ae0794941c7950f1ccd56666350a38255d80a0ce2f67fe3dd673  order9.py
006f0db90361addcde2b229689ef754e48f0ec640e89d2ec045b726d2e2d63ff  order9-independent.py
619c6df84b2039cf62c14b1201d49057e627ebb80c41ab5a0aedc0fdd7e0f2c8  order9-independent.log
98926de3d8492c4ae4e552b858be7396e33b359e5e067d5c943eb1da745602a5  order9.log

order9.log:
    caps 3
    allowed 81 pairs 567 triples 5508
    result None nodes 16311
    allowed 81 pairs 567 triples 5508
    result None nodes 16161
    allowed 81 pairs 567 triples 5508
    result None nodes 16755

order9-independent.log:
    edges 0 567 5508
    maximum 9 witness [0, 3, 7, 11, 13, 28, 45, 50, 73] visits 478783 by depth {0: 1, 1: 72, 2: 2076, 3: 26631, 4: 136794, 5: 224262, 6: 82863, 7: 5937, 8: 116, 9: 31}
    expanded cap 85 direct pair checks 3570
    edges 0 567 5508
    maximum 9 witness [0, 3, 7, 9, 14, 38, 42, 53, 59] visits 478785 by depth {0: 1, 1: 72, 2: 2076, 3: 26631, 4: 136794, 5: 224262, 6: 82863, 7: 5939, 8: 116, 9: 31}
    expanded cap 85 direct pair checks 3570
    edges 0 567 5508
    maximum 9 witness [0, 3, 7, 10, 12, 32, 34, 41, 70] visits 478786 by depth {0: 1, 1: 72, 2: 2076, 3: 26631, 4: 136794, 5: 224262, 6: 82863, 7: 5940, 8: 116, 9: 31}
    expanded cap 85 direct pair checks 3570

The two surviving order-three Jordan types, asymmetric translation systems and arbitrary finite linear spaces remain open. No hosted search interval is retired, no Lean checker verdict or official root submission is claimed.
