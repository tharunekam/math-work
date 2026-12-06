# The full height lattice and every section avoiding the zero section

On the split elliptic surface of the progression family, there are precisely eleven non-torsion abscissas defined by a binary form of degree sixteen. Equivalently, up to negation, eleven non-torsion sections avoid the zero section over the whole projective parameter line. Seven are the prescribed sections and four arise from other group words. At **every** rational parameter 0<m/n<1, none of the eleven abscissas gives a positive integer input on any positive integral affine chart. Counting all four two-torsion translates of each also gives at most one positive integer input on a common chart. The theorem concerns these sections of the generic curve and their specializations. [Generic group and basis](FullGenericGroup.md) · [Chart arithmetic](AtMostOneTorsionMark.md)

## Lattice

Use the basis above +a,−a,+1,−1,−c of the generic rank-five group. Fix each sign by choosing the square root Y of Z(Z−E)(Z−F) with positive leading coefficient in t. For Z=N/D take coprime homogeneous forms with deg N=deg D+16. Write H=deg N. At infinity this is equivalent to H=max(deg num,16+deg den) for the reduced rational function in t. Then H−16 is twice the intersection multiplicity with the zero section, summed over the base. Regularity means H=16. The three nonzero torsion sections are the branch roots and have no positive inputs.

The degree-sixteen binary forms E,F,E−F are pairwise coprime and squarefree, counting the simple zero of E−F at infinity. Hence there are 48 geometric places with exactly two roots colliding simply. Let b(P) count those where P meets the node, with degrees over ℚ as weights. The canonical quadratic height in the abscissa convention is h(P)=H(P)−b(P)/2. To see this directly, the duplication numerator on shifting one colliding root to zero is (N²−efD²)² and its denominator is 4DN(N−eD)(N−fD). At a place where e vanishes simply and f is a unit, a nodal point has N divisible by the parameter and D a unit. The numerator has order exactly two, and the denominator has order at least two. After cancelling the square, the doubled point avoids the node. At a smooth point the two forms have no common residual zero. Shifting a root is an integral change that preserves the weighted degree. Consequently H(2P)=4H(P)−2b(P), and every further doubling has no loss. This computes the limit of H(2ⁿP)/4ⁿ. The usual quadraticity of the elliptic canonical height gives its bilinear pairing. [Schütt and Shioda, §11](https://arxiv.org/abs/0907.0298)

The matrix of four times h in the signed basis is

    40    4    8   −8  −14
     4   40    8   −8  −14
     8    8   40    8    8
    −8   −8    8   40   −8
   −14  −14    8   −8   40

Its determinant is 35,831,808. The verifier evaluates h on each basis vector and pairwise sum. The inverse diagonal entries are 1/24, 1/24, 25/576, 25/576, 1/18. For a regular section, vᵀGv≤64. Cauchy–Schwarz applied to each coordinate with G positive definite yields |vᵢ|<2. There are 23 nonzero words up to sign with vᵀGv≤64. Their norms 40, 52, 60 and 64 occur 6, 4, 4 and 9 times.

At a simple collision of r and s, the nodal indicator is the parity of the valuation of the Kummer coordinate x−r. For a non-root nodal point the valuations of x−r and x−s are both odd, since their minimum is one and their sum is even by the curve equation. Away from the node the parity is even. At a torsion root the usual value (r−s)(r−w) is used for the missing coordinate. Thus adding sections adds their nodal bit vectors modulo two, including all four torsion choices. Evaluating H=h+b/2 for all 92 choices leaves eleven with H=16. Each has trivial torsion translate in the signed basis. In addition to the seven prescribed labels the four extra words are (0,1,−1,1,1), (0,1,0,0,1), (1,0,−1,1,1) and (1,0,0,0,1).

## Integral charts

The verifier reconstructs all eleven abscissas by exact polynomial interpolation from the elliptic group law. Seventeen values determine each polynomial by the degree theorem. Two extra evaluations and the seven original identities are checked. All coefficients are integers. For each of the eleven forms Z, the bounded resultant calculation gives gcd(Z,p)≤6400 uniformly for p=min(E,F). The largest sum of the absolute coefficients is 131,840. The integral chart condition and the gap q−p≥128n⁸ then force n≤7; the separate bounds per form are sharper. Checking all remaining first factors takes 73 exact tests across all forms. None meets the other two divisibility conditions.

For independent shifts the 33 actual rational functions have denominator degrees 4, 10 or 16. Using the same two necessary inequalities as for the original seven labels, the 19,819 reduced fractions of denominator ≤255 have at most one eligible label each. For larger denominators the interval verifier certifies a 512-cell cover, subdividing each cell admitting a pair into 64 pieces. Nine cross-label pairs remain in the interval tests. For three the common numerator factor has degree at most four, and the resulting rational common divisor is <q. For six the common factor has degree sixteen and coefficient sum 196,608. The gcd bound on the complementary numerators is four. Two have the seventh-section denominator from the earlier theorem. In the other four the relevant denominator is a nonzero integral quadratic squared times a homogeneous sextic squared. On every surviving subinterval the absolute normalized sextic is at least one. Its denominator after cancellation is therefore at least n¹²/6400, again forcing the common rational divisor below q. The local computations and interval bounds are exact.

The two points on the unbounded component in any real two-torsion orbit differ by the largest root q. Their abscissas, when finite, satisfy (x−q)(x′−q)=q(q−p)<q². Hence at most one point in each such orbit has abscissa >2q, a requirement for a positive input. This also covers repeated choices from the same label.

Run `python3 verify-regular-sections.py` followed by `python3 verify-regular-torsion-charts.py` in this directory with SymPy. Both use the same ordered coefficient file.
