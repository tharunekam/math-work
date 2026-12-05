# Primitive circuit: composite-modulus support and normalized row regularity

Independent mathematical supplement to ModularCircuit.lean. Not a native Lean receipt and not a physical determinant census. Owner mo364725-modular-circuit-20261205t1439z, generation 1, confirmed at operations revision 2463. The already-submitted source 75d66eb618865bdd26242ea9cf3c7c93477eae92 is untouched; run 47534742437 still queued at this checkpoint. W112's unrestricted original remains open.

## 1. Composite modulus, not just prime support

Let A be an integer matrix whose n columns form a rational circuit, i.e. rank n-1 and every proper column subfamily is rationally independent. Choose a primitive integral relation a (gcd of absolute coefficients one); all entries are nonzero. For any integer d>1 dividing at least one coefficient, put S_d={i:d does not divide a_i}. Then S_d is proper, and gcd(d,(a_i)_{i in S_d})=1, since the omitted coefficients are divisible by d. In particular S_d is nonempty.

Every square physical submatrix M on exactly the columns S_d satisfies M a|S_d=0 modulo d. Multiplication by its integral adjugate shows that d divides det(M) a_i for each i in S_d. Bezout for the displayed gcd gives d | det(M). Since S_d is rationally independent, some such actual row selection has nonzero determinant. Thus if all nonzero physical minors divisible by d have order at least h(d), then

    #S_d >= h(d),   # {i:d | a_i} <= n-h(d).

This is valid for composite moduli, including prime powers, without a unit entry in the reduced vector or a field rank argument. The support bound is expressed only in displayed physical rows, not in arbitrary lattice coordinates.

## 2. Consequences of the all-ground order-ten bound

Assume the explicit checked bounds used by the parent: all nonzero physical minors of order <=10 have absolute value <=4, and the minimum orders for nonzero minors divisible by 2 and 3 are respectively 5 and 8. For this paragraph also assume the magnitude bound 8 for order 11 (the parent's structural ceiling, not an asserted completed order-11 census). Take a circuit of n<=12 columns with no coefficient of absolute value one. Selecting n-1 independent physical rows gives a nonzero signed cofactor vector c spanning the same rational kernel as a. Primitivity implies c=g a with nonzero integer g. Consequently each |a_i| is at most the bound on minors of order n-1.

For n<=11, all magnitudes belong to {2,3,4}. The binary and ternary nonzero supports are disjoint, nonempty, and each proper. Section 1 gives size at least 5 and 8, impossible. For n=12, magnitudes lie in {2,3,4,5,6,7,8}. For d=5,6,7,8, h(d)>=11 by the bound four; hence each of these magnitudes occurs at most once. (This does not assert existence of a physical minor of any such magnitude.)

Let m_j count coefficients of magnitude j. If neither 5 nor 7 occurs, the binary and ternary supports are disjoint, again impossible. Thus m_5+m_7 is 1 or 2. The supports have intersection exactly the coefficients of magnitude 5 or 7, and their union omits exactly the coefficients of magnitude 6. If b and t are their respective cardinalities, then

    b = m_3+m_5+m_7 >=5,
    t = m_2+m_4+m_5+m_7+m_8 >=8,
    b+t = 12+m_5+m_7-m_6.

If exactly one of 5,7 occurs, necessarily m_6=0 and (b,t)=(5,8). If both occur and m_6=1, again (b,t)=(5,8); if both occur and m_6=0, (b,t) is (5,9) or (6,8). These are necessary count restrictions only. No assertion that any of the surviving profiles occurs in a simplex boundary.

## 3. Large primitive coefficient forces a totally unimodular normalized row configuration

General statement. A has n columns forming a rational circuit, r=n-1, and every r-by-r physical minor has absolute value <=D. Suppose max_i |a_i| > D/2. Then every independent selection of r actual rows maps Z^n surjectively onto Z^r. Furthermore, relative to any such selection B, A factors A=P B with an integer totally unimodular matrix P containing the identity rows.

Proof: for any independent row selection C, its signed cofactor vector is g_C a with a nonzero integer g_C. The large coefficient and determinant bound imply |g_C|=1. Thus the gcd of the maximal minors of C is one. Smith normal form (or the integer determinantal-divisor theorem) implies that C has an integral right inverse. In particular choose an integral Q with BQ=I_r. Every row of A belongs to the rational row span of B, so A=(AQ)B. Put P=AQ; it is integral and its rows indexed by the selected B rows equal I_r. For any r selected rows I, if A_I is dependent then det P_I=0; otherwise the cofactor vector of A_I=P_I B equals det(P_I) times that of B, so det(P_I)=g_{A_I}/g_B=+1 or -1. To check any k-by-k minor of P, on row set J and coordinate set T, append the identity rows indexed by the complement of T. If an appended identity row is already in J, the minor is zero because its restriction to T vanishes. Otherwise the resulting actual r-by-r minor is, up to sign, the desired minor. Hence every square minor of P is 0 or ±1, as claimed. For rank zero, the selected row set is empty, the map onto Z^0 is surjective, and the normalized matrix has zero columns; the empty minor is one.

In the surviving n=12 cases above, a coefficient 5 or 7 forces this conclusion with D=8. In particular, any remaining genuine obstruction at that circuit length has a regular normalized row matroid, with an actual physical row basis serving as an integral coordinate chart. This is a reduction in the possible row configurations, not an assertion that the original A is totally unimodular or that an integral column basis already exists. Indeed the primitive relation has no unit coefficient by hypothesis. A proof excluding these normalized charts in the actual boundary geometry would require additional physical input owned by W112.

## 4. Intrinsic deletion indices are exactly the primitive coefficients

For completeness, let L be the column lattice of A. The homomorphism Z^n -> L sending standard generators to the actual columns is surjective by definition; its kernel is Za by rational corank one and primitivity. For each i let L_i be generated by all columns except i. Quotienting Z^n by the other standard generators and the relation a shows

    L/L_i ≅ Z/(a_i).

In particular the index [L:L_i] is |a_i|, without any ambient saturation hypothesis. Since a rational circuit has rank n-1, these deletions are exactly its possible column bases over Q. Thus a circuit has an actual integral column basis precisely when a primitive coefficient is a unit. This explains why the profile restrictions and normalized-row result apply to intrinsic basis obstruction even when the initial physical column lattice is not saturated in its displayed ambient coordinates.

## 5. Source/verification separation

The proof in section 1 is an adjugate/Bezout strengthening of the prime-field rank-loss witness. It does not alter the existing 16-export Lean candidate, its exact source hash, or its pending strict verifier. The assumptions in sections 2–3 are the parent's order bounds and rational circuit hypothesis; no unrestricted rank-11 determinant census, exact original solution, or signed RETURN is claimed. Preserve W01's earlier all-ground minor and transfer attribution. Parent input: 02637bb523efdf75b5c9774c13c199bd07fb0a78, order-ten and order-eleven checkpoint b5bf17e295119236f5bf295eea2801f58c5e6e67.
