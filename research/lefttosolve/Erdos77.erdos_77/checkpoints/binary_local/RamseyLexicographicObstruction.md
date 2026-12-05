# The same array satisfies the full lexicographic-product lower bound

Use the definitions B,W,E,T and shift P=512 in `RamseyRecurrenceObstruction.md`. For every a,b,c,d≥1 the very same array obeys

    T(ac,bd)−1 ≥ [T(a,b)−1][T(c,d)−1].

The corresponding inequality for actual Ramsey numbers is given by the lexicographic product of two avoiding graphs: clique and independent-set maxima multiply, and the vertex orders multiply. The proof below verifies the numerical inequality directly for the oscillatory array.

## The polynomial contribution

Write V=B+W−1. First suppose all four indices are at least two. In each of the 16 cases obtained by fixing each index either equal to two or at least three, the difference

    V(ac,bd) − V(a,b)V(c,d)

is a polynomial of degree at most two in each free coordinate. Write a free coordinate as 3+x with x≥0. Newton's finite-difference formula expresses this polynomial as a sum of products of binomial coefficients binom(x_i,j_i), where 0≤j_i≤2. Each coefficient is the mixed forward difference of the indicated order at the origin. These are exact integer operations.

The companion 39-line certificate generator enumerates all 256 coefficients using only evaluations with each free x_i in {0,1,2}. All coefficients are positive. The minimum in each case, in bit order (a,b,c,d) with a as bit zero and a set bit denoting a free coordinate, is

    15, 12, 12, 11, 12, 6, 16, 8, 12, 16, 6, 8, 11, 8, 8, 3.

This proves polynomial-part supermultiplicativity on the entire unbounded four-dimensional domain. For these indices also V(a,b)≤a²b². If either argument is two then U(a)U(b)=0 and the remaining terms total at most 4ab≤a²b². When both are at least three the first terms total at most 4ab≤(4/9)a²b² and U(a)U(b)≤a²b²/4.

## The oscillatory term at mixed indices

Put u=min(a,b), v=min(c,d), and w=min(ac,bd), so w≥uv. If neither input contributes E, the polynomial-part result already gives the desired inequality. Otherwise exchange the two input pairs if necessary so v>P. Let u'=(u−P)_+ and v'=v−P. Both ac and bd exceed 2P, because u≥2 and v>P. This yields

    E(ac,bd) ≥ a²b²c²d² h(w−P)/16.

By the preceding upper bound for V and by E(a,b)≤a²b²h(u'), all terms in the product involving an E factor sum to at most

    3a²b²c²d² h(u')h(v').

It suffices to prove h(w−P)≥48h(u')h(v'). The explicit active-step function satisfies g(t)≤8t/9 for every t and g(t)≥2t/3 for t≥3. The exponent surplus is at least

    g(w−P)−g(u')−g(v') ≥ (2u/3−8/9)v − 8u/9 + 2P/9.

The right side increases in both variables for u≥2 and v>P and its value at u=2,v=P+1 is greater than 300. The bounds (8/21)ρ^t≤A(t)≤2ρ^t hold for every t≥0, with ρ=7/4. Thus h(w−P)/(h(u')h(v')) is at least (2/21)ρ^300, more than the required 48.

Finally, if a shifted index is one, symmetry and exchange of the factors allow a=1. The exact boundary value gives T(1,b)−1=b. For c=1 the product formula is equality. For c≥2, the previously proved constructive sum bound is superadditive in the second argument, so T(c,bd)≥bT(c,d). This proves the stated inequality on the remaining boundary.

All original diagonal liminf and limsup calculations continue to apply because the construction is unchanged. In particular this full multiplicative two-clique-parameter lower recurrence, combined with Pascal and the constructive sum and doubling inequalities, still permits two different diagonal root limits.
