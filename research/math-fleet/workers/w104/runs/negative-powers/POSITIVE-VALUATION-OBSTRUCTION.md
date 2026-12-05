# A degree condition for every positive rational power in large even dimension

Let q=2ᵐ, n=2m, and choose coprime positive odd integers a<b with gcd(ab,q²−1)=1. Put K=a(b−1)/2 and L=v₂(b−a). When **q≥32K⁶**, four-uniformity of the power with exponent a/b modulo q²−1 requires

    gcd(n,L)=2.

In fact a derivative has six inputs whenever this gcd differs from two. The same conclusion holds for the inverse exponent b/a and for Frobenius rotations. In particular if L is odd the entire family is excluded in every sufficiently large even dimension in which its members are permutations. This includes fixed ratios such as 5/13, with L=3. The condition also specializes to the familiar gcd(n,k)=2 restriction for Gold and Kasami exponents, since both 2ᵏ+1 and 2²ᵏ−2ᵏ+1 differ from one by an integer of 2-adic valuation k. The statement leaves open positive ratios and degrees for which the gcd equals two.

Use the rational function R of degree K from the [opposite-residue argument](POSITIVE-OPPOSITE-PARITY.md). Its parameter t=w+w⁻¹ encodes the input pair, and the b-th power of the derivative output equals R(t). Two distinct rational points t=1,∞ still lie above 1 for all admissible a,b. The local Frobenius averaging argument at 1 consequently gives global average F(F−1)≥1, where F counts fixed sheets in the arithmetic q-Frobenius coset. The geometric cover is separable: as a function of w, its logarithmic derivative is

    w^(a−1)(1+w^(b−a))/[(1+wᵃ)(1+wᵇ)],

which is nonzero. The map w↦t is separable as well. We handle arbitrary, possibly wild, ramification at t=0.

## Local normal form at the zero fibre

Write b−a=2ᴸr with r odd, s=2ᴸ and E=2^(L−1). The zero at t=0 has multiplicity Er. Write z=1/t and take a formal parameter X at infinity with z=X²+X, so w=(X+1)/X. For Mⱼ(X)=Xʲ+(X+1)ʲ one has

    R(t)=Mₐ(X)ᵇ/M_b(X)ᵃ.

Let W be the unique r-th root of 1/R in GF(2)((1/z)) with leading term zᴱ. This root exists by tame Hensel lifting. Put u=1/X and Aⱼ(u)=((1+u)ʲ+1)/u, a polynomial with constant term one. Modulo uˢ the identity (1+u)ᵇ=(1+u)ᵃ(1+uˢ)ʳ gives

    A_b ≡ Aₐ+u^(s−1),
    A_bᵃ/Aₐᵇ = (A_b/Aₐ)ᵃ Aₐ^(−sr) ≡ 1+u^(s−1).

The same congruence holds after taking the unique r-th root of the unit series: raising 1+u^(s−1) to its odd r-th power preserves it modulo uˢ, including s=2. Multiplying by Xˢ now gives

    W = Xˢ+X+O(1) = T_L(z)+O(1),
    T_L(Z)=Z+Z²+⋯+Z^(2^(L−1)).

The second equality telescopes because z=X²+X. Both W and T_L(z) lie in GF(2)((1/z)), so their difference has a constant term c∈GF(2), with the rest in z⁻¹GF(2)[[z⁻¹]]. Since T_L has derivative one, there is a unique correction ε in that maximal ideal with T_L(ε)=W−T_L(z)−c. Thus Z=z+ε is a new local coordinate at infinity, defined over GF(2), with GF(2)((1/z))=GF(2)((1/Z)) and

    R(t) = (T_L(Z)+c)^(−r).

## Arithmetic Frobenius on the local sheets

Write y=R(t) for the base coordinate and choose θ with θʳ=1/y. Over algebraically closed residue constants the zero cluster at t=0 has r subclusters, each described by

    T_L(Z)=λθ−c,            λʳ=1.

Each subcluster has E sheets. The roots in it form an affine space under the additive group V=ker T_L, since T_L is separable and additive. The change of uniformizer is invertible and identifies these roots with the sheets of the original local cover. The other clusters above y=0 specialise to nonzero ζ+ζ⁻¹ for nontrivial a-th roots of unity. None of those points is GF(q)-rational, by gcd(a,q²−1)=1, so none of their sheets is fixed by a q-Frobenius lift.

Choose a q-Frobenius lift fixing one solution Z in the λ=1 subcluster. Concretely use the coefficientwise q-th power in the closed-residue Laurent-series field with uniformizer 1/Z, extend this automorphism to a separable closure, and restrict it to the local splitting field and then to the original arithmetic splitting field. It fixes y and θ=T_L(Z)+c. Hence it acts on the subclusters by λ↦λᑫ. On the λ=1 subcluster its number of fixed sheets equals |V(GF(q))|, since it fixes Z and acts by q-th power on all constant differences v∈V.

If |V(GF(q))|≥4 this element already fixes at least three roots. If |V(GF(q))|=1, the additive endomorphism v↦vᑫ−v is bijective on the finite group V. On every Frobenius-stable affine subcluster the induced affine transformation then fixes exactly one sheet. There are gcd(r,q−1) stable subclusters, an odd number. Thus the chosen coset element fixes an odd number of sheets in total. The first moment of F is one and its second factorial moment is at least one by the two rational points above y=1. Therefore average F(F−2)≥0, so the odd fixed count forces some coset element to fix at least three roots, as in the [two-local-fibres proof](POSITIVE-OPPOSITE-PARITY.md).

Finally, T_L(v)=0 implies v^(2ᴸ)=v, and on GF(2ᴸ) it is the absolute trace. Let g=gcd(m,L). Inside the intersection GF(q)∩GF(2ᴸ)=GF(2ᵍ), its restriction is (L/g) times the absolute trace of GF(2ᵍ). Hence the fixed-kernel size is 2ᵍ if L/g is even and 2^(g−1) otherwise. In the former case gcd(2m,L)=2g, and in the latter it is g. The size equals two exactly when gcd(2m,L)=2. All remaining cases above yield a Frobenius-stable geometric triple component. Its genus, degree, good-point estimate and six-input recovery are precisely those in the [positive rational obstruction](POSITIVE-OPPOSITE-PARITY.md), giving the asserted bound q≥32K⁶.

The companion `local-trace-check.py` computes the Laurent principal part independently from the Dickson pair polynomials in the t-coordinate. It agrees with T_L in all 2,350 coprime odd pairs a<b≤151. Direct trace and Frobenius iteration also verify all 300 fixed-kernel counts with 1≤L≤10 and 1≤m≤30. The [Lean-checked finite coset argument](CosetTriple.lean) records the group-counting implication separately from this local function-field calculation.
