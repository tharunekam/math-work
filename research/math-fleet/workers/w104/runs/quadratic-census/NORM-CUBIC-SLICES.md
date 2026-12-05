# Derivative fibers for cubic norm powers

Let K=GF(Q), Q=2^m, L=GF(Q²). Throughout, Δ is the maximum fiber size of the derivative at increment one. We study f(x)=x·N(x)^(2^k) for the relative norm N. Write σ(z)=z^(2^k), use T=x+x^Q for relative trace, and tr for absolute trace on K. Each choice of T∈K has Q preimages. Its projected derivative is

    D(x)=N(x)^σ+(x+1)(T+1)^σ,
    D(x)+D(x)^Q = T(T+1)^σ = T^(2^k+1)+T.

Within the relative-trace slice T the real output lies in an affine translate of the binary-linear image of

    L_T(A)=A^(2·2^k)+T^σ A^σ+(T+1)^σ A,    A∈K.

In any occupied slot, this slice contributes precisely |ker L_T| inputs. Real components may be taken in any fixed basis 1,ω of L/K with relative trace of ω equal to one. The real outputs at fixed imaginary component then lie in a single copy of K.

## Nontrivial common divisor

Put g=gcd(k,m) and h=2^g. For m/g≥3, Δ≥h+2. In particular all k with g≥2 and m/g≥3 are excluded from the uniformity-four count.

The fixed field of σ is F=GF(h). Choose u∈K outside the fixed field of σ², possible since the order of σ is at least three. Define

    a=(σ²(u)+u)/(σ(u)+u),     b=1+a.

Both a and b are nonzero. The F-linear operator σ²(z)+aσ(z)+bz vanishes on the F-span of 1 and u. On its h+1 one-dimensional subspaces, the quantity Z=σ(z)/z for z≠0 is constant and takes distinct values. Dividing the linear relation by z gives σ(Z)Z+aZ+b=0. Set c=σ⁻¹(a) and write Z=cT. The h+1 distinct T satisfy Tσ(T)+T=t for the same nonzero t=b/(cσ(c)).

Projection onto relative trace now gives at least (h+1)Q inputs to the Q full derivative outputs of trace t. Some full fiber has at least h+1 members, and each such fiber is even by the involution x↦x+1. Hence Δ≥h+2. The derivation uses neither irreducibility estimates nor a finite census.

When 0<k<m and m/g=2, necessarily k=m/2. Writing J=2^k, multiplication of d=1+J+J³ by J modulo J⁴−1 gives 1+J+J², the Bracken–Leander exponent when k is odd. When k is even, three divides d. The excluded range therefore stops at a known positive family.

## k=1

For all m≥4, Δ≥6. Here the imaginary output function is T³+T. Three distinct roots B,C,D above t≠0 obey B+C+D=0 and

    B²+BC+C²=1.

For a root B the slice linear map is

    L_B(A)=(A²+A)²+(B+1)²(A²+A).

The image of A↦A²+A is exactly the absolute trace-zero hyperplane. Therefore |ker L_B|=4 if tr(B+1)=0, and it is 2 otherwise. Call these slice sizes heavy and light respectively.

For every C, the functional r↦tr(h_C r), h_C=(C+1)^−4, annihilates im L_C, since after multiplying L_C by h_C the result has shape z²+z. For a light C this hyperplane equals im L_C by dimension. To test if h_C also annihilates im L_B, use the nondegenerate trace pairing, move Frobenius powers from A onto h_C, then take a fourth power. The necessary and sufficient relation is

    h_C+B⁴h_C²+(B+1)⁸h_C⁴=0.

Multiplication by (C+1)^16 and a fourth root turn this into

    (C+1)³+B(C+1)²+(B+1)²=0.

Using B²+BC+C²=1 and C³+C=B C(B+C), the left side is (B+1)(BC+1). Since t≠0, B≠1. If BC=1 then B²+C²=0 and B=C, impossible. Thus for distinct B,C the heavy image intersects every affine translate of the light image, including the translated images giving the actual real outputs. Their common output receives at least 4+2 inputs.

It remains to obtain one heavy and one light root. Put τ=m mod 2. There exists B in K outside 0,1 such that tr(B)=1 and tr(B⁻¹)=τ. For even m, otherwise inversion preserves the set of all trace-one nonzero elements, hence preserves the absolute trace function on K*. But the reduced polynomials tr(x) and tr(x⁻¹) have disjoint exponent supports on K* for m≥3, since one support has binary weight one and the other has weight m−1. For odd m, if 1 alone has both traces one, inversion maps the remaining Q/2−1 trace-one elements bijectively onto the nonzero trace-zero elements. Thus 1+tr(x)+tr(x⁻¹) is the indicator of x=1 on K*. The unique reduced polynomial for this indicator is 1+x+⋯+x^(Q−2), with Q−1 terms. The trace expression has at most 2m+1 terms, strictly fewer when m≥5. Both contradictions use uniqueness of the degree <Q−1 polynomial for a function on K*.

Now C/B satisfies z²+z=1+B⁻², soluble by the trace condition. Its two values give the other two distinct roots C,D of the same nonzero cubic fiber. Their three traces sum to zero; since tr(B)=1, exactly two traces are one. Thus both heavy and light slices occur, proving the bound.

## k=m−2

For odd m≥5, Δ≥6. For even m, three divides the exponent. Rotate the exponent by four modulo Q²−1. Its new representative Q+5 yields F(x)=x⁴N(x). Consequently

    DF(x)=(T+1)x⁴+N(x)+T+1.

Write Y=T+1. The relative trace of DF is Y⁵+Y, and the variation along a fixed slice is

    M_Y(A)=Y A⁴+A²+(Y+1)A
          =Y(A²+A)²+(Y+1)(A²+A).

For Y≠0,1 its kernel has size four when tr(1/Y)=τ, and size two otherwise.

We show that the images of M_Y and M_C together span K for any distinct roots Y,C of the same nonzero Y⁵+Y. If a nonzero w annihilates both images under the absolute-trace pairing, then

    √(Yw)+(Y+1)w ∈ GF(2),
    √(Cw)+(C+1)w ∈ GF(2).

Indeed, these are precisely the functionals vanishing on all A²+A. Adding, z=(Y+C)w satisfies √z+z∈GF(2). For odd m, the equation √z+z=1 has no solutions by absolute trace. Thus z=1. Put s=Y+C, p=YC. Substitution of w=1/s into the first relation and squaring yields (p+1)/s²∈GF(2), so p=1 or p=1+s². Dividing Y⁵+C⁵=Y+C by s gives s⁴+p s²+p²=1. In either case s⁴+s²=0 and s=1. If p=1, Y,C would belong to GF(4) outside GF(2), impossible for odd m. If p=0, the roots are 0,1 and the common output is zero. No nonzero w exists. In particular every affine translate of one image meets every affine translate of the other.

To find a pair containing a size-four slice, choose v∈K outside 0,1, and set

    s=(v⁴+v+1)^(-1/4),    Y=v s,    C=(v+1)s.

The denominator is nonzero because tr(1)=1. Expanding Y⁵+C⁵ gives s⁵(v⁴+v+1)=s=Y+C. Neither root is 0 or 1, as Y=1 would force v=1, and C=1 would force v=0. Also

    tr(1/Y)=tr(1+v^(-3)+v^(-4))=τ+tr(v^(-3)+v^(-1)).

There exists U=v⁻¹ outside 0,1 with tr(U³+U)=0. Otherwise 1+tr(U³+U) equals the indicator of 1 on K*, with sparse support ≤2m+1<Q−1 in contradiction to its reduced polynomial. For this choice the Y slice contributes four and the C slice contributes at least two to any shared slot. Transversality supplies the shared slot, proving Δ≥6.

## A common trace-zero test for all coprime gaps

Suppose gcd(k,m)=1 and write ρ=σ⁻¹. The fixed field of σ is binary. Whenever distinct trace slices B,C have the same nonzero imaginary output, their real image spaces together span K. Thus an affine translate of one real image meets every affine translate of the other.

Indeed, if w≠0 annihilates im L_B and im L_C under the trace pairing, it annihilates the image of their difference (B+C)^σ(A^σ+A). Since A^σ+A ranges over the full trace-zero hyperplane, it follows that w=s^(-σ), with s=B+C. Write v=B/s. Dividing the projected collision by s gives w=v^σ+v+1. The adjoint condition for L_B is

    √(w^ρ)+w^ρ B+w(B+1)^σ=0.

Its three terms are √(1/s), v, and v+1, respectively. This forces s=1 and then v^σ=v. Both roots are binary and their common output is zero, a contradiction.

For B≠0,1, the projected fiber at B contains another root precisely when

    tr(((B+1)/B)^E)=0,        E=(1−2^(m−k))⁻¹ mod (Q−1).

For proof, write a second root B+1/H. After cancellation of the common output the relation becomes (B^σ+1)H^σ+BH=1. Taking H=hZ where h^(σ−1)=B/(B+1)^σ gives Z^σ+Z=1/(Bh). The latter right-hand side is ((B+1)/B)^E, since E=σ/(σ−1) as a multiplicative exponent. Solvability is exactly trace zero; the two solutions give two distinct additional roots. At B=0,1 the common zero projected output has just these two roots.

For every A∉GF(2), define

    B+1=(A²+A)/(A+A^ρ).

The denominator is nonzero, and L_B(A)=0 by direct substitution. Hence this B has a kernel with at least four elements. Whenever B≠0,1 and the trace test above vanishes, its four-input slice meets another slice contributing at least two and Δ≥6 follows. This sufficient condition involves only arithmetic on K.

If m is odd and gcd(k+1,m)=1, the hypothesis Δ≤4 would force the set of B obtained from the pairs {A,A+1}, A outside GF(2), and the set of B above passing the trace-zero test to partition K outside 0,1. Indeed L_0 has kernel size 2 by the gcd condition and L_1 always has kernel size 2. Every remaining A pair gives a single heavy B, and any duplication between different pairs would produce an eight-input kernel. There are Q/2−1 such pairs. Since B↦((B+1)/B)^E permutes K outside 0,1, for odd m the trace-zero test also has Q/2−1 solutions there. Transversality forces disjointness. ANTIPODAL-CUBICS.md excludes this partition in full generality by a power sum.

## The central coprime gap

When m is odd, m≥5, and k=(m−1)/2, the projected-slice argument gives Δ≥6. The exact value eight for this gap and for k=1 in odd half-degree is due to Xiong, Yan and Yuan, *On a conjecture of differentially 8-uniform power functions*, Designs, Codes and Cryptography. Multiplication of d by 2^((m+1)/2) modulo Q²−1 yields their exponent Q+2^((m+1)/2)+1. [Original paper](https://doi.org/10.1007/s10623-017-0416-7)

For a direct lower bound put θ=σ⁻¹. Then θ² is the squaring map and (θ−1)(θ+1)=1 as a multiplicative exponent modulo Q−1. Applying θ to all derivative outputs and writing Y=B+1 gives the projected polynomial Y^(θ+1)+Y. The linear image within the B slice is given by

    (A^θ+A)^θ+B(A^θ+A).

Its kernel has size four precisely when tr(B^(θ+1))=0 for B≠0. By the trace of 1 this is equivalent to tr(Y^(θ+1))=1. A Y outside 0,1 shares its projected output precisely when (Y^θ+1)H^θ+YH=1 has a solution H. Scaling H by h=(Y/(Y^θ+1))^(θ+1) reduces this criterion to tr(1/(Yh))=0. Here

    1/(Yh)=(1+Y^(-2))(1+Y^(-θ)),
    tr(1/(Yh))=1+tr(Y^(-(θ+2)))=1+tr(Y^(-(θ+1))).

The last equality uses θ(θ+1)=θ+2 in exponent arithmetic and trace invariance. Since θ+1 is an invertible exponent, U=Y^(θ+1) permutes K*. The sparse trace argument for odd m in the k=1 proof ensures that some U outside 0,1 has tr(U)=tr(1/U)=1. The corresponding slice has four inputs per occupied slot and shares its projected output with another slice. The general transversality proof gives a common full output receiving at least six inputs.

## Pullback to ambient exponents

Each obstruction passes to any multiple of the field degree, for every power agreeing with the excluded power on the subfield. Frobenius rotation preserves the fiber sizes. For invertible powers, compositional inversion also preserves the maximum fiber size. In particular the ambient exponent can have arbitrary binary weight. The power-sum proof in ANTIPODAL-CUBICS.md covers the remaining gaps in this cubic family. Cubic powers without an antipodal pair and other unrestricted exponents still require further arguments.
