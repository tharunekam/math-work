# Exact eventual differential maxima for a primitive family of positive fractions

Let 1<a<b be coprime odd integers with gcd(a−1,b−1)=2 and b−a>2. Put h=(b−a)/2 and K=a(b−1)/2. Let q=2^m, assume gcd(b,q−1)=1, set f(0)=0 and f(x)=x^(a/b) using the inverse of b modulo q−1. The exact differential uniformity for every sufficiently large eligible field is given by two fixed binary characters, computable from the two integers a,b.

Write S_i(Z)^2=D_i(Z)/Z for odd i, where D_i(w+w⁻¹)=w^i+w^(−i). Put N=Z^h S_a^b and Q=S_b^a. Let τ be 1 when the Berlekamp sign character of N(Z)+Y Q(Z) is the nonzero constant Artin–Schreier character over F₂(Y), and 0 otherwise (including the case of a geometrically nonconstant character). Let φ=Q'(0)=S_b'(0)∈F₂. Then for all sufficiently large m the answer is

* 2K when m is even;
* 2K−4 when m is odd and τ=1;
* 2K−2φ when m is odd and τ=0.

The cutoff q≥(ab+1)^(4K) suffices. Examples for the smallest pairs give (even-degree maximum, odd-degree maximum) equal to (18,18) for 3/7, (30,26) for 3/11, (50,48) for 5/11, and (36,34) for 3/13. Each statement is restricted to degrees where the denominator is invertible. Interchanging a,b extends the same results to the inverse permutations when both are units modulo q−1.

## Folding and primitivity

As for the negative fraction, parametrize nonendpoint inputs by x=1/(1+w^b). Inversion w↦w⁻¹ exchanges the two inputs x,x+1. On raising the actual derivative to the b-th power its value is

    (1+w^a)^b/(1+w^b)^a = F(w+w⁻¹),    F=N/Q.

Squaring this equality gives D_a^b/D_b^a and verifies the formula for F, with the common factor at w=1 cancelled. The folded degree is K. At output zero the tag Z=0 is the unique h-fold point, while (a−1)/2 other tags have tame index b. A subgroup of inertia fixing every exterior tag is transitive on the h central tags: its index divides b because the exterior normal local fields are tame of degree b, whereas gcd(h,b)=1. In the doubled w-cover the corresponding subgroup fixes all exterior physical sheets and is transitive on the 2h central ones for the same reason.

Suppose the folded geometric group admits a nontrivial system of blocks of size t. Its size divides K, and gcd(h,K)=1: gcd(h,a)=1 and gcd(h,(b−1)/2)=gcd((a−1)/2,(b−1)/2)=1. Some block intersects both the h-set and its complement, and since the supported transitive subgroup fixes an exterior tag it has to contain the whole h-set. This block is invariant under full inertia, hence t=h+i b. We have i≥1 since t cannot divide h. The number r=K/t of blocks satisfies r<a/2<b. Both t and K are congruent to −a/2 modulo b, a unit; therefore r≡1 modulo b and r=1. The folded group is primitive. Its Jordan set of size h satisfies 1<h<K/2, so the group is A_K or S_K by Praeger–Shalev, Section 3, Theorem 3.1(ii), DOI 10.1017/S1446788700002895.

## The two characters and the physical flip subgroup

The two w-sheets over a tag are given equivalently by U=w/(1+w) with U²+U=1/Z. For the roots Z_i of the generic folded numerator, the logarithmic derivative at zero gives Σ_i 1/Z_i=Q'(0)=φ because N(0)=N'(0)=0 and Q(0)=1. Thus U=Σ_i U_i satisfies U²+U=φ. The geometric flip kernel lies in even-parity vectors and the total flip parity of any degree-m arithmetic Frobenius element is mφ modulo two.

It is important that the geometric kernel is the full even space, also when K is even. Choose a subset B of K−1 tags containing the central h-set. Take the normal closure of the physically supported inertia subgroup above in the geometric preimage of the set stabilizer of B. It remains supported on B and its projection onto B is a nontrivial normal subgroup of A_(K−1) or S_(K−1), hence contains A_(K−1). Here K≥9. The resulting action is transitive on the 2(K−1) physical sheets of B, because its tag projection is transitive and the central physical inertia orbit contains both lifts of every central tag.

If the global kernel consisted only of constant vectors, this supported action would inject into its projected tag group. For projected A_(K−1), its tag stabilizer has no binary quotient and cannot exchange the two sheets. For projected S_(K−1) transitive doubling with trivial kernel is the S_(K−1)/A_(K−2) action. Every element fixing an individual physical sheet is even, and the even group preserves two distinct sections of the tag pairs. The original locally supported subgroup fixes individual sheets in B outside the central cluster, yet acts transitively on both lifts of the cluster. This is a contradiction. There is a nonconstant global kernel vector; subtract a three-cycle translate to obtain a vector of weight two, then apply two-transitivity to generate the full even flip space.

The folded arithmetic coset contains the tag identity unless τ=1 and m is odd. When it contains the identity and total flip parity is zero, all 2K physical sheets can be fixed. When the tag identity is available and total flip parity is one, the geometric flip subgroup permits exactly one pair to be flipped; no group element of that coset can fix all sheets. In the remaining case choose a tag transposition and absorb the flip parity on the two moved tags. Its 2K−4 fixed sheets attain the maximal possible count for an odd tag permutation.

The tag sign calculation uses the usual Artin–Schreier representation via Σ_(i<j) r_i/(r_i+r_j) for the generic roots r_i. The accompanying script uses integer resultants as in signed-discriminant.py. When the sign is geometrically trivial its constant can also be checked at the tame pole fibre: the (b−1)/2 pole clusters are permuted by doubling on nonzero Z/b modulo inversion; within each a-cycle, a Frobenius lift acts on cyclic labels by doubling followed by a translation. The translations are even. The overall sign is consequently the product of the cluster permutation sign and (2/a)^((b−1)/2). This independently checks every constant sign in the small table.

## Actual differential fibres

The rational map on w is separable of degree 2K, and its generic geometric splitting component and arithmetic twists realize the indicated Frobenius elements in every sufficiently large eligible field. Their normalized genera are bounded using a chosen w-input lift of each of the K tags and K equations of total degree at most ab+1. Use the rational map **after cancelling** the common factor (w+1)^a, so the equations have no identically vanishing finite input. Each component dominating the output is one-dimensional and its degree is at most Δ=(ab+1)^K. Deleting the ramified values, zero, one and infinity costs at most (4K+2)2^K K! places; the genus bound (Δ−1)(Δ−2)/2 and Hasse–Weil give a surviving point once q≥Δ⁴. Raising to the b-th power is bijective, so the physical fibre count is the derivative fibre count.

For the upper bound at any possibly ramified output, the number of rational points of the rational w-cover above it is no greater than the maximal fixed-sheet count of its arithmetic coset. At a rational value this follows by averaging the number of fixed sheets over a local Frobenius coset of inertia. Each Frobenius-stable inertia orbit contributes mean one and each other orbit contributes zero; the stable orbits are precisely the rational points in the normalized fibre. The point w=1 corresponds to x=∞ and is discarded. The two endpoints w=0,∞ correspond respectively to x=1,0, and both give output one. In that fibre they already have index a each, so even including both endpoints the number of distinct geometric points cannot exceed 2K−2a+2≤2K−4. The upper and lower bounds therefore coincide as stated.

The group argument and endpoint accounting received independent review in the W104 collaboration. This states an exact-strength subfamily of the earlier proper-positive-rational obstruction; its gcd and gap conditions are part of the new result.
