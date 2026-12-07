# Sharp Freiman order for trace-parameter moment curves in arbitrary degree

Let h≥2, ℓ=h+1, K=F_q with q=p^n and p>ℓ. If p≡1 or −1 modulo ℓ, the universal integral Freiman-ℓ group of

    Γ_h = {(x,x²,…,x^h) : x∈K}

is canonically ℤ⊕(K,+)^h. In particular this holds for every characteristic p>h+1 when h=2,3,5. For all orders up to h the universal group is free abelian on the q sites, by Newton's identities. The group at order ℓ is presented by at most two explicitly specified parameter-affine orbits. For prime fields the [separate arbitrary-degree result](PrimeMomentFreimanOrder.md) also works without the congruence whenever there is a nontrivial ℓ-sum collision.

## Trace templates

Write ε∈{1,−1} for q mod ℓ. If ε=1 take the split group T=K*; if ε=−1 take the norm-one group inside F_{q²}*. It is cyclic of order q−ε and contains an element ζ of order ℓ. For t∈T, form the ℓ-element multiset

    M_t = {tζ^i+(tζ^i)⁻¹ : i=0,…,ℓ−1}.

Its elements are in K in both cases: Frobenius of q acts either trivially on T or by inversion. The parameters can repeat, as allowed in Freiman relations. For k≥0 the kth sum is

    Σ_{z∈M_t} z^k = ℓ Σ_{0≤j≤k, ℓ | (2j−k)} binom(k,j) t^{2j−k},

where sums over multisets retain multiplicity. For 1≤k<ℓ only 2j−k=0 can occur, so all these sums are independent of t. At k=ℓ the two nonconstant contributions are ℓ(t^ℓ+t^{-ℓ}). If |T|>ℓ and t is a generator, their sum differs from 2ℓ since y+y⁻¹=2 implies y=1. Consequently M_1 and M_t give a genuine ℓ-term relation, and their sums of x^ℓ differ.

Let 0<j<n and σ=p^j. The congruence assumption gives σ≡s modulo ℓ for s equal to +1 or −1. For the moment z^{1+σ}, expand (tζ^i+(tζ^i)⁻¹)((tζ^i)^σ+(tζ^i)^{-σ}) and sum over i. Since ℓ≥3 it is never true that both 1−σ and 1+σ are multiples of ℓ. The result is

    ℓ(t^{σ−s}+t^{−(σ−s)}).

At t=1 this equals 2ℓ. For the generator t it differs because 0<σ−s≤q/p+1<q−ε. Thus one template also detects every mixed Frobenius degree 1+p^j, and by taking Frobenius powers detects p^i+p^j for distinct i,j.

The only size exception is |T|=ℓ, which here forces n=1 and p=ℓ+1. In this case compare all ℓth roots of unity with ℓ zeros. The same first h moments vanish, while the ℓth sums differ. There are no mixed Frobenius degrees to test in a prime field.

## Universal group

Consider K-valued functions preserving the full affine orbit of this one template. The monomial extraction and base-p-shadow argument of [the cubic proof](MomentFreimanFourGroup.md) applies verbatim. An admitted exponent with a digit ≥ℓ would force admission of ℓp^i. Two nonzero digits would force admission of a forbidden p^i+p^j. Exactly the degrees 0 and k p^i for 1≤k≤h and 0≤i<n survive. They are all preserved by every ℓ-term moment relation, and they are 1+hn distinct exponents below q. Thus the scalar solution space has precisely that dimension.

Use also the same construction over F_p and all of its affine images in K. The two prime-field multisets are distinct and have equal h moments. Any common divisor greater than one of the signed multiplicities, after first cancelling any common sites, would yield a shorter nontrivial equality by dividing out the divisor, since p>ℓ. Newton's identities preclude every such shorter equality. Hence the signed multiplicities have gcd one. For each role t of coefficient ρ_t, sum its translated templates on an arbitrary affine F_p-line through x to obtain ρ_t(p e_x−Σ_{y in the line}e_y)=0. Combining the roles by Bézout and subtracting the equations for two sites yields p(e_x−e_y)=0. The integral augmentation is an elementary p-group of dimension hn, as determined by its K-valued characters.

Its natural image in K^h is onto. For any a∈K, the Vandermonde matrix for t=1,…,h isolates each coordinate a^k using Γ_h(ta). The k-th powers span the additive group of K for 1≤k≤h: take the mixed k-th finite difference of x^k at x=0 in directions a,1,…,1. The value k!a is a signed sum of kth powers, and k! is invertible in F_p. Counting dimensions and splitting off the free constant generator finishes the proof.
