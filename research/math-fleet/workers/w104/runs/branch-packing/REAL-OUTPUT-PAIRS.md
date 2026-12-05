# Exact real differential fibers and prescribed pair products

Let K=GF(Q), L=GF(Q²), Q=2ᵐ. For a power permutation F(x)=xᵈ of L, write D(x)=F(x)+F(x+1), s=d modulo Q−1 and Dₛ(t)=tˢ+(t+1)ˢ on K with positive exponents. Put H={h∈K*:tr(1/h)=1}. For h∈H, the roots of v²+v=1/h are v and v+1 in L and conjugation interchanges them. Put g(h)=D(v)∈K. Write A for the image of Dₛ and G for the image of g.

Every unordered collision {h,k} with h≠k and g(h)=g(k) contributes four inputs to each of two real derivative outputs b,c. It contributes eight if b=c. Their product is prescribed by a base-field derivative:

    bc = Dₛ(h/(h+k)).

The other real-output inputs are exactly those with relative trace zero and one. This gives a complete criterion for all real fibers to have size at most four. For each output, first add its base inputs and relative-trace-one inputs. This sum must be at most four. In addition, the two endpoints of every collision must be distinct, must lie in V=K*∖(A∪G), and must be disjoint from the endpoints of every other collision. These conditions together are necessary and sufficient. The result refines the [aggregate real-output identity](../high-weight/even-slopes/REAL-OUTPUT-MASS.md).

## Proof and explicit endpoints

Choose roots v and z for h and k, respectively. Let w=v+z and B=vᵈ+zᵈ. Then w∈K∖{0,1}. At a collision the traces of vᵈ and zᵈ both equal g=g(h), so B∈K. The two endpoints are

    b=B/wˢ,       c=(B+g)/(w+1)ˢ.

The points v/w, z/w, (v+1)/w and (z+1)/w are distinct and have output b and relative trace 1/w. Replacing z by z+1 gives four more with output c and relative trace 1/(w+1). The unordered endpoint pair is independent of the choices of roots. Conversely if x has trace T∉{0,1}, put v=x/T and z=(x+1)/T. These give distinct h and k, and the trace of D(x) is Tˢ(g(h)+g(k)). This is zero precisely at those collisions. This argument recovers the unordered pair from every input, ensuring disjoint input sets.

One has w(w+1)=1/h+1/k. Since vᵈ and zᵈ have the same trace g, the difference of their norms is B(B+g). Their norms are h⁻ˢ and k⁻ˢ. Consequently bc=(h⁻ˢ+k⁻ˢ)/(1/h+1/k)ˢ=(hˢ+kˢ)/(h+k)ˢ, the claimed base derivative. In particular if b=c then b²∈A. The set A is closed under square roots by Frobenius, so this fiber has at least ten inputs.

## Bounds using the two initial slices

Let C count unordered collisions and Cₚ count those of prescribed product p. Once the initial multiplicities are at most four, any power of differential uniformity at most four must satisfy

    2C ≤ |V|,     2Cₚ ≤ |V ∩ p/V|.

More generally for P⊆A the sum of 2Cₚ over p∈P is bounded by the size of the union of V∩p/V over p∈P. Every endpoint counted on the left must lie in that union and all endpoints must be distinct. If t counts four-input base outputs and I=|A∩G|, the first inequality becomes C≤t+I−1, since |A|=Q/2−t and |G|=Q/2−C.

For an arbitrary proposed upper bound U, let I_b be the initial number of actual inputs and assume each is at most U. Define c_b=⌊(U−I_b)/4⌋. For each p the number Cₚ is at most ⌊c_e/2⌋ plus the sum of min(c_b,c_(p/b)) over two-element orbits of b↦p/b on K*, where e²=p. Each collision endpoint uses one unit of capacity; a coincident endpoint uses two.

For inverse base s=−1, the prescribed product is (h+k)²/(hk) and its reciprocal has absolute trace zero. Each endpoint of a four-uniform permutation lies outside the inverse base image, hence differs from one and has reciprocal of absolute trace one.

## Kernel and direct checks

[PairProducts.lean](PairProducts.lean) proves the numerator, denominator and normalized product identities in an arbitrary characteristic-two field for every multiplicative function. The finite-field correspondence and the disjointness and counting statements above are ordinary mathematical arguments. The exact file passed Lean 4.33.1 with only propext, Classical.choice and Quot.sound. [Kernel receipt](LEAN-RECEIPT.json) and [axiom output](lean.log).

The [independent verifier](check.mjs) enumerates every unit exponent in ambient dimensions 4, 6, 8, 10, 12. It checks the product of every recovered endpoint pair against the base derivative and reconstructs the entire real-output histogram for comparison with direct evaluation of every ambient input. Across 2,500 unit powers it checks 31,464 collision pairs. [Results](output.jsonl).

In ambient dimension 12, d=307 passes the initial slices and the aggregate mass bound but has 24 required endpoints and only 12 available. In ambient dimension 14, d=995 has exactly 28 required and 28 available, but seven product classes need four endpoints while allowing only two. In dimension 10, d=71 passes these bounds and the exact reconstructed labels produce a fiber of size six. The observed real maxima for d=307 and d=995 are ten and eight, respectively; these examples distinguish the different necessary tests in dimensions with prior exact classifications.
