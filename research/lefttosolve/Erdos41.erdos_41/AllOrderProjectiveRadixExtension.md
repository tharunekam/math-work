# A prescribed-prefix B_h extension at the projective radix h²−h+1

For every fixed integer h≥2, every finite ordinary B_h set F of nonnegative integers (all repeated summands permitted), and every 0<c≤(h²−h+1)^(−1/h), there is an infinite ordinary B_h set A with F as an initial segment and
```
limsup A(X)/X^(1/h) = c,    liminf A(X)/X^(1/h) = 0.
```
At h=3 the endpoint is 7^(−1/3) and the preceding SevenRadixSingerExtension.md gives a direct proof by perfect differences. For arbitrary order, the projective chart is equidistributed after a compatible unit dilation. For h≥3 this endpoint is strictly larger than h^(−2/h), the prescribed-prefix endpoint stated in the revised Wang–Yang preprint, arXiv:2611.01871v2. The order-two statement here is independent of that comparison. These examples have large gaps, so the positive-liminf existence question remains open.

## Compatible affine and projective uniqueness

Let q tend to infinity through prime powers. Fix a primitive element θ of F_(q^h), which has minimal degree h over F_q. Write V=q^h−1 and R=V/(q−1). For a∈F_q let s_a=log_θ(θ+a) in Z/V. The s_a are B_h: equality of h-term sums gives equality at θ of two monic degree-h products of linear factors, hence the products agree as polynomials since the leading terms cancel. This is the standard Bose–Chowla argument (M. B. Nathanson, “The Bose–Chowla argument for Sidon sets”, Theorem 1). In the quotient Z/R by F_q^*, the residues p_a=s_a mod R are nonzero; equality of r-term projective sums for r≤h−1 gives proportional products of linear polynomials evaluated at θ. The difference polynomial has degree <h and is zero, the leading coefficients force scalar one, and the factors agree as multisets. Thus the high chart has ordinary B_(h−1) uniqueness modulo R. Both uniqueness properties survive multiplication of all s_a by the same unit u modulo V. After this multiplication take representatives
```
u s_a mod V = p_a + R l_a,    1≤p_a<R,  0≤l_a≤q−2.
```
We use the new digits from this point onward.

## Equidistribution by global unit dilation

Put d=h−1. Before dilation write f(k)=q^(−1) Σ_a exp(2πikp_a/R). Character orthogonality and the ordered representation bound d! imply
```
Σ_(k mod R) |f(k)|^(2d) ≤ d! R/q^d ≤ 2 d! .
```
Indeed there are at most d! partners for each of the q^d ordered d-tuples. A uniform unit u modulo V projects to a uniform unit modulo R. Surjectivity follows by lifting a given unit modulo R to avoid each prime dividing V but not R, using the Chinese remainder theorem. For fixed nonzero integer k, the orbit of k mod R has φ(R/gcd(k,R)) distinct elements, uniformly sampled by ku. Therefore
```
E_u |f(ku)|^(2d) ≤ 2 d! / φ(R/gcd(k,R)) → 0.
```
Here gcd(k,R)≤|k|, and φ(n)→∞. A finite-frequency union bound followed by a diagonal choice yields units u=u(q) for which every fixed nonzero frequency tends to zero. Thus the high labels p_a/R become equidistributed on the circle. The distribution functions on [0,1] converge uniformly to t since all interval boundaries have zero Haar mass; a finite uniform partition suffices. The lift of u to the full group is essential: compute both digits afresh after multiplying, to preserve full h-way uniqueness.

## One exact integer extension

Suppose the old B_h set S lies in [0,M], M≥1. Define
```
T=(h−1)q+hM+1,    B=(h−1)T+hq+hM+1,    X_a=B p_a+T+l_a.
```
All fresh vertices exceed M, are distinct, and lie below BR. Consider equal h-term sums with r fresh vertices on the left and s on the right. In the case r>s and (r,s)≠(h,0), we have s≤h−1 and r−s≤h−1. After removing multiples of B, the left excess has size at least T−(h−1)(q−2)−hM>0 and at most (h−1)T+h(q−2)+hM<B. This contradicts divisibility by B. For (h,0) every summand on the left exceeds every summand on the right. Interchange the sides if s>r.

When r=s, the tags cancel, and the low-sum difference has magnitude at most h(q−2)+hM<B. The high sums and the residual low sums therefore agree separately. If r≤h−1, projective uniqueness identifies the two fresh multisets. Cancel them and apply old B_h uniqueness to the equally long old lists, padding both with a common old vertex as needed. For an empty old set only r=h is relevant. If r=h, the identical high and low sums also give identical full logarithm sums modulo V. Bose–Chowla uniqueness identifies the fresh multisets. This proves B_h for the entire finite extension.

## The upper limit at every height

Choose q so that M=o(q) and the old count is o(B^(1/h)) stage by stage. Then B/q→C_h=h²−h+1 and R/q^(h−1)→1. At H=BR the entire q-point block is counted, giving normalized mass C_h^(−1/h)+o(1). At H=tBR and t bounded below, the number of new sites through H is at most q(t+o(1)) uniformly by equidistribution, so their ratio is at most (C_h^(−1/h)+o(1))t^(1−1/h).

For t→0 one needs a separate local bound. If m high labels lie in [0,L], their multisets of d=h−1 elements yield distinct integer sums in [0,dL]. Consequently binom(m+d−1,d)≤dL+1 and m≤(d!(dL+1))^(1/d). For H≥B we have L=H/B≥1, so the fresh normalized count is at most
```
O_h( (H/B)^(1/d) / H^(1/h) )
 = O_h( (R/B^d)^(1/(hd)) t^(1/(hd)) ) = o(1).
```
For H<B no fresh site occurs. Increasing q sufficiently at each stage makes the old mass negligible as soon as H≥B. In the empty interval between the preceding endpoint and B, the old normalized count only decreases; near B it tends to zero. Every finite tuple in the infinite union is covered by an individual finite stage. This proves both stated limits at c=C_h^(−1/h).

For c smaller, at each stage sort the q fresh sites and retain precisely the ranks i for which floor(ρi)>floor(ρ(i−1)), with ρ=c C_h^(1/h). Every prefix count in the fresh block is ρ times its original count up to one. The same endpoint, early-height, and preceding-gap estimates give the full range. For c=0 an arbitrary sufficiently sparse infinite B_h extension also works.

## Origin and scope

The high/low counting construction and the endpoint 7 at order 3 are in SevenRadixSingerExtension.md. The global unit argument here avoids a character-sum hypothesis for the higher-order charts. The field multiplication and polynomial-degree input are classical Bose–Chowla/Singer methods. The conclusion specifies a subsequential upper density, with no positive lower-density assertion.