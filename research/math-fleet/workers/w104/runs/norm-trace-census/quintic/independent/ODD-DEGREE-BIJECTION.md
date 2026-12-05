# A bijection for every odd norm tower

Let k=F_Q, K=F_(Q^h), E=F_(Q²), L=F_(Q^(2h)), with Q a power of two, h odd, and gcd(j,h)=1. Put q=Q^h and σ=Q^j-Frobenius on K. The physical exponent d is one modulo q+1 and −Q^j modulo q−1. These coprime odd moduli determine d modulo q²−1. For any prescribed y∈E outside k set Y=y², p=Tr_(E/k)(Y)≠0, and C=N_(E/k)(Y)/p². Then Tr_(k/F₂)(C)=1, since Y/p solves Z²+Z+C=0 outside k. The following construction counts the original input values for this individual y.

For x∈L let n=N_(L/K)(x), n'=N_(L/K)(x+1). At a target outside k neither x=0 nor x=1 can occur. The two congruences on d give x^(2d)=x²/(n n^σ). Define w=1/(n n^σ), t=1/(n'n'^σ). The physical derivative equation after squaring is Y=(w+t)x²+t. As K∩E=k, one has w≠t. Write w=pW, t=pT, r=T/W and f(Z)=Z²+Z+C. The q-Frobenius on E is the Q-Frobenius since h is odd. Taking the two relative norms gives

    n²=f(T)/(W+T)²,        (n')²=f(W)/(W+T)².

The absolute trace of C from K to F₂ is one because h is odd. Therefore f has no K-root. Its quotient R=f(T)/f(W) satisfies R R^σ=r².

## Non-ground ratios

For each r∈K outside k, compute

    R = ∏_(0≤i<h, i even) r^(σ^i) / ∏_(0≤i<h, i odd) r^(σ^i).

Its product with its σ-conjugate telescopes to r². A homogeneous solution satisfies λλ^σ=1, hence λ^(σ²)=λ. The fixed field is k because h is odd and σ generates Gal(K/k); consequently λ²=1 and λ=1. Furthermore R=1 forces r=1, R=r forces r^σ=r, and R=r² forces (r^σ)²=1. Thus none of R+1, R+r, R+r² vanish here.

Take every K-root W of

    (r²+R) W² + (r+R) W = (1+R) C.

This is precisely f(rW)=R f(W), and W≠0. Set T=rW, Z=(r+1)W+1, B=(r+1)(r^σ+1)(R+1)(R^σ+1)/r². As (R+1)f(W)=(r+1)W Z and f(W)≠0, one has Z≠0. Keep W exactly when

    p² = B W^σ / (W Z Z^σ).

For an enumerator collecting all targets, its right side lies in k exactly when (B/B^σ)(W^σ)² Z^(σ²)=W W^(σ²) Z. Take the unique square root in k and group the record by the actual pair (p,C). The two distinct conjugate targets Y for these invariants each receive one input per record.

For prescribed Y the inverse map is the unique x with

    x² = (Y+pT)/(p(W+T)).

Indeed the two displayed norm equations follow for that x, directly by taking norms. The condition on p² is exactly (pW)² n²(n²)^σ=1 after substituting (R+1)f(W)=(r+1)WZ, R R^σ=r². Taking square roots recovers w=pW. Dividing the two norm equations recovers t/w=r and hence t=pT. The derivative at x has square Y, so equals y. The actual ordered norm pair is unique, giving a bijection. The partner x+1 already occurs at (1/r,T). No subsequent factor of two is needed in an exhaustive enumeration of all r. A distinct (W,r) row gives a distinct input in each prescribed fibre.

## Inputs in E and exact subfield periods

For ground r≠1, uniqueness gives R=r. The ratio equation implies W²=C/r, hence W∈k and x∈E. Conversely if x∈E then n,n' are the E/k norms and all ratios are ground. On E the physical power is x^(−Q) at every nonzero x. The derivative condition reduces to x²+x=y^(−Q). Its absolute trace equals Tr_(k/F₂)(1/(pC)), since squaring and Q-Frobenius preserve the absolute trace and Tr_(E/k)(1/Y)=1/(pC). Thus precisely two E-inputs must be added if this trace is zero, and none otherwise.

In fact for each e|h a non-ground row has r∈F_(Q^e) exactly when its input x∈F_(Q^(2e)). In one direction R then belongs to F_(Q^e), and the displayed separable quadratic places W in an extension of that field of degree at most two. Since W∈K and h/e is odd, W already belongs to F_(Q^e). The inverse formula places x in the asserted field. Conversely its norms and their conjugates lie in F_(Q^e), since q acts as Q^e on F_(Q^(2e)). Thus the least such e is the length of the Q²-Frobenius orbit of x. This orbit and the orbit of x+1 are disjoint: if a Frobenius power carried x to x+1, its square would fix x, and on an odd cycle that same power would fix x. A single non-ground row therefore gives at least 2e distinct physical inputs, with e≥3. At composite h, proper non-ground subfields can contribute. Writing g_e(y) for the full original fibre in F_(Q^(2e)), the primitive contribution at h is Σ_(e|h) μ(h/e)g_e(y), a multiple of 2h whenever h>1. Restriction of the original exponent to each subfield is the same two congruences there because h/e is odd.

## Direct finite checks

Run `node verify.js` next to `results.json`. One path enumerates every original x and evaluates x^d+(x+1)^d in a polynomial basis of L. A second enumerates each non-ground r and W in K and reconstructs each x. For every y∈E outside k it checks equality of the *sets of original input words*, including the separate predicted E contribution, and checks the original derivative at every reconstructed word. The finite fields come from a Rabin irreducibility test and a primitive field generator. Neither path needs a presumed minimum orbit size.

For Q=4,h=5,j=1, the twelve targets have fibre-size histogram {0:8,2:4}; j=2 gives {0:4,2:4,10:4}. At Q=8,h=3,j=1 the 56 targets give {0:32,2:18,8:6}. In the composite tower Q=2,h=9, j=1,2,7,8 give eighteen inputs on each of the two non-ground targets, while j=4,5 have empty fibres at both. The committed data cover 21 triples, up through a full 1,048,576-element input space. These are counts on E outside k; other target values in L can have different fibres.
