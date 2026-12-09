# Exact prescribed survivors at Rankin height with omitted prime rows

Write L=log X, L₂=log L and L₃=log L₂. Fix A>0 and B≥1. There is a constant c₀=c₀(A,B)>0 such that for all sufficiently large X the following holds with
```
H = floor(c₀ X L L₃ / L₂²),    M = ceil(2(H+2X)/X).
```
At most L^A prime labels E through X may be withheld. Assume their small-prime factor satisfies
```
∏_{p∈E, p≤M} (1−1/p)^(−1) ≤ B.
```
Let D be any set of at most L^A integers in [0,H] that omits a residue at every available prime. There is one chosen class for each prime p≤X outside E whose entire uncovered set on [0,H] is exactly D. No row is used at primes in E, so D may occupy every residue at a withheld prime. The positions of marks and omitted labels can depend on X. With E empty, CRT identifies the interval with a translate in the genuine primorial wheel.

## Scope and previous results

The scale X L L₃/L₂² is classical. Ford, Green, Konyagin, Maynard and Tao achieve the larger unrestricted scale X L L₃/L₂. François Brunel's archived paragraph *Prescribing the exact uncovered set at the large-gap scale* already realizes any admissible D of size at most L^17 at that larger scale, and allows a fixed number of withheld labels p≫X/(log X)^b. Its proof transfers the published Ford et al. construction. The present argument permits every fixed exponent A, and permits a polylogarithmic number of withheld labels at arbitrary locations subject to the small-cofactor factor B. For A≤17 and E empty, Brunel’s larger height applies. The arbitrary fixed-multiple case for bounded or power-sparse D is also covered by the earlier W388 `ProtectedWords.md` and `AbsoluteHoles.md` arguments under their respective conditions. The finite last-stage distinct-prime repair is Banks–Freiberg–Maynard, Lemma 5.1. Holt proves eventual occurrence of each admissible consecutive-gap constellation in Eratosthenes’ sieve. No assertion of prior priority or an upper bound for the global maximum Y(X) follows from the result here.

- [François Brunel, immutable prior manuscript](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L8990)
- [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*](https://arxiv.org/abs/1412.5029)
- [Banks, Freiberg and Maynard, *Limit points of the sequence of normalized prime gaps*, Section 5](https://ora.ox.ac.uk/objects/uuid:aa4199bb-d60f-4da4-875e-7f84b6099d32/files/mf71be4f5154aa0ae79b008e721c48f24)
- [Fred B. Holt, *Eratosthenes sieve supports the k-tuple conjecture*](https://arxiv.org/abs/2502.20470)

## A translated zero class

For each available p≤M choose c mod p so that no c+d, d∈D, vanishes modulo p. This is possible by admissibility. By CRT its modulus is at most exp(O(M))=X^o(1), using the elementary Chebyshev estimate for the product of primes. Pick the common shift c in [X,2X]. The translated interval is positive and contained in [1,N], N=H+2X. All translated marks are positive integers no larger than N.

Set y=L^(A+4) and Y=exp(L L₃/(16 L₂)). Eventually M<y<Y<X/2. Assign class zero at all available p≤M. Also assign zero to all available Y<p≤X/2 unless p divides some translated mark. These assignments preserve every mark. The product of the marks has at most O_A(L^(A+1)) distinct prime factors, even just by comparison with powers of two. A mark count of zero gives the empty product.

Let F consist of the primes at most Y, all withheld primes and every prime dividing the product of the marks. Its cardinality is at most π(Y)+O_A(L^(A+1))≤π(2Y) for large X. A survivor which has no prime factor beyond X/2 is a product of primes in F. Replace the j-th smallest element of F by the j-th prime without changing any exponent. Each integer goes to a positive integer no larger than itself; unique factorization gives injectivity. The count is at most Ψ(N,2Y), uniformly in the choice of F.

## Smooth survivors and the prime cofactor

Here is the elementary smooth-number estimate used at these parameters. Put V=2Y, u=log N/log V, b=(log u)/(2log V), and σ=1−b. Rankin's bound gives
```
Ψ(N,V) ≤ N^σ ∏_{p≤V}(1−p^(−σ))^(−1).
```
Eventually σ>3/4. The prime-power terms of degree at least two contribute O(1) to the logarithm of the product. The degree-one sum is at most log log V+O(1)+O(e^(b log V)). For the last error, use Chebyshev and partial summation, or dyadic summation, to bound Σ_{p≤V}(p^b−1)/p by a constant times 1+∫₀^{b log V}(e^t−1)/t dt+e^(b log V)/log V, which is O(e^(b log V)). Mertens supplies the log log V term. Thus
```
Ψ(N,V) ≪ N log V · exp(−u log u/2 + O(√u)).
```
Here u∼16 L₂/L₃, log u∼L₃, and log V≤L for large X. The bound is O(N/L^5)=o(X/L).

Every other survivor has a factor ℓ>X/2 prime. It has the form mℓ with m≤M. Every prime divisor of m is ≤M and must belong to E, because the other such primes received their zero class. Uniformly for m≤M the Chebyshev upper estimate gives π(N/m)≪N/(mL): one has N/m≫X. Therefore the number of these candidate sites, with multiplicities allowed, is at most
```
O(N/L) · Σ_{m≤M, all p|m in E} 1/m  ≤  O(BN/L).
```

## Random classes avoiding the marks and final distinct-prime repair

Independently at available y<p≤Y, choose a uniformly random residue among those missing all translated marks. For a candidate n outside the marks a prime can fail to offer the residue of n only when p divides one of the nonzero differences n−(c+d). At most O(L^(A+1)/log y) primes in this band divide the product of those differences. Their total reciprocal mass is O(L^(A+1)/(y log y))=o(1). The omitted E labels in the same band cost at most L^A/y=o(1). At each remaining prime the conditional probability of covering n is at least 1/p. Mertens' product and independence give the uniform survival bound
```
(1+o(1)) log y/log Y = (16(A+4)+o_A(1)) L₂²/(L L₃).
```
The expectation of the number of surviving unwanted sites is now O_A(B c₀ X/L)+o(X/L), including the smooth-number term. Fix c₀ sufficiently small, in terms of A,B only, then fix a choice of classes leaving fewer than X/(4L) unwanted sites.

There are (1/2+o(1))X/L primes in (X/2,X]. At most L^A of these are withheld. To cover an unwanted n by a class n mod q while sparing D, at most |D| additional primes are forbidden: each nonzero difference from a marked integer has absolute value ≤H<(X/2)², so at most one prime q>X/2 can divide it. Greedily assign a different allowed prime to every unwanted site. At all unassigned available primes choose any class missing the marks. Subtract the shift c from every assigned class to return to the prescribed positions in [0,H]. This proves the assertion with every indicated uniformity.

If E consists of a fixed donor and a fixed number of comparably large reserve primes, its small-prime factor B is bounded. Exact survivor tuples for the four- and six-site cyclic models can consequently be completed with those labels withheld and then restored as required. A separate finite-complexity prime-pattern construction supplies the particular large labels and their congruences; the prescription argument does not require the marked positions to be primes.

## Four- and six-site obstructions throughout the Rankin range

Fix one of the two explicit Gaussian or Eisenstein models. For every sufficiently large X run its original reserve-label affine-form construction at parameter scale a sufficiently small fixed multiple of X. It supplies r distinct primes Q_j≍X below X/2 and two lists of integer sites of total diameter between aX and bX, for fixed a,b>0. Excluding the O(X) exceptional equalities in the two parameters preserves a positive main term. Dilate all sites by a common integer K of order L L₃/L₂², choosing K coprime to the fixed donor and small enough that the resulting diameter is at most H. This choice need not enter the prime-pattern system: the labels and undilated coordinates have already been selected. All Q_j exceed K, so each congruence and noncongruence at a reserve prime is preserved. The donor incidence is also preserved. The dilated diameter is between positive constant multiples of X L L₃/L₂². Translate the sites into [0,H].

For the prescription theorem take D to be the 2r marked sites and E to consist of the donor and r reserve primes. Their small-prime factor is bounded by the fixed donor's Euler factor. Every other small prime has an omitted residue by the finite base; dilation and translation preserve this. All primes above 2r have a spare class by cardinality. The theorem supplies the full fixed rows with exactly these 2r survivors. Restoring the donor and assigning the r anchor classes covers [0,H]. The cycled matchings preclude a donor deletion at all r replacement classes. The coordinate span, every Q_j and the covered length satisfy Q_j>√H and Q_j≍X, uniformly for each fixed model. In particular there is such a genuine obstruction near the classical Rankin scale at **every sufficiently large cutoff X**, and its marked sites themselves span that scale. It concerns constrained reassignment, not maximality of this particular phase.

For r=4, the positive-density large-factor version in the four-site note also suffices when only the strict inequality Q_j>√H is needed. Taking any fixed 1/2<γ<exp(−2/3) ensures Q_j≫X^γ>√(X·polylog X). This version uses pairwise linear-form factor counts instead of the prime-pattern theorem.
