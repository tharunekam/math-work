# Independent extra prime-power periods through exponent 20 (and 50 for large extra primes)

**Scope: fixed progression admissibility, not pointwise positivity.** Let M be a positive even modulus, R a residue, and P_p the exact Fibonacci matrix order at an odd prime p|M. Suppose that for every p with R nonzero modulo p the period P_p divides 6 or 6*ell^E(ell) for a prime ell>=5, with

|ell|E(ell)|
|---:|---:|
|5|27|
|7|50|
|11|24|
|13|20|
|17,19|27|
|23|32|
|29|40|
|31,37,41,43|50|
|all ell>=47|50|

Then the progression R mod M contains infinitely many represented integers. In particular all independent extra prime powers up to exponent 20 are allowed, regardless of the number of nonzero-residue primes or groups. Zero-residue coordinates and prime powers of the target modulus remain unrestricted. This improves the cube theorem in the immediately preceding generation-40 packet (commit a6a0658a13eb899720902cf45a220b6ec399d966).

## 1. Use the one-hit even-index reflection

Keep the notation and quotient Q(q)=L_(3q)/L_(3q/ell) of the cube packet. Choose the even multiplier m=6 for odd R and m=2 for even R, so Fibonacci parity is opposite R. The earlier reflection lemma (generation36-reflected-tail) gives at most ONE hit for fixed even index parity when P_p=2 mod 4. Here this always holds because P_p divides 6*ell^j and its determinant forces even period. In detail, the Binet quadratic in alpha^s for a fixed even-index Fibonacci value has root product -1; every alpha^s with s even has odd order, since the order of alpha divides a number of 2-adic valuation one. Two such roots cannot have product -1. The fixed parity and alpha^s determine A^s, and distinct unit lifts at level j give distinct exponents modulo P_p, as before. Prime 5 is excluded by its period 20.

Thus the total expected hits of an ell group are at most

    T_ell = sum_(j=1)^E h_j / (ell^j-ell^(j-1)),

not twice this. All previous unit projection and independent CRT arguments continue to apply. In particular, even the cube packet's older capacity bounds now give zero-hit lifts for EVERY independent cube group, including ell=5 and 7.

## 2. Improved symbolic capacity inequality

Put q=ell^j, v=q-q/ell and h=h_j. The primes in the group divide Q(q), and the cube argument gives

    product p_i <= Q(q) < 2*phi^(3v) < 2*(1619/1000)^(3v).

The last rational upper bound follows by squaring and subtracting x+1: 1619^2-1619*1000-1000^2>0. Each eligible p_i has the form 2q*k_i+1 with p_i mod 5 in {1,4}. For ell=5 use the elementary bound k_i>=i. For ell!=5 the condition on k_i modulo 5 is k_i=0 or one fixed nonzero residue. In sorted positive order k_i>=2i for i>=2 (for i=2t the smallest possible is 5t; for i=2t+1 with t>=1 it is 5t+1). Also k_1>=1. Thus

    product p_i > (2q)^h*h!                 if ell=5,
                > (4q)^h*h!/2               otherwise.

By summing the integral of log x from 1 to h, h! >= (h/e)^h > (h/3)^h for h>=1. Suppose h>=A*v with rational A=a/b>0, and use a reference lower bound L<=ell (for the uniform row L=47; other rows L=ell). Let q0=L^j, v0=q0-q0/L. Define c=2,d=1 for ell=5 and c=4,d=2 otherwise. If

    B=c*q0*floor(A*v0/3)>1
    B^a * 1000^(3b) * v0^(d*b) > 1619^(3b) * (v0+1)^(d*b),

then raising the strict rational inequality to v/b shows B^(A*v) > (1619/1000)^(3v)*(1+1/v0)^(d*v) >= 2^d*(1619/1000)^(3v). But the lower product bound exceeds B^(A*v) when d=1 or B^(A*v)/2 when d=2. Either case contradicts Q(q)<2*(1619/1000)^(3v). Hence h/v<A. All inequality checks are exact integer powers of small bases; no large Lucas-number factorization is needed in these higher levels. The bounds remain valid at all larger ell in the uniform row.

## 3. Strengthen the low-level capacity rows

The old rows j=1,2,3 come from the exact verified cube packet, except for these improvements:

* For ell=5,7,11 at j=2, Q(q) has respectively 4,4,5 distinct prime factors. The verifier supplies complete integer factorizations. The two large factors in the ell=11 row are certified by the full Lucas primality criterion, with complete p-1 factorizations and trial-proved prime leaves.
* For ell=13, use L_(3k)=L_k*(L_k^2+3) for odd k (Binet). At the finite q=169 and q=2197, both ratios L_q/L_(q/ell) and (L_q^2+3)/(L_(q/ell)^2+3) are exact integers whose product is Q(q). All eligible primes whose period divides 2q divide the first ratio (exact exponent excludes the denominator). A remaining prime has period divisible by 3 as well as 2q, so p=6q*k+1 and it divides the second ratio. The first ratio at q=169 is exactly 596107814364089 * 671040394220849329, with both factors certified by full Lucas primality; the second admits at most 14 primes by exact increasing-candidate product. Hence h_2<=16. At q=2197 the same two capacity lists give at most 76+135=211 (composite candidate integers retained, so no probable primality assumption). These are exact bounds without claiming the full factorization of the second ratio. A bounded ECM attempt on the p-1 cofactor of the 196-bit probable-prime factor 78860606172081877329818897864636608633384251965253851978285929 did not factor that cofactor at B1=10000, B2=100000, 30 curves, seed 40; no primality assertion about that 196-bit integer is used.

The four large certified primes and their p-1 data are in verify.py. In particular the improved h_j counts are not estimates or probable-prime evidence.

## 4. Certified sums

Each higher-level budget appears in the integer numerator arrays in verify.py. Floating logs were used only for discovery; all 461 threshold inequalities and every sum were then checked exactly. The second implementation replays the new Lucas prime certificates with independent modular powering, the strengthened capacity bounds with matrix powering and exact bracketing products, and all exact inequalities. It also binds the unchanged initial rows to the preceding cube packet's log.

| ell | maximum exponent | strict/weak upper budget for T_ell |
|---:|---:|---:|
|5|27|391/200|
|7|50|30503/18375|
|11|24|120619/121000|
|13|20|1012081/1014000|
|17|27|568819/578000|
|19|27|1608473/1624500|
|23|32|287207/290950|
|29|40|5719477/5887000|
|31|50|2766113/2883000|
|37|50|325749/342250|
|41|50|382813/420250|
|43|50|1696789/1849000|
|>=47|50|959/1000|

Only ell=5 and ell=7 require a bound below two rather than below one. Choose independently a unit lift with at most one hit for each of those two groups and zero hits in all others. Combine these by CRT. Complete the zero-residue extension, positive-index selection, Catalan two-coordinate support, and Dirichlet argument exactly as in the cube theorem. The even multipliers still have F_m a power of two. This proves the stated structural sufficient criterion.

## Reproduction and limitations

From this directory run:

    python verify.py > verify.log
    python cross.py ../generation40-prime-power-groups/verify.log > cross.log

Both completed with exit code zero, on exact integers only. The first packet's source/log blobs are fixed by a6a0658. This packet has not been independently analytically reviewed or Lean-checked. It does not cover coupled distinct extra primes, general unbounded exponents, arbitrary cores, or every integer of a progression. No complete solution or counterexample to A154404 is claimed. The growth of the crude weighted capacity sums over infinitely many levels is harmonic; finite exponent checks do not imply an unrestricted-exponent theorem.
