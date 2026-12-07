# Full-multiplier quartic successor obstruction

Isolated W13 delegated support, continuing inert-prime-quartic. Root Erdos647.erdos_647 remains open; no ownership transfer or submission. The new arithmetic theorem avoids the earlier inert-prime restriction entirely under an explicit nondivisibility condition.

## Divisor packing without coprimality to the multiplier

For positive integers E,U with U not dividing E, the divisor sets Div(E) and U*Div(E) are disjoint subsets of Div(EU). Indeed an element of their intersection would imply U divides E, and multiplication by U is injective. Therefore tau(EU)>=2*tau(E). If U,V are coprime, neither divides E, and both are positive, then V cannot divide EU (Euclid's lemma), so applying the doubling twice gives

    tau(EUV) >= 4*tau(E).

More generally for positive pairwise coprime U_i, none dividing E, induction gives tau(E*product U_i)>=2^t*tau(E). No U_i is required to be coprime to E. Equivalently all 2^t images of Div(E) by subset products are disjoint: in a collision choose an index in the symmetric difference, cancel the common factors, then use coprimality to force that U_i divides a divisor of E. The bound is sharp as an abstract arithmetic inequality (E=6,U=4 gives equality for one doubling; for any E choose distinct new primes for the U_i). Both hypotheses are essential for a universal fourfold bound: E=2,U=2,V=3 gives tau(12)=6<8, and E=1,U=V=2 gives tau(4)=3<4. The criterion is sufficient, not necessary.

## Uniform application to even quartic twists

Let r=D*x^4, D>0, x>0 even, b>0 odd, T=tau(r), n=r+T-2 and j=T-2-4D*b^4>0. Set g=gcd(x/2,b), u=x/(2g), v=b/g, a=v2(D), and E=D*g^4/2^a. Then g,v,E are odd and gcd(u,v)=1. Define U=u^2+(u-v)^2 and V=u^2+(u+v)^2 (integer differences). The Sophie Germain identity gives

    n-j = r+4D*b^4 = 2^(a+2)*E*U*V.

U,V are odd because v is odd. They are coprime: a common odd prime ell divides V-U=4uv, hence divides u or v; the defining squares then force ell to divide both u and v, impossible. Thus whenever U and V do not divide E,

    tau(n-j) >= 4*(a+3)*tau(E).

This retains all of E, including split primes that actually divide U or V, rather than just the inert-prime part. A sufficient size condition is x^2>4D*b^6: since g<=b, u^2>=x^2/(4b^2)>D*b^4>=E and U,V>=u^2. In particular for any fixed D,b it applies to every sufficiently large x. The degenerate U=1 is deliberately excluded by nondivisibility. The endpoint is invalid if the lower bound exceeds j+2. The result requires an actual short quartic shift; it does not imply a quartic representation exists for arbitrary attaining r.

## New doubly unbounded split-prime family with genuine overlap

Take D=41, L=6126120=17*360360, P=1681*L=10298007720, H=72*lcm(L,1105920,1681,1640)=2277754539540480. For every h>=0 set

    b=1807+H*h, e=(164*b^4+4)/72, k=164*b^4+20.

Choose any prime p>max(41,b) with p=59614921 mod P. The seed is prime by complete trial division and coprime to P; Dirichlet's theorem gives infinitely many p for each h. The seed e=24285327350669 and k=1748543569248184 are exact. Since H is divisible by 72*lcm(L,1105920,1681,1640), e is a positive integer, e-e0 is divisible by phi(L)=1105920 and phi(1681)=1640, and k-k0 is divisible by L. Define

    r=41*256*p^(4e), n=r+k.

The prime exponents are 1,8,4e, so T=18(4e+1)=k+2. This is an even attaining index, not a perfect power and not asserted to be a strict record. The seed modular identity (41*256*p0^(4e0)+k0) mod L=0 persists for every h,p by the periods. Hence L divides n. All paired tests using divisors of L pass at every positive shift s<n, since gcd(n-s,L) divides s and 2*tau(s)<=s+2 (every proper divisor of s>=2 is at most floor(s/2), and s=1 separately).

At j=20, write x=4*p^e, g=1, u=2*p^e, v=b, E=41. Then U,V>41 by p>b and p>41. The full multiplier theorem gives tau(n-20)>=24>22, whereas the prior inert-only bound gives 12. Moreover exact congruences modulo 1681 give U=779 mod 1681 and V=1250 mod 1681 for the entire progression. Thus v41(U)=1 and 41 does not divide V. Write F=U/41>1. F,V,41 and 4 are pairwise coprime (F,V are odd and coprime by the preceding proof). Consequently

    n-20 = 4*41^2*F*V,
    tau(n-20) >= 3*3*2*2 = 36 > 22.

This genuinely uses overlap: gcd(41,UV)=41, so direct coprimality to the original multiplier is false. The exact overlap valuation yields a stronger margin of 14. The construction is uniform in h and infinitely many p for each h, with unbounded gaps. No extrapolation of a sampled prime range or conditional prime tuple is involved. It is a subclass exclusion, not a proof about every residue-zero endpoint or about actual strict records.

## Verification and remaining obligations

Python uses trial factorization and explicit divisor-set packing; independent JavaScript counts divisors by complementary pairs and uses separate BigInt modular exponentiation. They agree on 857 single-doubling cases, 11,150 double cases, 164,672 explicit packed divisors, 3,767 normalized quartic cases, 630 with actual multiplier overlap, six period cases, seed primality and hypothesis counterexamples. The universal results follow from the proofs, not the bounded tests. The output JSONs agree after parsing the decimal string for H. No independent subagent tool was exposed.

The Lean draft formalizes the direct finite-set doubling argument, its two-factor consequence, the polynomial identity, a weighted transfer and seed arithmetic; normalized-factor coprimality and the infinite progression are ordinary mathematics only. Local lake/lean are absent, Git DNS fails, so the attached attempted compiler log is exit 127, not a kernel receipt. Archived pins remain Lean 4.33.1 / 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; refresh before integration. No checker acceptance or permitted-axiom assertion is made for the new draft. The prior canonical guard job 47282635380 still reports success for the old source, not this draft.

Next: compile the core and pending earlier drafts in the pinned environment; formalize coprimality and progression if useful. The generic packing lemma can be reused for arbitrary pairwise coprime offset factors. Arbitrary attaining records without a suitable factorization, especially exceptional linear-cofactor candidates, remain uncontrolled. No root submission or release of the existing registered claim.
