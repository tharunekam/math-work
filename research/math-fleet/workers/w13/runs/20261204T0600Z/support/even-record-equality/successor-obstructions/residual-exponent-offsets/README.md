# Residual-exponent offsets: no common exponent required

Scope: isolated support for the existing w13 root, which remains UNSOLVED. Parent 7fcb171dbe9d66577a6f8dca6de2ae9087489926. At this observation the principal worker STATE is checkpointed, and the registered operations entry names the same run but its recorded expiry has passed. The public site still reports one agent and an open root. No authenticated site heartbeat is available; no takeover, claim mutation or root submission is attempted. This extends the previous common-exponent result to odd prime exponents whose gcd is one, with arbitrary arity, and incorporates the residue-17/64 constraints.

## General theorem

Let r=2^a product(p_i^e_i), a>=1, with distinct odd primes p_i and positive exponents. Choose any even d>=2, write e_i=d c_i+b_i with 0<=b_i<d, and let B=product(p_i^c_i)>1, C=product_{c_i>0}(p_i^b_i), E=product_{c_i=0}(p_i^b_i), A=2^a C E. Thus r=A B^d. Write d=2^v u with u odd and v>=1. Then

    tau(r-A) >= (a+v+3) tau(C) 2^(tau(d)-2),
    tau(r+A) >= (a+2) tau(C) 2^tau(u).

No common divisor of the e_i is required. In particular, d may exceed some e_i; those factors are in E and may be discarded safely in a lower bound. Proof: r±A=A(B^d±1); 2^a C(B^d±1) divides this positive integer. C is odd, its prime support is contained in B's, and gcd(C,B^d±1)=1. The exact 2-adic valuation of B^d+1 is one, and v2(B^d-1)>=v+2 by the odd-base square identity and repeated squaring. For each divisor h>2 of d, the classical Bang–Zsigmondy theorem gives a distinct odd primitive prime divisor of B^h-1 of order h; these divide B^d-1, are outside B, and number tau(d)-2. For each f|u apply that theorem at exponent 2^(v+1)f>=4. The order of B^d modulo this odd prime is exactly two, so it divides B^d+1. These tau(u) primes are distinct and outside B. The exceptional h=2 is excluded and (B,h)=(2,6) cannot occur for odd B>1. Multiplicativity and monotonicity under positive divisibility give the claimed bounds. This uses a classical mathematical theorem, not a new Lean axiom.

With T=tau(r) and n=r+T-2, strictness at r requires the minus lower bound to be strictly less than T+A. Good(n) requires it to be at most T+A; if A<T-2, then it further requires the plus bound to be at most T-A. These follow immediately by comparing the two neighboring scores. The earlier shared-exponent result only addressed odd-core exponents with a common divisor; this test instead allows arbitrary residue vectors at any chosen d, at the cost of the actual offset A.

## Infinite family with distinct odd-prime exponents of gcd one

Fix p=67567 and any s>=2. Choose arbitrary distinct odd primes q_2,...,q_s>19 different from p. Let W=360360, h>=s+3, and

    d=8 W 17^h 19^h,
    r=16 p^(d+1) product_{i=2}^s q_i^(i d),
    A=16p, B=p product_{i=2}^s q_i^i,
    T=5(d+2) product_{i=2}^s (i d+1), n=r+T-2.

The odd-prime exponents are pairwise distinct; gcd(d+1,2d)=1, so their common gcd is one. The only odd exponent is d+1 at p, congruent to one modulo four. Here C=p and E=1. The base B is a unit modulo W,64,17; the unit-group exponents divide 60,16,16 respectively, all dividing d. Also d is a multiple of W,64,17, so T=10 modulo each and r=A modulo each. Direct arithmetic gives A+8=1081080, divisible by W and congruent to 56 modulo64 and 16 modulo17. Thus these exact attainment candidates satisfy the necessary wheel, dyadic and residue-17 restrictions (not all the actual prime-cofactor conditions).

Write d=64u. Then tau(u)=48(h+1)^2, tau(d)=7 tau(u), and 2^(8h)<d<2^(22+9h), since 256<323<512 and 8W<2^22. For i<=s<=h, i d+1<2^(23+10h), and d+2<2^(23+9h). Consequently T<2^(3+s(23+10h))<=2^(3+23h+10h^2). Also A<2^21 and T>A+2 since h>=5. Elementary comparison shows 48(h+1)^2>max(21,3+23h+10h^2)+1 for h>=5, so 2^tau(u)>T+A. Both divisor lower bounds at A exceed T+A. Hence both scores violate n+2, and r cannot be a strict record. This is a two-sided infinite-family exclusion despite the absence of a shared odd-core exponent.

## Exact certificate, independent of Bang–Zsigmondy

Take s=2, q_2=47, d=8W*17*19*23*29*31=19253807052480 (this separate finite parameter need not equal the h-family parameter). The actual r=16*67567^(d+1)*47^(2d) has T=3707090860141767199917816010; A=1081072 and B=149255503. The same residue argument applies, or verify modular powers directly. The independent Python and JavaScript replays exhibit 92 distinct genuine odd primes dividing B^d-1 and 92 distinct genuine odd primes dividing B^d+1, with complete trial-division primality tests and binary modular exponentiation. Each list gives at least 2^92=4951760157141521099596496896 distinct divisors of its neighboring integer. This exceeds T+A, and T>A+2. Therefore the two actual scores invalidate this specific candidate without invoking primitive-divisor existence. The lists are in REPLAY.json; the search enumerates divisors of 2d plus one, caps the tested primes at 10^9, and stops at 92 on each side.

The same replays checked 540 small residual-offset configurations (including discarded outside primes E) by actual divisor factorization, and 100 arbitrary-arity threshold instances. Samples are checks of the proof, not its justification.

## Remaining scope and formal status

Residue-offset bounds are now available for arbitrary exponent vectors with a useful d and sufficiently small residual A. They do not exclude generic low-exponent or linear-cofactor attaining records; for those, the offset can be too large or the primitive factor count too small. In particular this is not a complete root proof or evidence of an actual Good endpoint. The Lean draft contains the positive-divisibility stripping and two-sided score transfer lemmas, conditional on the stated arithmetic lower bounds. It does not claim formalization of Bang–Zsigmondy or of all 184 concrete primality certificates. Local lean/lake absent and network checkout DNS failed. Existing scoped research CI has no new run; no workflow or other owner's files were changed. No independent subagent tool was available. Next: compile the drafts in the owner's pinned environment and seek nonlocal control of bounded exponent profiles or a complete witness; do not repeat these tests or claim full verification.
