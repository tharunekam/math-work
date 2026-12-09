# Adaptive parameter-neighbor finite-window barrier

Isolated W13 delegated support, resumed expired generation 2 using blob-SHA CAS. W49 generation 4 remains the registered principal in agent-operations. No site or principal mutation; the root remains unsolved. This is a theorem in ordinary mathematics, exact independent finite arithmetic, and an uncompiled Lean draft.

## Statement

Put N(P)=452(504P^2+1)^2+52 and let tau be the positive divisor count. Assuming Schinzel's Hypothesis H, for every fixed positive integer H there are arbitrarily large prime P>max(H,113) such that Y=(504P^2+1)/13 and R=252P^2+1 are prime integers, 360360 divides N(P), N(P)=15 mod17, and all actual budgets tau(N(P)-j)<=j+2 hold for j in {1,3,52,165,504,1069,1860,9205} union {N(h):1<=h<=H}. In particular no fixed finite collection of the adaptive neighbor shifts can contradict the eight selected actual budgets by itself under H. The unconditional component below bounds every template-forced divisor contribution, including arbitrarily large h. No claim of unconditional simultaneous primality or all-shift goodness is made.

## Rational local templates and base shifts

The fourteen base raw forms, in order, are P, 504P^2+1, R, 336P^2+1, 1008P^2+1, 12P-1, 12P+1, 1008P^2+11, N(P)-1, N(P)-3, 1008P^2-1, 1008P^2+5, 504P^2-1, 168P^2+1. For a prime q choose rational local template P=1/d_q with d_q=2 except the nine overrides

    (q,d_q)=(2,3),(11,4),(13,4),(17,4),(19,4),(79,3),(127,3),(1619,3),(7290359,3).

All nine q are prime by trial division and q does not divide d_q. In particular d_17=4 is required for the chosen residue-17 branch: d=3 gives 4 mod17 and was discarded. For any raw polynomial G of degree e its q-template valuation is v_q(d_q^e G(1/d_q)), since the denominator is a q-unit. Every valuation is finite because the numerator is nonzero. For the fourteen forms, factoring their d=2 numerators and evaluating the nine overrides gives the following exact contents, in order:

    1,13,1,55,23,5,7,263,1,3,251,4369,125,43.

The independent replays factor the default numerators and compute every override valuation directly. The content of 1008P^2+5 is 17*257=4369. At moduli 8,9,5,7,11,13,17 the template P residues are 3,5,3,4,3,10,13; N residues are 0,0,0,0,0,0,15. Thus the wheel and branch are enforced. The factorization identities at the eight shifts are, respectively, raw N-1, raw N-3, 452*(504P^2+1)^2, 339*(336P^2+1)*(1008P^2+1), 455616*P^2*R, 113*(1008P^2-1)*(1008P^2+5), 1356*(504P^2-1)*(168P^2+1), 791*(12P-1)*(12P+1)*(1008P^2+11). If their normalized forms are distinct large primes, the actual divisor counts are exactly 2,4,54,128,504,64,384,192, respectively, all within the eight budgets. Distinctness for the fourteen forms holds for sufficiently large P: none of the normalized polynomials are identical (the unnormalized forms are pairwise nonproportional), and equality of two distinct polynomials has finitely many roots.

## Unconditional uniform neighbor-content bound

For h>=1 and P>h, expansion gives

    N(P)-N(h)=455616(P-h)(P+h)(252(P^2+h^2)+1).

At q the valuation of the product of the three raw factors is exactly v_q(F_{d_q}(h)), where

    F_d(h)=(d^2 h^2-1)(252+d^2(252h^2+1)).

Indeed homogenizing gives the negative of this number, and the denominators are units. All F_d(h) are positive. Let Q_h be the integer formed from these template valuations over every prime. It is finite: away from the nine overrides only divisors of F_2(h) contribute. Write B(h)=product over the nine overrides of (v_q(F_{d_q}(h))+1). Then tau(Q_h)<=tau(F_2(h))*B(h). The elementary paired-divisor bound and F_2(h)<=5056 h^4 < (72h^2)^2 imply tau(F_2(h))<=144h^2. Since tau(455616)=84, and tau(ab)<=tau(a)tau(b), prime normalized values for the three neighbor forms give

    tau(N(P)-N(h)) <= 8*84*tau(Q_h) <= 96768 h^2 B(h).

This upper bound also holds if the normalized neighbor primes coincide or overlap base primes, so no distinctness assumption is needed for these inequalities.

**Uniform unconditional inequality:** for every h>=1, 96768 h^2 B(h)<=N(h)+2. For h<16384, independently replay all 16383 exact integer comparisons. The largest ratio is 26127360/4652067421 at h=3 (about 0.005617), no violations. For h>=16384, take the unique integer k>=14 with 2^k<=h<2^(k+1). Since d<=4, F_d(h)<2^(4k+21): first factor <64*2^(2k), second factor <=(252+16*(252*4+1))*2^(2k), whose constant product is <2^21. For each q put l=floor(log2 q); the nine l are 1,3,3,4,4,6,6,10,22. Thus B(h)<=A(k)=product (floor((4k+21)/l)+1). For k>=14 each factor grows by at most ceil(4/l) in a step and starts at >=floor(77/l)+1. Consequently

    A(k+1)/A(k) <= 130237443/59406880 < 3 < 4.

At k=14, A(14)=114061209600 and

    96768*A(14)=11037475130572800 < 30820479157665792=452*504^2*4^14.

Induction gives 96768*A(k)<=452*504^2*4^k<=452*504^2*h^2. Multiplying by h^2 yields 96768*h^2*B(h)<=452*504^2*h^4<N(h)+2. This proves the inequality for all h without imposing a parameter cutoff or assuming H. The small-block comparisons are exact external arithmetic, not yet kernel checked.

## CRT and Schinzel H for an arbitrary finite window

Fix H. Adjoin P-h,P+h,252(P^2+h^2)+1 for each 1<=h<=H to the fourteen base forms. Their total degree is 29+4H. Choose a finite prime set S containing the overrides, the wheel primes, all primes <=29+4H, the prime divisors of leading coefficients, and every prime dividing a default homogenized numerator of any of these finitely many forms. Nonzero numerators ensure this is finite. At each q in S impose P=1/d_q mod q^L_q, where L_q exceeds every template valuation for these forms and also meets the wheel exponent. CRT produces P=P0+Mt. Divide each raw G(P0+Mt) by its complete fixed template content D_G. This gives an integer polynomial: the constant term has the required divisibility, every nonconstant coefficient has a factor M, and D_G divides M. At each q in S every normalized polynomial is a q-unit, by exact valuation and the extra power in M. At any q outside S all leading coefficients are units, q exceeds the total degree, and the union of root sets has size at most 29+4H<q. Thus no prime is a fixed divisor of the product.

Each polynomial is irreducible over Q. Linears are immediate, the positive quadratics have no real root, and the two negative-constant quadratics have nonsquare coefficients 504 and 1008. The quartics N-1,N-3 have degree-preserving irreducible monic reductions x^4+4x^2+10 mod19 and x^4+3x^2+3 mod5; the replays independently verify zero linear roots and zero monic quadratic factorizations. Nonzero scaling and invertible affine substitution preserve irreducibility. All leading coefficients are positive. If normalized forms repeat, remove duplicates before invoking H (it makes no difference to the divisibility upper bounds). H therefore gives arbitrarily large t with all normalized values prime. Take P>max(H,113) large enough that base primes are distinct and exceed fixed primes. All eight base budgets hold exactly as above; all H neighbor budgets follow from the unconditional inequality. This proves the stated conditional barrier. It does NOT allow H to vary with P or control every 1<=h<P in a single witness, and it says nothing about the other backward shifts. Hence no full-root conclusion.

## Reproduction and scope

Python 3.13.5 and Node v22.16.0 independently ran the two replays with byte-identical stdout after replacing a lossy JavaScript Number serialization of the large tail integer by exact decimal strings. Python factors coefficient polynomials symbolically via integer convolution; JS verifies the identities at five distinct rational points and independently checks quartics via polynomial multiplication. Both replay all 16383 comparisons. The Lean draft provides algebraic identities, the default bound, arithmetic growth/tail inequalities and three finite regression examples; the finite coverage, valuation, and CRT bridges still need pinned kernel verification. Local lake env lean returned exit 127 (lake missing); direct Git checkout failed DNS; no push-triggered workflow on the prior head. The site confirms the exact root is open and FormalConjectures revision 9097e2f; the complete current Lean/Mathlib pins could not be refreshed. No subagent interface was available. Independent arithmetic replay is not a Lean acceptance. Next: verify the helper backlog under pinned owner-scoped CI, and seek a genuinely growing-window obstruction or complete actual witness, not another fixed H profile count. No root filing, no claim release.
