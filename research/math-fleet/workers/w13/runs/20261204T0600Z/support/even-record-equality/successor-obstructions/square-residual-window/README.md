# Square residual branch: exact local admissibility and two unconditional exclusions

W13 isolated support; preceding work e9a90b25570fc5bfe91729d9e5ab7d04bf06adae. The root remains open. The previous factor-chain classification leaves a square residual only if 13p-1=504P², 13p+1=2R, with P,p,R prime. Set y=504P²+1, p=y/13, R=252P²+1, N(P)=452y²+52. When these primes are large, r=N-52=76388p² has tau(r)=54 and exact attainment.

## 1. Irreducible factors in the new finite window

For 1<=j<=1069, the quartic F_j=452(504X²+1)²+52-j has rational factorization only at j=52,165,504,1069. Proof: divide by its leading coefficient, obtaining X^4+bX²+c with b=2/504 and c=(504-j)/(452*504²). If a rational linear factor exists then the quadratic in X² has a rational root. Otherwise a factorization into monic quadratics has shape (X²+uX+v)(X²-uX+w); its odd coefficient is u(w-v)=0. If u=0, the quadratic in X² splits iff (j-52)/452 is a rational square. This requires j-52=113t² with integer t, giving t=0,1,2,3. If u is nonzero, w=v and v²=c; for c nonnegative the rational-square condition requires 504-j=113t² for t=0,1,2. Thus v<=1/504, making u²=2v-b<=0, contrary to u nonzero. (The rational-square statements follow by clearing reduced denominators and the squarefree factor 113.) The exceptional factorizations are
F_52=452(504X²+1)²,
F_165=339(336X²+1)(1008X²+1),
F_504=455616X²(252X²+1),
F_1069=113(1008X²-1)(1008X²+5).
The quadratic factors shown are irreducible over Q: the positive ones have no real root, and 1008 is not square. At 165 the two positive quadratic values have gcd dividing 2 and are odd; at 1069 their gcd divides 6 and neither is divisible by 2 or 3. Thus their residual primes are distinct. In the 504 square case P and R are distinct for P>1.

## 2. Two explicit exact CRT profiles

The certificate stores the residues of P in ascending prime order for all 180 primes <=1069. At every prime l between 1069 and 4277, use the least x in [1,l-1] with 504x²+1 and 252x²+1 nonzero mod l, and N(x) mod l outside [1,1069]. The independent programs verify existence. Use exponent 14 at 2, 8 at 3, 5 at 5,7,11,13, 3 for remaining primes <37, and 2 otherwise. All 587 prime powers are coprime, so CRT supplies one class per branch. The classes are reduced; 504P²+1 is exactly divisible by 13 once and has no other factor among the selected primes, and R is a unit at all of them. The necessary wheel holds and N mod 17 is respectively 13 or 15.

Every valuation at each of the 1069 shifts is strictly below the modulus exponent and hence exact on the entire class. Compute the divisor count of the known core, then multiply by 2 for an irreducible residual, by 4 at 165 and 1069, by 3 at 52 and by 6 at 504. At 52 and 504 these are exact if the required large primes occur. The 1068 nonattaining rows in both profiles meet j+2 and all rows j>52 meet the stricter j+1. At j=504 the divisor count is 504 and the earlier-score slack is 1. Selected counts at shifts (52,165,504,1069) are (54,64,504,8) for branch 13 and (54,128,504,32) for branch 15. There are 1,255,006 exact valuation tests across the two classes.

Conditional finite-window result: under Schinzel H, both profiles are realized with these exact actual divisor counts for arbitrarily large P. Substitute the CRT progression into each irreducible factor of F_j, remove its fixed prime-power content, and include P, p=(504P²+1)/13, R. The integral polynomials have positive leading coefficient and remain irreducible over Q. Each stripped content divides every coefficient after substitution: the constant term has the indicated exact valuation below the corresponding modulus exponent, and all nonconstant terms of the difference from that constant are multiples of the CRT modulus. The leading coefficients have no prime factors outside the CRT alphabet (the original leading coefficients have only primes at most 113; the progression difference adds only selected primes). At primes dividing the modulus all resulting polynomials are units by the exact valuation checks. At primes outside the modulus the substitution is invertible, and the sum of degrees is at most 4*(1069-2)+1+2+2=4273<l. Each such prime therefore has a residue avoiding every root. H would supply simultaneous primes and the claimed actual finite-window counts. This is NOT a proof of simultaneous prime existence, actual global strictness, or the root.

## 3. Actual unconditional exclusions of both classes beyond the window

For branch 13, the following moduli and residues for P suffice, independently of any primality conditions:
(128,1),(9,2),(5,3),(361,21),(139,8),(619,12).
Polynomial substitution yields D13=128*9*5*361*139*619=178910213760 dividing N-1080. The factors are pairwise coprime prime powers; tau(D13)=576. The least nonnegative P for which D13²<N-1080 is 4087, as checked by exact binary search and the monotonicity of N. Divisor pairing therefore gives tau(N-1080)>=1152>1082 for all such P>=4087. The earlier score excess over N+2 is at least 70.

For branch 15 the corresponding pairs are
(8,1),(729,20),(5,3),(241,76),(367,48),(487,180),(1459,2).
D15=8*729*5*241*367*487*1459=1832545977239160 divides N-1440, with tau(D15)=896. The exact threshold for D15²<N-1440 is P=413550. Thus tau(N-1440)>=1792>1442, a score excess of at least 350.

Both are uniform unconditional exclusions of explicitly defined congruence classes, and both whole constructed CRT progressions are contained in those classes. Indeed, for D|m and D²<m, the divisors of D and their multiples by m/D are disjoint sets of divisors of m. Hence tau(m)>=2tau(D). Neither argument depends on H or on the parameters actually being prime. Both shifts are PREDECESSORS of the candidate attaining index, not successors. A hypothetical r in either class cannot be a global strict attaining record. The remaining square branch outside these two congruence classes is not excluded; the nonsquare residual case and general attaining indices also remain open.

## 4. Verification and limitations

Python 3.13.5 trial-division prime enumeration and repeated-division valuations and Node v22.16.0 sieve enumeration and successive-power tests reproduce identical output bytes. They are two independent computational replays, not two independent subagents. The new Lean source is a DRAFT covering factor identities, monotonicity, the previously checked paired-divisor argument, numeric core counts, finite modular tests and failure bridges assuming the displayed divisibility. The congruence-to-divisibility and CRT/H arguments are ordinary proofs; the draft has no kernel verdict. lake env lean SquareResidualWindow.lean returned 127 (lake unavailable); direct Git checkout failed DNS. Current upstream pins not refreshed. Public site brief still reports open; authenticated claim and planner execution not available. Existing registered W49 generation 4 preserved; no principal STATE/registry/site lease change. No root submission. Next: seek a genuine global exclusion of the square subcase or new nonlocal constraints on the surviving nonsquare chains, and obtain pinned kernel verification of the accumulated drafts.
