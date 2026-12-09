# Uniform nonsmoothness at the first triple split, with no astronomical parameter threshold

Isolated W13 delegated support for Erdos647.erdos_647; W49 generation 4 remains the registered principal owner. The root is open. This continues the preceding square-residual j165 chain and all-shift factor taxonomy. It excludes an entire exceptional class left out of the previous large-parameter arguments, not a chosen CRT progression.

## Exact necessary theorem (ordinary proof, with finite exact replay)

Assume P>113 is prime, Y=504P^2+1, p=Y/13 and R=252P^2+1 are prime integers (in particular 13|Y), N=452Y^2+52, 360360|N, and N mod17 is 13 or 15. These are the earlier necessary square-residual conditions. Assume the three actual shift inequalities at j=1,3,9205 (all follow if N is Good). Put
A=12P-1, B=12P+1, C=1008P^2+11.
Then N-9205=791ABC. All three factors are odd and coprime to 3. A,B are coprime (difference 2); gcd(A,C) and gcd(B,C) divide 18 by reducing C=7(12P)^2+11 modulo A or B. Thus A,B,C are pairwise coprime. Define S={5,7,113}. The claim is that **each of A,B,C contains a prime outside S**, for EVERY P>113 satisfying the hypotheses, without a large-parameter cutoff.

C has no factor 5 (the five residues checked) or 7 (C≡4 mod7); C≡3 mod8 and 113≡1 mod8. Hence C cannot be S-smooth. Because 5|N and 5|9205, exactly one of the coprime A,B is divisible by 5. If A or B is S-smooth, write it as M=5^a 7^b 113^c. As P is odd, A≡11 and B≡13 mod24. The eight parity products of 5,7,113 modulo24 give exactly:
A smooth: a odd, b odd, c even;
B smooth: a odd, b even, c odd.
Both require a>=1; hence at most one of A,B is S-smooth. In particular if one is smooth, the other linear factor and C each have a nontrivial S-free residual, and these residuals are coprime to each other and to the full S-part D of 791ABC. Because 791=7*113, the known smooth part contains 5^a 7^(b+1) 113^(c+1). By multiplicativity of tau, the budget 9207 implies
4(a+1)(b+2)(c+2)<=9207, i.e. (a+1)(b+2)(c+2)<=2301.
This finite bound is exact as a necessary condition; it follows regardless of whether any of the other S-exponents are large. In particular 1<=a<=574, 0<=b<=floor(2301/(2(a+1)))-2, 0<=c<=floor(2301/((a+1)(b+2)))-2.

Enumerate these triples independently for each of the signs A or B. Recover the only possible P from P=(M+1)/12 for A, P=(M-1)/12 for B. Exact parity ensures integer P odd. The count is 35,460 triples per sign, 4,890 after the parity check for each, 4,888/4,889 after P>113, and 137/107 after wheel and mod17. For these 244 rows the replay supplies a proper divisor >=2 of P, p or R in 238 cases (the divisor need not itself be prime, though our search uses certified small primes). For the remaining SIX rows the replay gives an actual shift violation:
side,a,b,c ; shift, known divisor, tau(known divisor)
A,123,7,0 ; 3,69,4
A,341,1,0 ; 1,6133,2
B,9,2,39 ; 1,47,2
B,9,6,11 ; 1,499,2
B,19,8,3 ; 1,541,2
B,25,22,1 ; 1,47,2.
Each certificate checks d|(N-j), d^2<N-j, 2tau(d)>j+2. The disjoint two-copy divisor argument then proves actual violations, not probable-prime failures. The chain-divisor rows do not assert these six remaining parameters are prime; they are rejected without needing that assertion. As attainment would be r=N-52, the j=1 or 3 failures are actual successors strictly after r. All cases are now excluded under the stated hypotheses. No lower-range endpoint scan was repeated.

## Consequences for arbitrary parameters in this square-residual branch

Let D=5^a 7^b 113^c be the FULL S-part of N-9205, now with a,b,c>=1 (the exponent convention here includes fixed 791). Let U,V,Z be the S-free parts of A,B,C respectively. They are pairwise coprime, each >1 and coprime to D. Thus exactly
tau(N-9205)=T tau(U)tau(V)tau(Z), T=(a+1)(b+1)(c+1).
Necessarily 8T<=9207, or T<=1150, for every P>113 satisfying the hypotheses. This is the eightfold bound without the prior astronomically large cutoff or an assumed nontrivial residual. The direct one-pair bound would only impose T<=4603 when applicable.

Further, Z cannot be a square (Z≡3 mod8) or cube (Z≡4 mod7), since C's S-part is a power of 113, which is 1 modulo 8 and 7. If U or V is a square, since it is coprime to 6 its residue mod24 is 1; the corresponding linear core must have the same parity pattern as the smooth factor above, so must contain 5. At most one of U,V can be square. Therefore:
* For 461<=T<=1150 the product of the three residual divisor counts is <=19. Each count is >=2; the only unordered possibilities are (2,2,2),(2,2,3),(2,2,4),(2,3,3). The last is impossible, as two counts 3 would be squares of primes; Z cannot have count 3, and U,V cannot both be squares. Thus at most one nonprime residual. A count 3 is allowed only in the linear group containing 5. A count 4 in the quadratic group Z must be a squarefree semiprime, never a prime cube.
* For 576<=T<=767, the product <=15 permits only all prime residuals or a single prime square on the 5-containing linear group.
* For 768<=T<=1150 the product <=11 forces all three residuals to be prime.

There are exactly 13,614 triples with a,b,c>=1,T<=1150. Counts in T<=460,461..575,576..767,768..1150 are 3645,1378,2626,5965, respectively. Hence 5,965 core profiles force simultaneous primality of the three residual factors. These are structural counts, not counts of actual Good endpoints.

## Exact local limit, conditional on Schinzel H

Every one of the 13,614 core exponent profiles is locally admissible for three prime residuals at j9205, jointly with the exact attainments/necessary counts at j52,165,504 and prime cofactors at j1,3. This is a symbolic construction for all exponents, not an assertion of actual simultaneous primality or coverage of all other shifts.

Choose the side of 5 in A or B; if b>1 choose which linear factor has extra 7^(b-1); if c>1 choose which of A,B,C has extra 113^(c-1); choose branch N mod17=13 or 15. These give 256,392 choices. At 5 use the base roots P=3 (A) or 2 (B); if a=1 use residues P=8 or 7 mod25, respectively, so both that linear factor and A165=336P^2+1 have exact 5-valuation one. If a>=2 lift the linear root to exact valuation a (mod5^(a+1)); the root mod25 is 23 or 2, respectively, at which A165 has exact valuation one. B165=1008P^2+1 is a unit at 5. Both P,Y,R are units. At 7, use P=1 for no additional valuation, P=3 for A or P=4 for B and lift to exact b-1. At 113 choose P=1 for none, P=66 for A, P=47 for B, or P=8 for C, then lift to exact c-1. All selected roots are simple (linear derivative 12 or quadratic derivative 2016P); ordinary simple-root lifting gives unique lifts modulo every power and a non-root lift for exact valuation. The finite replay verifies the other polynomials are units at those base primes, including A165,B165. At 2,3,11,13 use P≡1 mod64,1 mod9,14 mod121,3 mod169; at 17 choose P=1 or4. These impose exact 11-valuation one in A165, no 113 in either j165 factor, and exact 13-valuation one in Y. All the wheel conditions follow; the 5 and 7 conditions follow from the chosen residues and the explicit formula for N. At 19 use P=1 mod19; direct evaluation shows all ten polynomials below are units (including the two new shifts); the 19 check is also a finite Lean draft obligation.

The modulus is the product of these pairwise coprime prime-power moduli, each exponent larger than the fixed valuation in any normalized form. Substitute the CRT progression into the ten polynomials P, Y/13, R, A165/55, B165, A/coreA, B/coreB, C/coreC, N-1, (N-3)/3. They are integer polynomials; their selected prime-power content is exactly the displayed denominators, removed, so each has unit constant and all nonconstant coefficients divisible by the selected primes. For j1 and j3 this uses the wheel N≡0 mod9, N≡0 at the other wheel primes, N mod17=13 or15, N mod113=52 and the additional residue at19. N-1 and N-3 are rationally irreducible by the preceding all-shift factor classification (j<52); the remaining linear and positive quadratics are irreducible over Q. Their total degree is 21. At every unselected prime l>=23 the leading coefficients are units (only 2,3,7,13 and selected primes occur), so at most 21 roots are forbidden. Thus no fixed prime divisor of the product exists; H would give simultaneous prime values arbitrarily far along this progression. At large P the normalized primes avoid fixed cores. The exact divisor counts then are 2,4,54,64,504,8T at shifts 1,3,52,165,504,9205 respectively. The earlier-score counts at all listed j>52 are strictly below j+2. This proves the precise local limitation for these SIX shifts, even at the high-core primality band; it proves neither a global witness nor an actual strict record unconditionally. No conjecture is needed for the necessary theorem or exclusion above.

## Engineering and residual gap

Python 3.13.5 trial-division prime list and independently implemented BigInt V8 sieve replay give byte-identical 5,028-byte outputs (matching exact Git blob SHA and SHA-256 of Python output); 244 rows contain exact divisors, not primality assertions. The Lean draft includes the factor identity, finite congruences, multiplicative bound and budget classifiers, and a generated 244-row kernel-decidable finite certificate checker. The ordinary proof connects the finite computation to the full hypotheses; formal integration and pinned compilation remain pending. Local lake is unavailable, exit 127, and direct Git checkout DNS fails. Prior canonical guard was successful but does not verify this draft. No subagent tool or authenticated claim planner available; independently written arithmetic replays instead. Principal owner and registries unchanged, support only. Remaining: compile draft and accumulated support, formalize the smooth-part reduction and finite coverage bridge, then control arbitrary exceptional parameters and all other shifts. No root checker acceptance or root submission.
