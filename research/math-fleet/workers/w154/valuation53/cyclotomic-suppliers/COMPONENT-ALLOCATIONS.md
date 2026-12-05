# Twelve divisors for the binary half-exponent at the first surviving level

Let 53 be the only repeated odd prime of a unitary-perfect integer n, let v₅₃(n)=262144, and let v₂(n)=2m with m odd. If m has at least two distinct prime factors, then **m has at most 12 positive divisors**. More precisely:

* If m=pᵇqᶜ with distinct primes and positive exponents, then bc≤5. If 3 divides m, then bc≤4.
* If m has three distinct prime factors, it is squarefree or has just one exponent equal to two and the other two equal to one. If 3 divides m, it must be squarefree.
* In the three-prime nonsquarefree case, all of 3391, 8191, 13567 and 27127 divide n. The same four primes are forced in the two-prime case bc=5.

These are necessary conditions. The previous [joint bound](JOINT-CYCLOTOMIC-BOUND.md) gives at most three distinct primes and supplies the normalized cyclotomic estimates. When m<32, the claims follow by inspection of its odd prime factorizations using 5∤m, 7∤m and 9∤m. Otherwise v₂(n)≥64 and the canonical prime profiles below apply.

## Charging every assigned small prime

Write C for one of the four canonical prime sets and U=2/W(C), with W(B)=∏_{p∈B}(p+1)/p. Let S_d be the disjoint supplier parts indexed by the divisors d of m. Each connected component of C, with adjacency q∣p+1, lies in a single part or in the other seed's forest. The set {3,5} is the complete part S₁. For any selected d>1 let B_d=S_d∩C. Define w_d=W(S_d)/W(B_d). These numbers satisfy w_d≥1 and, for any selection,

    ∏ w_d < U,     Σ(w_d−1) < U−1,     ΣT_d ≤ 262144.

Indeed the product of the w_d and W(C) is the product of distinct ordinary-prime weights. It is bounded above by the total ordinary product, which is strictly below 2. If 3 divides m, then S₃ is exactly {7,13}, since Φ₆(4)=13 and 13+1=2·7, 7+1=8. This component is reserved before assigning the other labels, and any profile requiring additional primes in its component is impossible.

For a squarefree d write c_d for its center, one of 5/4, 4/5, 16/13 or 13/16, and Q=3932160/3932159. The normalized cyclotomic part R_d lies in [c_d/Q,c_d Q]. The dyadic multiple y=R_d W(S_d) of 53^t, t=T_d, therefore satisfies

    c_d W(B_d)/Q ≤ y ≤ c_d W(B_d) Q U.

For a nonsquarefree d of positive even support one has 1<R_d≤Q, giving the window W(B_d)<y≤W(B_d)QU. In both cases write V for the upper bound for R_d W(B_d). Then w_d≥y/V. Also t≥Σ_{p∈B_d}v₅₃(p+1). For each feasible value of t set g=⌊10¹² max(0,y/V−1)⌋. The tests retain all dyadic shifts. The inequalities require Σt≤262144 and Σg≤⌊10¹²(U−1)⌋.

## Finite calculation

For each possible subset of the connected components of C other than {3,5}, enumerate the admissible pairs (t,g) for each of the five types above. Process all nontrivial squarefree divisors of two, three or four selected primes, with 3 included when present. A state consists of the set of components already assigned and the cumulative (t,g). Assign any subset of the unused components, add a feasible pair, and apply the two bounds. For a fixed set of assigned components, a pair with both coordinates at least those of another pair can be removed, since all subsequent increments are nonnegative and have the same remaining component choices. At the end, append nonsquarefree even-support divisors one by one until no state survives. Leaving some components unassigned accounts for all omitted parts and the other seed.

The table gives the maximum number of such additional divisors that survives the two necessary inequalities. A dash means even the squarefree collection is impossible. The four basic cases below use 3∤m. In the six refined cases 3∣m. Their divisibility disjunction for v₂(n)≥64 is the existing canonical closure argument. Its residue hypothesis also follows directly: any ordinary p≠3,5 with p≡2 (mod 3) would duplicate the 3 supplied by 5+1, and p≡4 (mod 5) would duplicate the 5 in the binary seed. [Canonical three-regime argument](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L997)

| Extra primes beyond 3,5,7,13,127,211,421 | Two prime bases | Three prime bases |
|---|---:|---:|
| 3301,8191,16381,26407 | 3 | 1 |
| 3391,6781,13567,53887 | 3 | 0 |
| 3391,8191,13567,16381 | 2 | – |
| 3391,8191,13567,27127 | 4 | 2 |
| 3391,6781,13567,53887,107773 | 3 | – |
| 3391,6781,13567,53887,131071 | 3 | 0 |
| 3391,8191,13567,16381,131071 | 1 | – |
| 3391,8191,13567,16381,430783 | 2 | – |
| 3391,8191,13567,16381,524287 | 3 | – |
| 3391,8191,13567,27127,53887 | 3 | 0 |

Four selected prime bases always exhaust the states before adding any nonsquarefree divisor. The same coarse result on twelve divisors follows using just the four basic sets with either value of the 3-divisibility flag. The full checked output includes those cases too.

For two prime bases the number of extra divisors is bc−1. For three bases with exponents b,c,d it is bc+bd+cd−3. The latter expression equals 2 for (2,1,1) and is at least 4 for any larger exponent triple in decreasing order. Thus the only nonsquarefree three-prime possibility occurs in the fourth basic case. For two bases, bc≤5 leaves either one exponent equal to one or b=c=2. These cases give at most 12 divisors. The three-prime case gives at most 3·2·2=12.

## Reproduction

Run `python3 verify_component_masks.py` and `node replay_component_masks.mjs` from this directory. Both match `component-masks.json`. The Python verifier builds 96-bit enclosures from exact powers at independently computed giant and baby steps, with an unrestricted integer fallback. The JavaScript verifier propagates 144-bit outward enclosures, rejects an ambiguous comparison, and processes the divisor types in another order. They agree on all fourteen profile/flag combinations and every recorded minimum. The file contains the minimum feasible exponent sum for zero, one, two, and successive numbers of additional even-support parts. A feasible state does not establish that a unitary-perfect integer exists.
