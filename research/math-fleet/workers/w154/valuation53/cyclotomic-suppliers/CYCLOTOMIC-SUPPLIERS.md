# The binary exponent has at most five distinct odd prime factors when v₅₃(n) = 262144

Let n be unitary perfect, let 53 be its unique repeated odd prime, and write a = v₂(n) = 2m with m odd. Put e = v₅₃(n). **If e = 262144, then m has at most five distinct prime factors.** The joint argument in [JOINT-CYCLOTOMIC-BOUND.md](JOINT-CYCLOTOMIC-BOUND.md) sharpens this to three distinct prime factors, with additional bounds on their multiplicities.

More generally, whenever 4096 ∣ e, a ≥ 64 and k = ω(m) ≥ 1, the following inequality holds:

    e ≥ 10906 · max(0, 2^(k−1) − 6).

If 3 does not divide m, the coefficient can be raised to 12696. These bounds apply without any upper bound on the largest prime of n or on a. At k ≥ 6 the first bound gives e ≥ 283556. If a < 64, m < 32 already has fewer than six distinct prime factors. Together these observations prove the headline.

## Partitioning the binary prime divisors

The earlier binary obstruction proves 53 ∤ 2ᵃ+1. Every prime divisor of U = 2ᵃ+1 = 4ᵐ+1 is thus an ordinary simple odd prime dividing n. In particular U is squarefree. Since m is odd, the cyclotomic factorization is

    U = product of C_d over d | m,       C_d = Φ_(2d)(4).

The positive integers C_d are pairwise coprime because their product is squarefree. Partition the ordinary primes dividing U by their C_d. Extend each part to include all its descendants: if p is in the part and an ordinary prime q divides p+1, put q in the same part. A simple prime q has exactly one supplier among all the unitary components, and any child q is smaller than its parent. The parts S_d are therefore disjoint. The other seed (53ᵉ+1)/2 supplies the remaining forest. These are the same cancellation and uniqueness arguments used for the earlier two-seed partition. [Two-seed argument and related work](../../forest/TWO-SEED-FOREST.md)

Let W(S) = ∏_(p∈S) (p+1)/p. Define K_d and T_d as the sums of v₂(p+1) and v₅₃(p+1), respectively, over S_d. All ordinary child factors cancel inside S_d, leaving

    W(S_d) = 2^K_d · 53^T_d / C_d,       Σ_d T_d ≤ e.

The uncancelled ordinary factors in the denominator are exactly the roots of S_d, with product C_d. For d=1 the root is 5 and its only ordinary child is 3, so W(S₁)=8/5. The product W over all ordinary primes is strictly less than 2 by the unitary-perfect identity.

## Four small-prime sets and at most six exceptions

The canonical frontier proofs at the repeated-53 node give a ≤ 63 outside four explicit prime sets when 4096 ∣ e. Their side conditions hold. Since a ≡ 2 (mod 4), 5 divides U. If 5 ∣ m, then 25 divides U because 25 divides 4⁵+1 and m/5 is odd. If 7 ∣ m, then 29 divides U because 29 divides 4⁷+1 and m/7 is odd. The components of 5 and 29 then both supply 3. Each case contradicts the uniqueness of 53 as the repeated odd prime. In particular a ≢ 10 (mod 20) and a ≢ 14 (mod 28). The four prime sets and their cutoff at 63 are prior canonical results. [First frontier proof](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R2.H1.lean) · [Four-set reduction](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R2.H2.R1.lean) · [Four-set proof](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R2.H2.R1.H1.lean)

For a ≥ 64 one of the four sets in the table below occurs. It includes the common primes 3,5,7,13,127,211,421 and the indicated four others. Join two members p,q when q ∣ p+1. Every connected component lies entirely in one supplier part. The component {3,5} belongs to S₁. In each row at most six other components remain, as verified by direct divisibility of these eleven small integers. Thus, apart from at most six indices d>1, S_d avoids the whole specified set C. Every avoiding part satisfies 1 ≤ W(S_d) < 2/W(C).

## An exact window for squarefree divisors

For squarefree d ∣ m, Möbius inversion gives

    C_d / 4^φ(d) = ∏_(h|d) (1+4^(−h))^μ(d/h).

The h=1 term gives 5/4 or 4/5 according to the parity of ω(d). If 3 ∣ d, also separate h=3: its opposite Möbius sign changes these centers to 16/13 or 13/16. All remaining h are odd and at least 11, since 5 and 7 do not divide m. Their product and its reciprocal are bounded by Q = 3932160/3932159. Indeed ∑_(h≥11 odd) 4^(−h) = 1/3932160. For any finite subfamily, ∏(1+x) ≤ 1/∏(1−x) ≤ 1/(1−∑x). This also bounds the product with arbitrary choices of exponents ±1 and its reciprocal.

Writing c for the center, every squarefree d whose part avoids C must therefore have a dyadic multiple of 53^T_d in the closed interval

    [ c/Q,  (2/W(C)) · c · Q ].

This follows by multiplying C_d/4^φ(d) by W(S_d). The exponent of 2 in this product can have either sign. Each window is contained in (1,2) or (1/2,1), so for each t only one shift of 53ᵗ needs checking.

| Extra primes in C | Other connected components at most | 3∤d, even ω | 3∤d, odd ω | 3∣d, even ω | 3∣d, odd ω |
|---|---:|---:|---:|---:|---:|
| 3301, 8191, 16381, 26407 | 3 | 76 | **12696** | 1866 | **10906** |
| 3391, 6781, 13567, 53887 | 5 | 76 | **12696** | 1866 | **29713** |
| 3391, 8191, 13567, 16381 | 6 | 37690 | **31503** | 1866 | **67327** |
| 3391, 8191, 13567, 27127 | 6 | 76 | **12696** | 1866 | **10906** |

Each entry is the first t ≥ 0 that passes the stated necessary interval condition. Exactly 2^(k−1) squarefree divisors of m have odd support, by toggling any one of its k distinct primes. None is 1. At most six of their supplier parts intersect C, and every remaining one contributes at least 10906 to e. If 3∤m all remaining parts contribute at least 12696. This proves the inequality.

The exact-integer verifier calculates every cyclotomic window and every connected-component count, then tests all smaller exponents by integer cross-multiplication. The independent JavaScript replay encloses successive normalized powers of 53 between outward-rounded 120-bit endpoints. None of its comparisons straddles a decision boundary. Both implementations return the same sixteen first exponents. Run `python3 verify_cyclotomic_suppliers.py` and `node replay_cyclotomic_windows.mjs`. The arithmetic and proof above are independent of a Lean certificate for this particular conclusion.
