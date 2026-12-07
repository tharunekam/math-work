# Variance-conditioned physical moment bounds and the order-47 energy-36 domain

For a permutation f of the 46 positive lag labels put d_i=f(i)−i. On this shell the sum of d_i² equals 36. The original calibrated variance V in millionths satisfies Σw₂(i)d_i²≤36V≤Σw₃(i)d_i². All three quantities use the same unscaled shell normalization.

Suppose V belongs to [l,h], and fix an additive integer objective A=ΣA(i,f(i)). For a signed dyadic multiplier T/Q choose w=w₂ and u=h if T≥0, and w=w₃ and u=l otherwise. For any fixed integer m,
   
    Q A ≤ Q Σ [A(i,f(i))−A(i,i)−floor(T(w(i)−m)d_i²/Q)] + Q Σ A(i,i) + T · 36 (u−m).
   
The bracketed sum may be maximized by the original exact-energy transfer, including any certified prefix condition. Add the diagonal gauge and round the last scalar upward. The minimum with the original unconditional maximum is still an upper bound on the restricted domain. Proposal slopes use floating point solely to select signed integers T. Every maximization uses exactly representable integers and the corrections use BigInt. The code verifies a sufficient magnitude bound before invoking a proposed objective. Every new physical estimate remains conditioned on the chosen variance slab. Neighboring slabs require separate estimates.

The small direct controls enumerate actual permutations at orders 4–8 and check all 552 objective bounds on 69 nonempty variance subdomains. These validate the wrapper independently of high-order inputs. The lag-range table and polymer recurrence both give 2,216,286,629,440 words on the full order-47 shell. The latter sums unique ordered products of indecomposable permutation blocks. Each proper cut of an indecomposable block has at least two directed crossings. Hence Σ(j−f(j))²≥Σ|j−f(j)|≥2(k−1), bounding the length k of each required block by 19. Sorted unused labels minimize the squared displacement of a suffix. Those two facts justify all bounds in the independent enumeration. No high-order permanent estimate is inferred from the counts themselves.

The attached existing angular and second-prefix sources certify [1,6] at every feasible variance. Its 54,682,295 words all have V≥382808, while the first-label-1 angular certificate proves all its cells hitting [382808,672725]. The other order-47 prefixes require their own certificates.

Run `node run.js` for both shell counts, all brute-force controls, and the signed-sector join. Run `node run.js --full-inputs` to replay the two inherited production kernels as well.
