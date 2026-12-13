# No-common-host weight 21 is impossible by divisible pure-chart deficits

Conditional theorem for W102's regular ternary translation model, using SPECIAL-HOSTS.md and PROJECTION-MOMENT.md. Original geometry, ownership and attribution remain W102's and the earlier contributors'. This is not an unrestricted MO 460505 result.

**Theorem.** A two-dimensional vector section R of weight 21 necessarily has a common host containing its two short directions. In particular every section with no such host has weight at most 20.

Suppose otherwise. By special-host saturation the two labels have weights 10 and 11, their exclusive host counts are 31 and 34, there are exactly 87 mixed quotient charts, and all exterior weight lies at their 87 distinct weight-one shorts. There are U >= 2 neither-labelled charts. Let n_s,n_t denote the pure chart counts. Thus n_s+n_t=34-U<=32.

In PG(4,3), the image of each exclusive host is a projective line; in any hyperplane J each line meets J in either one or four points. Count with multiplicities, even if two host images coincide. For label i, the total line incidences in J are therefore congruent to h_i modulo 3, where h_s=31,h_t=34. Each mixed chart contributes exactly one incidence of each label. By PROJECTION-MOMENT.md the number q_J of mixed charts in J is a multiple of three (equivalently count the original host incidences in the inverse-image six-space: 364+3(21+q_J)=436+9h). Thus the sum of the pure-chart multiplicities for either label inside J is 1 modulo 3. The total pure multiplicity for each label is respectively ell_s=37, ell_t=49, both 1 modulo 3.

For a pure chart C of label i, write its line multiplicity m(C) in {1,2,3} and deficit g(C)=3-m(C). Extend g by zero outside that label's pure charts. Its total mass is D_i=3n_i-ell_i, a nonnegative integer congruent to 2 modulo 3. For every hyperplane J the outside mass sum_{C notin J} g(C) is divisible by three, since the total pure multiplicity and its restriction to J are congruent. The following elementary counting obstruction rules out D_i=2 and 5.

**Divisible mass lemma.** Let nonnegative integer weights on PG(4,3) have total D and mass outside every hyperplane divisible by 3. If D is 2 modulo 3 then D>=8. There are 121 hyperplanes, and each point is outside exactly 81 of them: identify a hyperplane with a nonzero functional modulo scalar, so 121 total and (3^4-1)/2=40 through a fixed point. Summing outside masses gives exactly 81D. For D=2 every outside mass must be zero, contradicting 81D=162. For D=5 every outside mass is at most 3, contradicting 81D=405>363=121*3. These are the only nonnegative integers less than 8 congruent to 2 modulo 3.

Consequently 3n_s>=37+8=45 and 3n_t>=49+8=57; hence n_s>=15 and n_t>=19. But n_s+n_t<=32, a contradiction. This eliminates all 90 earlier necessary arithmetic profiles for the no-common-host weight-21 case.

The common-host case is not eliminated by this argument: the exterior weight distribution and mixed-chart divisibility used above require no-common-host saturation. The unconditional two-space weight bound remains 21, and the fifth generalized Hamming weight bound remains 87. No registered root proof, no change to constructive reservations. Independent owner review of the complete geometric chain is required.

Verification: the exact regression enumerates PG(4,3) points and dual hyperplanes, checks all 14,641 point-hyperplane incidences and all 146,410 line-hyperplane incidences for the 1,210 distinct lines, and excludes every previously feasible pure-chart profile. See verifier for actual counts. Lean arithmetic lemmas only formalize the final integer contradiction.
