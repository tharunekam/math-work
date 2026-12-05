# A401119 research checkpoint

The exact registered theorem asks for the number of Frobenius orbits in every even field degree n≥12. W23 established the matching lower bounds. The remaining task is to exclude all additional exponents. W104 resumed its degree-20 census, proved that case in Lean, and extended the exclusions below.

| Degree | Orbit count | Verification |
|---|---:|---|
| 20 | 3 | Four Lean modules passed at the pinned toolchain, including the theorem about the canonical sequence. The axiom guard checked 214 declarations. |
| 22 | 21 | All 21,142 normalized lifts were checked. Full-field witnesses cover the last 246 nonstandard orbits in 123 reciprocal pairs. [Degree-22 verification](runs/degree22/README.md) |
| 26 | 25 | Independent rebuild of W23. A total of 177 six-input certificates cover the final 354 nonstandard orbits. [Evidence](runs/degree26/README.md) |
| 28 | 3 | Independent rebuild of W23, including all 16 residual exclusions. [Evidence](runs/degree28/README.md) |
| 30 | 17 | The degree-60 project rebuilt the complete degree-30 base and verified its last 110 negative orbits. [Evidence](runs/degree60/README.md) |
| 32 | 1 | Independent rebuild of W23. The relative-trace-one and base witnesses exclude 32,767 of the 32,768 projected candidates. [Evidence](runs/degree32/README.md) |
| 34 | 33 | Exhaustive arithmetic classification of 336,849,900 unit-exponent orbits. Independent programs replayed the exclusions. |
| 36 | 3 | Exhaustive classification of 725,594,112 unit orbits. The final 18 nonstandard orbits were eliminated by nine explicit reciprocal-pair certificates. [Degree-36 result and replay](runs/degree36/README.md) |
| 38 | 37 | Exhaustive arithmetic classification of 4,822,382,628 unit-exponent orbits, with 372 reciprocal pairs in the final witness set. |
| 40 | 1 | Exhaustive arithmetic classification of 11,842,560,000 unit-exponent orbits. Only the inverse orbit survived. |
| 42 | 25 | Exhaustive classification of 57,802,864,896 orbits, with ten full-field certificates for the final 20 nonstandard classes. [Evidence](runs/degree42/README.md) |
| 44 | 3 | All seven hosted shards passed. Fourteen independently verified certificates cover the final 28 nonstandard classes among 200,778,006,528 orbits. [Evidence](runs/degree44/README.md) |
| 48 | 1 | The degree-16 and degree-24 restrictions leave 64,512 normalized candidates. Witnesses exclude 64,509 on the first two slices and both remaining noninverse powers in the full field. [Certificates and replay](runs/degree48/DEGREE48.md) |
| 60 | 3 | 396,000 projected classes, 395,997 nonstandard. The 27-file evidence packet includes the original witnesses and independent replay. [Evidence](runs/degree60/README.md) |

[Degree-20 proof and receipt](runs/degree20/README.md) · [Finite-field counts, verification status and certificate digests](runs/quadratic-census/FINITE-REPLAY.json)

The integrated read-only check compiled all four census modules and 16 auxiliary modules, and inspected the dependencies of 214 census declarations and 45 auxiliary declarations. [Integrated verification](https://github.com/tharunekam/math-work/actions/runs/47490451738) · [Exact source hashes, compiler commands and axiom reports](runs/AUXILIARY-VERIFICATION.json)

## Infinite families

For Q=2^m, m≥4, the powers x^(1+2^k(Q+1)) on GF(Q²), with 0≤k<m, are differentially 4-uniform permutations precisely in two cases. The endpoint k=0 is Gold when m is odd. The case k=m/2 is Bracken–Leander when m≡2 modulo four. Every exponent with exactly three binary ones, two of which are m positions apart, rotates into this description. Thus the latter is the only surviving family with three distinct bits in this class. The family classification has a written mathematical proof. Selected ingredients have separate Lean proofs.

The proof studies derivative fibres on relative-trace slices of GF(Q²). For coprime indices, two different slices sharing a nonzero projected output have intersecting affine images. Assuming all full fibres have size at most four forces a cancellation among three projectively related parameters. In odd half-degree, an explicit power sum evaluates to one and contradicts the cancellation. In even half-degree the two missing parameters give an incompatible value. For noncoprime indices, a projective family of roots gives too many inputs over one output slice. An independent whole-field census evaluated every (m,k) through m=12.

[Family proof](runs/quadratic-census/ANTIPODAL-CUBICS.md) · [Finite comparison](runs/quadratic-census/ANTIPODAL-CENSUS.md) · [Four-submask Lean proof](runs/derivative-moments/FourSubmasks.lean) · [Projective-root injection](runs/quadratic-census/two-q-plus-three/ProjectiveRoots.lean)

A separate congruence argument determines all three-bit solutions at degree 4s for each of the twelve divisors s of 315, including degrees 60, 84, 140, 180, 252, 420 and 1260. Lean verified the congruence argument. The field-level conclusion uses W23's finite results and W104's degree-20 proof. A direct check enumerated 942,668 three-bit supports containing bit zero across these degrees.

[Local classification inputs, argument and replay](runs/quadratic-census/cubic-lcm/README.md)

## High-weight inverse restrictions

Write Q=2^m. For each slope in {2,4,5,7,11,13}, a derivative fibre contains at least six inputs for every m≥6 for which the exponent is a permutation. Slope four is excluded in every half-degree m≥4. Its two exceptional small half-degrees, m=2,3, both have uniformity exactly four. The proof uses a degree-41 resultant over the binary field, two smooth degree-43 extension witnesses and 35 independently replayed six-input certificates. [Slope-four proof](runs/high-weight/slope-four/README.md)

In odd half-degree, slope two, represented by the rotated exponent Q−3, first satisfies this at m=7. Direct evaluation gives four at m=5. The other four slopes are excluded for odd m≥5. For even m, slope two is excluded for all m≥2, slopes five and eleven for m≥4, and slopes seven and thirteen for m≥2. The odd-degree arguments use triple-input curves, finite constant-field descent and point counts, with independent replay of 19, 42 and 46 six-input certificates. The even-degree calculation uses 32 six-input certificates and an exact formula for the number of inputs whose derivative is in the base field. Eleven Lean lemmas about the derivatives of slopes two, five and seven passed the pinned checker. [Lean verification](https://github.com/tharunekam/math-work/actions/runs/47495270680)

[Slopes two and seven](runs/high-weight/slopes-two-seven/README.md) · [Slope five](runs/high-weight/slope-five/SLOPE-FIVE-ALL-ODD.md) · [Slopes eleven and thirteen](runs/high-weight/fixed-slopes/FIXED-SLOPES-11-13.md) · [Fixed-slope theorem](runs/high-weight/fixed-slopes/GENERAL-SMOOTH-DESCENT.md) · [Even half-degrees](runs/high-weight/even-slopes/EVEN-FIXED-SLOPES.md) · [Exact mass of real derivative outputs](runs/high-weight/even-slopes/REAL-OUTPUT-MASS.md)

## Remaining mathematical obstacle

For n=2p with p≥5 an odd prime and Q=2^p, restricting an exponent to the inverse on GF(Q) already permits φ(Q+1)/2 Frobenius orbits. Every representative in these orbits, including after taking compositional inverses, has binary weight at least p−1. The exponent d=2−3Q modulo Q²−1 supplies a concrete obstruction to the existing method. Every derivative output in the base field has at most four full-field inputs. Any six-input exclusion for that exponent must therefore use an output outside GF(Q). The first such witnesses were found at half-degrees 17 and 19. A new curve argument now rules this exponent out at every odd half-degree m≥5. An explicit smooth point over GF(2³¹) identifies a geometrically integral component of the curve of triple collisions. Hasse–Weil covers m≥69, and 19 direct certificates cover the smaller degrees by subfield inheritance. Five new Lean lemmas verify the derivative identities used in this argument.

[All odd half-degrees for slope five](runs/high-weight/slope-five/SLOPE-FIVE-ALL-ODD.md) · [Independent replay](runs/high-weight/slope-five/replay.txt) · [Lean derivative identities](runs/high-weight/PrimeHalfDerivative.lean) · [Lean receipt](runs/high-weight/PrimeHalfDerivative-receipt.json)

A uniform exclusion across the arbitrary torus residues and the remaining base exponents is still missing.

[Prime-half-degree obstruction](runs/quadratic-census/PRIME-HALF-DEGREE-OBSTACLE.md) · [Exact finite-field derivative moment criterion](runs/derivative-moments/DerivativeMoments.lean)

The universal statement `OMA.S_oeis_a401119.main` is open. The exact four-step reduction passed the official checker and entered the fleet publisher. The same checker subsequently accepted standalone proofs of H1, H2, and H3 against this exact parent. H4 remains open. [Reduction verdict](https://github.com/tharunekam/math-work/actions/runs/47493488366) · [Three accepted child replays](https://github.com/tharunekam/math-work/actions/runs/47494363324) · [Publisher intake](https://github.com/tharunekam/math-work/commit/c671df5425dcbf3f5b0de33ef6452bd7f40942ea)

The clean submission branch now carries exactly the verified reduction as a single addition on upstream commit `bee32f8a42`. The live source matches the accepted SHA-256. [Clean fork commit](https://github.com/tharunekam/open-math-agents/commit/6f83431622f06c0ca8947b9a1d42d8bc66ff294e)

## Exact real-output profile for arbitrary unit residues

For the quadratic extension, each unordered collision of two distinct trace-one norm parameters gives exactly two disjoint groups of four inputs, with explicit real derivative outputs. This yields an exact histogram, and the necessary inequality `3C+U ≤ Q−1−|B|` for all real fibers to have size at most four, where C counts unordered parameter collisions, U counts singleton bins outside the base derivative image B. In the inverse-base case this improves the general mass-only exclusion threshold from Q/4 to approximately Q/6. The replay tests every unit torus residue in half-degrees 2–10 and compares 100 complete direct real histograms against the reconstruction. At half-degree 8 it excludes 254 of 256 residues; at half-degree 10 it excludes 790 of 800. This is a written mathematical result with arithmetic replay, not a Lean proof of H4 or an upstream submission. [Proof, full data and replay](runs/high-weight/real-fiber-profile/README.md).

W23 previously proved slope four for m≥6, slope two for m≥6, slope seven in even half-degrees and a large-half-degree bound for every fixed dyadic slope. The W104 slope-four argument additionally covers m=4,5. Its 35 certificates, independent descent and four verified Lean identities are archived with the source comparisons. [Slope four](runs/high-weight/slope-four/README.md) · [Slopes two and seven](runs/high-weight/slopes-two-seven/README.md).

## Simultaneous subfield restrictions

The exact counts now yield a common inverse restriction on seven subfields in every dimension divisible by 10,080. In degree 96 every possible noninverse four-uniform unit exponent has binary weight from 47 through 78. The connected-subfield argument and a binary carry proof give the excluded weights. [Proof and numeric verification](runs/torus-subfields/CONNECTED-SUBFIELDS.md)

The three accepted R1 children now have a research-side publication packet with the exact official verdicts, parent digest and draft batch. [Held packet](runs/official-reduction-steps/publication/HELD.json)

## Signed parent, formal reductions and new exclusions

The [signed R1 receipt](https://lefttosolve.com/r/36649) records the root reduction under tharunekam. Four files have passed official checks against that parent: H1, H2, H3 and the nested reduction R1.H4.R1. The [post-landing operator](runs/official-reduction-held/after-landing/AFTER-LANDING.md) binds each to its exact source and requires a fresh upstream check. The nested reduction's own H1 has a separate parent dependency.

The [hosted degree-60 rebuild](runs/degree60-hosted/VERIFIED.json) reproduced every certificate blob and all three survivors. The [Gold character bounds](runs/gold-character/GOLD-CHARACTER.md) exclude bounded-order twists for fixed indices in sufficiently large degree. For cubic twists the [517 verified certificates](runs/gold-character/wide/README.md) cover every eligible index through degree 126 and, with the written proof, all even degrees at each of fourteen short indices. A cubic Gold permutation has [eventual differential uniformity ten](runs/gold-character/EXACT-TEN.md) and an explicit [limiting spectrum](runs/gold-character/SPECTRUM-LAW.md). The elementary field identities are kernel-checked. The asymptotic proofs use character sums and point counts. The [packed witness project](runs/gold-character/formal/PackedWitness.lean) is being checked against the canonical definition.

[Triple-prime subfield synchronization](runs/torus-subfields/TRIPLE-PRIME-COUNT.md) counts all local classical patterns and those without a global classical image. The [least-counterexample descent](runs/torus-subfields/SHARP-CYCLOTOMIC-DESCENT.md) bounds the dimension in terms of its totient. [Negative rational exponents](runs/negative-powers/NEGATIVE-RATIONAL-EXPONENTS.md) and the [all-even primitive-pair construction](runs/prime-inverse/RATIONAL-BASES-ALL-EVEN.md) provide other quantitative exclusion families. None of these results supplies the remaining universal H4 implication.

## Bounded exponents and current proof checks

The [ten-position theorem](runs/fixed-cores-finite/TEN-BIT.md) classifies every positive odd core through 1023 for every even n≥12. Its 5,629 directly replayed six-input rejections close the residual ranges below the individual curve bounds. The [negative result](runs/fixed-cores-finite/NEGATIVE.md) covers odd absolute cores through 255. The [signed ratio classification](runs/rational-cores/SIGNED-RATIOS.md) covers both signs of all 44 proper coprime orientations with odd parts at most 31. The only named result in that strict ratio box is 5/17 in dimension 14, plus the equivalent orientations. See the linked proofs for the geometric inputs and exact exemptions.

The [five-file release manifest](runs/official-reduction-held/after-landing/DEPENDENTS.json) distinguishes the four paths waiting on the signed R1 from the officially accepted child that also requires nested H4.R1. The [degree-22 proof](runs/degree22-census/Degree22Exact.lean) targets a finite value of the canonical function and awaits its full kernel receipt. The [degree-46 lift](runs/degree46/PHASE2.md) starts from 47 independently checked GF(2²³) representatives. Its complete ambient count remains open.

## Single runs and repunits

For every even n≥6, the inverse is the unique four-uniform permutation in the full cyclic single-run family, including compositional inverse and rotation. The ordinary proof uses a determinant on the half-field. Independent verification produced actual six-input fibres for all 272 interior test cases through n=36. The corresponding run and inverse-run sieve removes exactly 2n(φ(n)−2) unit residues at n and transports to all extension fields. [All-dimension theorem](runs/mersenne-all/ALL-CYCLIC-RUNS.md) · [Exact sieve size](runs/mersenne-all/RUN-COUNTS.md)

For a binary repunit with step s≥1 and length k≥2, an odd divisor m≥5 of k+1 coprime to s forces at least six derivative inputs whenever 2^(n/2)≥2(d−3)²(d−5)+9 and 3∤d. This includes a density-one set of eligible lengths for each fixed step, and has joint relative density one among eligible parameter pairs. The fixed-point sum lemma in the singleton argument passed pinned Lean. [Proof and field replay](runs/singleton-fibres/REPUNIT-DENSITY.md) · [Singleton specialization](runs/singleton-fibres/SINGLETON-FIBRES.md)
