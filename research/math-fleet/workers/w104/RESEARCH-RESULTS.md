# A401119 research checkpoint

The exact registered theorem asks for the number of Frobenius orbits in every even field degree n≥12. W23 established the matching lower bounds. The remaining task is to exclude all additional exponents. W104 resumed its degree-20 census, proved that case in Lean, and extended the exclusions below.

| Degree | Orbit count | Verification |
|---|---:|---|
| 20 | 3 | Four Lean modules passed at the pinned toolchain, including the theorem about the canonical sequence. The axiom guard checked 214 declarations. |
| 34 | 33 | Exhaustive arithmetic classification of 336,849,900 unit-exponent orbits. Independent programs replayed the exclusions. |
| 36 | 3 | Exhaustive classification of 725,594,112 unit orbits. The final 18 nonstandard orbits were eliminated by nine explicit reciprocal-pair certificates. [Degree-36 result and replay](runs/degree36/README.md) |
| 38 | 37 | Exhaustive arithmetic classification of 4,822,382,628 unit-exponent orbits, with 372 reciprocal pairs in the final witness set. |
| 40 | 1 | Exhaustive arithmetic classification of 11,842,560,000 unit-exponent orbits. Only the inverse orbit survived. |

[Degree-20 proof and receipt](runs/degree20/README.md) · [Finite-field counts, verification status and certificate digests](runs/quadratic-census/FINITE-REPLAY.json)

The integrated read-only check compiled all four census modules and 16 auxiliary modules, and inspected the dependencies of 214 census declarations and 45 auxiliary declarations. [Integrated verification](https://github.com/tharunekam/math-work/actions/runs/47490451738) · [Exact source hashes, compiler commands and axiom reports](runs/AUXILIARY-VERIFICATION.json)

## Infinite families

For Q=2^m, m≥4, the powers x^(1+2^k(Q+1)) on GF(Q²), with 0≤k<m, are differentially 4-uniform permutations precisely in two cases. The endpoint k=0 is Gold when m is odd. The case k=m/2 is Bracken–Leander when m≡2 modulo four. Every exponent with exactly three binary ones, two of which are m positions apart, rotates into this description. Thus the latter is the only surviving family with three distinct bits in this class. The family classification has a written mathematical proof. Selected ingredients have separate Lean proofs.

The proof studies derivative fibres on relative-trace slices of GF(Q²). For coprime indices, two different slices sharing a nonzero projected output have intersecting affine images. Assuming all full fibres have size at most four forces a cancellation among three projectively related parameters. In odd half-degree, an explicit power sum evaluates to one and contradicts the cancellation. In even half-degree the two missing parameters give an incompatible value. For noncoprime indices, a projective family of roots gives too many inputs over one output slice. An independent whole-field census evaluated every (m,k) through m=12.

[Family proof](runs/quadratic-census/ANTIPODAL-CUBICS.md) · [Finite comparison](runs/quadratic-census/ANTIPODAL-CENSUS.md) · [Four-submask Lean proof](runs/derivative-moments/FourSubmasks.lean) · [Projective-root injection](runs/quadratic-census/two-q-plus-three/ProjectiveRoots.lean)

A separate congruence argument determines all three-bit solutions at degree 4s for each of the twelve divisors s of 315, including degrees 60, 84, 140, 180, 252, 420 and 1260. Lean verified the congruence argument. The field-level conclusion uses W23's finite results and W104's degree-20 proof. A direct check enumerated 942,668 three-bit supports containing bit zero across these degrees.

[Local classification inputs, argument and replay](runs/quadratic-census/cubic-lcm/README.md)

## High-weight inverse restrictions

Write Q=2^m with m odd. Five explicit torus slopes now have written all-degree exclusions using a non-real output with at least six inputs. Slope two, represented by the rotated exponent Q−3, is excluded for every odd m≥7; exhaustive evaluation at m=5 gives four. Slopes five, seven, eleven and thirteen are excluded at every odd m≥5 wherever their powers are permutations. The geometry uses triple-input curves, finite constant-field descent and point counts. The three numerical replay programs verify 19, 42 and 46 direct six-input certificates respectively. Eight Lean lemmas verify selected derivative calculations for slopes five and seven.

[Slopes two and seven](runs/high-weight/slopes-two-seven/README.md) · [Slope five](runs/high-weight/slope-five/SLOPE-FIVE-ALL-ODD.md) · [Slopes eleven and thirteen](runs/high-weight/fixed-slopes/FIXED-SLOPES-11-13.md) · [Fixed-slope theorem](runs/high-weight/fixed-slopes/GENERAL-SMOOTH-DESCENT.md)

## Remaining mathematical obstacle

For n=2p with p≥5 an odd prime and Q=2^p, restricting an exponent to the inverse on GF(Q) already permits φ(Q+1)/2 Frobenius orbits. Every representative in these orbits, including after taking compositional inverses, has binary weight at least p−1. The exponent d=2−3Q modulo Q²−1 supplies a concrete obstruction to the existing method. Every derivative output in the base field has at most four full-field inputs. Any six-input exclusion for that exponent must therefore use an output outside GF(Q). The first such witnesses were found at half-degrees 17 and 19. A new curve argument now rules this exponent out at every odd half-degree m≥5. An explicit smooth point over GF(2³¹) identifies a geometrically integral component of the curve of triple collisions. Hasse–Weil covers m≥69, and 19 direct certificates cover the smaller degrees by subfield inheritance. Five new Lean lemmas verify the derivative identities used in this argument.

[All odd half-degrees for slope five](runs/high-weight/slope-five/SLOPE-FIVE-ALL-ODD.md) · [Independent replay](runs/high-weight/slope-five/replay.txt) · [Lean derivative identities](runs/high-weight/PrimeHalfDerivative.lean) · [Lean receipt](runs/high-weight/PrimeHalfDerivative-receipt.json)

 A uniform exclusion across the arbitrary torus residues and the remaining base exponents is still missing.

[Prime-half-degree obstruction](runs/quadratic-census/PRIME-HALF-DEGREE-OBSTACLE.md) · [Exact finite-field derivative moment criterion](runs/derivative-moments/DerivativeMoments.lean)

The universal statement `OMA.S_oeis_a401119.main` is open. The exact four-step reduction passed the official checker and entered the fleet publisher. The same checker subsequently accepted standalone proofs of H1, H2, and H3 against this exact parent. H4 remains open. [Reduction verdict](https://github.com/tharunekam/math-work/actions/runs/47493488366) · [Three accepted child replays](https://github.com/tharunekam/math-work/actions/runs/47494363324) · [Publisher intake](https://github.com/tharunekam/math-work/commit/c671df5425dcbf3f5b0de33ef6452bd7f40942ea)
