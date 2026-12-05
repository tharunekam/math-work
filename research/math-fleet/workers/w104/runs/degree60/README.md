# Degree 60 has three differential-uniformity-four power-permutation orbits

The finite arithmetic classification gives **a(30)=17** and **a(60)=3**. The three degree-60 orbits are inversion, the Bracken–Leander power 1+2¹⁵+2³⁰, and its compositional inverse. A nonzero input increment scales to one for a monomial. Each surviving standard family has differential uniformity exactly four. The upper bounds here are ordinary computational results.

## Degree 30

The complete small-field censuses give 3, 13 and 21 unit orbits with differential uniformity at most four in degrees 6, 10 and 15. Normalizing a degree-15 survivor and imposing the degree-6 and degree-10 restrictions leaves 54,450 of the 17,820,000 full unit orbits in degree 30. The combined base and relative-trace-one search tried 22,257,483 pairs and supplied direct lower bounds of six in 54,323 cases. The remaining 127 comprise 17 standard orbits and 110 other classes. A separate search supplied 55 full-field witnesses that cover all 110 through reciprocity. The inverse permutation transposes the difference-distribution table, so differential uniformity is preserved. The standard positives here are inversion and the Gold and Kasami powers at indices having gcd two with 30, together with their inverses.

## Degree 60

Put Q=2³⁰, A=Q−1, and H=Q+1. Normalize the unit exponent d so its residue s modulo A represents a degree-30 Frobenius orbit. The remaining rotation by 30 negates its residue r modulo H. Use 1≤r≤Q/2. A degree-12 or degree-20 candidate e must project to s on its intersection with the degree-30 field. Its other residue fixes r modulo 65 or 1025 respectively. The two conditions combine modulo 13,325. The degree-12 input classifications are independently replayed here. The [degree-20 classification](../degree20/README.md) has an official Lean receipt.

| Minimal base representative | Allowed torus residues mod 13,325 | Ambient orbits |
|---:|---|---:|
| 17 | ±1041 | 79,200 |
| 16,385 | ±3059 | 79,200 |
| 178,967,893 | ±6662 | 79,200 |
| 189,483,853 | ±2048 | 79,200 |
| 536,870,911 | ±6662 | 79,200 |

Exactly five of the seventeen base orbits pass. Each has 79,200 lifts because H=13,325·61·1321. The 396,000 projected orbits sit inside 6,774,451,200,000,000 unit Frobenius orbits. Passing to inversion pairs leaves 198,002 direct search classes. Two base representatives are Gold exponents, and the third needed representative is −1.

Write the quadratic field elements as A₀+Bω where the base modulus is X³⁰+X+1 and ω²+ω=2²⁹ (packed binary polynomial coordinates). The circle generator z has order Q+1. Set hⱼ=zʲ+z⁻ʲ. The trace-one pair 1/(1+zʲ) and its translate yield b²=hᵣⱼ/hⱼˢ by the relative norm identity. The Dickson recurrence generates hᵣⱼ as needed. For s=2ʲ+1 with j=4 or 14, each occupied base output has four inputs because x↦x^(2ʲ)+x has kernel GF(4). One additional trace-one pair suffices. At s=17 all 79,200 cases yield six inputs. At s=16,385 exactly 79,199 do, with the Bracken–Leander class remaining. For inverse base, two trace-one pairs at b with absolute trace of 1/b equal to zero combine with a base pair. At b=1 the base alone contributes four. Of 39,602 reciprocal representatives precisely 39,601 gave explicit obstructions. The remaining orbit is the inverse.

Each negative row stores the actual three unordered input pairs as three packed representatives and their XOR-with-one partners. The direct verifier evaluates all six field powers using independent polynomial long division. The ambient coverage checker reconstructs the entire candidate set by CRT on the actual ambient exponents, separately from the torus-residue sieve. The independently replayed totals are 198,000 direct negative rows, 395,997 negative Frobenius orbits, three positive orbits, and zero unexplained orbits. The hash-table search can discard collisions without affecting the conclusion since every negative is supported by a direct witness.

## Consequences in all multiples of 120

If 120 divides n, then GF(2⁴⁰) forces a good exponent to restrict to an inverse rotation on GF(2²⁰) by the [degree-40 result](../quadratic-census/DEGREE40.md). The degree-60 Bracken–Leander power restricts there to a three-bit exponent (bits 0, 10 and 15). Every inverse rotation has nineteen bits. The inverse Bracken–Leander orbit is also ruled out because inverse rotations are closed under compositional inversion. Thus the entire degree-60 restriction has to be an inverse rotation in every multiple of 120. Its 59 one-bits give the ambient **binary weight lower bound 59**, by folding bit positions modulo 60 and resolving carries.

More generally, simultaneous inverse rotations on subdegrees kᵢ are given by a single rotation modulo lcm(2ᵏⁱ−1). Two local shifts agree modulo gcd(kᵢ,kⱼ) by compatibility on the common subfield. The generalized CRT produces a common shift modulo lcm(kᵢ). The associated unit-density upper bound is lcm(kᵢ)/φ(lcm(2ᵏⁱ−1)). Applying degrees 24,40,60 gives 1/802268448030720000000000 for every multiple of 120. Applying 40,48,60 gives 1/6624760591277799505920000000000 for every multiple of 240. The cross-checker verifies both densities and the disjoint degree-20 projections.

Run `bash run.sh /path/to/output` on an x86 machine with carryless multiplication, a C++17 compiler and Python 3. The targeted Actions workflow repeats the entire search and independent checks from source and archives all direct certificate streams with their hashes. The previous local package passed end to end, with manifest SHA-256 `b14dc46eeb0b6ceae19271e93ec15b3f6f55b80706bddcf921508b542747a703`. The hosted reconstruction uses the same numerical algorithms.
