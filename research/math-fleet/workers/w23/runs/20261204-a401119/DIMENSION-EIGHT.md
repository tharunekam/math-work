# OEIS A401119: a(8)=1 and the universal modulus-255 sieve

[Run 47315448205](https://github.com/tharunekam/math-work/actions/runs/47315448205), job 144984119547, head e316a3aea0796b0a5e91968ae9cd68fc5d4f2651, exact Lean/mathlib pins in receipts/diagnostic49-raw.json. All 13 declarations in EightExact, and all 102 declarations in its two prerequisites, passed their axiom guards. `dimension_eight_exact`, `unique_inverse_projection_mod_255` and `canonical_minus_one_mod_255` depend only on Classical.choice, Quot.sound and propext. The four residual exponents 7, 11, 13, 43 each admit six distinct equal-derivative inputs; finite unit coverage plus inversion and Frobenius account for every other noninverse candidate.

Thus for every n>0 divisible by eight, every admissible d reduces to the orbit of −1 modulo 255. Explicit residues: 127, 191, 223, 239, 247, 251, 253, 254. Conversely the ground-degree orbit has differential uniformity four. This necessary condition in larger dimensions does not exclude every other lift.

The parent Actions run concluded failure because a fourth, independent downstream module, DensityWeight, had compiler errors. The checker reports its 19 expressions as unguarded; none are counted in this milestone. See the raw and uncut job logs for module separation.
