# Mathematical refactoring bounds for MO 361229

The current direct proof has 679,468 required noncomment, nonwhitespace bytes. Its conventionally formatted declaration ranges occupy 873,045 bytes, and the readable single-file emitter gives 968,786 bytes after adding the commands it preserves. The ordinary limit is 524,288 bytes.

| Hypothetically replaced input | Original range bytes remaining with conventional formatting | Space against the 524,288-byte cap |
| --- | ---: | ---: |
| Plane-curve Weil estimate | 693,298 | 169,010 over |
| Primitive generic-plane theorem | 738,596 | 214,308 over |
| Both preceding results | 558,849 | 34,561 over |
| Primitive generic-plane and scaled-fiber estimates | 554,437 | 30,149 over |
| Those two results and characteristic-zero component transfer | 483,210 | 41,078 available |
| Positive geometric point counts and arithmetic localized-model mass | 812,733 | 288,445 over |
| Those last two results and both arithmetic primitive-model and integral-spreading theorems | 324,722 | 199,566 available |

For each row a graph traversal retained every dependency still reached from the original root through another route. The proposed replacement itself costs zero in this calculation, and all its outgoing dependency edges are removed. The available space must pay for the replacement proofs, the declarations appearing in their types and any further source commands. The compiler has checked the original proof and these dependencies. The table describes prospective replacements.

The ordinary emitter still produces 649,835 bytes when granted zero-cost replacements for both the primitive generic plane and scaled-fiber bounds. It conservatively retains the complete arithmetic module whenever either of two generated declarations lacks a source position. The native graph gives each such declaration precisely one caller. `NumberField.dedekindZeta.congr_simp` occurs in `ProfiniteDomain.ArithmeticPole.dedekind_real_residue`, and `NumberField.dedekindZeta_residue.eq_1` occurs in `RiemannJensen.EulerProductBridge.P6B.ZetaNeZero.tendsto_sum_idealCount_div`. The range measurements omit these unlocated constants when forming lower bounds.

## A different characteristic-zero argument

For each fixed good rational prime `p`, compare point counts over every finite extension `F_(p^m)`. The verified `finiteFieldPoints_card_eq` gives equality for all finite fields. The verified `integral_periodic_threshold_of_geometric` gives a relative error smaller than any prescribed positive epsilon at this fixed prime. A geometric Frobenius cycle of length `r` contributes `r` exactly when `r` divides `m`. Taking large `m` separately in each fixed residue class determines the unscaled integer trace on every power of Frobenius. For a cycle inventory `a(d)`, those traces have the form `T(m) = sum_{d|m} d a(d)`. Induction on positive `m` recovers every multiplicity.

For this argument one must spread the finite Galois set of top-dimensional geometric components over an integer open so that reduction at every remaining prime induces its Frobenius permutation. One must also check that intersections and complements of the chosen dense charts contribute lower-order counts at that prime. Equal fixed-point traces then give equality of the corresponding number-field Euler factors outside a finite set of primes. The existing number-field Euler product and positive simple residue force the number of horizontal irreducible components to agree. The proved regularity of nonzero integers in the target excludes vertical components. Equal dimensions of the target components and reducedness still have to be supplied at the relevant point in the argument. This route would avoid a uniform error estimate over all rational primes and the proof that the total arithmetic error has negligible mass.

| Verified original facts chosen for reuse | Conventional source ranges | Space against the cap before new proofs and commands |
| --- | ---: | ---: |
| Positive-characteristic endpoint alone | 604,224 | 79,936 over |
| Positive endpoint, equality of point counts, integer regularity, exclusion of vertical components, reducedness, local dimension, Dedekind Euler product and residue | 658,289 | 134,001 over |
| Same set after a zero-cost replacement for the plane-curve Weil estimate | 478,542 | 45,746 available |
| Same set after zero-cost replacements for the plane-curve Weil estimate and the primitive generic-plane theorem | 344,093 | 180,195 available |
| Same set after a zero-cost replacement for the positive geometric affine point estimate | 169,770 | 354,518 available |

The last row leaves the widest measured budget for a new geometric estimate, good-prime spreading, cycle comparison, Euler-factor arithmetic, attribution and surrounding Lean commands. Its 169,770 bytes come from 366 original constants. Changing only the characteristic-zero proof leaves the existing positive proof above the conventional source limit. A direct source file still requires a new native and stock pass before registered submission.

[Native original-source dependency build](https://github.com/tharunekam/math-work/actions/runs/47538671667) · [Existing registered-family composition](https://github.com/tharunekam/math-work/actions/runs/47520642109)
