# A necessary change of high incidence geometry for the whole prime pool through five million

Fix just the 67 partial ordinary phases in `stripe-720-ordinary-direction-core.json`. Give every other ordinary prime in the stage-16 roster and every additional ordinary prime through 5,000,000 an independently arbitrary multiplier phase. Also allow all exterior primes through 5,000,000, with arbitrary low phases. There is still a low subset of measure at least

```text
5291796463035670703 / 101687676706323903283200
```

on which a full cover requires the following high-coordinate incidence property. At some exterior coordinate q, **every** point of the affine plane over F_q must miss at least q−2 of the distinct active high lines. More explicitly, if each q has a point C_q through which all but at most q−3 active high lines pass, there is a simultaneous high lift avoiding every prime and every admissible algebraic grid. The C_q may be chosen separately on each low fiber. With all C_q fixed to the origin the allowance increases to q−2 displaced lines at each q. Since q≥41, an unrestricted candidate preserving the 67 ordinary projections needs genuinely nonconcurrent high phases. Merely choosing a different pencil center for each conditional fiber cannot suffice.

With all original ordinary phases preserved except for any two arbitrary changes, a simpler unconditional estimate gives the larger low margin 1286430408899972093623/122025212047588683939840. These statements concern the complete prime range through 5,000,000 and the existing ordinary roster. The low measures count low fibers admitting at least one high escape under the stated incidence condition. They need not be lower bounds on full-plane density.

## Direction certificate

Write e for the joint order of 2 and 3 modulo p, and h for its part supported on the 13 ordinary prime coordinates. At a high q dividing e the necessary projected equation is an affine line in F_q². Its normal direction is uniquely determined by (2^(e/q),3^(e/q)). If the first quantity is nontrivial, compute d satisfying (2^(e/q))^d=3^(e/q); the zero-offset line is k+d l=0. Otherwise it is l=0, denoted d=−1. There are q+1 projective choices.

First discard the 1,683 primes with some exterior square q² dividing e; their later treatment is below. The other 338,584 projected signatures use 53,632 distinct exterior coordinates. Repeatedly remove any coordinate at which an unrepresented direction exists and delete every signature containing that coordinate. Selecting the unrepresented direction makes all deleted signatures fail at that coordinate, for concurrent lines and a noncentral point of a ray. A count smaller than q+1 suffices before any directions are evaluated. After the count and direction passes 32,714 signatures remain on 28 coordinates, including 12,878 signatures with multiple high coordinates.

The JSON gives one explicit direction for each of the 28 survivors. Together with the previously removed directions, these choices mismatch every mixed signature. Exactly 115 single-coordinate signatures remain, listed individually in the certificate. Their necessary low activation conditions have unconditional total upper measure 174161957166669546/2^64. Subtract this from the earlier two-phase-change margin to obtain the stated larger low fraction.

For the 67-projection result restrict to the coarse survivor support used by that earlier certificate. A matched row with low order h and g=gcd(h,2520) meets only coarse cells lying on one character level modulo g and has conditional measure g/h there. In each candidate level take the lesser of the selected surviving mass and the number of positive coarse cells times ceil(2^32 g/h), in the same mass units. Maximize across all possible phases. For g>420 use the unconditional 1/h. The upper costs for all 115 rows sum to 96431755893398160/2^64. Subtracting them from the 67-projection margin gives the displayed positive value.

## Arbitrary centers, off-center lines, and second digits

Fix a surviving low fiber. For each q choose any point C_q through which all but at most q−3 distinct active projected lines pass. On the ray C_q+λv_q, where v_q is a nonzero vector of the selected direction, a concurrent line whose direction differs can meet only at λ=0. An off-center line contributes at most one value of λ; if parallel to v_q it contributes none. Also exclude the algebraic origin, which uses at most one further λ. At most 1+(q−3)+1=q−1 parameters are excluded. Thus choose a parameter leaving all those lines. If C_q is the origin the two compulsory exclusions coincide. A potentially dangerous concurrent signature whose directions all match belongs to the 115 rows already excluded on the low fiber.

For a prime whose high part contains q², the survivors of its mod-q line impose one additional affine line on the two free q-adic second digits. At the chosen noncentral point, each surviving concurrent projection has the selected direction. The complete census shows fewer than q such squareful rows per direction for every q. The most crowded case is q=41 with 11 rows of direction 3; the smallest gap q−count is 30. Consequently one can choose the second digits avoiding all those rows, also for higher powers of q. This argument handles all 1,683 squareful primes. The independent choices at all primes combine by CRT. Algebraic grids on any outside coordinates absent from the roster can be avoided independently.

A power constraint on m implies concurrency only if it actually gives the corresponding projected intercept. Knowing q divides a chosen power degree does not by itself force trivial q-projection inside the joint-order subgroup if the ambient group has a larger q-adic order.

## Reproduction

```bash
node stripe_720_projective_obstruction.mjs
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_ordinary_direction_core.mjs /tmp/w74-7735.json
node stripe_720_projective_core.mjs /tmp/w74-7735.json
```

The first command re-enumerates the prime range with exact modular arithmetic, checks every squareful direction count, runs all reduction passes and validates the 115 residual rows and unconditional margin. The last two commands authenticate the ordinary support and check the sharper projected costs. This numeric finite-incidence certificate and its CRT argument are worker research; no Lean reduction of the full 5M sieve is claimed.
