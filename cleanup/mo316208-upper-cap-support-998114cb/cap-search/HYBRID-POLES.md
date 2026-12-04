# Exact direct high-to-high pole equations

hybrid_any_search.py rebuilds the frozen unrestricted physical circuit, preserving its free virtual closure, real directed arcs and all non-pole constraints. For each pole that safely fits the CP-SAT integer validator it replaces the modular equations and their quotient variables with a single exact equality. Other poles retain the original modular equations. These formulations have the same feasible physical caps. Relative search speed has not been measured in these build-only controls.

## Mathematical equivalence and overflow

At a doubled pole S=a+b, let d=b−a and let L be the least common multiple of all available |d| at S. Write g for the positive gcd of the signed integers L/d. The new row is Σ (L/d)/g x[a,b]=0. Each real variable is Boolean. Multiplying the original rational sum Σ x[a,b]/d by the nonzero L/g gives exactly this row, since the fixed motif already vanishes independently at every pole. With L chosen minimally, g is one; the implementation still normalizes it explicitly.

All scaling, coefficient construction and activity bounds use Python integers. The minimum possible charge is the sum of all negative coefficients; the maximum is the sum of all positive ones. Candidate direct rows must fit the signed 64-bit domain on both sides. When the combined unsigned activity is below 2⁶¹ the direct row is small enough for the adapter's fast path. For larger activities still strictly within the signed domain, the adapter builds a one-row CP-SAT model with the actual binary domains and requires the native overflow validator to accept it before choosing the direct row. Each resulting full model is validated again. An unsafe row retains the provider's original CRT formulation. Its moduli have product strictly exceeding every possible absolute charge, so satisfying all congruences is equivalent to zero.

No integer is converted through binary64. A control inserts the nonrepresentable binary64 integer 2⁵⁴+1 and checks the exact coefficient in the generated protobuf. Separate controls exercise the int64 range rejection and the stricter native overflow rejection. A forced-fallback C90 control keeps every original modular row and compares all resulting constraints by variable name.

## Widths through 90

Every populated pole surviving the existing support filter at any integer width 26..90 admits the direct row, for any legal core/translation/sink triple. This statement uses the post-filter domains. The largest high offset is C+9≤99, so |d|≤99. At a fixed pole the parity of |d| equals the parity of S. Start with every positive length of this parity up to 99.

If removing one length d reduces the LCM, d alone attains a highest prime-power exponent for at least one prime p. In a candidate domain still containing d, after integer scaling every other coefficient is divisible by p, while the coefficient at d is a unit modulo p. There is only one unordered high pair at fixed S and |d|, and at most one of its two directions may be used. Thus neither orientation of d has prime-power support. The frozen filter tests that modulus, so d is removed on its next applicable pass. Repeat on the reduced superset. This argument also covers any subset of the initial domain, regardless of the motif and sink.

For even S the remaining universal lengths have LCM 10,708,457,760. The sum of absolute coefficients, counting both possible orientations, is at most 44,845,089,660. For odd S the corresponding bounds are 1,504,203,675,975 and 7,914,709,409,754. In a smaller domain its LCM divides the respective universal LCM, so the same bounds apply. Both are well within the direct safety threshold. The exact elimination layers and surviving lengths appear in hybrid-controls.json.

## Measured instances

| Original core, s=0, z=10 | Supported poles | Removed CRT equations | Maximum L | Maximum sum of absolute coefficients | Final variables | Final constraints |
|---|---:|---:|---:|---:|---:|---:|
| C=90 | 106 | 473 | 110,880 | 375,705 at S=102 | 2,216 | 1,134 |
| C=150 | 226 | 1,326 | 1,003,917,915 | 5,069,012,205 at S=139 | 8,831 | 4,413 |

The unrestricted *unfiltered* C90 high-slot pairs can have L=126187983663182839765532348501593275, so applying a direct signed-64 model to raw arcs without support analysis would be unsafe. The C150 measurements apply to the indicated instance. Wider instances are classified independently, pole by pole.

```bash
python cap-search/check_hybrid_poles.py
python cap-search/hybrid_any_search.py 90 0 10 --build-only --output cap-search/hybrid-results/C90-s0-z10-build
```

The adapter has the same CLI and physical-positive acceptance as any_circuit_search.py. It saves a complete cap even if its physical wiring lacks archived lower witnesses. Use a fresh output prefix. Native solver status alone supplies no independent physical certificate or formal exclusion.
