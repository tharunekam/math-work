# Forty-five exact recurrence families for every adjacent shift gap above 1.01

Let S consist of the positive shifts F_s+F_t² with s,t≥2 and 3∤s or 3∤t. All consecutive pairs (x,y) in S with 100y>101x have the following exact classification.

* There are 38 explicit finite exceptions in `gap-families.json`.
* All other pairs belong to one of the 45 families in that file, each indexed by j≥2. In each family, the lower and upper endpoints both satisfy
  `X_(j+4) = 18 X_(j+3) − 18 X_(j+1) + X_j`.
  Four initial integer pairs suffice to generate a whole family. They are included as well as the Fibonacci index formulas.
* Every listed pair is consecutive in the full admissible shift set. The families account for all 45 gaps in each shell F_(6j)<x≤F_(6j+6) for j≥3, and for 45 of the 46 in shell j=2. Its additional pair is (234,237). The first two shells account for the other 37 finite exceptions.

## Pinning integer endpoints to their quadratic limits

Use φ=(1+√5)/2, λ=φ⁶, and the closed quadratic model E from GAP-SPECTRUM.md. With t=λ^j/√5, the two-sided uniform approximation has error 2 in the integer scale. The 45 model gaps lift bijectively with endpoints within 2 for j≥4, by GAP-ANNULI.md. The new calculation determines those integer endpoints exactly.

For each of the 90 endpoints z in the unit cell, `gap-families.cjs` proves the following statement for every model point at distance at most 1/1000 from z. If z is not a linear or square rail then that point equals z. If z is a rail, the nearby point is either z or has a term equal to that exact rail. The verifier enumerates a,b≥−40 with a≤10 and b≤7. Larger offsets already have a component above λ+1. Smaller offsets belong to one of the right intervals based at a linear or square rail described in GAP-SPECTRUM.md. Both interval endpoints and possible interior intersections are checked by integer order in ℚ(√5). A tail starting at the target rail has that required term by construction. Zero and the case of two omitted exponents are far below this neighborhood. Every lower endpoint is verified to be a nonrail point.

For a shift in the two-unit neighborhood of t z, its own Binet model point, normalized to the unit cell, is within 4/t of z. For j≥4, t>46368, so the radius above applies. If z is nonrail, every admissible representation φ^a+φ^(2b)/√5=z produces exactly the same integer shift whenever its shifted indices are admissible. Indeed if A=z/√5, Binet's formula reads

    F_(6j+a)+F_(3j+b)² = Tr(λ^j A) − (2/5)(−1)^(3j+b).

The trace involves only A, and choosing the opposite parity for b would change an integer by 4/5. Thus every representation gives the single integer computed by the finite representative in the table.

A linear rail φ^a cannot also have a finite two-term representation. Its trace gives F_(6j+a) exactly, while the formula above would differ by 2/5. The rail is distinct from every square rail as well, since the identity √5 φ^a=φ^(2b) would contradict the quadratic field norms. Near the linear rail every actual candidate therefore has linear term F_(6j+a). The smallest attainable right endpoint there is F_(6j+a)+1, using F₂².

At a square rail φ^(2b)/√5 the smallest nearby integer shift is F_(3j+b)² itself. The identity F_n²=F_(2n−2)+F_(n−2)² realizes it for n≥4, with admissibility because 2n−2 and n−2 cannot both be multiples of 3. A finite representation of exactly this rail gives the same integer by the trace and the parity argument above. A nearby point whose square component is precisely the rail contributes at least the square plus one. These three cases give the endpoint rules in the table, including the six linear-rail and three square-rail right endpoints.

The finite bottom calculation enumerates every shift through F₂₄+1 and checks the classification directly for j≤3. The smallest offset occurring is −8 in a linear term and −4 in a square term, so the table has valid indices throughout j≥2. In particular the stabilized description starts before the general separation estimate is needed.

## Integer recurrences

The Binet trace is a linear combination of λ^j and λ^(−j), whose characteristic polynomial is z²−18z+1. The remaining term is either alternating or constant. Multiplying by z²−1 gives the common polynomial z⁴−18z³+18z−1. Every one of the 90 endpoint formulas thus satisfies the displayed recurrence. Run `node gap-families.cjs` to export the table with its initial values and the complete finite exception list.

This is a classification of gaps between shifts. The primality of translations into these intervals is a separate question.
