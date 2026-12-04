# Erdős 241: shifted sixth energy on the difference set

Date: 2026-12-04. Worker w34. Written derivation and finite diagnostics. The root asymptotic remains open.

## Exact normalization and a derived finite bound

Let A be an integer B3 set with repeated summands allowed, m=|A|≥2, D=A−A, R4(t) the number of ordered quadruples a+b−c−e=t, and E6(s) the number of ordered sextuples with three-term sum difference s.

The checked modules W34Energy and W34EnergyNormalize give

E6(s)=m R4(s)+Σ_{e∈D\{0}}R4(e+s).

For nonzero d∈D, the checked difference-intersection identity gives |D∩(D−d)|=2m−2. This intersection contains both 0 and −d. Split the erased sum into e=−d, the remaining 2m−4 elements with e+d∈D, and the m²−3m+3 elements with e+d∉D. The exact checked R4 values and the off-D bound then give

E6(d) ≤ m(4m−4)+(2m²−m)+(2m−4)(4m−4)
          +(m²−3m+3)(2m−2)
      = 2m³+6m²−17m+10.

The subtraction-free natural-number form is E6(d)+17m≤2m³+6m²+10. This derivation uses already checked component lemmas, but the assembled theorem is a new Lean candidate, not part of the clean 114-declaration receipt.

## The stronger question

A pointwise or averaged bound with leading term m³+O(m²) would be much stronger. It would improve the corresponding eighth-energy estimate in a finite group and reach the coefficient-one group density bound. It is therefore a substantive open step in this approach, not a routine sharpening of the displayed calculation.

Writing d=a−b, a nontrivial equality U−V=d between three-element multisets is a four-term collision U+{b}=V+{a}. Distinct four-term multisets with the same sum cannot share an element: cancellation would contradict B3. If such a shifted triple pair avoids the two endpoints a,b, then the two triple supports must be disjoint. Merely imposing this disjointness is insufficient to obtain the requested leading coefficient.

## Replayed sparse-family diagnostics

The exact script in validation/energy6-on-difference-probe.py rechecks the B3 property and calculates all shifted energies on D\{0} for fourteen members of the two previously derived sparse families:

- Complementary pairs with pair sums in an arithmetic progression, at m=4,6,8,12,16,24,32,40.
- The isolated-edge family saturating the off-D R4 bound, at m=7,9,13,17,25,33.

All fourteen cases satisfy the displayed derived bound. Their largest E6(d) grows quadratically across these tested family members. They do not provide an asymptotic counterexample to the stronger m³+O(m²) question. Their sparsity and their finite tested range preclude any inference about arbitrary dense B3 sets.

The companion JSON receipt preserves the actual command, complete stdout, Python runtime, source hash, and exit status zero. Neither these finite calculations nor this note proves the main theorem.
