# Historical native failures repaired on the independent evidence branch (2026-12-08)

Authentic job logs fetched from GitHub on this run, not inferred from source:

- Run 47834546403/job 146681853074 and run 47835213821/job 146684202928: MixedTriangleResidue.lean:67,68,82,83 ring-hom numeral 4 remains unmapped (phi 4 or rho 4) in the expected polynomial type; line 121 deterministic 200000-heartbeat timeout. Physical polynomial identities themselves printed only propext and Quot.sound. Add explicit ring-hom four preservation by additive expansion and include it in the descent simplification, and raise only the finite-field obstruction theorem's heartbeat limit.
- Run 47872576246/job 146815691826, 47882407132/job 146850376604 and 47883492026/job 146854222547: RamifiedRareTransfer.lean:69, rewriting CharP.cast_eq_zero did not match the numeral 2 in 2*d=0; prove the numeral equality explicitly using exact_mod_cast before rewriting.
- Run 47883072532/job 146852724993: ConjugateDVRBridge.lean:13 invalid field Irreducible.not_unit, line 51 unrestricted simp converted the dyadic residue hypothesis into not IsUnit 2 rather than the required residue-field equality. Use the first component of Irreducible and an explicit map-add/map-one proof of the residue numeral, preserving the genuine dyadic premise.

These are targeted source repairs, not successful receipts yet. Earlier odd-ramification provider runs 47870943669 and 47872576223 were observed successful. No foreground files, ownership records, or upstream proof paths were modified. All new Lean candidates require stock verification.
