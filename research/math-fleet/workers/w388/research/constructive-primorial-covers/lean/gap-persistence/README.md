# Persistence of ordinary reduced-residue gaps

For a modulus (m), suppose (a<b<m) are coprime to (m) and no interior integer is coprime to (m). If (q≥3) is prime and (q) does not divide (m), the same gap length occurs among the reduced residues of (mq).

Inspect the three intervals obtained by adding (0,m,2m). For either endpoint, at most one translate is divisible by (q), since two hits would imply that (q) divides (m) or (2m). Two endpoints therefore exclude at most two choices. In a remaining interval the endpoints are coprime to (mq). Every internal integer still fails coprimality to (m), and the right endpoint is below (3m≤mq). All witnesses lie inside the catalogue's finite interval.

The four native modules and their five audited lemmas passed under Lean 4.33.1. The elementary prime premise in `lift_of_prime_divisors` is exactly the divisor classification supplied by `Nat.Prime.eq_one_or_self_of_dvd` at the pinned Mathlib revision. The two list directions in `gap_iff` identify ordinary integer gaps with adjacent entries in a strictly increasing list. The no-intermediate converse also handles a nondecreasing list with repeated equal endpoints.

`CanonicalGapPersistence.lean` applies this to the exact `Erdos854.gapSet` definition. The canonical full-import wrapper awaits stock verification. The attempted narrow Mathlib import hit a local process termination before diagnostics. The four completed core files do not require that Mathlib import.
