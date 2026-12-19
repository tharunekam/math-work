# Conjugate-orientation cross-coset collisions and unit-orbit preservation

Research only (`Erdos661.erdos_661`). Follows audited run `49414363488` (`1,532` declarations, `0` errors, `0` stderr, `78` axiom-free, zero nonstandard axioms, `1` deprecation warning at line 16540: `push_neg` -> `push Not`).

## Results formalized in `Erdos661Helpers.lean`

1. Fixed the sole deprecation warning (`W32OrientedCoset.heavy_classes_obstruction`: `push_neg at hA` -> `push Not at hA`).
2. Added `namespace W32ConjugateOrientation`:
   - Eisenstein conjugation `eConj (x, y) = (x - y, -y)` and exact order-6 unit rotation `eRot6 (x, y) = (x - y, x) = (1 + ω) * (x, y)` (note: `(−y, x − y)` is order 3, whereas `(x − y, x)` satisfies `eRot6^[3] = neg` and `eRot6^[6] = id`).
   - Norm invariance (`eNorm_eConj`, `eNorm_eRot6`, `eNorm_eRot6_iter`), ring-homomorphism identities (`eConj_eAdd`, `eConj_eMul`, `eRot6_eAdd`, `eRot6_eSub`, `eRot6_eMul`, `eRot6_iter_eAdd`, `eRot6_iter_eMul`), and `eNorm_eq_zero_iff`.
   - `non_sign_conjugate_collision`: for `N(p1) ≠ 0`, `N(w) ≠ 0`, `p2.2 ≠ 0`, and `2 * p2.1 ≠ p2.2`, flipping `p2 -> conj(p2)` preserves `eNorm` while producing a strictly non-sign-pair collision (`u ≠ v` and `u ≠ -v`).
   - `unit_orbit_coset_diff` and `unit_orbit_chord_norm_dvd`: because `eRot6^[k]` preserves the ideal `hE`, rotated cosets `δ + hW` and `eRot6^[k]⁻¹ δ + hW'` still satisfy `P = N(h) ∣ N(z - eRot6^[k] z')`.
   - `conjugate_shift_residual`: because `eConj(hE) = eConj(h)E`, conjugate cosets `δ + hW` and `conj(δ) + hW'` satisfy `z - conj(z') = h*w - conj(h)*conj(w')`, explaining why non-rotation equal-norm hits escape divisibility by `P*Q_δ` (observed 6 non-trivial hits on `[-4,4]^2` with `p=(7,13,19)`, `P=1729`, `Q_δ=247`; e.g., `w=(1,-2), w'=(-3,-2)` at norm `12964` where `N(w)=N(w')=7`).
3. Added `namespace W32UnitOrbitCosetWitness` (`decide`):
   - Primitive (`(1, 3) ∈ L`, `gcd(1, 3) = 1`), disjoint bipartite pair `(A, B)` with `|A|=12, |B|=12, |V|=96, |L|=12` (`|L|/|V| = 1/8`, well below the `1/2` sign-pair cap).
   - Explicit non-sign-pair conjugate collision `eMul (3,1) (4,1) = (11,6)` vs `eMul (3,1) (eConj (4,1)) = (10,1)` at norm `91`.

No full root theorem or official `tools/check.sh` acceptance claimed. Awaits GitHub Actions verification of the updated `Erdos661Helpers.lean`.
