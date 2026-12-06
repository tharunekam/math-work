import EmptyCubeOperators

/-! The finite energy bound on a cube, with the two support estimates
stated only at corners of empty faces. -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace MathFleet.W58.SaturatedCubeEnergy

open NoTwoDegree
open SaturatedEmptyLink (Cube FaceCondition)
open EmptyCubeOperators

noncomputable def mass {n : ℕ} (H : SimpleGraph (Cube n)) : Vector n :=
  emptyOp H (fun _ => 1)

noncomputable def signedDegree {n : ℕ} (H : SimpleGraph (Cube n)) : Vector n :=
  signedOp H (fun _ => 1)

theorem mass_nonneg {n : ℕ} (H : SimpleGraph (Cube n)) : 0 ≤ mass H := by
  intro x
  unfold mass emptyOp
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> norm_num

/-- An empty face forces n+2k ≤ M² when the number of incident empty
faces is at least k and the signed degree has magnitude at most M
at every empty-incident vertex. -/
theorem cube_energy {n : ℕ} (H : SimpleGraph (Cube n)) (hc : FaceCondition H)
    (k M : ℝ) (hk : 0 < k)
    (hmin : ∀ (x : Cube n) (i j : Fin n), i ≠ j → face H x i j = 0 → k ≤ mass H x)
    (hcap : ∀ (x : Cube n) (i j : Fin n), i ≠ j → face H x i j = 0 →
      |signedDegree H x| ≤ M)
    (x₀ : Cube n) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) (hz : face H x₀ i₀ j₀ = 0) :
    (n : ℝ) + 2 * k ≤ M^2 := by
  let b := mass H
  let t := signedDegree H
  have hb : 0 ≤ b := mass_nonneg H
  have hbne : b ≠ 0 := by
    intro hbzero
    have hpositive : 0 < b x₀ := hk.trans_le (hmin x₀ i₀ j₀ hne hz)
    rw [hbzero, Pi.zero_apply] at hpositive
    exact lt_irrefl _ hpositive
  have hnorm : 0 < b ⬝ᵥ b := lt_of_le_of_ne
    (dotProduct_nonneg_of_nonneg hb hb)
    (Ne.symm fun he => hbne (dotProduct_self_eq_zero.mp he))
  have lower (x : Cube n) : k * b x ≤ emptyOp H b x := by
    calc
      _ = emptyOp H (fun _ => k) x := (empty_const H k x).symm
      _ ≤ _ := empty_mono_on_faces H _ _ x fun i j hlt hdr =>
        hmin _ i j (ne_of_lt hlt) ((face_opposite H x (ne_of_lt hlt)).trans hdr)
  have hquadratic : k * (b ⬝ᵥ b) ≤ b ⬝ᵥ emptyOp H b := by
    calc
      _ = b ⬝ᵥ (k • b) := by rw [dotProduct_smul, smul_eq_mul]
      _ ≤ _ := dotProduct_le_dotProduct_of_nonneg_left lower hb
  have upper (x : Cube n) : |signedOp H b x| ≤ M * b x := by
    have bounds (i j : Fin n) (hlt : i < j) (hdr : face H x i j = 0) :
        |t (flip (flip x i) j)| ≤ M :=
      hcap _ i j (ne_of_lt hlt) ((face_opposite H x (ne_of_lt hlt)).trans hdr)
    have htransport : signedOp H b x = emptyOp H t x :=
      signed_empty_commute H hc (fun _ => 1) x
    rw [htransport]
    apply abs_le.mpr
    constructor
    · calc
        -(M * b x) = (-M) * b x := (neg_mul M (b x)).symm
        _ = emptyOp H (fun _ => -M) x := (empty_const H (-M) x).symm
        _ ≤ _ := empty_mono_on_faces H _ _ x
          fun i j hlt hdr => (abs_le.mp (bounds i j hlt hdr)).1
    · calc
        _ ≤ emptyOp H (fun _ => M) x := empty_mono_on_faces H _ _ x
          fun i j hlt hdr => (abs_le.mp (bounds i j hlt hdr)).2
        _ = _ := empty_const H M x
  have hupper : signedOp H b ⬝ᵥ signedOp H b ≤ M^2 * (b ⬝ᵥ b) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := abs_le.mp (upper x)
    have hp : 0 ≤ M * b x + signedOp H b x := by linarith only [h.1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) hp]
  have heq : signedOp H b ⬝ᵥ signedOp H b =
      (n : ℝ) * (b ⬝ᵥ b) + 2 * (b ⬝ᵥ emptyOp H b) := by
    calc
      _ = b ⬝ᵥ signedOp H (signedOp H b) := signed_adjoint H b (signedOp H b)
      _ = _ := by
        unfold dotProduct
        simp only [signed_square H hc, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
  rw [heq] at hupper
  apply (mul_le_mul_iff_left₀ hnorm).mp
  nlinarith only [hquadratic, hupper]

#print axioms mass_nonneg
#print axioms cube_energy

end MathFleet.W58.SaturatedCubeEnergy
