import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace Erdos132.RotationExceptions

open scoped Classical ComplexConjugate

/-- Squared length of a fixed point and a point rotated about 0. -/
theorem rotate_norm_sq (a b u : ℂ) (hu : ‖u‖=1) :
    ‖a-u*b‖^2 = ‖a‖^2+‖b‖^2-2*((u*b)*conj a).re := by
  calc
    ‖a-u*b‖^2 = ‖u*b-a‖^2 := congrArg (fun x : ℝ => x^2) (norm_sub_rev a (u*b))
    _ = Complex.normSq (u*b-a) := (Complex.normSq_eq_norm_sq _).symm
    _ = Complex.normSq (u*b)+Complex.normSq a-2*((u*b)*conj a).re := Complex.normSq_sub _ _
    _ = _ := by simp only [Complex.normSq_eq_norm_sq,norm_mul,hu,one_mul]; ring

/-- At any fixed real projection, the two possible products are complex
conjugates. Division by a nonzero z recovers the original phases. -/
theorem projection_cover {z : ℂ} (nz : z ≠ 0) (t : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧ {u : ℂ | ‖u‖=1 ∧ (u*z).re=t} ⊆ (F : Set ℂ) := by
  classical
  by_cases hit : ∃ v : ℂ, ‖v‖=1 ∧ (v*z).re=t
  · obtain ⟨v,hv,rt⟩ := hit
    refine ⟨{v,conj (v*z)/z},(Finset.card_insert_le _ _).trans (by simp),?_⟩
    rintro u ⟨hu,ru⟩
    have reEq : (u*z).re=(v*z).re := ru.trans rt.symm
    have normEq : ‖u*z‖^2=‖v*z‖^2 := by simp only [norm_mul,hu,hv]
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at normEq
    rw [reEq] at normEq
    have prod : ((u*z).im-(v*z).im)*((u*z).im+(v*z).im)=0 := by nlinarith only [normEq]
    rcases mul_eq_zero.mp prod with h | h
    · have eq : u*z=v*z := Complex.ext reEq (sub_eq_zero.mp h)
      exact Finset.mem_insert.mpr (Or.inl (mul_right_cancel₀ nz eq))
    · have imag : (u*z).im = -(v*z).im := by linarith only [h]
      have eq : u*z=conj (v*z) := Complex.ext (by simpa only [Complex.conj_re] using reEq)
        (by simpa only [Complex.conj_im] using imag)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((eq_div_iff nz).mpr eq)))
  · refine ⟨∅,by simp,?_⟩
    intro u hu
    exact (hit ⟨u,hu⟩).elim

private theorem finite_of_cover {A : Set ℂ} (cover : ∃ F : Finset ℂ, F.card ≤ 2 ∧ A ⊆ (F : Set ℂ)) :
    A.Finite := by
  obtain ⟨F,_,inside⟩ := cover
  exact F.finite_toSet.subset inside

theorem card_le_of_cover {A : Set ℂ} (cover : ∃ F : Finset ℂ, F.card ≤ 2 ∧ A ⊆ (F : Set ℂ))
    (U : Finset ℂ) (inside : (U : Set ℂ) ⊆ A) : U.card ≤ 2 := by
  obtain ⟨F,small,encloses⟩ := cover
  have sub : U ⊆ F := by
    intro u hu
    exact encloses (inside hu)
  exact (Finset.card_le_card sub).trans small

private theorem projection_subcover {A : Set ℂ} {z : ℂ} (nz : z ≠ 0) (t : ℝ)
    (sub : A ⊆ {u : ℂ | ‖u‖=1 ∧ (u*z).re=t}) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧ A ⊆ (F : Set ℂ) := by
  obtain ⟨F,small,cover⟩ := projection_cover nz t
  exact ⟨F,small,sub.trans cover⟩

private theorem conj_ne {z : ℂ} (hz : z ≠ 0) : conj z ≠ 0 := by
  intro h
  apply hz
  simpa using congrArg (fun w : ℂ => conj w) h

theorem fixed_length_cover {a b : ℂ} (ha : a≠0) (hb : b≠0) (d : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧ {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=d} ⊆ (F : Set ℂ) := by
  apply projection_subcover (z := b*conj a) (mul_ne_zero hb (conj_ne ha))
    ((‖a‖^2+‖b‖^2-d^2)/2)
  rintro u ⟨hu,eq⟩
  refine ⟨hu,?_⟩
  have h := rotate_norm_sq a b u hu
  rw [eq,mul_assoc u b (conj a)] at h
  linarith only [h]

theorem fixed_left_cover {a b c : ℂ} (ha : a≠0) (ne : b≠c) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧
      {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖a-u*c‖} ⊆ (F : Set ℂ) := by
  apply projection_subcover (z := (b-c)*conj a) (mul_ne_zero (sub_ne_zero.mpr ne) (conj_ne ha))
    ((‖b‖^2-‖c‖^2)/2)
  rintro u ⟨hu,eq⟩
  refine ⟨hu,?_⟩
  have h1 := rotate_norm_sq a b u hu
  have h2 := rotate_norm_sq a c u hu
  have eq2 := congrArg (fun x : ℝ => x^2) eq
  have sub : u*((b-c)*conj a) = (u*b)*conj a-(u*c)*conj a := by ring
  rw [sub,Complex.sub_re]
  linarith only [h1,h2,eq2]

theorem fixed_right_cover {a b c : ℂ} (hb : b≠0) (ne : a≠c) :
    ∃ F : Finset ℂ, F.card ≤ 2 ∧
      {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖c-u*b‖} ⊆ (F : Set ℂ) := by
  apply projection_subcover (z := b*conj (a-c)) (mul_ne_zero hb (conj_ne (sub_ne_zero.mpr ne)))
    ((‖a‖^2-‖c‖^2)/2)
  rintro u ⟨hu,eq⟩
  refine ⟨hu,?_⟩
  have h1 := rotate_norm_sq a b u hu
  have h2 := rotate_norm_sq c b u hu
  have eq2 := congrArg (fun x : ℝ => x^2) eq
  have sub : u*(b*conj (a-c)) = (u*b)*conj a-(u*b)*conj c := by rw [map_sub]; ring
  rw [sub,Complex.sub_re]
  linarith only [h1,h2,eq2]

theorem fixed_length {a b : ℂ} (ha : a≠0) (hb : b≠0) (d : ℝ) :
    {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=d}.Finite :=
  finite_of_cover (fixed_length_cover ha hb d)

theorem fixed_left {a b c : ℂ} (ha : a≠0) (ne : b≠c) :
    {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖a-u*c‖}.Finite :=
  finite_of_cover (fixed_left_cover ha ne)

theorem fixed_right {a b c : ℂ} (hb : b≠0) (ne : a≠c) :
    {u : ℂ | ‖u‖=1 ∧ ‖a-u*b‖=‖c-u*b‖}.Finite :=
  finite_of_cover (fixed_right_cover hb ne)

end Erdos132.RotationExceptions

#print axioms Erdos132.RotationExceptions.rotate_norm_sq
#print axioms Erdos132.RotationExceptions.projection_cover
#print axioms Erdos132.RotationExceptions.card_le_of_cover
#print axioms Erdos132.RotationExceptions.fixed_length_cover
#print axioms Erdos132.RotationExceptions.fixed_left_cover
#print axioms Erdos132.RotationExceptions.fixed_right_cover
#print axioms Erdos132.RotationExceptions.fixed_length
#print axioms Erdos132.RotationExceptions.fixed_left
#print axioms Erdos132.RotationExceptions.fixed_right
