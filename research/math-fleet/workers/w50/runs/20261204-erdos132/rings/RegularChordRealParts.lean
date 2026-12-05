import RegularChordAngles
import Mathlib.Analysis.Complex.Trigonometric

namespace Erdos132.RegularChordOrder

open Finset
open scoped Classical

/-- The exponential phase matches the unit-root parametrization with real
numerator 2k+p. The natural-number numerator used by angle has the same cast. -/
noncomputable def phase (n p k : ℕ) : ℂ :=
  Complex.exp ((((2*(k:ℝ)+(p:ℝ))*Real.pi/(n:ℝ) : ℝ) : ℂ) * Complex.I)

theorem phase_re (n p k : ℕ) : (phase n p k).re = Real.cos (angle n p k) := by
  rw [phase,Complex.exp_ofReal_mul_I_re]
  simp only [angle,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem phase_im (n p k : ℕ) : (phase n p k).im = Real.sin (angle n p k) := by
  rw [phase,Complex.exp_ofReal_mul_I_im]
  simp only [angle,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

/-- Law of cosines on the indexed phases, for arbitrary real scales. -/
theorem coordinate_square (n p k : ℕ) (r s : ℝ) :
    (s-r*(phase n p k).re)^2 + (r*(phase n p k).im)^2 = sqChord n p r s k := by
  rw [phase_re,phase_im]
  unfold sqChord
  linear_combination r^2 * Real.sin_sq_add_cos_sq (angle n p k)

private theorem cos_nonzero_index {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) (nk : k ≠ 0) :
    Real.cos (angle n 0 k) < 1 := by
  obtain ⟨j,which,same⟩ := representative (p := 0) hn (by decide) hk
  have jp : 0 < j.val := by rcases which with e | e <;> omega
  have zerobound : 0 < count n 0 := by rw [count_zero]; omega
  have c := Real.strictAntiOn_cos (angle_mem (by omega : 0 < n) (by decide : 0 ≤ 1) zerobound)
    (angle_mem (by omega : 0 < n) (by decide : 0 ≤ 1) j.isLt) (angle_strict (by omega : 0 < n) 0 jp)
  rw [← same]
  simpa [angle] using c

/-- Push a complete complex phase enumeration through the real-part
projection. Quotient or coset enumeration is the only group-theoretic input. -/
theorem all_real_parts {α : Type*} [Fintype α] (d : α → ℂ) (n p : ℕ)
    (cover : Set.range d = Set.range (fun i : Fin n => phase n p i.val)) :
    (univ : Finset α).image (fun q => (d q).re) =
      (range n).image (fun k => Real.cos (angle n p k)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    have havePhase : d q ∈ Set.range (fun i : Fin n => phase n p i.val) := by
      rw [←cover]
      exact ⟨q,rfl⟩
    obtain ⟨i,e⟩ := havePhase
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by rw [←e,phase_re]⟩
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    let i : Fin n := ⟨k,mem_range.mp hk⟩
    have realized : phase n p k ∈ Set.range d := by
      rw [cover]
      exact ⟨i,rfl⟩
    obtain ⟨q,e⟩ := realized
    exact mem_image.mpr ⟨q,mem_univ _,by rw [e,phase_re]⟩

/-- In a single ring the deleted identity direction is exactly index zero;
no nonzero residue has cosine one. -/
theorem nonidentity_real_parts {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ)
    (tag : α) (injective : Function.Injective d) (one : d tag = 1) {n : ℕ} (hn : 2 ≤ n)
    (cover : Set.range d = Set.range (fun i : Fin n => phase n 0 i.val)) :
    ((univ : Finset α).erase tag).image (fun q => (d q).re) =
      ((range n).erase 0).image (fun k => Real.cos (angle n 0 k)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have havePhase : d q ∈ Set.range (fun i : Fin n => phase n 0 i.val) := by
      rw [←cover]
      exact ⟨q,rfl⟩
    obtain ⟨i,e⟩ := havePhase
    have nonzero : i.val ≠ 0 := by
      intro zero
      apply (mem_erase.mp hq).1
      apply injective
      rw [one,←e]
      change phase n 0 i.val = 1
      simp [phase,zero]
    exact mem_image.mpr ⟨i.val,mem_erase.mpr ⟨nonzero,mem_range.mpr i.isLt⟩,by rw [←e,phase_re]⟩
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨nonzero,member⟩ := mem_erase.mp hk
    let i : Fin n := ⟨k,mem_range.mp member⟩
    have realized : phase n 0 k ∈ Set.range d := by
      rw [cover]
      exact ⟨i,rfl⟩
    obtain ⟨q,e⟩ := realized
    have qt : q ≠ tag := by
      intro eq
      have rpart : (d q).re = 1 := by simp [eq,one]
      rw [e,phase_re] at rpart
      exact (cos_nonzero_index hn (mem_range.mp member) nonzero).ne rpart
    exact mem_image.mpr ⟨q,mem_erase.mpr ⟨qt,mem_univ _⟩,by rw [e,phase_re]⟩

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.phase_re
#print axioms Erdos132.RegularChordOrder.phase_im
#print axioms Erdos132.RegularChordOrder.coordinate_square
#print axioms Erdos132.RegularChordOrder.all_real_parts
#print axioms Erdos132.RegularChordOrder.nonidentity_real_parts
