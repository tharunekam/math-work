import PuncturedWalkSteps
import WalkDisplacement

namespace Erdos132.PuncturedWalk
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_mul → chordNormSq_mul, sq_pos → chordNormSq_pos
open Erdos132.CircleChordProgressions (punctured_thirteen)

/-- The lag data specific to word 12 make the shift rotation a primitive
thirteenth root. Coordinates are expressed relative to the first point. -/
theorem twelve_punctured_orbit (u : Nat → ℂ) (L H J : ℝ) (positive : 0<L)
    (first : ∀ i, i≤10 → chordNormSq (u i)=L)
    (second : ∀ i, i+1≤10 → chordNormSq (u i+u (i+1))=H)
    (third : ∀ i, i+2≤10 → chordNormSq (u i+u (i+1)+u (i+2))=J)
    (distinct2 : displacement u 2≠0) (distinct9 : displacement u 9≠0)
    (wrap10 : chordNormSq (displacement u 10)=chordNormSq (displacement u 3))
    (wrap8 : chordNormSq (displacement u 8)=chordNormSq (displacement u 5))
    (wrap11 : chordNormSq (displacement u 11)=chordNormSq (displacement u 2)) :
    ∃ W q : ℂ, W≠0 ∧ q^13=1 ∧ q≠1 ∧
      ∀ i, i≤11 → displacement u i = W*(q^i-1) := by
  have no_period : ¬ ∀ i, i+2≤10 → u (i+2)=u i := by
    intro periodic
    have e2 := periodic 0 (by decide)
    have e3 := periodic 1 (by decide)
    have e4 := periodic 2 (by decide)
    have e5 := periodic 3 (by decide)
    have e6 := periodic 4 (by decide)
    have e7 := periodic 5 (by decide)
    have e8 := periodic 6 (by decide)
    have e9 := periodic 7 (by decide)
    have sum2 : displacement u 2=u 0+u 1 := by simp [displacement]
    have sum3 : displacement u 3=2*u 0+u 1 := by simp [displacement,e2] <;> ring
    have sum5 : displacement u 5=3*u 0+2*u 1 := by simp [displacement,e4,e3,e2] <;> ring
    have sum8 : displacement u 8=4*(u 0+u 1) := by simp [displacement,e7,e6,e5,e4,e3,e2] <;> ring
    have sum10 : displacement u 10=5*(u 0+u 1) := by simp [displacement,e9,e8,e7,e6,e5,e4,e3,e2] <;> ring
    exact no_alternating_metric ((first 0 (by decide)).trans (first 1 (by decide)).symm)
      (sum2 ▸ distinct2) (by rwa [←sum10,←sum3]) (by rwa [←sum8,←sum5])
  let q := u 1/u 0
  have steps : ∀ i, i≤10 → u i = u 0*q^i :=
    (shift_dichotomy u 10 L H J positive first second third).resolve_left no_period
  have seed : u 0 ≠ 0 := by
    intro z
    have base := first 0 (by decide)
    simp [z,chordNormSq] at base
    linarith
  have nontrivial : q ≠ 1 := by
    intro one
    apply no_period
    intro i hi
    have left := steps (i+2) hi
    have right := steps i (by omega)
    rw [one,one_pow,mul_one] at left right
    exact left.trans right.symm
  have unit : chordNormSq q=1 := by
    have same := (first 1 (by decide)).trans (first 0 (by decide)).symm
    have initial := steps 1 (by decide)
    rw [pow_one] at initial
    rw [initial,chordNormSq_mul] at same
    exact mul_left_cancel₀ (chordNormSq_pos seed).ne' (same.trans (mul_one _).symm)
  have qpos : q ≠ 0 := by
    intro trivial
    norm_num [trivial,chordNormSq] at unit
  let W := u 0/(q-1)
  have Wpos : W ≠ 0 := div_ne_zero seed (sub_ne_zero.mpr nontrivial)
  have form (n : Nat) (bound : n≤11) : displacement u n = W*(q^n-1) := by
    induction n with
    | zero => simp [displacement]
    | succ n ih =>
      rw [displacement,ih (by omega),steps n (by omega),pow_succ]
      dsimp [W]
      field_simp [sub_ne_zero.mpr nontrivial] <;> ring
  have chords : chordNormSq (q^11-1)=chordNormSq (q^2-1) := by
    rw [form 11 (by decide),form 2 (by decide),chordNormSq_mul,chordNormSq_mul] at wrap11
    exact mul_left_cancel₀ (chordNormSq_pos Wpos).ne' wrap11
  have powUnit (i : Nat) : chordNormSq (q^i)=1 := by
    induction i with
    | zero => norm_num [chordNormSq]
    | succ i ih => rw [pow_succ,chordNormSq_mul,ih,unit,one_mul]
  have notNine : q^9≠1 := by
    intro eq
    exact distinct9 (by rw [form 9 (by decide),eq,sub_self,mul_zero])
  obtain ⟨period,primitive⟩ := punctured_thirteen (powUnit 11) (powUnit 2) chords qpos notNine
  exact ⟨W,q,Wpos,period,primitive,form⟩

end Erdos132.PuncturedWalk
#print axioms Erdos132.PuncturedWalk.twelve_punctured_orbit
