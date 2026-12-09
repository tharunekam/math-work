import PuncturedWalkSteps
import WalkDisplacement

namespace Erdos132.OddClosedWalk
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos, sq_mul → chordNormSq_mul
open Erdos132.PuncturedWalk (displacement shift_dichotomy)

/-- A positive odd number of equal-length edges cannot close if the step
vectors alternate. The two directions would occur different numbers of times. -/
theorem no_alternating {u : Nat → ℂ} {t : Nat} (ht : 1≤t)
    (equal : chordNormSq (u 0)=chordNormSq (u 1)) (pos : 0<chordNormSq (u 0))
    (closed : displacement u (2*t+1)=0)
    (alternate : ∀ i, i+2≤2*t → u (i+2)=u i) : False := by
  have even (i : Nat) (hi : i≤t) : u (2*i)=u 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)=2*i+2 by omega,alternate (2*i) (by omega),ih (by omega)]
  have odd (i : Nat) (hi : i<t) : u (2*i+1)=u 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)+1=(2*i+1)+2 by omega,alternate (2*i+1) (by omega),ih (by omega)]
  have evenSum (i : Nat) (hi : i≤t) : displacement u (2*i)=(i:ℂ)*(u 0+u 1) := by
    induction i with
    | zero => simp [displacement]
    | succ i ih =>
      rw [show 2*(i+1)=(2*i+1)+1 by omega,displacement,displacement,
        ih (by omega),even i (by omega),odd i (by omega),Nat.cast_succ]
      ring
  rw [displacement,evenSum t (by omega),even t (by omega)] at closed
  have vectors : (((t:ℂ)+1)*u 0) = -((t:ℂ)*u 1) := by linear_combination closed
  have lens := congrArg chordNormSq vectors
  have sqNeg (z : ℂ) : chordNormSq (-z)=chordNormSq z := by simp [chordNormSq]
  have scaleA : chordNormSq ((t:ℂ)+1)=((t:ℝ)+1)^2 := by simp [chordNormSq]
  have scaleB : chordNormSq (t:ℂ)=(t:ℝ)^2 := by simp [chordNormSq]
  rw [sqNeg,chordNormSq_mul,chordNormSq_mul,scaleA,scaleB,← equal] at lens
  have impossible := mul_right_cancel₀ pos.ne' lens
  have nt : (0:ℝ)≤t := by positivity
  nlinarith

/-- A closed odd planar walk with three fixed consecutive chord lengths is
an orbit of a root of unity. The conclusion allows star polygons and does
not assume the walk is convex, simple, or labelled in angular order. -/
theorem orbit {u : Nat → ℂ} {t : Nat} (ht : 1≤t) {L H J : ℝ} (positive : 0<L)
    (first : ∀ i, i≤2*t → chordNormSq (u i)=L)
    (second : ∀ i, i+1≤2*t → chordNormSq (u i+u (i+1))=H)
    (third : ∀ i, i+2≤2*t → chordNormSq (u i+u (i+1)+u (i+2))=J)
    (closed : displacement u (2*t+1)=0) :
    ∃ W q : ℂ, W≠0 ∧ q^(2*t+1)=1 ∧ q≠1 ∧
      ∀ i, i≤2*t+1 → displacement u i=W*(q^i-1) := by
  have h0 := first 0 (by omega)
  have h1 := first 1 (by omega)
  have positive0 : 0<chordNormSq (u 0) := by rwa [h0]
  have seed : u 0≠0 := by
    intro eq
    norm_num [eq,chordNormSq] at positive0
  have no_period := no_alternating ht (h0.trans h1.symm) positive0 closed
  let q := u 1/u 0
  have steps : ∀ i, i≤2*t → u i=u 0*q^i :=
    (shift_dichotomy u _ L H J positive first second third).resolve_left no_period
  have different : q≠1 := by
    intro one
    apply no_period
    intro i hi
    have left := steps (i+2) hi
    have right := steps i (by omega)
    rw [one,one_pow,mul_one] at left right
    exact left.trans right.symm
  let W := u 0/(q-1)
  have Wpos : W≠0 := div_ne_zero seed (sub_ne_zero.mpr different)
  have form (i : Nat) (hi : i≤2*t+1) : displacement u i=W*(q^i-1) := by
    induction i with
    | zero => simp [displacement]
    | succ i ih =>
      rw [displacement,ih (by omega),steps i (by omega),pow_succ]
      dsimp [W]
      field_simp [sub_ne_zero.mpr different] <;> ring
  have product : W*(q^(2*t+1)-1)=0 := (form _ (by omega)).symm.trans closed
  exact ⟨W,q,Wpos,sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left Wpos),different,form⟩

end Erdos132.OddClosedWalk
#print axioms Erdos132.OddClosedWalk.no_alternating
#print axioms Erdos132.OddClosedWalk.orbit
