import DiameterFrame
import WalkDisplacement

namespace Erdos132.OrientedEqualTurns

open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.DiameterFrame (dot det)
open Erdos132.PuncturedWalk (displacement)

private theorem magnitude (a b : ℂ) :
    (dot a b)^2+(det a b)^2=chordNormSq a*chordNormSq b := by
  simp only [dot,det,chordNormSq]
  ring

private theorem restore (a b : ℂ) :
    (chordNormSq a : ℂ)*b=a*(⟨dot a b,det a b⟩ : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,dot,det,chordNormSq] <;> ring

/-- Equal lengths, equal adjacent two-step chords and the orientation select
a single complex multiplier, independent of the initial edge vector. -/
theorem same_turn {a b u v : ℂ} {L H : ℝ} (pos : 0<L)
    (sa : chordNormSq a=L) (sb : chordNormSq b=L) (su : chordNormSq u=L) (sv : chordNormSq v=L)
    (ab : chordNormSq (a+b)=H) (uv : chordNormSq (u+v)=H) (left : 0<det a b) (right : 0<det u v) :
    a*v=u*b := by
  have dots : dot a b=dot u v := by
    simp only [dot,chordNormSq,Complex.add_re,Complex.add_im] at *
    nlinarith
  have p:=magnitude a b
  have q:=magnitude u v
  rw [sa,sb,dots] at p
  rw [su,sv] at q
  have squares : (det a b)^2=(det u v)^2 := by linarith
  have eq : det a b=det u v := by
    have fact : (det a b - det u v)*(det a b + det u v)=0 := by nlinarith [squares]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (ne_of_gt (add_pos left right)))
  have scaled : (L:ℂ)*(a*v)=(L:ℂ)*(u*b) := by
    have ha:=restore a b
    have hu:=restore u v
    rw [sa,dots,eq] at ha
    rw [su] at hu
    calc
      (L:ℂ)*(a*v)=a*((L:ℂ)*v) := by ring
      _=u*(a*(⟨dot u v,det u v⟩ : ℂ)) := by rw [hu]; ring
      _=(L:ℂ)*(u*b) := by rw [←ha]; ring
  exact mul_left_cancel₀ (show (L:ℂ)≠0 by exact_mod_cast pos.ne') scaled

/-- An equilateral closed walk whose internal signed turns agree is a regular
orbit even when the angle between the last and first edge has been left free. -/
theorem closed_open_chain {n : Nat} (two : 2≤n) (u : Nat → ℂ) (L H : ℝ) (pos : 0<L)
    (first : ∀i,i<n → chordNormSq (u i)=L)
    (second : ∀i,i+1<n → chordNormSq (u i+u (i+1))=H)
    (oriented : ∀i,i+1<n → 0<det (u i) (u (i+1)))
    (closed : displacement u n=0) :
    ∃ W q : ℂ,W≠0 ∧ q^n=1 ∧ q≠1 ∧
      ∀i,i≤n → displacement u i=W*(q^i-1) := by
  have s0:=first 0 (by omega)
  have s1:=first 1 (by omega)
  have nz : u 0≠0 := by
    intro e
    simp [e,chordNormSq] at s0
    linarith
  let q:=u 1/u 0
  have follows (i : Nat) (h : i+1<n) : u (i+1)=u i*q := by
    have eq:=same_turn pos s0 s1 (first i (by omega)) (first (i+1) h)
      (second 0 (by omega)) (second i h) (oriented 0 (by omega)) (oriented i h)
    dsimp [q]
    field_simp [nz]
    linear_combination eq
  have allEdges (i : Nat) (h : i<n) : u i=u 0*q^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [follows i h,ih (by omega),pow_succ]; ring
  have different : q≠1 := by
    intro same
    have eq:=follows 0 (by omega)
    rw [same,mul_one] at eq
    have positive:=oriented 0 (by omega)
    rw [eq] at positive
    have flat : det (u 0) (u 0)=0 := by unfold det; ring
    rw [flat] at positive
    exact (lt_irrefl 0) positive
  let W:=u 0/(q-1)
  have wne : W≠0 := div_ne_zero nz (sub_ne_zero.mpr different)
  have form (i : Nat) (hi : i≤n) : displacement u i=W*(q^i-1) := by
    induction i with
    | zero => simp [displacement]
    | succ i ih =>
      rw [displacement,ih (by omega),allEdges i (by omega),pow_succ]
      dsimp [W]
      field_simp [sub_ne_zero.mpr different] <;> ring
  have zero : W*(q^n-1)=0 := (form n (le_refl _)).symm.trans closed
  exact ⟨W,q,wne,sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left wne),different,form⟩

end Erdos132.OrientedEqualTurns
#print axioms Erdos132.OrientedEqualTurns.same_turn
#print axioms Erdos132.OrientedEqualTurns.closed_open_chain
