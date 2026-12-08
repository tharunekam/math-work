import PlanarGram
import Mathlib.Tactic

namespace Erdos132.BinaryMatchingRatio
open Erdos132.PlanarGram
abbrev Mask := Fin 6→Bool

/-- A convenient injection of the six edges of K4 in the original
four-point Cayley–Menger identity. -/
def label {R : Type*} [One R] (t : R) (u : Bool) : R := if u then t else 1

def gram {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  8*a*b*c+2*(a+b-d)*(a+c-e)*(b+c-f)
    -2*a*(b+c-f)^2-2*b*(a+c-e)^2-2*c*(a+b-d)^2

def maskGram {R : Type*} [CommRing R] (t : R) (p : Mask) : R :=
  gram (label t (p 0)) (label t (p 1)) (label t (p 2))
    (label t (p 3)) (label t (p 4)) (label t (p 5))

def potential (t : ℝ) : Prop :=
  t=2 ∨ t=3 ∨ t=2+Real.sqrt 3 ∨ t=(3+Real.sqrt 5)/2

private theorem roots (t : ℝ) (pos : 1<t)
    (q : (t-2)*(t-3)*(t^2-4*t+1)*(t^2-3*t+1)=0) : potential t := by
  rcases mul_eq_zero.mp q with q|q
  · rcases mul_eq_zero.mp q with q|q
    · rcases mul_eq_zero.mp q with q|q
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
      have h : (t-2-Real.sqrt 3)*(t-2+Real.sqrt 3)=0 := by linear_combination q-s
      rcases mul_eq_zero.mp h with h|h
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · have hi : 1<Real.sqrt 3 := by nlinarith only [s,Real.sqrt_nonneg 3]
        linarith
  · have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
    have h : (2*t-3-Real.sqrt 5)*(2*t-3+Real.sqrt 5)=0 := by linear_combination 4*q-s
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · have hi : 1<Real.sqrt 5 := by nlinarith only [s,Real.sqrt_nonneg 5]
      linarith

/-- Every polynomial arising from a four-pin binary mask is one of
these eleven explicit products. The universal proof expands all 64 Boolean masks in the real polynomial identity. -/
def forms {R : Type*} [CommRing R] (t : R) : List R :=
  [4,4*t^3,
   -2*t*(t-3), -2*(t^2-4*t+1), 2*(3*t-1), -2*t^2*(t-3),
   -4*t^2*(t-2), -2*(t+1)*(t^2-3*t+1), -2*t*(t^2-4*t+1), 4*(2*t-1), 2*t*(3*t-1)]

set_option maxHeartbeats 0 in
theorem masks (p : Mask) (t : ℝ) : maskGram t p∈forms t := by
  unfold maskGram
  generalize p 0=b0
  generalize p 1=b1
  generalize p 2=b2
  generalize p 3=b3
  generalize p 4=b4
  generalize p 5=b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [label,if_false,if_true,Bool.false_eq_true,gram,forms,List.mem_cons,
      List.not_mem_nil,or_false] <;> first
    | left; ring
    | right; left; ring
    | right; right; left; ring
    | right; right; right; left; ring
    | right; right; right; right; left; ring
    | right; right; right; right; right; left; ring
    | right; right; right; right; right; right; left; ring
    | right; right; right; right; right; right; right; left; ring
    | right; right; right; right; right; right; right; right; left; ring
    | right; right; right; right; right; right; right; right; right; left; ring
    | right; right; right; right; right; right; right; right; right; right; ring

theorem mask_ratio (p : Mask) (t : ℝ) (pos : 1<t) (zero : maskGram t p=0) : potential t := by
  have h := masks p t
  rw [zero] at h
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at h

  apply roots t pos
  by_contra nz
  have n2 : t-2≠0 := by intro e; simp [e] at nz
  have n3 : t-3≠0 := by intro e; simp [e] at nz
  have q4 : t^2-4*t+1≠0 := by intro e; simp [e] at nz
  have q3 : t^2-3*t+1≠0 := by intro e; simp [e] at nz
  have nt : t≠0 := by linarith
  have np : t+1≠0 := by linarith
  have n3t : 3*t-1≠0 := by linarith
  have n2t : 2*t-1≠0 := by linarith
  have p2 : (-2:ℝ)≠0 := by norm_num
  have p4 : (-4:ℝ)≠0 := by norm_num
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · norm_num at h
  · exact (mul_ne_zero (by norm_num) (pow_ne_zero _ nt)) h.symm
  · exact (mul_ne_zero (mul_ne_zero p2 nt) n3) h.symm
  · exact (mul_ne_zero p2 q4) h.symm
  · exact (mul_ne_zero (by norm_num) n3t) h.symm
  · exact (mul_ne_zero (mul_ne_zero p2 (pow_ne_zero _ nt)) n3) h.symm
  · exact (mul_ne_zero (mul_ne_zero p4 (pow_ne_zero _ nt)) n2) h.symm
  · exact (mul_ne_zero (mul_ne_zero p2 np) q3) h.symm
  · exact (mul_ne_zero (mul_ne_zero p2 nt) q4) h.symm
  · exact (mul_ne_zero (by norm_num) n2t) h.symm
  · exact (mul_ne_zero (mul_ne_zero (by norm_num) nt) n3t) h.symm

/-- Physical signature for four pins. No four-set classification theorem
is needed to force the four candidate ratios. -/
theorem physical_ratio (v : Fin 4→Plane) (t : ℝ) (pos : 1<t)
    (sides : ∀i j : Fin 4,i≠j→sqDist (v i) (v j)=1 ∨ sqDist (v i) (v j)=t) :
    potential t := by
  let z : Fin 6→ℝ := ![sqDist (v 0) (v 1),sqDist (v 0) (v 2),sqDist (v 0) (v 3),
    sqDist (v 1) (v 2),sqDist (v 1) (v 3),sqDist (v 2) (v 3)]
  have cover (k : Fin 6) : z k=1 ∨ z k=t := by
    fin_cases k
    exacts [sides 0 1 (by decide),sides 0 2 (by decide),sides 0 3 (by decide),
      sides 1 2 (by decide),sides 1 3 (by decide),sides 2 3 (by decide)]
  have chooseBit (i : Fin 6) : ∃b : Bool,label t b=z i := by
    rcases cover i with one|hi
    · exact ⟨false,one.symm⟩
    · exact ⟨true,hi.symm⟩
  choose p hp using chooseBit
  apply mask_ratio p t pos
  rw [maskGram,hp 0,hp 1,hp 2,hp 3,hp 4,hp 5]
  have eq := gram_eq_zero (v 0) (v 1) (v 2) (v 3)
  change gram (sqDist (v 0) (v 1)) (sqDist (v 0) (v 2)) (sqDist (v 0) (v 3))
    (sqDist (v 1) (v 2)) (sqDist (v 1) (v 3)) (sqDist (v 2) (v 3))=0
  unfold gramPolynomial at eq
  unfold gram
  linear_combination eq

#print axioms mask_ratio
#print axioms physical_ratio
end Erdos132.BinaryMatchingRatio
