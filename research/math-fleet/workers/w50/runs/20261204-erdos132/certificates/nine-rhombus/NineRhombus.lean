import RhombusPolarization

namespace Erdos132.NineRhombus

open Erdos132.RhombusPolarization (Plane same_midpoint polarization)
open scoped Classical

abbrev Site := Fin 9

/-- Upper-triangle octal words take lexicographically ordered edges, with
the first edge in the least significant digit. Eight denotes the diagonal. -/
def key (w : ℕ) (i j : Site) : ℕ :=
  if i=j then 8 else
    let a := min i.val j.val
    let b := max i.val j.val
    w / 8^(a*(17-a)/2+(b-a-1))%8

def Realizes (w : ℕ) (f : Site ↪ Plane) (v : ℕ → ℝ) : Prop :=
  ∀ i j, dist (f i) (f j)^2 = v (key w i j)

theorem of_distances {w : ℕ} (f : Site ↪ Plane) (v : ℕ → ℝ) (zero : v 8=0)
    (measured : ∀ i j : Site, i<j → dist (f i) (f j)^2=v (key w i j)) :
    Realizes w f v := by
  intro i j
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact measured i j lt
  · simp [key,zero]
  · have symmetric : key w i j=key w j i := by
      simp only [key,if_neg gt.ne,if_neg gt.ne',min_comm i.val j.val,max_comm i.val j.val]
    rw [symmetric,dist_comm (f i) (f j)]
    exact measured j i gt

theorem diagonal {w : ℕ} {f : Site ↪ Plane} {v : ℕ → ℝ} (measure : Realizes w f v) :
    v 8=0 := by simpa [key] using (measure 0 0).symm

structure Frame where
  a : Site
  b : Site
  c : Site
  d : Site
  pin : Site
deriving Repr, DecidableEq

def EqualCrossEdges (w : ℕ) (q : Frame) : Prop :=
  q.a≠q.b ∧ q.c≠q.d ∧ key w q.c q.a=key w q.c q.b ∧
  key w q.c q.a=key w q.d q.a ∧ key w q.c q.a=key w q.d q.b

instance (w : ℕ) (q : Frame) : Decidable (EqualCrossEdges w q) := by
  unfold EqualCrossEdges
  infer_instance

/-- Use the first endpoint of the first diagonal as the comparison pin.
This removes one of the squared-distance variables from the right side. -/
theorem row {w : ℕ} {f : Site ↪ Plane} {v : ℕ → ℝ} (real : Realizes w f v)
    (q : Frame) (cert : EqualCrossEdges w q) :
    v (key w q.a q.pin)+v (key w q.b q.pin)-v (key w q.c q.pin)-v (key w q.d q.pin) =
    v (key w q.a q.a)+v (key w q.b q.a)-v (key w q.c q.a)-v (key w q.d q.a) := by
  obtain ⟨ab,cd,cb,da,db⟩ := cert
  have agree {i j : Site} (same : key w q.c q.a=key w i j) :
      dist (f i) (f j)=dist (f q.c) (f q.a) := by
    have sq : dist (f i) (f j)^2=dist (f q.c) (f q.a)^2 := by
      rw [real i j,real q.c q.a,same]
    simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt sq
  have mid := same_midpoint (fun e => ab (f.injective e)) (fun e => cd (f.injective e))
    rfl (agree cb) (agree da) (agree db)
  simpa only [real q.a q.pin,real q.b q.pin,real q.c q.pin,real q.d q.pin,
    real q.a q.a,real q.b q.a,real q.c q.a,real q.d q.a] using polarization mid (f q.pin) (f q.a)

def Agrees (v : ℕ → ℝ) (ratios : List ℤ) : Prop :=
  ∀ i : Fin ratios.length, (ratios.getD 0 0 : ℝ)*v i.val = (ratios.getD i.val 0 : ℝ)*v 0

end Erdos132.NineRhombus
#print axioms Erdos132.NineRhombus.of_distances
#print axioms Erdos132.NineRhombus.row
