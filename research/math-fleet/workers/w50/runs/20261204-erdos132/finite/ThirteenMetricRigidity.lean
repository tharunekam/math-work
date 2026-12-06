import PhysicalRareRanks
import ThirteenOrbitGeometry

namespace Erdos132.ThirteenMetricRigidity

open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.RhombusPolarization (Realizes Agrees key)
open Erdos132.RigidRareRanks (records)

private def anchor (r : ℕ × List ℕ) : Bool := decide (0 < r.2.getD 0 0 ∧ key r.1 0 1 = 0)
set_option maxRecDepth 75000 in
set_option maxHeartbeats 10000000 in
private theorem anchors : records.all anchor = true := by decide +kernel

/-- The complete labelled metric, including all 78 edges, is proportional
for any two physical realizations of a calibrated positive palette. -/
theorem proportional {w : ℕ} {marks : List ℕ} (listed : (w,marks) ∈ records)
    (calibrated : ∀ (f : Vertex ↪ Plane) (v : ℕ → ℝ), Realizes w f v → Agrees v marks)
    (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code w e = code w h ↔ radius f e = radius f h)
    (pg : ∀ e h : Edge, code w e = code w h ↔ radius g e = radius g h) :
    ∃ s : ℝ, 0 < s ∧ ∀ i j : Vertex, dist (f i) (f j) = s * dist (g i) (g j) := by
  obtain ⟨lf,mf⟩ := Erdos132.EqualityPattern.palette_of_pattern w f pf
  obtain ⟨lg,mg⟩ := Erdos132.EqualityPattern.palette_of_pattern w g pg
  obtain ⟨v,a,_⟩ := Erdos132.RhombusPolarization.from_palette f lf
    (fun i j before => mf ⟨(i,j),before⟩)
  obtain ⟨z,b,_⟩ := Erdos132.RhombusPolarization.from_palette g lg
    (fun i j before => mg ⟨(i,j),before⟩)
  have marksOk : 0 < marks.getD 0 0 ∧ key w 0 1 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp anchors (w,marks) listed)
  have va := a 0 1
  have vb := b 0 1
  rw [marksOk.2] at va vb
  have pv : 0 < v 0 := va ▸ sq_pos_of_pos (dist_pos.mpr (f.injective.ne (by decide)))
  have pz : 0 < z 0 := vb ▸ sq_pos_of_pos (dist_pos.mpr (g.injective.ne (by decide)))
  have denominator : (0 : ℝ) < (marks.getD 0 0 : ℝ) := by exact_mod_cast marksOk.1
  have ratio (k : Fin marks.length) : v k.val = (v 0/z 0)*z k.val := by
    have h1 := calibrated f v a k
    have h2 := calibrated g z b k
    have identity : v k.val*z 0 = v 0*z k.val := by
      apply mul_left_cancel₀ denominator.ne'
      linear_combination (z 0)*h1 - (v 0)*h2
    field_simp [pz.ne'] <;> nlinarith only [identity]
  have ascending (i j : Vertex) (before : i < j) :
      dist (f i) (f j) = Real.sqrt (v 0/z 0)*dist (g i) (g j) := by
    have same : key w i j = colour w i j := by
      simp only [key,if_neg before.ne,min_eq_left before.le,max_eq_right before.le]
    have inside : key w i j < marks.length :=
      by rw [same]; exact Erdos132.RigidRareRanks.bounded listed before
    have squares : (dist (f i) (f j))^2 = (v 0/z 0)*(dist (g i) (g j))^2 :=
      (a i j).trans ((ratio ⟨_,inside⟩).trans (congrArg (fun x : ℝ => (v 0/z 0)*x) (b i j).symm))
    simpa only [Real.sqrt_mul (div_pos pv pz).le,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt squares
  refine ⟨Real.sqrt (v 0/z 0),Real.sqrt_pos.mpr (div_pos pv pz),?_⟩
  intro i j
  rcases lt_trichotomy i j with before | eq | after
  · exact ascending i j before
  · simp [eq]
  · simpa only [dist_comm (f j) (f i),dist_comm (g j) (g i)] using ascending j i after

/-- The labelled plane metrics are rigid up to one scale for the 322
triangular classes in the catalogue. The three regular classes are omitted. -/
theorem triangular (i : Fin 325) (n151 : i ≠ 151) (n213 : i ≠ 213) (n214 : i ≠ 214)
    (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code (representative i) e = code (representative i) h ↔ radius f e = radius f h)
    (pg : ∀ e h : Edge, code (representative i) e = code (representative i) h ↔ radius g e = radius g h) :
    ∃ s : ℝ, 0 < s ∧ ∀ a b : Vertex, dist (f a) (f b) = s*dist (g a) (g b) := by
  by_cases special : i = 124
  · subst i
    exact proportional (marks:=[3,1,4,7,9,12,13]) (by simp [records])
      Erdos132.ThirteenExceptionalPencils.orbit124 f g pf pg
  obtain ⟨marks,m⟩ := Erdos132.ThirteenFullRigidity.classified i special n151 n213 n214
  apply proportional (marks:=marks) _ (fun a b h => Erdos132.ThirteenFullRigidity.calibrated m a b h) f g pf pg
  simp only [records,List.mem_cons]
  exact Or.inr (Or.inr (Or.inr (Or.inr m)))

end Erdos132.ThirteenMetricRigidity
#print axioms Erdos132.ThirteenMetricRigidity.proportional
#print axioms Erdos132.ThirteenMetricRigidity.triangular
