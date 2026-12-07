import IntegralReferencePlanes
import IntegralReferenceSound

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum value distance pin)
open Erdos132.IntegralProjection (Model)
open Erdos132.ReflectedSpectrum (System Equation)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.IntegralAnchorGeometry (point metric distance_value)

private theorem digit_lt {i j : Fin 9} (h : i<j) (word : ℕ) :
    digit 9 word i.val j.val =
      (word >>> (3*(i.val*(17-i.val)/2+(j.val-i.val-1))))%8 := by
  have hh : i.val ≤ j.val := Nat.le_of_lt h
  have off : 2*9-i.val-1=17-i.val := by omega
  simp only [digit,Nat.min_eq_left hh,Nat.max_eq_right hh,off]

private theorem old_hit {d : Datum} (h : d.oldEdges=true) {i j : Fin 9} (lt : i<j) :
    d.lengths[digit 9 d.word i.val j.val]? =
      some (distance d (pin d i.val) (pin d j.val)) := by
  have allEdges := (Bool.and_eq_true_iff.mp h).2
  have first := List.all_eq_true.mp allEdges i.val (List.mem_range.mpr i.isLt)
  have pair := List.all_eq_true.mp first j.val (List.mem_range.mpr j.isLt)
  rw [digit_lt lt]
  exact eq_of_beq (by simpa only [if_pos (show i.val<j.val from lt)] using pair)

theorem physical_distance_matrix {s : System} [NeZero s.palette] (m : Model) (d : Datum)
    (size : s.palette=d.lengths.length) (word : s.word=d.word) (edges : d.oldEdges=true)
    {β : ℝ} (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (p : Fin 9 → Plane) (x : Fin s.palette → ℝ)
    (normalized : ∀ i : Fin s.palette,(m.D:ℝ)*x i=x 0*value β (d.lengths.getD i.val default))
    (den : (m.D:ℝ)≠0)
    (pattern : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=s.palette) s.word i j)) :
    ∀ i j : Fin 9,(x 0/(m.D:ℝ))*value β (distance d (pin d i.val) (pin d j.val)) =
      sqDist (p i) (p j) := by
  have upper (i j : Fin 9) (lt : i<j) :
      (x 0/(m.D:ℝ))*value β (distance d (pin d i.val) (pin d j.val))=sqDist (p i) (p j) := by
    let k := digit 9 d.word i.val j.val
    have hit := old_hit edges lt
    obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hit
    let c : Fin s.palette := ⟨k,size.symm ▸ hk⟩
    have cc : colour (k:=s.palette) s.word i j=c := by
      apply Fin.ext
      change digit 9 s.word i.val j.val % s.palette=k
      rw [word,Nat.mod_eq_of_lt c.isLt]
    have known : d.lengths.getD k default=distance d (pin d i.val) (pin d j.val) := by
      rw [List.getD_eq_getElem?_getD]
      change (d.lengths[digit 9 d.word i.val j.val]?).getD default=_
      rw [hit]
      rfl
    rw [pattern i j lt,cc,←known]
    have hval := normalized c
    change (m.D:ℝ)*x c=x 0*value β (d.lengths.getD k default) at hval
    field_simp [den] <;> linear_combination -hval
  intro i j
  rcases lt_trichotomy i j with lt | eq | gt
  · exact upper i j lt
  · subst j
    rw [distance_value d shape]
    simp [Erdos132.FieldTrilateration.distance,Erdos132.FieldTrilateration.norm,
      Erdos132.FieldTrilateration.difference,sqDist]
  · have reversed := upper j i gt
    rw [distance_value d shape] at reversed ⊢
    have swap (a b : ℝ × ℝ) : Erdos132.FieldTrilateration.distance (metric d β) a b =
        Erdos132.FieldTrilateration.distance (metric d β) b a := by
      simp only [Erdos132.FieldTrilateration.distance,Erdos132.FieldTrilateration.norm,
        Erdos132.FieldTrilateration.difference]
      ring
    rw [swap]
    exact reversed.trans (congrArg (fun t : ℝ => t^2) (dist_comm (p j) (p i)))

theorem realized_chart (s : System) [NeZero s.palette] (m : Model) (old : List Poly)
    (d : Datum) (c : Pins) (w : List (ℕ × ℤ)) (same : consistent s m old d c=true)
    (hk : s.palette≤8) (sys : s.checkedAt 9=true) (forms : m.checked old w=true)
    (edges : d.oldEdges=true) (p : Fin 9 → Plane) (x : Fin s.palette → ℝ)
    (inj : Function.Injective x) (nz : ∀i,x i≠0)
    (pattern : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=s.palette) s.word i j)) :
    ∃ β unitScale : ℝ, Irrational β ∧ β^2=(d.trace:ℝ)*β+d.constant ∧ unitScale≠0 ∧
      ∃ X : Plane → ℝ × ℝ, (∀ i : Fin 9,X (p i)=point β (pin d i.val)) ∧
        ∀ a b,Erdos132.FieldTrilateration.distance
          (Erdos132.PlanarModelTransfer.scaleForm unitScale (metric d β)) (X a) (X b)=sqDist a b := by
  have allData : c.correct d=true ∧ s.palette=d.lengths.length ∧ s.word=d.word ∧
      m.lengths=d.lengths ∧ m.trace=d.trace ∧ m.constantTerm=d.constant ∧
      old=s.equations.map Equation.target ∧ d.trace^2+4*d.constant∈discriminants := by
    simpa [consistent,and_assoc] using same
  obtain ⟨pins,size,word,_⟩ := allData
  obtain ⟨β,irr,shape,normalized⟩ := realized s m old d c w same hk sys forms p x inj nz pattern
  have pos : 0<m.D := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp forms).1).1
  have den : (m.D:ℝ)≠0 := by exact_mod_cast pos.ne'
  have scale := div_ne_zero (nz 0) den
  have pairs := physical_distance_matrix m d size word edges shape p x normalized den pattern
  exact ⟨β,x 0/(m.D:ℝ),irr,shape,scale,model_coordinates d c pins irr shape scale p pairs⟩

end Erdos132.IntegralReference
#print axioms Erdos132.IntegralReference.physical_distance_matrix
#print axioms Erdos132.IntegralReference.realized_chart
