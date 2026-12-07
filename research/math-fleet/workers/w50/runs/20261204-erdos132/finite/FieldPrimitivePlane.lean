import FieldHomogeneous
import FieldPairIndices

namespace Erdos132.FieldReparam
open Erdos132.FourCoefficient (Closed)
open Erdos132.FieldSpoke (Model Represents edge)
open Erdos132.FieldSpoke.PlaneFrame (Realizes length)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldQuota (digit)
open Erdos132.FieldQuota.PairIndices (offset)

private theorem getD_map {α β : Type*} (xs : List α) (f : α → β) (a : α) (k : Nat) :
    (xs.map f).getD k (f a)=f (xs.getD k a) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- Recover all four physical squared lengths from a single positive base and
the coordinate equations, including the original palette denominator. -/
theorem physical_palette {h : Primitive} {r : Change} {m : Model} {u t Q : ℝ}
    {q : Nat → ℝ} (qpos : 0<Q) (raw : h.check r=true) (vpos : 0<(r.divisor:ℝ))
    (normalized : r.oldPalette.map (eval ((h.leading:ℝ)*u))=
      m.palette.map (fun z => (r.divisor:ℝ)*Erdos132.FourCoefficient.eval z t))
    (measure : ∀ k<4, eval ((h.leading:ℝ)*u) (r.oldPalette.getD k [])*Q=(h.first:ℝ)*q k) :
    let s := Q*(r.divisor:ℝ)/(h.first:ℝ)
    0<s ∧ ∀ k<4, q k=s*Erdos132.FourCoefficient.eval (m.palette.getD k FieldSpoke.zero) t := by
  obtain ⟨_,first,_,_,_,_⟩ := of_decide_eq_true raw
  have pos : 0<(h.first:ℝ) := by exact_mod_cast first
  refine ⟨div_pos (mul_pos qpos vpos) pos,?_⟩
  intro k hk
  have atK := congrArg (fun xs : List ℝ => xs.getD k 0) normalized
  have lhs := getD_map r.oldPalette (eval ((h.leading:ℝ)*u)) [] k
  have rhs := getD_map m.palette (fun z => (r.divisor:ℝ)*Erdos132.FourCoefficient.eval z t) FieldSpoke.zero k
  simp only [eval] at lhs
  simp [FieldSpoke.zero,FourCoefficient.constant,FourCoefficient.eval] at rhs
  rw [lhs,rhs] at atK
  have e := measure k hk
  rw [atK] at e
  field_simp [pos.ne']
  <;> linarith only [e]

/-- The packed old word describes upper-triangular physical squared lengths.
Symmetry and the zero diagonal extend these measurements to the entire ordered
core, as required by every subsequent Gram and spoke calculation. -/
theorem realizes_of_packed_measurements {m : Model} {s t : ℝ} (spos : 0<s)
    (indexed : FieldQuota.PairIndices.paletteOK m=true) (four : m.palette.length=4)
    (closed : ∀ z∈m.palette, Closed m.m z) (x : Nat → Plane) (q : Nat → ℝ)
    (measure : ∀ i j, i<j → j<m.n → sqDist (x i) (x j)=q (digit m.word (offset m.n (i,j))))
    (scale : ∀ k<4, q k=s*Erdos132.FourCoefficient.eval (m.palette.getD k FieldSpoke.zero) t) :
    Realizes m s t x := by
  obtain ⟨_,order,bounds⟩ := FieldQuota.PairIndices.colour_bounds indexed
  have ordered (i j : Nat) (ij : i<j) (jn : j<m.n) :
      Represents m.m t (edge m i j) (length s (x i) (x j)) := by
    let k := digit m.word (offset m.n (i,j))
    have inside : offset m.n (i,j)<m.n*(m.n-1)/2 := by
      apply List.mem_range.mp
      rw [←(of_decide_eq_true order :
        (FieldQuota.PairIndices.pairs m.n).map (offset m.n)=List.range (m.n*(m.n-1)/2))]
      exact List.mem_map.mpr ⟨(i,j),FieldQuota.PairIndices.mem_pairs.mpr ⟨ij,jn⟩,rfl⟩
    have small : k<4 := bounds _ inside
    have fits : k<m.palette.length := by omega
    have mem : m.palette.getD k FieldSpoke.zero∈m.palette := by
      have member : m.palette[k]∈m.palette := List.mem_iff_getElem.mpr ⟨k,fits,rfl⟩
      simpa [List.getD_eq_getElem?_getD,fits] using member
    have word : edge m i j=m.palette.getD k FieldSpoke.zero := by
      simp [edge,ij.ne,min_eq_left ij.le,max_eq_right ij.le,offset,k,digit]
    rw [word]
    refine ⟨closed _ mem,?_⟩
    unfold length
    rw [measure i j ij jn,scale k small]
    field_simp [spos.ne'] <;> ring
  intro i hi j hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ordered i j lt hj
  · subst j
    refine ⟨by simpa [edge,FieldSpoke.zero] using FourCoefficient.constant_closed m.m 0,?_⟩
    simp [edge,FieldSpoke.zero,FourCoefficient.eval,FourCoefficient.constant,length,sqDist]
  · have sym : edge m j i=edge m i j := by
      simp only [edge,if_neg gt.ne,if_neg gt.ne',min_comm j i,max_comm j i]
    have h := ordered j i gt hi
    rw [sym] at h
    simpa only [length,sqDist,dist_comm (x j) (x i)] using h

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.physical_palette
#print axioms Erdos132.FieldReparam.realizes_of_packed_measurements
