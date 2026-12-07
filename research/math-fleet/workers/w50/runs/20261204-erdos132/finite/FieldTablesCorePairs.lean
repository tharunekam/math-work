import FieldTablesLabels
import FieldQuotaEnumerated

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldQuota (digit)
open Erdos132.FieldQuota.PairIndices (pairs offset)

private theorem core_mem {n i j : Nat} :
    (i,j)∈pairs n ↔ i<j ∧ j<n := by
  constructor
  · intro h
    obtain ⟨a,_,t⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨bn,ab⟩ := List.mem_filter.mp hb
    exact ⟨of_decide_eq_true ab,List.mem_range.mp bn⟩
  · rintro ⟨ij,jn⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨j,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr jn,decide_eq_true ij⟩

private theorem map_at {α β : Type*} (xs : List α) (f : α → β) (a : α) (b : β)
    {i : Nat} (hi : i<xs.length) : (xs.map f).getD i b=f (xs.getD i a) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ _ => exact ih (by simpa using hi)

private theorem append_at {α : Type*} (xs ys : List α) (d : α)
    {i : Nat} (hi : i<xs.length) : (xs++ys).getD i d=xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ _ => exact ih (by simpa using hi)

theorem core_digit {m : Model} {s t D : ℝ} {x : Nat → Plane}
    (chart : Chart m s t x) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (fresh : D∉m.palette.map (fun z => eval z t)) {i j : Nat} (ij : i<j) (jn : j<m.n) :
    edgeLabel m s t (x i,x j)=digit m.word (offset m.n (i,j)) := by
  let old := m.palette.map (fun z => eval z t)
  let k := digit m.word (offset m.n (i,j))
  obtain ⟨_,ordered,bounds⟩ := FieldQuota.PairIndices.colour_bounds indexed
  have packed : (pairs m.n).map (offset m.n)=List.range (m.n*(m.n-1)/2) :=
    of_decide_eq_true ordered
  have inside : offset m.n (i,j)<m.n*(m.n-1)/2 := by
    apply List.mem_range.mp
    rw [←packed]
    exact List.mem_map.mpr ⟨(i,j),core_mem.mpr ⟨ij,jn⟩,rfl⟩
  have small : k<4 := bounds _ inside
  have four : m.palette.length=4 := by
    have h := chart.checked
    unfold FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have hidx : k<m.palette.length := by omega
  have hlen : k<old.length := by simpa [old] using hidx
  have field : FieldSpoke.edge m i j=m.palette.getD k FieldSpoke.zero := by
    simp [FieldSpoke.edge,ij.ne,min_eq_left ij.le,max_eq_right ij.le,offset,k,digit]
  have physical := (chart.realizes i (by omega) j jn).2
  rw [field] at physical
  have oldat : old.getD k 0=length s (x i) (x j) :=
    (map_at m.palette (fun z => eval z t) FieldSpoke.zero 0 hidx).trans physical
  have member : length s (x i) (x j)∈old := by
    rw [←oldat]
    have retrieved : old[k]∈old := List.mem_iff_getElem.mpr ⟨k,hlen,rfl⟩
    simpa [List.getD_eq_getElem?_getD,hlen] using retrieved
  apply (label_iff_range (evaluated_palette chart indexed fresh) (Or.inl member) k hlen.le).2
  exact oldat.symm.trans (append_at old [D] 0 hlen).symm

theorem original_core_colours {m : Model} {s t D : ℝ} {x : Nat → Plane}
    (chart : Chart m s t x) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (fresh : D∉m.palette.map (fun z => eval z t)) :
    (pairs m.n).map (fun e => edgeLabel m s t (x e.1,x e.2)) =
      FieldQuota.digits m.word (m.n*(m.n-1)/2) := by
  calc
    _ = (pairs m.n).map (fun e => digit m.word (offset m.n e)) := by
      apply List.map_congr_left
      rintro ⟨i,j⟩ h
      obtain ⟨ij,jn⟩ := core_mem.mp h
      exact core_digit chart indexed fresh ij jn
    _ = _ := FieldQuota.PairIndices.digits_in_order m.n m.word
      (FieldQuota.PairIndices.colour_bounds indexed).2.1

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.core_digit
#print axioms Erdos132.FieldTables.original_core_colours
