import FieldTablesDecode
import FieldPairIndices

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def edgeLabel (m : Model) (s t : ℝ) (e : Plane × Plane) : Nat :=
  (m.palette.map (fun z => eval z t)).findIdx (fun v => decide (v=length s e.1 e.2))

private theorem getD_mem {α : Type*} (xs : List α) (d : α) {i : Nat} (hi : i<xs.length) :
    xs.getD i d∈xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih (by simpa using hi))

private theorem index_injective {α : Type*} (xs : List α) (d : α) (nd : xs.Nodup)
    {i j : Nat} (hi : i<xs.length) (hj : j<xs.length)
    (same : xs.getD i d=xs.getD j d) : i=j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨nx,tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        change x=xs.getD j d at same
        exact False.elim (nx (same.symm ▸ getD_mem xs d (by simpa using hj)))
    | succ i =>
      cases j with
      | zero =>
        change xs.getD i d=x at same
        exact False.elim (nx (same ▸ getD_mem xs d (by simpa using hi)))
      | succ j =>
        exact congrArg Nat.succ (ih tail (by simpa using hi) (by simpa using hj) same)

theorem label_iff_range {old : List ℝ} {D y : ℝ} (nd : (old++[D]).Nodup)
    (allowed : y∈old ∨ y=D) (k : Nat) (hk : k≤old.length) :
    old.findIdx (fun v => decide (v=y))=k ↔ y=(old++[D]).getD k 0 := by
  have atLabel := range_get old D y allowed
  have hcap : old.findIdx (fun v => decide (v=y))≤old.length := List.findIdx_le_length
  constructor
  · intro h
    simpa only [h] using atLabel.symm
  · intro h
    apply index_injective (old++[D]) 0 nd _ _ (atLabel.trans h)
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem evaluated_palette {m : Model} {s t : ℝ} {x : Nat → Plane}
    (chart : Chart m s t x) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    {D : ℝ} (fresh : D∉m.palette.map (fun v => eval v t)) :
    ((m.palette.map (fun z => eval z t))++[D]).Nodup := by
  have nd := (FieldQuota.PairIndices.colour_bounds indexed).1
  have old := List.Nodup.map_on (f:=fun v => eval v t)
    (fun u hu v hv => eval_injective chart.root chart.irreducible
      (chart.coefficients u hu) (chart.coefficients v hv)) nd
  apply old.append (by simp)
  intro z hz last
  have eq : z=D := by simpa using last
  exact fresh (eq ▸ hz)

theorem label_iff_distance {m : Model} {s t D : ℝ} {u v : Plane} {d : ℝ}
    (positive : 0<s) (nonneg : 0≤d)
    (nd : ((m.palette.map (fun z => eval z t))++[D]).Nodup)
    (allowed : length s u v∈m.palette.map (fun z => eval z t) ∨ length s u v=D)
    {k : Nat} (hk : k≤m.palette.length)
    (square : d^2=s*((m.palette.map (fun z => eval z t))++[D]).getD k 0) :
    edgeLabel m s t (u,v)=k ↔ dist u v=d := by
  let old := m.palette.map (fun z => eval z t)
  change old.findIdx (fun z => decide (z=length s u v))=k ↔ dist u v=d
  rw [label_iff_range nd allowed k (by simpa [old] using hk)]
  constructor
  · intro h
    apply (sq_eq_sq₀ dist_nonneg nonneg).mp
    change dist u v^2/s=_ at h
    rw [square]
    simpa only [mul_comm s] using (div_eq_iff positive.ne').mp h
  · intro h
    unfold length sqDist
    rw [h,square]
    field_simp [positive.ne']

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.label_iff_range
#print axioms Erdos132.FieldTables.evaluated_palette
#print axioms Erdos132.FieldTables.label_iff_distance
