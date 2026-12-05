module
public import ProjectionGroup
public import ProjectionChange
public import ProjectionCoordinates
public section
namespace Erdos132.Coverage.ProjectionAdapter
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileProjection
open Erdos132.Coverage.ProjectionChange Erdos132.Coverage.ProjectionCoordinates
open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup

structure Adapter where
  k : Nat
  pair : Bool
  sourceBase : Nat
  sourceFirst : Nat
  sourceShade : Fin 4
  targetBase : Nat
  targetFirst : Nat
  targetShade : Fin 4
  order : Nat
  palette : Nat

@[expose] def pick (a : Adapter) (i : Fin a.k) : Fin a.k :=
  ⟨((a.order >>> (3*i.val)) % 8)%a.k,Nat.mod_lt _ (by have := i.isLt; omega)⟩

@[expose] def forward (a : Adapter) (c : Fin 4) : Fin 4 := digit a.palette c.val
@[expose] def inverse (a : Adapter) (c : Fin 4) : Fin 4 :=
  if forward a 0=c then 0 else if forward a 1=c then 1 else if forward a 2=c then 2 else 3

@[expose] def recode (a : Adapter) (y : Nat) : Nat := remap (pick a) (forward a) y

@[expose] def Valid (a : Adapter) : Prop :=
  (∀ i j, pick a i=pick a j → i=j) ∧
  (∀ c, inverse a (forward a c)=c) ∧ (∀ c, forward a (inverse a c)=c) ∧
  (∀ i j : Fin a.k, i≠j → forward a (inherited a.k a.sourceBase (pick a i) (pick a j)) =
    inherited a.k a.targetBase i j) ∧
  (a.pair=true → recode a a.sourceFirst=a.targetFirst ∧ forward a a.sourceShade=a.targetShade)

instance (a : Adapter) : Decidable (Valid a) := by
  unfold Valid
  infer_instance

@[expose] def raw (a : Adapter) (y : Nat) : Cell :=
  ⟨a.k,a.pair,a.sourceBase,if a.pair then a.sourceFirst else y,y,a.sourceShade,0⟩

@[expose] def canonical (a : Adapter) (z : Nat) : Cell :=
  ⟨a.k,a.pair,a.targetBase,if a.pair then a.targetFirst else z,z,a.targetShade,0⟩

@[expose] def arity (a : Adapter) : Nat := if a.pair then 2 else 1

theorem row_recode (a : Adapter) (h : Valid a) (y : Nat) (v : Fin (arity a)) :
    recode a (row (raw a y) v) = row (canonical a (recode a y)) v := by
  by_cases b : a.pair=true <;> by_cases v0 : v.val=0
  · simpa [row,raw,canonical,b,v0] using (h.2.2.2.2 b).1
  · simp [row,raw,canonical,b,v0]
  · simp [row,raw,canonical,b,v0]
  · simp [row,raw,canonical,b,v0]

/-- A verified adapter pulls an entire symbolic mask back to its raw base
and first profile. It serves every value of the final profile. -/
theorem embeds_canonical (a : Adapter) (h : Valid a) (y : Nat) :
    Embeds (graph (canonical a (recode a y))) (graph (raw a y)) := by
  refine embed_of_relabelling (k:=a.k) (t:=arity a)
    (graph (canonical a (recode a y))) (graph (raw a y))
    (symmetric (canonical a (recode a y))) (symmetric (raw a y))
    (pick a) h.1 (forward a) (inverse a) ?_ h.2.1 ?_ ?_ ?_
  · intro c d eq
    simpa only [h.2.2.1] using congrArg (forward a) eq
  · intro i j ne
    exact (congrArg (forward a) (old_edge (raw a y) (pick a i) (pick a j))).trans
      ((h.2.2.2.1 i j ne).trans (old_edge (canonical a (recode a y)) i j).symm)
  · intro v
    change encodeRow a.k _ = encodeRow a.k _
    apply congrArg (encodeRow a.k)
    funext i
    calc
      forward a (digit (projected (k:=a.k) (t:=arity a) (graph (raw a y)) v) (pick a i).val) =
          forward a (digit (row (raw a y) v) (pick a i).val) :=
        congrArg (forward a) (projected_digit (raw a y) v (pick a i))
      _ = digit (recode a (row (raw a y) v)) i.val :=
        (digit_remap (pick a) (forward a) _ i).symm
      _ = digit (row (canonical a (recode a y)) v) i.val :=
        congrArg (fun w => digit w i.val) (row_recode a h y v)
      _ = graph (canonical a (recode a y)) (old i) (fresh v) :=
        (incoming_edge (canonical a (recode a y)) i v).symm
  · intro u v ne
    by_cases b : a.pair=true
    · exact (congrArg (forward a) (mutual_edge (raw a y) u v)).trans
        ((h.2.2.2.2 b).2.trans (mutual_edge (canonical a (recode a y)) u v).symm)
    · have hu := u.isLt
      have hv := v.isLt
      change u.val < arity a at hu
      change v.val < arity a at hv
      simp [arity,b] at hu hv
      exact False.elim (ne (Fin.ext (by omega)))

theorem checked_flatten (pages : List (List Adapter))
    (h : pages.all (fun p => p.all (fun a => decide (Valid a))) = true) :
    pages.flatten.all (fun a => decide (Valid a)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp ha
  exact List.all_eq_true.mp (List.all_eq_true.mp h p hp) a mem

end Erdos132.Coverage.ProjectionAdapter
#print axioms Erdos132.Coverage.ProjectionAdapter.row_recode
#print axioms Erdos132.Coverage.ProjectionAdapter.embeds_canonical
