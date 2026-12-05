module
public import ProjectionGroup
public section
namespace Erdos132.Coverage.ProjectionRegions
open Erdos132.Coverage Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProjectionGroup
open Erdos132.Coverage.ProjectionCell

/-- An ordered old-site subset together with a renaming from canonical
to actual edge colours. A local profile then specifies a cylinder. -/
structure Layout (k : Nat) where
  position : Fin k → Fin 6
  toRaw : Fin 4 → Fin 4

@[expose] def decoded (k order palette : Nat) : Layout k :=
  ⟨fun i => ⟨((order >>> (3*i.val)) % 8) % 6,Nat.mod_lt _ (by decide)⟩,
   fun c => digit palette c.val⟩

@[expose] def required {k : Nat} (layout : Layout k) (y : Nat) : List Feature :=
  (List.finRange k).map fun i => ⟨layout.position i,layout.toRaw (digit y i.val)⟩

@[expose] def region (g : Group) (layout : Layout g.signature.k)
    (n : Nat) (col : Feature → Nat) : Nat :=
  unionMask (fun c => support n col (required layout (value c))) g.cells

theorem matching_digits {k n j y : Nat} {profiles : Nat → Nat} (l : Layout k)
    (hit : (support n (column profiles n) (required l y)).testBit j = true) (i : Fin k) :
    digit (profiles j) (l.position i).val = l.toRaw (digit y i.val) := by
  exact support_sound _ hit ⟨l.position i,l.toRaw (digit y i.val)⟩
    (List.mem_map.mpr ⟨i,by simp,rfl⟩)

/-- One cylinder-mask hit supplies both the actual obstruction and every
literal-colour agreement needed to place it into the ambient graph. -/
theorem hit_checked (g : Group) (h : good g=true) (l : Layout g.signature.k)
    (n j : Nat) (profiles : Nat → Nat)
    (hit : (region g l n (column profiles n)).testBit j=true) :
    ∃ c ∈ g.cells, check c=true ∧ key c=g.signature ∧
      ∀ i : Fin g.signature.k, digit (profiles j) (l.position i).val =
        l.toRaw (digit (value c) i.val) := by
  obtain ⟨c,mem,hc⟩ := hit_of_union _ g.cells j hit
  obtain ⟨checked,signature⟩ :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 c mem)
  exact ⟨c,mem,checked,(sameKey_iff _ _).mp signature,matching_digits l hc⟩

end Erdos132.Coverage.ProjectionRegions
#print axioms Erdos132.Coverage.ProjectionRegions.hit_checked
