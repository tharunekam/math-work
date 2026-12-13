import Ray
import Mathlib.Combinatorics.SimpleGraph.Clique
import FormalConjectures.ErdosProblems.«601»

/-! Star graphs as rayless witnesses for successor-order obstructions. -/

namespace OrdinalRay

open Ordinal SimpleGraph Set

/-- A graph whose every edge meets a prescribed vertex has no infinite
simple path. The first and the third edges would repeat that vertex. -/
theorem no_ray_if_every_edge_meets {V : Type*} (G : SimpleGraph V) (c : V)
    (meets : ∀ x y, G.Adj x y → x = c ∨ y = c) : ¬ HasRay G := by
  rintro ⟨f, inj, edges⟩
  rcases meets _ _ (edges 0) with h0 | h1 <;>
    rcases meets _ _ (edges 2) with h2 | h3
  · exact (by decide : (0 : ℕ) ≠ 2) (inj (h0.trans h2.symm))
  · exact (by decide : (0 : ℕ) ≠ 3) (inj (h0.trans h3.symm))
  · exact (by decide : (1 : ℕ) ≠ 2) (inj (h1.trans h2.symm))
  · exact (by decide : (1 : ℕ) ≠ 3) (inj (h1.trans h3.symm))

/-- Every nontrivial successor ordinal fails the registered partition
relation. A star centered at its last point witnesses failure. -/
theorem not_at_nontrivial_successor (α : Ordinal.{0}) (pos : 0 < α) :
    ¬ Erdos601.HasPathOrIndepSetOfType (Order.succ α) := by
  let V := (Order.succ α).ToType
  let r := fun x y : V => x < y
  have cut : α < Ordinal.type r := (Order.lt_succ α).trans_eq (Ordinal.type_toType _).symm
  let c : V := Ordinal.enum r ⟨α, cut⟩
  have hc : Ordinal.typein r c = α := Ordinal.typein_enum r cut
  have last (x : V) : x ≤ c := by
    apply (Ordinal.typein_le_typein' _).mp
    change Ordinal.typein r x ≤ Ordinal.typein r c
    rw [hc]
    exact Order.lt_succ_iff.mp (Ordinal.typein_lt_self x)
  let G : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ (x = c ∨ y = c)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  intro good
  rcases good G with path | ⟨S, independent, full⟩
  · exact no_ray_if_every_edge_meets G c (fun _ _ h => h.2) path
  · by_cases inside : c ∈ S
    · have only (x : S) : x.val = c := by
        by_contra diff
        exact (isIndepSet_iff G).mp independent x.property inside diff ⟨diff, Or.inr rfl⟩
      let : Nonempty S := ⟨⟨c, inside⟩⟩
      let : Subsingleton S := ⟨fun x y => Subtype.ext ((only x).trans (only y).symm)⟩
      have one : typeLT S = 1 := Ordinal.type_eq_one_of_unique _
      have smaller : (1 : Ordinal.{0}) < Order.succ α :=
        (Order.one_le_iff_ne_zero.mpr pos.ne').trans_lt (Order.lt_succ α)
      exact smaller.ne (one.symm.trans full)
    · have incl (x : S) : x.val ∈ Set.Iio c := (last x).lt_of_ne (fun e => inside (e ▸ x.property))
      let f : S → Set.Iio c := fun x => ⟨x.val, incl x⟩
      have mono : StrictMono f := fun _ _ h => h
      have bounded : typeLT S ≤ α := (RelEmbedding.ofMonotone f (fun _ _ h => mono h)).ordinal_type_le.trans_eq
        ((Ordinal.type_Iio_lt c).trans hc)
      exact (Order.lt_succ α).not_ge (full ▸ bounded)

end OrdinalRay

#print axioms OrdinalRay.no_ray_if_every_edge_meets
#print axioms OrdinalRay.not_at_nontrivial_successor
