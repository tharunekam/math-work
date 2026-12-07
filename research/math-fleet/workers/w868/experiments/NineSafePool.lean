import W868Draft.NineCoreAttachments
import W868Draft.CoverSearchSound

namespace W868.NineCover

abbrev LegalAttachment (K : SimpleGraph (Fin 9)) := {N : Finset (Fin 9) // Admissible K N}

def Blocks (N : Finset (Fin 9)) (f : Fin 9 → Fin 4) : Prop :=
  ∀ c : Fin 4, ∃ i ∈ N, f i = c

def ProperPool (K : SimpleGraph (Fin 9)) (f : Fin 9 → Fin 4) : Prop :=
  ∀ i j, K.Adj i j → f i ≠ f j

theorem cost_of_blocking {N : Finset (Fin 9)} {f : Fin 9 → Fin 4}
    (hit : Blocks N f) : 4 ≤ N.card := by
  classical
  have surj : N.image f = Finset.univ := by
    ext c
    simp only [Finset.mem_univ,iff_true]
    exact Finset.mem_image.mpr (hit c)
  calc
    4 = (Finset.univ : Finset (Fin 4)).card := by decide
    _ = (N.image f).card := congrArg Finset.card surj.symm
    _ ≤ N.card := Finset.card_image_le

/-- The exact interface between the abstract certificate rules and the
finite hypothesis consumed by the graph-theoretic reduction. -/
theorem positive_nine_of_safe
    (verified : ∀ K : SimpleGraph (Fin 9), K.CliqueFree 4 → Nat.card K.edgeSet ≤ 28 →
      W868.CoverSearch.SafePool
        (fun a : LegalAttachment K => a.val.card)
        (fun a f => Blocks a.val f) (ProperPool K) (28 - Nat.card K.edgeSet)) :
    PositiveNine := by
  intro K L hK allowed budget
  have rem : Nat.card K.edgeSet ≤ 28 := by omega
  have lift (xs : List (Finset (Fin 9))) (okay : ∀ s ∈ xs, Admissible K s) :
      ∃ ys : List (LegalAttachment K), ys.map (fun a => a.val) = xs := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons s xs ih =>
      obtain ⟨ys,eq⟩ := ih (fun a h => okay a (List.mem_cons_of_mem _ h))
      exact ⟨⟨s,okay s List.mem_cons_self⟩ :: ys,congrArg (List.cons s) eq⟩
  obtain ⟨ys,eq⟩ := lift L allowed
  have cost : (ys.map (fun a => a.val.card)).sum = (L.map Finset.card).sum := by
    rw [←eq,List.map_map]
    rfl
  have fits : (ys.map (fun a => a.val.card)).sum ≤ 28 - Nat.card K.edgeSet := by
    rw [cost]
    omega
  obtain ⟨f,proper,clear⟩ := verified K hK rem ys fits
  refine ⟨f,proper,?_⟩
  intro N member
  rw [←eq] at member
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp member
  by_contra fail
  apply clear s inside
  intro c
  by_contra absent
  exact fail ⟨c,fun i hi h => absent ⟨i,hi,h⟩⟩

end W868.NineCover

#print axioms W868.NineCover.cost_of_blocking
#print axioms W868.NineCover.positive_nine_of_safe
