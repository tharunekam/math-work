module
prelude
public import CoreRefinePhysicalGrids

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Turn each coarse block's bounded local freezing multiplier into one
complete disjoint cover. The predicate holds at every original point of
every refined cell, at that cell's actual resulting stride. -/
theorem core_disjoint_frozen_row_cover (H r M D J L : Nat) (rp : 0<r) (mp : 0<M) (jp : 0<J)
    (outer : r*M≤H) (inner : D*J≤M) (good : Nat → Nat → Nat → Prop)
    (localStep : ∀ start : Nat, ∃ d, 0<d ∧ d≤D ∧
      ∀ t, t<2*M → ∀ k, k<L → good (start+t*r) (d*r) k) :
    ∃ P : CorePhysicalGrid H, ∀ c, 0<P.stride c ∧ P.stride c≤D*r ∧
      J≤P.length c ∧ P.length c<2*J ∧ (∃ d, 0<d ∧ d≤D ∧ P.stride c=d*r) ∧
      ∀ t : Fin (P.length c), ∀ k, k<L → good (P.put ⟨c,t⟩).val (P.stride c) k := by
  obtain ⟨P,bounds⟩ := core_physical_grid_of_residue H r M rp mp outer
  let d (c : P.Cell) := Classical.choose (localStep (P.start c))
  have selected (c : P.Cell) := Classical.choose_spec (localStep (P.start c))
  have room (c : P.Cell) : d c*J≤P.length c :=
    Nat.le_trans (Nat.mul_le_mul_right J (selected c).2.1) (Nat.le_trans inner (bounds c).2.1)
  let choices (c : P.Cell) := core_physical_grid_of_residue (P.length c) (d c) J (selected c).1 jp (room c)
  let S (c : P.Cell) := Classical.choose (choices c)
  have shape (c : P.Cell) := Classical.choose_spec (choices c)
  refine ⟨P.refine S,?_⟩
  rintro ⟨c,e⟩
  have step : (P.refine S).stride ⟨c,e⟩=d c*r := by
    change (S c).stride e*P.stride c=_
    rw [((shape c) e).1,(bounds c).1]
  refine ⟨step.symm ▸ Nat.mul_pos (selected c).1 rp,
    step.symm ▸ Nat.mul_le_mul_right r (selected c).2.1,((shape c) e).2.1,((shape c) e).2.2,
    ⟨d c,(selected c).1,(selected c).2.1,step⟩,?_⟩
  intro t k hk
  let v := (S c).put ⟨e,t⟩
  have loc : ((P.refine S).put ⟨⟨c,e⟩,t⟩).val=P.start c+v.val*r := by
    change (P.put ⟨c,v⟩).val=P.start c+v.val*r
    rw [P.value c,(bounds c).1]
  rw [loc,step]
  exact (selected c).2.2 v.val (Nat.lt_trans v.isLt (bounds c).2.2) k hk

end E138Regularity.PhysicalProbeSampling
