module
prelude
public import CorePhysicalProgressionGrid

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Refine the inherited ordinary height interval separately for each
horizontal cell, with precisely that horizontal stride. Both coordinates
of every original site remain in their own parent intervals. -/
theorem core_inherited_planar_rectangles {H W : Nat} (P : CorePhysicalGrid H)
    (L : Nat) (lp : 0<L) (pos : ∀ c, 0<P.stride c) (room : ∀ c, P.stride c*L≤W) :
    ∃ V : P.Cell → CorePhysicalGrid W,
      (∀ c v, (V c).stride v=P.stride c ∧ L≤(V c).length v ∧ (V c).length v<2*L) ∧
      let R := (c : P.Cell) × Fin (P.length c)
      let Site := (z : R) × ((v : (V z.1).Cell) × Fin ((V z.1).length v))
      let put := fun z : Site => (P.put z.1,(V z.1.1).put z.2)
      let get := fun z : Fin H × Fin W => (⟨P.get z.1,(V (P.get z.1).1).get z.2⟩ : Site)
      (∀ z, get (put z)=z) ∧ ∀ z, put (get z)=z := by
  let choices (c : P.Cell) := core_physical_grid_of_residue W (P.stride c) L (pos c) lp (room c)
  let V (c : P.Cell) := Classical.choose (choices c)
  refine ⟨V,fun c => Classical.choose_spec (choices c),?_⟩
  intro R Site put get
  constructor
  · rintro ⟨a,b⟩
    change (⟨P.get (P.put a),(V (P.get (P.put a)).1).get ((V a.1).put b)⟩ : Site)=⟨a,b⟩
    rw [P.get_put,(V a.1).get_put]
  · rintro ⟨u,v⟩
    change (P.put (P.get u),(V (P.get u).1).put ((V (P.get u).1).get v))=(u,v)
    rw [P.put_get,(V (P.get u).1).put_get]

end E138Regularity.PhysicalProbeSampling
