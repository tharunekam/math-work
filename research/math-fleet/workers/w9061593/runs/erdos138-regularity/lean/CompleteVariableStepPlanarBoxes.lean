import ComposeOrdinaryAPPartitions
import FullCyclicGridPartition

open E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The vertical partition is allowed to depend on the actual horizontal
cell. Its terminal remainder is absorbed. Every original planar point has
a unique pair of horizontal and vertical indices, and both strides are
the physical stride attached to the horizontal cell. -/
theorem complete_variable_step_planar_boxes {p H : ℕ} [Fact p.Prime] (P : OrdinaryAPPartition H)
    (q : ZMod p) (nz : ∀ c, (P.stride c:ZMod p)*q≠0) (L : ℕ) (lp : 0<L) (fit : L≤p) :
    ∃ len : P.Label → Fin (p/L) → ℕ,
      (∀ c v, L≤len c v ∧ len c v<2*L) ∧
      let V := fun (c : P.Label) (v : Fin (p/L)) => ((P.stride c:ZMod p)*q)*((v.val*L:ℕ):ZMod p)
      let Site := (c : P.Label) × (Fin (P.length c) × ((v : Fin (p/L)) × Fin (len c v)))
      Function.Bijective (fun z : Site => (P.index ⟨z.1,z.2.1⟩,
        V z.1 z.2.2.1+z.2.2.2.val • ((P.stride z.1:ZMod p)*q))) := by
  classical
  choose len size bij using fun c : P.Label => full_cyclic_grid_partition lp fit 0 ((P.stride c:ZMod p)*q) (nz c)
  refine ⟨len,fun c v => ⟨(size c v).1,(size c v).2.1⟩,?_⟩
  intro V Site
  let vertical (c : P.Label) (w : (v : Fin (p/L)) × Fin (len c v)) :=
    V c w.1+w.2.val • ((P.stride c:ZMod p)*q)
  have vbij (c : P.Label) : Function.Bijective (vertical c) := by
    have eq (w : (v : Fin (p/L)) × Fin (len c v)) :
        vertical c w=0+((P.stride c:ZMod p)*q)*((w.1.val*L+w.2.val:ℕ):ZMod p) := by
      simp only [vertical,V,nsmul_eq_mul,Nat.cast_add,zero_add]
      ring
    have ef := funext eq
    rw [ef]
    exact bij c
  constructor
  · rintro ⟨c,t,w⟩ ⟨d,u,v⟩ eq
    have h : (⟨c,t⟩ : (i : P.Label) × Fin (P.length i))=⟨d,u⟩ :=
      P.index.injective (congrArg Prod.fst eq)
    cases h
    have e := (vbij c).injective (congrArg Prod.snd eq)
    cases e
    rfl
  · rintro ⟨x,y⟩
    obtain ⟨⟨c,t⟩,hx⟩ := P.index.surjective x
    obtain ⟨w,hw⟩ := (vbij c).surjective y
    exact ⟨⟨c,t,w⟩,Prod.ext hx hw⟩

end E138Regularity.PhysicalProbeSampling
