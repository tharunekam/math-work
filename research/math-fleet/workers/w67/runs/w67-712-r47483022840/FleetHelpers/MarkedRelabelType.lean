import FleetHelpers.MarkedExtremalEnvelope

namespace FleetHelpers.MarkedRelabelType
open Finset FleetHelpers.MarkedExtremalEnvelope FleetHelpers.MarkedDeletionSum

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def family (e : α ≃ β) (F : Finset (Finset α)) := F.image (fun T => T.map e.toEmbedding)

theorem uniform {r : Nat} (e : α ≃ β) (F : Finset (Finset α)) (u : F.IsUniform r) :
    (family e F).IsUniform r := by
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  simpa only [card_map] using u S hs

theorem safe {r k : Nat} (e : α ≃ β) (F : Finset (Finset α))
    (free : ¬F.ContainsCompleteHypergraph r k) : ¬(family e F).ContainsCompleteHypergraph r k := by
  rintro ⟨Q,sz,clique⟩
  apply free
  refine ⟨Q.map e.symm.toEmbedding,by simpa only [card_map] using sz,?_⟩
  intro T ht
  have data := mem_powersetCard.mp ht
  have inside : T.map e.toEmbedding⊆Q := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    obtain ⟨z,hz,h⟩ := mem_map.mp (data.1 ha)
    have zz : z=e a := by rw [←h]; exact (e.apply_symm_apply z).symm
    exact zz ▸ hz
  obtain ⟨S,hS,eq⟩ := mem_image.mp (clique (mem_powersetCard.mpr
    ⟨inside,by simpa only [card_map] using data.2⟩))
  exact (map_injective e.toEmbedding eq) ▸ hS

/-- Send either chosen ordered pair of distinct points to the other. -/
theorem twoPoint (a b x y : α) (ab : a≠b) (xy : x≠y) :
    ∃ p : α ≃ α,p a=x ∧ p b=y := by
  let s := Equiv.swap a x
  let z := s.symm y
  have sa : s a=x := Equiv.swap_apply_left _ _
  have sz : s z=y := s.apply_symm_apply y
  have za : z≠a := fun eq => xy (sa.symm.trans ((congrArg s eq.symm).trans sz))
  let t := Equiv.swap b z
  have ta : t a=a := Equiv.swap_apply_of_ne_of_ne ab (Ne.symm za)
  have tb : t b=z := Equiv.swap_apply_left _ _
  exact ⟨t.trans s,(congrArg s ta).trans sa,(congrArg s tb).trans sz⟩

theorem move {n : Nat} (p : Fin n ≃ Fin n) (a b : Fin n) (c : Nat) :
    prescribedAt a b c≤prescribedAt (p a) (p b) c := by
  classical
  unfold prescribedAt Hypergraph.extremalNumber at *
  apply sup_le
  intro F hF
  obtain ⟨sub,free,count⟩ := mem_filter.mp hF
  have u : F.IsUniform 3 := fun _ ht => (mem_powersetCard.mp (mem_powerset.mp sub ht)).2
  have ub := witnessBound (family p F) (uniform p F u) (safe p F free) (p a) (p b)
  have codes := mapCodegree p.toEmbedding F a b
  change (FleetHelpers.PairStarRestoration.coedges F a b).card=
    (FleetHelpers.PairStarRestoration.coedges (family p F) (p a) (p b)).card at codes
  rw [←codes,count] at ub
  simpa only [family,card_image_of_injective _ (map_injective _)] using ub

theorem anyPair {n : Nat} (a b x y : Fin n) (ab : a≠b) (xy : x≠y) (c : Nat) :
    prescribedAt a b c=prescribedAt x y c := by
  obtain ⟨p,pa,pb⟩ := twoPoint a b x y ab xy
  obtain ⟨q,qx,qy⟩ := twoPoint x y a b xy ab
  have one := move p a b c
  have two := move q x y c
  rw [pa,pb] at one
  rw [qx,qy] at two
  exact le_antisymm one two

#print axioms uniform
#print axioms safe
#print axioms twoPoint
#print axioms move
#print axioms anyPair
end FleetHelpers.MarkedRelabelType
