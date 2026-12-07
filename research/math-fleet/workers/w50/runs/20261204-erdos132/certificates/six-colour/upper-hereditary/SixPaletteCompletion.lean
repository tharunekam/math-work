import SixPhysicalInduction
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

namespace Erdos132.SixHereditary
open Erdos132.PatternRestriction
open Erdos132.PhysicalPrimaryCatalogue (Key Covers)

/-- Two injections of the same finite set into the ambient palette differ by a
permutation of that full palette, including any colours absent on the parent. -/
theorem extend_hues {α β : Type*} [Fintype α] [Fintype β] (f g : α ↪ β) :
    ∃ σ : Equiv.Perm β, ∀ i, σ (f i)=g i := by
  classical
  let S : Set β := Set.range f
  let T : Set β := Set.range g
  let e : α ≃ S := Equiv.ofInjective f f.injective
  let q : α ≃ T := Equiv.ofInjective g g.injective
  let inside := e.symm.trans q
  have same : Fintype.card S = Fintype.card T := Fintype.card_congr inside
  have outside : Fintype.card (↥Sᶜ : Type _) = Fintype.card (↥Tᶜ : Type _) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,same]
  let complement := Fintype.equivOfCardEq outside
  let a := Equiv.Set.sumCompl S
  let b := Equiv.Set.sumCompl T
  let σ := (a.symm.trans (Equiv.sumCongr inside complement)).trans b
  refine ⟨σ,?_⟩
  intro i
  change σ (a (Sum.inl (e i)))=b (Sum.inl (q i))
  change b ((Equiv.sumCongr inside complement) (a.symm (a (Sum.inl (e i)))) ) = b (Sum.inl (q i))
  rw [a.symm_apply_apply]
  change b (Sum.inl (q (e.symm (e i)))) = b (Sum.inl (q i))
  rw [e.symm_apply_apply]

theorem complete_of_covers {n : ℕ} {keys : List Key} (h : Covers n 6 keys)
    (bound : ∀ key ∈ keys, key.1 ≤ 6) : Complete n keys := by
  intro d physical
  obtain ⟨key,member,ne,⟨e⟩⟩ := h d physical
  letI : NeZero key.1 := ne
  have hk : 0 < key.1 ∧ key.1≤6 := ⟨Nat.pos_of_ne_zero (NeZero.ne _),bound key member⟩
  let lower : Fin key.1 ↪ Fin 6 :=
    ⟨Fin.castLE hk.2,fun _ _ h=>Fin.ext (congrArg Fin.val h)⟩
  obtain ⟨σ,assign⟩ := extend_hues lower e.colour
  refine ⟨key,member,hk,⟨⟨e.site,σ.toEmbedding,?_⟩⟩⟩
  intro i j ij
  rw [e.edges i j ij]
  exact (assign _).symm

end Erdos132.SixHereditary
#print axioms Erdos132.SixHereditary.extend_hues
#print axioms Erdos132.SixHereditary.complete_of_covers
