import FleetHelpers.OrderTen

namespace FleetHelpers.MaxEightLink
open Finset
open FleetHelpers
open FleetHelpers.LinkCases
open FleetHelpers.MaskFamilies
open FleetHelpers.VertexDeletion
open FleetHelpers.VertexLinks
open FleetHelpers.RegisteredLinks

theorem belowExtremal {n : Nat} (F : Finset (Finset (Fin n))) (u : F.IsUniform 3)
    (free : ¬F.ContainsCompleteHypergraph 3 4) : F.card≤Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f:=Finset.card)
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => mem_powersetCard.mpr ⟨subset_univ _,u _ h⟩),free⟩

private theorem grow {n small big : Nat} (F : Finset (Finset (Fin (n+1)))) (u : F.IsUniform 3)
    (free : ¬F.ContainsCompleteHypergraph 3 4) (size : F.card=big)
    (old : ∀ H : Finset (Finset (Fin n)),H.IsUniform 3 → ¬H.ContainsCompleteHypergraph 3 4 →
       H.card=small → TenOrbit.represented n H)
    (cap : Hypergraph.cliqueExtremalNumber n 3 4≤small)
    (average : (n+1)*(small-1)<big*(n+1-3)) (diff : big=small+TenDeletion.requiredLinkSize n) :
    TenOrbit.represented (n+1) F := by
  obtain ⟨v,hv⟩ := exists_large_deletion F u (small-1) (by simpa only [size] using average)
  have u' := eraseVertex_uniform (r:=3) v F
  have f' := eraseVertex_free v F free
  have x := (belowExtremal _ u' f').trans cap
  have k : (eraseVertex v F 3).card=small := by omega
  have d := card_decomposition v F u
  exact TenOrbit.represented_step F v u free (old _ u' f' k) (by omega)

theorem classification (F : Finset (Finset (Fin 8))) (u : F.IsUniform 3)
    (free : ¬F.ContainsCompleteHypergraph 3 4) (size : F.card=36) : TenOrbit.represented 8 F := by
  have six (X : Finset (Finset (Fin 6))) (uX : X.IsUniform 3) (fX : ¬X.ContainsCompleteHypergraph 3 4)
      (sX : X.card=14) : TenOrbit.represented 6 X := by
    obtain ⟨p,hp⟩ := SixRegistered.classify_six X uX fX sX
    exact ⟨CaseID.c0,rfl,p,hp⟩
  have seven (X : Finset (Finset (Fin 7))) (uX : X.IsUniform 3) (fX : ¬X.ContainsCompleteHypergraph 3 4)
      (sX : X.card=23) : TenOrbit.represented 7 X :=
    grow (n:=6) X uX fX sX six SmallOrders.extremal_six.le (by decide) (by decide)
  exact grow (n:=7) F u free size seven SevenHypergraph.extremal_seven_le (by decide) (by decide)

def HitsFour (F : Finset (Finset (Fin 8))) := ∀ v : Fin 8, ∀ X∈(univ : Finset (Fin 8)).powersetCard 4,
    v∉X → ∃ T∈F,v∈T ∧ T⊆insert v X

set_option maxHeartbeats 40000000
set_option maxRecDepth 50000

private theorem registered (id : CaseID) (size : (stage id).vertices=8) : HitsFour (family 8 (stage id).base) := by
  cases id with
  | c0 => exact ((by decide : (stage .c0).vertices≠8) size).elim
  | c1 => exact ((by decide : (stage .c1).vertices≠8) size).elim
  | c2 => exact ((by decide : (stage .c2).vertices≠8) size).elim
  | c3 => exact ((by decide : (stage .c3).vertices≠8) size).elim
  | c4 => exact ((by decide : (stage .c4).vertices≠8) size).elim
  | c5 => unfold HitsFour; decide +kernel
  | c6 => unfold HitsFour; decide +kernel
  | c7 => unfold HitsFour; decide +kernel
  | c8 => unfold HitsFour; decide +kernel
  | c9 => unfold HitsFour; decide +kernel
  | c10 => unfold HitsFour; decide +kernel
  | c11 => exact ((by decide : (stage .c11).vertices≠8) size).elim
  | c12 => exact ((by decide : (stage .c12).vertices≠8) size).elim

theorem everyLink (F : Finset (Finset (Fin 8))) (u : F.IsUniform 3)
    (free : ¬F.ContainsCompleteHypergraph 3 4) (size : F.card=36) : HitsFour F := by
  classical
  obtain ⟨id,vtx,p,eq⟩ := classification F u free size
  intro v X hx outside
  let Y := X.image p
  have hY : Y∈(univ : Finset (Fin 8)).powersetCard 4 := mem_powersetCard.mpr
    ⟨subset_univ _,(card_image_of_injective _ p.injective).trans (mem_powersetCard.mp hx).2⟩
  have off : p v∉Y := by
    rintro hy
    obtain ⟨z,hz,zz⟩ := mem_image.mp hy
    exact outside (p.injective zz ▸ hz)
  obtain ⟨T,ht,contains,inside⟩ := registered id vtx (p v) Y hY off
  rw [←eq] at ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,eqx⟩ := mem_image.mp contains
  refine ⟨S,hs,p.injective eqx ▸ hx,?_⟩
  intro t ht
  have member := inside (mem_image.mpr ⟨t,ht,rfl⟩)
  rcases mem_insert.mp member with hit|other
  · exact mem_insert.mpr (Or.inl (p.injective hit))
  · obtain ⟨z,hz,zz⟩ := mem_image.mp other
    exact mem_insert.mpr (Or.inr (p.injective zz ▸ hz))

#print axioms classification
#print axioms everyLink
end FleetHelpers.MaxEightLink
