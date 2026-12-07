import FleetHelpers.OrderEleven
import FleetHelpers.MarkedExtremalEnvelope

namespace FleetHelpers.TenMaximumLinks
open Finset FleetHelpers FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.ElevenOrbitCore FleetHelpers.ElevenDeletion
open FleetHelpers.MarkedDeletionSum FleetHelpers.PairStarRestoration
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

def Hits {n : Nat} (F : Finset (Finset (Fin n))) (k : Nat) :=
  ∀ (c : Fin n),∀ X∈(univ : Finset (Fin n)).powersetCard k,c∉X →
    ∃ T∈F,c∈T ∧ T⊆insert c X

def pairFloor {n : Nat} (F : Finset (Finset (Fin n))) (k : Nat) :=
  ∀ a b : Fin n,a≠b → k≤(coedges F a b).card

private theorem backHits {n k : Nat} (F : Finset (Finset (Fin n))) (p : Equiv.Perm (Fin n))
    (hit : Hits (relabel p F) k) : Hits F k := by
  classical
  intro v X hx outside
  let Y := X.image p
  have hy : Y∈(univ : Finset (Fin n)).powersetCard k := mem_powersetCard.mpr
    ⟨subset_univ _,(card_image_of_injective _ p.injective).trans (mem_powersetCard.mp hx).2⟩
  have outsideY : p v∉Y := by
    rintro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    exact outside (p.injective eq ▸ hz)
  obtain ⟨T,ht,q,sub⟩ := hit (p v) Y hy outsideY
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,eq⟩ := mem_image.mp q
  refine ⟨S,hs,p.injective eq ▸ hx,?_⟩
  intro t ht
  rcases mem_insert.mp (sub (mem_image.mpr ⟨t,ht,rfl⟩)) with eq|h
  · exact mem_insert.mpr (Or.inl (p.injective eq))
  · obtain ⟨z,hz,zz⟩ := mem_image.mp h
    exact mem_insert.mpr (Or.inr (p.injective zz ▸ hz))

private theorem backFloor {n k : Nat} (F : Finset (Finset (Fin n))) (p : Equiv.Perm (Fin n))
    (valid : pairFloor (relabel p F) k) : pairFloor F k := by
  intro a b ab
  have q := valid (p a) (p b) (fun e => ab (p.injective e))
  have transported := mapCodegree p.toEmbedding F a b
  have h : (coedges F a b).card=(coedges (relabel p F) (p a) (p b)).card := by
    simpa only [relabel,Finset.map_eq_image,Equiv.coe_toEmbedding] using transported
  rw [h]
  exact q

set_option maxRecDepth 200000
set_option maxHeartbeats 600000000

private theorem seventyFiveData : ∀ m∈tenMasks,Hits (family 10 m) 5 := by
  decide +kernel

theorem seventyFive (F : Finset (Finset (Fin 10))) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (size : F.card=75) : Hits F 5 := by
  have checks : ElevenOrbitCore.Checks :=
    ⟨ElevenBroadCases.aligned,ElevenBroadCases.registered,ElevenBroadCases.reject⟩
  obtain ⟨eight,nine⟩ := ElevenPrior.initial
  obtain ⟨mask,hm,p,eq⟩ := ElevenOrbitCore.cover_ten checks eight nine F u safe size
  apply backHits F p
  rw [eq]
  exact seventyFiveData mask hm

private theorem nineTarget (id : ElevenBroadCases.CaseID) : (ElevenBroadCases.stage id).vertices=8 →
    ∀ row∈(ElevenBroadCases.stage id).maps,pairFloor (family 9 row.target) 2 := by
  cases id <;> decide +kernel

private theorem nineBase (id : ElevenBroadCases.CaseID) : (ElevenBroadCases.stage id).vertices=9 →
    (ElevenBroadCases.stage id).need=21 → pairFloor (family 9 (ElevenBroadCases.stage id).base) 2 := by
  cases id <;> decide +kernel

private theorem go {n : Nat} (H : Family (n+1)) (v : Fin (n+1)) (u : H.IsUniform 3)
    (safe : ¬H.ContainsCompleteHypergraph 3 4) (par : Source n 17 (eraseVertex v H 3))
    (link : (edgeLink v H).card=17) :
    ∃ id,(ElevenBroadCases.stage id).vertices=n ∧ ∃ row∈(ElevenBroadCases.stage id).maps,
      ∃ p : Equiv.Perm (Fin (n+1)),relabel p H=family (n+1) row.target := by
  obtain ⟨id,verts,need,p,eq⟩ := par
  subst n
  obtain ⟨row,hr,q,h⟩ := StageExtension.classify_family _ (ElevenBroadCases.aligned id)
    (ElevenBroadCases.registered id) (ElevenBroadCases.reject id) H v p u safe eq (link.trans need.symm)
  exact ⟨id,rfl,row,hr,q,h⟩

theorem floorNine53 (F : Family 9) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (size : F.card=53) : pairFloor F 2 := by
  obtain ⟨v,hv⟩ := exists_large_deletion F u 35 (by rw [size]; decide)
  have uc := eraseVertex_uniform (r:=3) v F
  have fc := eraseVertex_free v F safe
  have cap := (MarkedExtremalEnvelope.ordinaryBound _ uc fc).trans SmallOrders.extremal_eight.le
  have large : (eraseVertex v F 3).card=36 := by omega
  have atEight := ElevenPrior.initial.1 _ uc fc large
  have total := card_decomposition v F u
  obtain ⟨id,hv,row,hr,p,eq⟩ := go F v u safe atEight (by omega)
  apply backFloor F p
  rw [eq]
  exact nineTarget id hv row hr

theorem floorNine54 (F : Family 9) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (size : F.card=54) : pairFloor F 2 := by
  obtain ⟨id,verts,need,p,eq⟩ := ElevenPrior.initial.2 F u safe size
  apply backFloor F p
  rw [eq]
  exact nineBase id verts need

#print axioms seventyFive
#print axioms floorNine53
#print axioms floorNine54
end FleetHelpers.TenMaximumLinks
