import CoordinateFaceEdges
import DualPrismStars

/-! An actual three-cube has an even number of empty faces when every
square has size zero, one or three. The graph may have other adjacencies;
the statement depends only on its twelve cube edges. -/

namespace MathFleet.W58.CoordinateThree

open FaceLocalization CoordinateFaceGraph NoTwoIncidenceCNF

instance {I : Type*} [Fintype I] (f : Face I) (x : Vertex I) : Decidable (Through f x) := by
  unfold Through
  infer_instance

def cell (j : Fin 6) : Face (Fin 3) :=
  let s := ([4,5,2,0,1,3] : List Nat)[j.val]!
  fun i => if i.val = s/2 then some (s%2 == 1) else none

def site (t : Fin 12) : Vertex (Fin 3) × Fin 3 :=
  let e := DualPrismStars.localEdges3[t.val]!
  let i := ([0,1,1,0,0,1,1,0,2,2,2,2] : List Nat)[t.val]!
  (vertex 3 e.1,⟨i%3,Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem geometry :
    (∀ i j : Fin 12, site i = site j → i = j) ∧
    (∀ (v : Vertex (Fin 3)) (i : Fin 3), v i = false → ∃ t : Fin 12, site t = (v,i)) ∧
    (∀ (t : Fin 12) (j : Fin 6), t.val ∈ DualPrismGraph.slots j ↔
      Through (cell j) (site t).1 ∧ cell j (site t).2 = none ∧ (site t).1 (site t).2 = false) ∧
    (∀ j : Fin 6, (moving (cell j)).card = 2) ∧
    (∀ f : Face (Fin 3), (moving f).card = 2 → ∃ j : Fin 6, cell j = f) ∧
    (∀ i j : Fin 6, cell i = cell j → i = j) := by
  decide +kernel

private def siteEmbedding : Fin 12 ↪ (Vertex (Fin 3) × Fin 3) := ⟨site,geometry.1⟩
private def cellEmbedding : Fin 6 ↪ Face (Fin 3) := ⟨cell,geometry.2.2.2.2.2⟩

def slotsUsed (m : Fin 4096) (j : Fin 6) : Finset (Fin 12) :=
  Finset.univ.filter fun t => t.val ∈ DualPrismGraph.slots j ∧ m.val.testBit t.val = true

def selected (m : Fin 4096) : Finset (Fin 6) :=
  Finset.univ.filter fun j => (slotsUsed m j).card = 0

noncomputable def bit (H : SimpleGraph (Vertex (Fin 3))) (t : Fin 12) : Bool := by
  classical
  exact decide (H.Adj (site t).1 (CoordinateFaceGraph.flip (site t).1 (site t).2))

noncomputable def raw (H : SimpleGraph (Vertex (Fin 3))) : Fin 4096 :=
  let l := List.ofFn (bit H)
  ⟨DualPrismCertificate.bits l, by
    simpa only [l,List.length_ofFn] using DualPrismRelative.bits_bound l⟩

private theorem bit_read (H : SimpleGraph (Vertex (Fin 3))) (t : Fin 12) :
    (raw H).val.testBit t.val = bit H t := by
  unfold raw
  rw [DualPrismMask.bits_lookup,List.getElem?_ofFn,dif_pos t.isLt]

private theorem used_read (H : SimpleGraph (Vertex (Fin 3))) (j : Fin 6) :
    (slotsUsed (raw H) j).map siteEmbedding = used H (cell j) := by
  classical
  ext q
  rcases q with ⟨v,i⟩
  constructor
  · intro hm
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hm
    obtain ⟨hs,hr⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hv,hi,hb⟩ := (geometry.2.2.1 t j).mp hs
    rw [bit_read] at hr
    have ha := of_decide_eq_true hr
    change site t = (v,i) at he
    have h1 : (site t).1 = v := congrArg Prod.fst he
    have h2 : (site t).2 = i := congrArg Prod.snd he
    subst v
    subst i
    exact (mem_used H (cell j) _ _).mpr ⟨hv,hi,hb,ha⟩
  · intro hm
    obtain ⟨hv,hi,hb,ha⟩ := (mem_used H _ _ _).mp hm
    obtain ⟨t,he⟩ := geometry.2.1 v i hb
    have h1 : (site t).1 = v := congrArg Prod.fst he
    have h2 : (site t).2 = i := congrArg Prod.snd he
    subst v
    subst i
    refine Finset.mem_map.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
    · exact (geometry.2.2.1 t j).mpr ⟨hv,hi,hb⟩
    · rw [bit_read]
      exact decide_eq_true ha

private theorem selection_read (H : SimpleGraph (Vertex (Fin 3))) (j : Fin 6) :
    j ∈ selected (raw H) ↔ cell j ∈ family H := by
  have hc := congrArg Finset.card (used_read H j)
  rw [Finset.card_map] at hc
  rw [mem_family,empty_iff_no_used,← Finset.card_eq_zero]
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,hc,geometry.2.2.2.1 j]

instance (t : Nat) : Decidable (AllowedCount t) := by unfold AllowedCount; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity_test : ∀ m : Fin 4096,
    (∀ j : Fin 6, AllowedCount (slotsUsed m j).card) → Even (selected m).card := by
  decide +kernel

theorem even_family (H : SimpleGraph (Vertex (Fin 3))) (ha : AllowedSquares H) :
    Even (family H).card := by
  classical
  have he : (selected (raw H)).map cellEmbedding = family H := by
    ext f
    constructor
    · intro hm
      obtain ⟨j,hj,hf⟩ := Finset.mem_map.mp hm
      subst f
      exact (selection_read H j).mp hj
    · intro hf
      obtain ⟨j,hj⟩ := geometry.2.2.2.2.1 f ((mem_family H f).mp hf).1
      subst f
      exact Finset.mem_map.mpr ⟨j,(selection_read H j).mpr hf,rfl⟩
  rw [←he,Finset.card_map]
  apply parity_test
  intro j
  have hc := congrArg Finset.card (used_read H j)
  rw [Finset.card_map] at hc
  rw [hc]
  exact ha _ (geometry.2.2.2.1 j)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem partner_shape : ∀ (f g : Face (Fin 3)), (moving f).card = 2 →
    (moving g).card = 2 → f ≠ g → ∀ (i : Fin 3) (v : Bool), f i = some v →
    g = Function.update f i (some (!v)) ∨
    ∃ j b, f j = none ∧ g = cross f i j b := by
  decide +kernel

theorem partners (H : SimpleGraph (Vertex (Fin 3))) (ha : AllowedSquares H) :
    HasPartners (family H) := by
  classical
  intro f hf i v hv
  obtain ⟨k,hk⟩ := even_family H ha
  have hpos := Finset.card_pos.mpr ⟨f,hf⟩
  have hcard := Finset.card_erase_add_one hf
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0 < ((family H).erase f).card)
  obtain ⟨hgf,hG⟩ := Finset.mem_erase.mp hg
  rcases partner_shape f g ((mem_family H f).mp hf).1 ((mem_family H g).mp hG).1
      hgf.symm i v hv with he | ⟨j,b,hj,he⟩
  · exact Or.inl (he ▸ hG)
  · exact Or.inr ⟨j,b,hj,he ▸ hG⟩

#print axioms even_family
#print axioms partners

end MathFleet.W58.CoordinateThree
