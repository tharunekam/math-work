import FleetHelpers.LinkExtension

namespace FleetHelpers.LinkExtension

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

def atMostTwo (f : V → W) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ i, (e.filter (fun v => f v=i)).card≤2

/-- Link edges avoiding their own base colour exclude three copies of a colour. -/
theorem family_atMostTwo (f : V → W) (H : Finset (Finset W))
    (L : W → Finset (Finset W)) (r : ℕ) (avoid : ∀ i, ∀ e ∈ L i, i∉e) :
    atMostTwo f (family f H L r) := by
  classical
  intro e he i
  by_contra! many
  let B := e.filter (fun v => f v=i)
  have hb : 2<B.card := many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(B.erase x).card by rw [card_erase_of_mem hx]; omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<((B.erase x).erase y).card by
    rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega)
  obtain ⟨yx,yB⟩ := mem_erase.mp hy
  obtain ⟨zy,zRest⟩ := mem_erase.mp hz
  obtain ⟨zx,zB⟩ := mem_erase.mp zRest
  obtain ⟨xE,xi⟩ := mem_filter.mp hx
  obtain ⟨yE,yi⟩ := mem_filter.mp yB
  obtain ⟨zE,zi⟩ := mem_filter.mp zB
  let T := (e.erase x).erase y
  have sub : T ⊆ e := fun a ha => (mem_erase.mp (mem_erase.mp ha).2).2
  have sz : T.card=r-2 := by
    rw [T,card_erase_of_mem (mem_erase.mpr ⟨yx,yE⟩),card_erase_of_mem xE,uniform f H L r e he]
    omega
  have leg := (mem_filter.mp he).2.2 x xE y yE yx.symm (xi.trans yi.symm) T
    (mem_powersetCard.mpr ⟨sub,sz⟩) (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
    (fun h => (mem_erase.mp h).1 rfl)
  have zT : z∈T := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,zE⟩⟩
  exact avoid (f x) (T.image f) (mem_filter.mp leg).2.2
    (mem_image.mpr ⟨z,zT,zi.trans xi.symm⟩)

/-- Combine a family having at most two points in each fibre per edge with
clique-free monochromatic edges. Four-uniformity or higher suffices. -/
theorem fill_clique_free (f : V → W) (A F : Finset (Finset V)) {r k : ℕ}
    (hr : 4≤r) (hk : r≤k) (two : atMostTwo f A)
    (mono : ∀ e ∈ F, ∃ i, ∀ v ∈ e, f v=i)
    (ha : ¬A.ContainsCompleteHypergraph r k) (hf : ¬F.ContainsCompleteHypergraph r k) :
    ¬(A∪F).ContainsCompleteHypergraph r k := by
  classical
  rintro ⟨S,sk,allEdges⟩
  by_cases allA : S.powersetCard r ⊆ A
  · exact ha ⟨S,sk,allA⟩
  obtain ⟨e,es,noA⟩ : ∃ e ∈ S.powersetCard r, e∉A := by
    by_contra! no
    exact allA (fun _ h => no _ h)
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp es
  obtain ⟨i,same⟩ := mono e ((mem_union.mp (allEdges es)).resolve_left noA)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<e.card by omega)
  let T := e.erase x
  have ts : T ⊆ S := (erase_subset _ _).trans sub
  have tc : T.card=r-1 := by rw [T,card_erase_of_mem hx,sz]
  have allColour : ∀ y ∈ S, f y=i := by
    intro y hy
    by_cases orig : y∈e
    · exact same _ orig
    have ny : y∉T := fun h => orig (mem_erase.mp h).2
    have c : (insert y T).card=r := by rw [card_insert_of_notMem ny,tc]; omega
    have member := allEdges (mem_powersetCard.mpr ⟨insert_subset hy ts,c⟩)
    have inside : T ⊆ (insert y T).filter (fun v => f v=i) := fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem hv,same _ (mem_erase.mp hv).2⟩
    have notA : insert y T∉A := by
      intro h
      have small := (card_le_card inside).trans (two _ h i)
      omega
    obtain ⟨j,constant⟩ := mono _ ((mem_union.mp member).resolve_left notA)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<T.card by omega)
    exact (constant y (mem_insert_self _ _)).trans
      ((constant v (mem_insert_of_mem hv)).symm.trans (same v (mem_erase.mp hv).2))
  apply hf
  refine ⟨S,sk,?_⟩
  intro d hd
  obtain ⟨ds,dc⟩ := mem_powersetCard.mp hd
  have eq : d.filter (fun v => f v=i) = d := by
    ext v
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,allColour v (ds h)⟩⟩
  apply (mem_union.mp (allEdges hd)).resolve_left
  intro member
  have small := two d member i
  rw [eq,dc] at small
  omega

end FleetHelpers.LinkExtension
