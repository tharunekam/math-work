import FleetHelpers.MarkedExtremalEnvelope

namespace FleetHelpers.RootLinkCover
open Finset FleetHelpers.VertexDeletion FleetHelpers.MarkedExtremalEnvelope

variable {V : Type*} [DecidableEq V]
def incident (F : Finset (Finset V)) (w : V) := F.filter (fun T => w∈T)
def link (F : Finset (Finset V)) (w : V) := (incident F w).image (fun T => T.erase w)

theorem linkCard (F : Finset (Finset V)) (w : V) : (link F w).card=(incident F w).card := by
  apply card_image_of_injOn
  intro A hA B hB eq
  have x := insert_erase (mem_filter.mp hA).2
  have y := insert_erase (mem_filter.mp hB).2
  exact x.symm.trans ((congrArg (insert w) eq).trans y)

theorem complementWitness {n : Nat} (ell : Nat) (F : Finset (Finset (Fin (n+1)))) (w : Fin (n+1))
    (u : F.IsUniform 3) (D : Finset (Fin (n+1))) (dw : w∉D) (cost : D.card≤ell)
    (cover : ∀ T∈F,w∈T → ∃ x∈T,x∈D) :
    ∃ Y : Finset (Fin (n+1)),w∉Y ∧ Y.card=n-ell ∧
      (∀ T∈F,w∈T → ¬T⊆insert w Y) ∧ (incident F w).card+(n-ell).choose 2≤n.choose 2 := by
  classical
  let W := (univ : Finset (Fin (n+1))).erase w
  have Wsize : W.card=n := by simp [W]
  have dIn : D⊆W := fun x hx => mem_erase.mpr ⟨fun eq => dw (eq ▸ hx),mem_univ _⟩
  have Ypossible : n-ell≤(W\D).card := by rw [card_sdiff_of_subset dIn,Wsize]; omega
  obtain ⟨Y,subY,sizeY⟩ := exists_subset_card_eq Ypossible
  have inW : Y⊆W := subY.trans (sdiff_subset)
  have off : w∉Y := fun hw => (mem_erase.mp (inW hw)).1 rfl
  have avoided (x : Fin (n+1)) (hx : x∈Y) : x∉D := (mem_sdiff.mp (subY hx)).2
  have confined : link F w ⊆ W.powersetCard 2 := by
    intro p hp
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hp
    obtain ⟨hF,hw⟩ := mem_filter.mp hT
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩,
      by rw [card_erase_of_mem hw,u T hF]⟩
  have disj : Disjoint (link F w) (Y.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro p hp hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hp
    obtain ⟨x,hx,hd⟩ := cover T (mem_filter.mp hT).1 (mem_filter.mp hT).2
    have xw : x≠w := fun eq => dw (eq ▸ hd)
    exact avoided x ((mem_powersetCard.mp hy).1 (mem_erase.mpr ⟨xw,hx⟩)) hd
  have both : link F w∪Y.powersetCard 2⊆W.powersetCard 2 :=
    union_subset confined (fun _ ht => mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp ht).1.trans inW,(mem_powersetCard.mp ht).2⟩)
  have capacity := card_le_card both
  rw [card_union_of_disjoint disj,linkCard,card_powersetCard,card_powersetCard,sizeY,Wsize] at capacity
  refine ⟨Y,off,sizeY,?_,capacity⟩
  intro T hT hw sub
  obtain ⟨x,hx,hd⟩ := cover T hT hw
  rcases mem_insert.mp (sub hx) with xw|inside
  · exact dw (xw ▸ hd)
  · exact avoided _ inside hd

theorem oldUpper {n : Nat} (ell : Nat) (F : Finset (Finset (Fin (n+1)))) (w : Fin (n+1))
    (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (D : Finset (Fin (n+1))) (dw : w∉D) (cost : D.card≤ell)
    (cover : ∀ T∈F,w∈T → ∃ x∈T,x∈D) :
    F.card+(n-ell).choose 2≤Hypergraph.cliqueExtremalNumber n 3 4+n.choose 2 := by
  obtain ⟨_,_,_,_,localCap⟩ := complementWitness ell F w u D dw cost cover
  have up := ordinaryBound _ (eraseVertex_uniform (r:=3) w F) (eraseVertex_free w F safe)
  rw [card_eraseVertex w F u] at up
  have parts : (incident F w).card+(F.filter (fun T => w∉T)).card=F.card :=
    card_filter_add_card_filter_not (s:=F) (fun T => w∈T)
  omega

#print axioms linkCard
#print axioms complementWitness
#print axioms oldUpper
end FleetHelpers.RootLinkCover
