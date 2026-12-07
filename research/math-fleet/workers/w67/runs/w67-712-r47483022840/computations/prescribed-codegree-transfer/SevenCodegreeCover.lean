import FleetHelpers.MaxEightLink

namespace FleetHelpers.SevenCodegreeCover
open Finset
open FleetHelpers
open FleetHelpers.VertexDeletion
open FleetHelpers.MaxEightLink

def atRoot (F : Finset (Finset (Fin 8))) (w : Fin 8) := F.filter (fun T => w∈T)
def offRoot (F : Finset (Finset (Fin 8))) (w : Fin 8) := F.filter (fun T => w∉T)
def oldLink (F : Finset (Finset (Fin 8))) (w : Fin 8) := (atRoot F w).image (fun T => T.erase w)

theorem linkCard (F : Finset (Finset (Fin 8))) (w : Fin 8) :
    (oldLink F w).card=(atRoot F w).card := by
  apply card_image_of_injOn
  intro A hA B hB eq
  have x := insert_erase (mem_filter.mp hA).2
  have y := insert_erase (mem_filter.mp hB).2
  exact x.symm.trans ((congrArg (insert w) eq).trans y)

theorem offBound (F : Finset (Finset (Fin 8))) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (w : Fin 8) : (offRoot F w).card≤23 := by
  have cut := (belowExtremal _ (eraseVertex_uniform (r:=3) w F) (eraseVertex_free w F safe)).trans
    SevenHypergraph.extremal_seven_le
  rwa [card_eraseVertex w F u] at cut

theorem cannotCover (ell : Nat) (small : ell≤3) (F : Finset (Finset (Fin 8))) (w : Fin 8)
    (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4) (oldSize : F.card=33+ell)
    (D : Finset (Fin 8)) (dw : w∉D) (cost : D.card≤ell)
    (cover : ∀ T∈F,w∈T → ∃ x∈T,x∈D) : False := by
  classical
  let W := (univ : Finset (Fin 8)).erase w
  have Wsize : W.card=7 := by simp [W]
  have subD : D⊆W := by
    intro v hv
    exact mem_erase.mpr ⟨fun eq => dw (eq ▸ hv),mem_univ _⟩
  have Xsize : 7-ell≤(W \ D).card := by
    rw [card_sdiff_of_subset subD,Wsize]
    omega
  obtain ⟨Y,subY,sizeY⟩ := Finset.exists_subset_card_eq Xsize
  have insideW : Y⊆W := subY.trans (sdiff_subset)
  have avoided (v : Fin 8) (hy : v∈Y) : v∉D := (mem_sdiff.mp (subY hy)).2
  have offW : w∉Y := fun hw => (mem_erase.mp (insideW hw)).1 rfl
  have confined : oldLink F w ⊆ W.powersetCard 2 := by
    intro p hp
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hp
    obtain ⟨hF,hw⟩ := mem_filter.mp hT
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩,
      by rw [card_erase_of_mem hw,u T hF]⟩
  have disj : Disjoint (oldLink F w) (Y.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro p hp hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hp
    obtain ⟨x,hx,hd⟩ := cover T (mem_filter.mp hT).1 (mem_filter.mp hT).2
    have xw : x≠w := fun eq => dw (eq ▸ hd)
    exact avoided x ((mem_powersetCard.mp hy).1 (mem_erase.mpr ⟨xw,hx⟩)) hd
  have both : oldLink F w ∪ Y.powersetCard 2⊆W.powersetCard 2 :=
    union_subset confined (fun t ht => mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans insideW,(mem_powersetCard.mp ht).2⟩)
  have capacity := card_le_card both
  rw [card_union_of_disjoint disj,linkCard,card_powersetCard,card_powersetCard,sizeY,Wsize] at capacity
  have parts : (atRoot F w).card+(offRoot F w).card=F.card :=
    card_filter_add_card_filter_not (s:=F) (fun T => w∈T)
  have upper := offBound F u safe w
  have options : ell=0 ∨ ell=1 ∨ ell=2 ∨ ell=3 := by omega
  rcases options with h|h|h|h <;> subst ell
  · norm_num [Nat.choose] at capacity; omega
  · norm_num [Nat.choose] at capacity; omega
  · norm_num [Nat.choose] at capacity; omega
  · have m : F.card=36 := oldSize
    have y4 : Y.card=4 := sizeY
    obtain ⟨T,hT,hw,thin⟩ := everyLink F u safe m w Y (mem_powersetCard.mpr ⟨subset_univ _,y4⟩) offW
    obtain ⟨x,hx,hd⟩ := cover T hT hw
    rcases mem_insert.mp (thin hx) with eq|inY
    · exact dw (eq ▸ hd)
    · exact avoided _ inY hd

#print axioms linkCard
#print axioms offBound
#print axioms cannotCover
end FleetHelpers.SevenCodegreeCover
