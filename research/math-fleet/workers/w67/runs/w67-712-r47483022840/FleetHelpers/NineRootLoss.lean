import FleetHelpers.TwelveRootLinks

namespace FleetHelpers.NineRootLoss
open Finset
open FleetHelpers.TenRootLinks (counted hitUnion)
open FleetHelpers.TwelveRootLinks

def W (w : Fin 10) := (univ : Finset (Fin 10)).erase w
def inside (w : Fin 10) := (W w).powersetCard 2
def spoke (w x : Fin 10) : Finset (Fin 10) := {w,x}
def spokes (w : Fin 10) := (W w).image (spoke w)
def inner (F : Family) (a : Fin 12) (w : Fin 10) := link F a ∩ inside w
def outer (F : Family) (a : Fin 12) (w : Fin 10) := (W w).filter (fun x => spoke w x∈link F a)
def blanks (F : Family) (w : Fin 10) := inside w \ (inner F 0 w∪inner F 1 w)
def deficient (F : Family) (w : Fin 10) := W w \ (outer F 0 w∩outer F 1 w)

set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

theorem geometry : ∀ w : Fin 10, inside w∪spokes w=e2 ∧ Disjoint (inside w) (spokes w) ∧
    (inside w).card=36 ∧ (W w).card=9 ∧ (∀ x∈W w,∀ y∈W w,spoke w x=spoke w y → x=y) := by decide +kernel

theorem split (F : Family) (a : Fin 12) (w : Fin 10) :
    (link F a).card=(inner F a w).card+(outer F a w).card := by
  have g := geometry w
  have filtered : link F a⊆e2 := fun _ ht => (mem_filter.mp ht).1
  have eq : link F a∩(inside w∪spokes w)=link F a := by rw [g.1]; exact inter_eq_left.mpr filtered
  have h := congrArg Finset.card eq
  rw [hitUnion _ _ _ g.2.1] at h
  have count : (outer F a w).card=(link F a∩spokes w).card :=
    counted _ _ _ (fun x hx y hy => g.2.2.2.2 x hx y hy)
  rw [count]
  exact h.symm

theorem cost (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) (w : Fin 10)
    (marked : starSet F=W w) :
    (link F 0).card+(link F 1).card+(blanks F w).card+(deficient F w).card≤54 := by
  have g := geometry w
  have disj : Disjoint (inner F 0 w) (inner F 1 w) := by
    apply Finset.disjoint_left.mpr
    intro P ha hb
    have innerP := mem_powersetCard.mp (mem_inter.mp ha).2
    obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp innerP.2
    subst P
    have inX : x∈starSet F := marked.symm ▸ innerP.1 (by simp)
    have inY : y∈starSet F := marked.symm ▸ innerP.1 (by simp)
    rcases exclusive F safe inX inY xy with h|h
    · exact h (mem_inter.mp ha).1
    · exact h (mem_inter.mp hb).1
  have sub : inner F 0 w∪inner F 1 w⊆inside w := union_subset inter_subset_right inter_subset_right
  have cb := card_sdiff_of_subset sub
  rw [card_union_of_disjoint disj,g.2.2.1] at cb
  have A (a : Fin 12) : outer F a w⊆W w := filter_subset _ _
  have coin : outer F 0 w∩outer F 1 w⊆W w := inter_subset_left.trans (A 0)
  have cd := card_sdiff_of_subset coin
  rw [g.2.2.2.1] at cd
  have g1 := card_union_add_card_inter (outer F 0 w) (outer F 1 w)
  have g2 := card_le_card (union_subset (A 0) (A 1))
  rw [g.2.2.2.1] at g2
  have i0 := card_le_card sub
  rw [card_union_of_disjoint disj,g.2.2.1] at i0
  have i1 := card_le_card coin
  rw [g.2.2.2.1] at i1
  rw [split F 0 w,split F 1 w]
  unfold deficient blanks
  omega

theorem oldEdgeCovered (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) (w : Fin 10)
    (T : Finset (Fin 10)) (ht : T∈core F) (hw : w∈T) :
    T.erase w∈blanks F w ∨ ∃ x∈T,x∈deficient F w := by
  classical
  have unif := uniformCore F T ht
  have pSize : (T.erase w).card=2 := by rw [card_erase_of_mem hw,unif]
  obtain ⟨x,y,xy,pEq⟩ := card_eq_two.mp pSize
  have contained (v : Fin 10) (e : v∈({x,y} : Finset (Fin 10))) : v∈T.erase w := pEq.symm ▸ e
  have X := mem_erase.mp (contained x (by simp))
  have Y := mem_erase.mp (contained y (by simp))
  have xW : x∈W w := mem_erase.mpr ⟨X.1,mem_univ _⟩
  have yW : y∈W w := mem_erase.mpr ⟨Y.1,mem_univ _⟩
  have P : T.erase w∈inside w := mem_powersetCard.mpr
    ⟨fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_univ _⟩,pSize⟩
  by_cases a : x∈deficient F w
  · exact Or.inr ⟨x,X.2,a⟩
  by_cases b : y∈deficient F w
  · exact Or.inr ⟨y,Y.2,b⟩
  have double (v : Fin 10) (vW : v∈W w) (known : v∉deficient F w) :
      spoke w v∈link F 0 ∧ spoke w v∈link F 1 := by
    have both : v∈outer F 0 w∩outer F 1 w := by
      by_contra no
      exact known (mem_sdiff.mpr ⟨vW,no⟩)
    exact ⟨(mem_filter.mp (mem_inter.mp both).1).2,(mem_filter.mp (mem_inter.mp both).2).2⟩
  have xlinks := double x xW a
  have ylinks := double y yW b
  have tEq : ({w,x,y} : Finset (Fin 10))=T := by rw [←pEq,insert_erase hw]
  have old : ({w,x,y} : Finset (Fin 10))∈core F := tEq.symm ▸ ht
  have l := oldObstruction F safe (a:=0) (by simp) (Ne.symm X.1) (Ne.symm Y.1) xy old xlinks.1 ylinks.1
  have r := oldObstruction F safe (a:=1) (by simp) (Ne.symm X.1) (Ne.symm Y.1) xy old xlinks.2 ylinks.2
  apply Or.inl
  apply mem_sdiff.mpr
  refine ⟨P,?_⟩
  rw [pEq]
  intro eitherSide
  rcases mem_union.mp eitherSide with lft|rgt
  · exact l (mem_inter.mp lft).1
  · exact r (mem_inter.mp rgt).1

theorem coverSet (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) (w : Fin 10) :
    ∃ D : Finset (Fin 10),w∉D ∧ D.card≤(blanks F w).card+(deficient F w).card ∧
      ∀ T∈core F,w∈T → ∃ x∈T,x∈D := by
  classical
  let B := blanks F w
  have isPair (p : {T // T∈B}) : p.val∈inside w := (mem_sdiff.mp p.property).1
  have nonempty (p : {T // T∈B}) : p.val.Nonempty := by
    apply Finset.card_pos.mp
    rw [(mem_powersetCard.mp (isPair p)).2]
    decide
  let choose := fun p : {T // T∈B} => p.val.min' (nonempty p)
  have hit (p : {T // T∈B}) : choose p∈p.val := Finset.min'_mem _ _
  let picked := B.attach.image choose
  let D := picked∪deficient F w
  have pickedInside : picked⊆W w := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact (mem_powersetCard.mp (isPair p)).1 (hit p)
  have good : D⊆W w := union_subset pickedInside (sdiff_subset)
  have outside : w∉D := fun hw => (mem_erase.mp (good hw)).1 rfl
  have cs : picked.card≤B.card := by
    have q := (Finset.card_image_le : (B.attach.image choose).card≤B.attach.card)
    simpa using q
  have unionBound := card_union_le picked (deficient F w)
  have costD : D.card≤(blanks F w).card+(deficient F w).card := by
    change (picked∪deficient F w).card≤B.card+(deficient F w).card
    omega
  refine ⟨D,outside,costD,?_⟩
  intro T ht hw
  rcases oldEdgeCovered F safe w T ht hw with blank|left
  · let p : {T // T∈B} := ⟨T.erase w,blank⟩
    refine ⟨choose p,(mem_erase.mp (hit p)).2,mem_union_left _ ?_⟩
    exact mem_image.mpr ⟨p,mem_attach _ _,rfl⟩
  · obtain ⟨v,hT,defect⟩ := left
    exact ⟨v,hT,mem_union_right _ defect⟩

#print axioms coverSet
#print axioms split
#print axioms cost
#print axioms oldEdgeCovered
end FleetHelpers.NineRootLoss
