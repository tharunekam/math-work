import MatchingColor
import ThreeBlockerCover
import OneRepeatedColor
import StrictGlobalHall
import SharpGlobalHall

namespace W64.PairPalette

open Finset

/-- With one common blocker and exactly n pairs, one reusable color on two
disjoint pairs suffices to extend the heavy precoloring. -/
theorem color_one_blocker_of_repeat {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (count : P.card = n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B : Finset (Fin n)} (hB : B ∈ H) (hitB : ∀ e ∈ P, (e ∩ B).Nonempty)
    (unique : ∀ D ∈ H, D ≠ B → ∃ e ∈ P, Disjoint e D)
    {a b : Finset (Fin n)} {k : Fin n} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (apart : Disjoint a b) (ka : k ∈ supportList H c a) (kb : k ∈ supportList H c b) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).Nonempty → d e ≠ d f := by
  classical
  let L := supportList H c
  let S := (P.erase a).erase b
  have subS : S ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have sizeS : S.card + 2 = n := by
    have eb := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩ : b ∈ P.erase a)
    have ea := card_erase_add_one ha
    change ((P.erase a).erase b).card + 2 = n
    omega
  have hall (T : Finset (Finset (Fin n))) (sub : T ⊆ S) : T.card ≤ (T.biUnion L).card :=
    pair_lists_hall_two P H (by omega) pair large linear c inj T (sub.trans subS)
      (by have := card_le_card sub; omega)
  by_cases slack : ∀ T ⊆ S, k ∈ T.biUnion L → T.card < (T.biUnion L).card
  · obtain ⟨g,listed,proper⟩ := repeat_on_disjoint_pair P L k apart ka kb hall slack
    exact assemble_listed_pairs P H c pair large inj g listed proper
  push Not at slack
  obtain ⟨T,subT,seen,short⟩ := slack
  have tp := subT.trans subS
  have nonempty : T.Nonempty := by obtain ⟨e,he,_⟩ := mem_biUnion.mp seen; exact ⟨e,he⟩
  have tight := le_antisymm (hall T subT) short
  have close : n ≤ T.card + 3 := by
    by_contra! bad
    exact (not_lt_of_ge short) (strict_pair_lists_hall_unconditional P H hn pair large linear
      c inj T tp nonempty (by omega))
  let M := (univ : Finset (Fin n)) \ T.biUnion L
  let Q := M.erase (c B)
  let eligible (j : Fin n) := P.filter fun e => j ∈ L e
  have absent (j : Fin n) (hj : j ∈ M) (e) (he : e ∈ T) : j ∉ L e :=
    fun h => (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨e,he,h⟩)
  have forbidden (D : Finset (Fin n)) (hd : D ∈ H) (e) :
      c D ∉ L e ↔ (e ∩ D).Nonempty := by
    rw [show L e = supportList H c e from rfl, not_mem_supportList_iff]
    constructor
    · rintro ⟨A,hA,hit,equal⟩
      exact inj hA hd equal ▸ hit
    · intro hit
      exact ⟨D,hd,hit,rfl⟩
  have own : c B ∈ M := mem_sdiff.mpr ⟨mem_univ _, by
    rintro h
    obtain ⟨e,he,yes⟩ := mem_biUnion.mp h
    exact (forbidden B hB e).2 (hitB e (tp he)) yes⟩
  have total : M.card + T.card = n := by
    rw [tight]
    simpa only [M, card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (T.biUnion L))
  have sizeQ : Q.card + 1 = M.card := card_erase_add_one own
  have lonely (j) (hj : j ∈ Q) :
      ∃ D ∈ H, D ≠ B ∧ c D = j ∧ ∀ e ∈ T, (e ∩ D).Nonempty := by
    obtain ⟨e,he⟩ := nonempty
    obtain ⟨dj,inM⟩ := mem_erase.mp hj
    obtain ⟨D,hd,_,col⟩ := not_mem_supportList_iff.mp (absent j inM e he)
    refine ⟨D,hd,fun eqn => dj (col.symm.trans (congrArg c eqn)),col,?_⟩
    intro f hf
    apply (forbidden D hd f).1
    rw [col]
    exact absent j inM f hf
  have occurs (j) (hj : j ∈ Q) : (eligible j).Nonempty := by
    obtain ⟨D,hd,neq,col,_⟩ := lonely j hj
    obtain ⟨e,he,sep⟩ := unique D hd neq
    refine ⟨e,mem_filter.mpr ⟨he,?_⟩⟩
    by_contra missing
    rw [← col] at missing
    exact not_disjoint_iff_nonempty_inter.mpr ((forbidden D hd e).1 missing) sep
  have outside (j) (hj : j ∈ Q) : eligible j ⊆ P \ T := by
    intro e he
    obtain ⟨ep, yes⟩ := mem_filter.mp he
    exact mem_sdiff.mpr ⟨ep,fun et => absent j (mem_erase.mp hj).2 e et yes⟩
  suffices matching : ∃ j ∈ Q, ∀ e ∈ eligible j, ∀ f ∈ eligible j, e ≠ f → Disjoint e f by
    obtain ⟨j,hj,good⟩ := matching
    apply color_of_matching_color P H hn pair large linear c inj j
    · intro e ep ej f fp fj
      exact good e (mem_filter.mpr ⟨ep,ej⟩) f (mem_filter.mpr ⟨fp,fj⟩)
    · obtain ⟨x,hx⟩ := occurs j hj
      obtain ⟨px,jx⟩ := mem_filter.mp hx
      have upper : P.filter (fun e => j ∉ supportList H c e) ⊆ P.erase x := by
        intro e he
        obtain ⟨ep,ej⟩ := mem_filter.mp he
        exact mem_erase.mpr ⟨fun eqn => ej (eqn.symm ▸ jx),ep⟩
      have h := card_le_card upper
      have rem := card_erase_add_one px
      omega
  have small := card_le_card subT
  by_cases same : T = S
  · have two : Q.Nonempty := card_pos.mp (by rw [same] at total; omega)
    obtain ⟨j,hj⟩ := two
    have sides (e) (he : e ∈ eligible j) : e = a ∨ e = b := by
      obtain ⟨ep,et⟩ := mem_sdiff.mp (outside j hj he)
      rw [same] at et
      by_contra! bad
      exact et (mem_erase.mpr ⟨bad.2,mem_erase.mpr ⟨bad.1,ep⟩⟩)
    refine ⟨j,hj,?_⟩
    intro e he f hf diff
    rcases sides e he with rfl | rfl <;> rcases sides f hf with rfl | rfl
    · exact (diff rfl).elim
    · exact apart
    · exact apart.symm
    · exact (diff rfl).elim
  have strict : T.card < S.card := lt_of_not_ge fun rev => same (eq_of_subset_of_card_le subT rev)
  have three : T.card + 3 = n := by omega
  obtain ⟨j,hj,l,hl,jl⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  obtain ⟨C,hC,cb,cj,hitsC⟩ := lonely j hj
  obtain ⟨D,hD,db,dl,hitsD⟩ := lonely l hl
  have cd : C ≠ D := fun eqn => jl (cj.symm.trans ((congrArg c eqn).trans dl))
  have sparse (e) (ep : e ∈ P) (A) (ah : A ∈ H) : (e ∩ A).card ≤ 1 := by
    apply linear e (mem_union_left H ep) A (mem_union_right P ah)
    intro eqn
    have light := pair e ep
    have heavy := large A ah
    rw [eqn] at light
    omega
  have exactHit (e A : Finset (Fin n)) (ep : e ∈ P) (ah : A ∈ H)
      (hit : (e ∩ A).Nonempty) : (e ∩ A).card = 1 := by
    have lower := card_pos.mpr hit
    have upper := sparse e ep A ah
    omega
  have cap (A) (ha' : A ∈ H) (E) (he : E ∈ H) (diff : A ≠ E) :=
    linear A (mem_union_right P ha') E (mem_union_right P he) diff
  have cover := three_blockers_cover T B C D (fun e he => pair e (tp he))
    (large B hB) (large C hC) (large D hD) (cap B hB C hC cb.symm)
    (cap B hB D hD db.symm) (cap C hC D hD cd)
    (fun e he => exactHit e B (tp he) hB (hitB e (tp he)))
    (fun e he => exactHit e C (tp he) hC (hitsC e he))
    (fun e he => exactHit e D (tp he) hD (hitsD e he)) three
  have dis : Disjoint (eligible j) (eligible l) := by
    apply disjoint_left.mpr
    intro e ej el
    obtain ⟨ep,je⟩ := mem_filter.mp ej
    have le' := (mem_filter.mp el).2
    rw [← cj] at je
    rw [← dl] at le'
    have sub : e ⊆ B := by
      intro x xe
      have present : x ∈ B ∪ C ∪ D := by rw [cover]; exact mem_univ x
      rcases mem_union.mp present with bc | xd
      · rcases mem_union.mp bc with xb | xc
        · exact xb
        · exact ((forbidden C hC e).2 ⟨x,mem_inter.mpr ⟨xe,xc⟩⟩ je).elim
      · exact ((forbidden D hD e).2 ⟨x,mem_inter.mpr ⟨xe,xd⟩⟩ le').elim
    have limit := sparse e ep B hB
    rw [inter_eq_left.mpr sub,pair e ep] at limit
    omega
  have budget := card_le_card (union_subset (outside j hj) (outside l hl))
  rw [card_union_of_disjoint dis] at budget
  have whole := card_sdiff_add_card_eq_card tp
  have one : (eligible j).card ≤ 1 ∨ (eligible l).card ≤ 1 := by omega
  rcases one with little | little
  · exact ⟨j,hj,fun e he f hf diff => (diff (card_le_one.mp little e he f hf)).elim⟩
  · exact ⟨l,hl,fun e he f hf diff => (diff (card_le_one.mp little e he f hf)).elim⟩

end W64.PairPalette
