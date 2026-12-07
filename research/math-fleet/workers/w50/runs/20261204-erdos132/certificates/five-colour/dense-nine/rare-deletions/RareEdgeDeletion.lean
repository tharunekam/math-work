import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Erdos132.RareEdgeDeletion
open Finset

variable {α : Type*} [DecidableEq α]

def support (F : Finset (α × α)) : Finset α := F.image Prod.fst ∪ F.image Prod.snd

theorem support_bound (F : Finset (α × α)) : (support F).card≤2*F.card := by
  calc (support F).card ≤ (F.image Prod.fst).card+(F.image Prod.snd).card := card_union_le _ _
       _ ≤ F.card+F.card := Nat.add_le_add card_image_le card_image_le
       _ = 2*F.card := by omega

def incident (F : Finset (α × α)) (w : α) : Finset (α × α) :=
  F.filter fun e => e.1=w ∨ e.2=w

def SevenCore (U : Finset α) (R B : Finset (α × α)) : Prop :=
  ∃ K ⊆ U, K.card=7 ∧ (∀e∈R, e.1∉K ∨ e.2∉K) ∧
    ∃ w∈K, ∀e∈B, e.1∈K → e.2∈K → e.1≠w ∧ e.2≠w

/-- Keep an explicitly protected site while deleting at most two sites. -/
private theorem keep_seven (U D : Finset α) (size : U.card=9) (small : D.card≤2)
    (w : α) (wu : w∈U) (wd : w∉D) : ∃ K ⊆ U\D, K.card=7 ∧ w∈K := by
  have cut := card_sdiff_add_card_inter U D
  have inter : (U∩D).card≤D.card := card_le_card inter_subset_right
  have member : w∈U\D := mem_sdiff.mpr ⟨wu,wd⟩
  have big : 6≤((U\D).erase w).card := by rw [card_erase_of_mem member]; omega
  obtain ⟨T,sub,num⟩ := exists_subset_card_eq big
  have outside : w∉T := fun h => (mem_erase.mp (sub h)).1 rfl
  refine ⟨insert w T,?_,?_,mem_insert_self _ _⟩
  · intro z hz
    rcases mem_insert.mp hz with eq|hit
    · simpa only [eq] using member
    · exact (mem_erase.mp (sub hit)).2
  · rw [card_insert_of_notMem outside,num]

private theorem from_cover (U D : Finset α) (R B : Finset (α × α))
    (size : U.card=9) (small : D.card≤2) (w : α) (wu : w∈U) (wd : w∉D)
    (hitRed : ∀e∈R, e.1∈D ∨ e.2∈D)
    (hitBlue : ∀e∈incident B w, e.1∈D ∨ e.2∈D) : SevenCore U R B := by
  obtain ⟨K,sub,num,keep⟩ := keep_seven U D size small w wu wd
  have away {x : α} (h : x∈K) : x∉D := (mem_sdiff.mp (sub h)).2
  refine ⟨K,fun _ h => (mem_sdiff.mp (sub h)).1,num,?_,w,keep,?_⟩
  · intro e he
    rcases hitRed e he with a|b
    · exact Or.inl (fun h => away h a)
    · exact Or.inr (fun h => away h b)
  · intro e he a b
    have impossible : ¬(e.1=w ∨ e.2=w) := by
      intro close
      rcases hitBlue e (mem_filter.mpr ⟨he,close⟩) with first|last
      · exact away a first
      · exact away b last
    exact ⟨fun h => impossible (Or.inl h),fun h => impossible (Or.inr h)⟩

/-- Choose a different endpoint from the protected site in every edge of the
first class and every touching edge of the second class. -/
theorem from_small_incidence (U : Finset α) (R B : Finset (α × α)) (size : U.card=9)
    (w : α) (wu : w∈U) (simple : ∀e∈R∪B, e.1≠e.2)
    (budget : R.card+(incident B w).card≤2) : SevenCore U R B := by
  let E := R∪incident B w
  let sel := fun e : α × α => if e.1=w then e.2 else e.1
  let D := E.image sel
  have ED : D.card≤2 := (card_image_le.trans (card_union_le _ _)).trans budget
  have safe : w∉D := by
    intro h
    obtain ⟨e,he,v⟩ := mem_image.mp h
    have member : e∈R∪B := by
      rcases mem_union.mp he with r|b
      · exact mem_union_left _ r
      · exact mem_union_right _ (mem_filter.mp b).1
    have distinct := simple e member
    by_cases eq : e.1=w
    · have two : e.2=w := by simpa only [sel,if_pos eq] using v
      exact distinct (eq.trans two.symm)
    · exact eq (by simpa only [sel,if_neg eq] using v)
  have hit (e : α × α) (he : e∈E) : e.1∈D ∨ e.2∈D := by
    have selIn : sel e∈D := mem_image_of_mem sel he
    by_cases eq : e.1=w
    · exact Or.inr (by simpa only [sel,if_pos eq] using selIn)
    · exact Or.inl (by simpa only [sel,if_neg eq] using selIn)
  exact from_cover U D R B size ED w wu safe
    (fun e he => hit e (mem_union_left _ he)) (fun e he => hit e (mem_union_right _ he))

private theorem outside (U T : Finset α) (h : T.card<U.card) : ∃w∈U,w∉T := by
  by_contra! fail
  exact (Nat.not_le_of_lt h) (card_le_card (fun x hx => fail x hx))

private theorem zero_incident (B : Finset (α×α)) (w : α) (absent : w∉support B) :
    incident B w=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e h
  obtain ⟨mem,first|last⟩ := mem_filter.mp h
  · exact absent (mem_union_left _ (mem_image.mpr ⟨e,mem,first⟩))
  · exact absent (mem_union_right _ (mem_image.mpr ⟨e,mem,last⟩))

theorem two_and_four (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (red : R.card≤2) (blue : B.card≤4) (simple : ∀e∈R∪B, e.1≠e.2) : SevenCore U R B := by
  have supportSmall := support_bound B
  obtain ⟨w,wu,absent⟩ := outside U (support B) (by omega)
  apply from_small_incidence U R B size w wu simple
  simpa only [zero_incident B w absent,card_empty,Nat.add_zero] using red

/-- For two three-edge classes, a two-site cover of the first one leaves a
site free of every edge of the second. A class with adjacent edges has such a cover. -/
theorem two_cover_and_three (U D : Finset α) (R B : Finset (α×α))
    (size : U.card=9) (small : D.card≤2) (blue : B.card≤3)
    (hits : ∀e∈R,e.1∈D ∨ e.2∈D) : SevenCore U R B := by
  have bound := card_union_le (support B) D
  have sup := support_bound B
  obtain ⟨w,wu,absent⟩ := outside U (support B∪D) (by omega)
  have noBlue : w∉support B := fun h => absent (mem_union_left _ h)
  apply from_cover U D R B size small w wu (fun h => absent (mem_union_right _ h)) hits
  rw [zero_incident B w noBlue]
  simp

private theorem fiber_sum_le {β : Type*} (U : Finset α) (F : Finset β) (f : β → α) :
    (∑x∈U, (F.filter fun e => f e=x).card)≤F.card := by
  classical
  calc
    (∑x∈U, (F.filter fun e => f e=x).card) =
        ∑x∈U, ∑e∈F, (if f e=x then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      simp only [card_eq_sum_ones,sum_filter]
    _ = ∑e∈F, ∑x∈U, (if f e=x then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ _e∈F, (1:ℕ) := by
      apply sum_le_sum
      intro e he
      by_cases present : f e∈U <;> simp [present]
    _ = F.card := by simp

theorem incidence_sum_le (U : Finset α) (B : Finset (α×α)) :
    (∑x∈U, (incident B x).card)≤2*B.card := by
  classical
  calc
    (∑x∈U, (incident B x).card) ≤
        ∑x∈U, ((B.filter fun e => e.1=x).card+(B.filter fun e => e.2=x).card) := by
      apply sum_le_sum
      intro x hx
      have sub : incident B x ⊆ (B.filter fun e => e.1=x) ∪ (B.filter fun e => e.2=x) := by
        intro e he
        obtain ⟨hit,first|last⟩ := mem_filter.mp he
        · exact mem_union_left _ (mem_filter.mpr ⟨hit,first⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hit,last⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    _ = (∑x∈U, (B.filter fun e => e.1=x).card) +
        (∑x∈U, (B.filter fun e => e.2=x).card) := sum_add_distrib
    _ ≤ B.card+B.card := Nat.add_le_add (fiber_sum_le U B Prod.fst) (fiber_sum_le U B Prod.snd)
    _ = _ := by omega

theorem one_and_five (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (red : R.card≤1) (blue : B.card≤5) (simple : ∀e∈R∪B,e.1≠e.2) : SevenCore U R B := by
  have small := incidence_sum_le U B
  have found : ∃w∈U,(incident B w).card≤1 := by
    by_contra! bad
    have lower : (∑ _w∈U,(2:ℕ))≤∑w∈U,(incident B w).card :=
      sum_le_sum (fun w hw => bad w hw)
    simp [size] at lower
    omega
  obtain ⟨w,wu,low⟩ := found
  exact from_small_incidence U R B size w wu simple (by omega)

def Adjacent (R : Finset (α×α)) : Prop :=
  ∃e∈R, ∃f∈R, e≠f ∧ ∃x : α, (x=e.1 ∨ x=e.2) ∧ (x=f.1 ∨ x=f.2)

private theorem cover_adjacent_three (R : Finset (α×α)) (size : R.card≤3)
    (adj : Adjacent R) :
    ∃ D : Finset α, D.card≤2 ∧ ∀e∈R,e.1∈D ∨ e.2∈D := by
  classical
  obtain ⟨e,he,f,hf,ne,x,xe,xf⟩ := adj
  let rest := (R.erase e).erase f
  let D := insert x (rest.image Prod.fst)
  have fmem : f∈R.erase e := mem_erase.mpr ⟨ne.symm,hf⟩
  have last : rest.card≤1 := by
    dsimp [rest]
    rw [card_erase_of_mem fmem,card_erase_of_mem he]
    omega
  have old : (rest.image Prod.fst).card≤rest.card := card_image_le
  have small : D.card≤2 := by
    dsimp [D]
    by_cases present : x∈rest.image Prod.fst
    · rw [insert_eq_of_mem present]
      omega
    · rw [card_insert_of_notMem present]
      omega
  refine ⟨D,small,?_⟩
  intro g hg
  have mem : x∈D := mem_insert_self _ _
  by_cases eq : g=e
  · subst g
    rcases xe with a|b
    · exact Or.inl (a ▸ mem)
    · exact Or.inr (b ▸ mem)
  by_cases eq2 : g=f
  · subst g
    rcases xf with a|b
    · exact Or.inl (a ▸ mem)
    · exact Or.inr (b ▸ mem)
  · have gr : g∈rest := mem_erase.mpr ⟨eq2,mem_erase.mpr ⟨eq,hg⟩⟩
    exact Or.inl (mem_insert_of_mem (mem_image_of_mem Prod.fst gr))

/-- This structural reduction applies to arbitrary graphs on nine sites. No
geometry, diagram classification or input-specific certificate is required. -/
theorem reduce (U : Finset α) (R B : Finset (α×α)) (size : U.card=9)
    (red : R.Nonempty) (blue : B.Nonempty) (budget : R.card+B.card≤6)
    (simple : ∀e∈R∪B,e.1≠e.2) :
    SevenCore U R B ∨ SevenCore U B R ∨
      (R.card=3 ∧ B.card=3 ∧ ¬Adjacent R ∧ ¬Adjacent B) := by
  have rp := card_pos.mpr red
  have bp := card_pos.mpr blue
  have reverse : ∀e∈B∪R,e.1≠e.2 := by simpa only [union_comm B R] using simple
  by_cases r1 : R.card≤1
  · exact Or.inl (one_and_five U R B size r1 (by omega) simple)
  by_cases b1 : B.card≤1
  · exact Or.inr (Or.inl (one_and_five U B R size b1 (by omega) reverse))
  by_cases r2 : R.card≤2
  · exact Or.inl (two_and_four U R B size r2 (by omega) simple)
  by_cases b2 : B.card≤2
  · exact Or.inr (Or.inl (two_and_four U B R size b2 (by omega) reverse))
  have r3 : R.card=3 := by omega
  have b3 : B.card=3 := by omega
  by_cases ra : Adjacent R
  · obtain ⟨D,small,hit⟩ := cover_adjacent_three R r3.le ra
    exact Or.inl (two_cover_and_three U D R B size small b3.le hit)
  by_cases ba : Adjacent B
  · obtain ⟨D,small,hit⟩ := cover_adjacent_three B b3.le ba
    exact Or.inr (Or.inl (two_cover_and_three U D B R size small r3.le hit))
  exact Or.inr (Or.inr ⟨r3,b3,ra,ba⟩)

end Erdos132.RareEdgeDeletion
#print axioms Erdos132.RareEdgeDeletion.from_small_incidence
#print axioms Erdos132.RareEdgeDeletion.two_and_four
#print axioms Erdos132.RareEdgeDeletion.two_cover_and_three

#print axioms Erdos132.RareEdgeDeletion.one_and_five

#print axioms Erdos132.RareEdgeDeletion.reduce
