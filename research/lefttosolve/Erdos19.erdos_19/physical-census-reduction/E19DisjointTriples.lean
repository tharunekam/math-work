import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace E19DisjointTriples

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Two shared distinct sites would violate linearity. -/
private theorem equal_of_two {F : Finset (Finset α)}
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    {A B : Finset α} (ha : A∈F) (hb : B∈F) {x y : α} (xy : x≠y)
    (ax : x∈A) (bx : x∈B) (ay : y∈A) (by' : y∈B) : A=B := by
  by_contra ne
  exact xy (Finset.card_le_one.mp (linear A ha B hb ne) x (Finset.mem_inter.mpr ⟨ax,bx⟩)
    y (Finset.mem_inter.mpr ⟨ay,by'⟩))

/-- Lines through x inject into a transverse triple by their intersection.
This controls every point of an intersecting family without a common point. -/
private theorem star_le {F : Finset (Finset α)}
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (meets : ∀ A∈F, ∀ B∈F, ∃ p∈A, p∈B)
    (x : α) {B : Finset α} (hb : B∈F) (miss : x∉B) :
    (F.filter (fun A => x∈A)).card ≤ B.card := by
  classical
  let S:=F.filter (fun A => x∈A)
  have hit (A : S) : ∃ p∈A.val, p∈B :=
    meets A.val (Finset.mem_filter.mp A.property).1 B hb
  let pick (A : S) : B := ⟨Classical.choose (hit A),(Classical.choose_spec (hit A)).2⟩
  apply Finset.card_le_card_of_injective (f:=pick)
  intro A C eq
  have ac : (pick A).val=(pick C).val := congrArg Subtype.val eq
  have pA : (pick A).val∈A.val := (Classical.choose_spec (hit A)).1
  have pC : (pick A).val∈C.val := by rw [ac];exact (Classical.choose_spec (hit C)).1
  have distinct : x≠(pick A).val := by
    intro e
    apply miss
    rw [e]
    exact (pick A).property
  have aa := Finset.mem_filter.mp A.property
  have cc := Finset.mem_filter.mp C.property
  exact Subtype.ext (equal_of_two linear aa.1 cc.1 distinct aa.2 cc.2 pA pC)

/-- With a common site, the other two sites of each triple form disjoint petals. -/
private theorem pencil_bound {F : Finset (Finset α)} {S : Finset α}
    (inside : ∀ A∈F, A⊆S) (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (x : α) (common : ∀ A∈F, x∈A) :
    2*F.card ≤ (S.erase x).card := by
  classical
  have dis : (F : Set (Finset α)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro y ay by'
    have a := Finset.mem_erase.mp ay
    have b := Finset.mem_erase.mp by'
    exact ne (equal_of_two linear ha hb a.1.symm (common A ha) (common B hb) a.2 b.2)
  have sub : (F.biUnion fun A => A.erase x) ⊆ S.erase x := by
    intro y hy
    obtain ⟨A,ha,h⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,inside A ha (Finset.mem_erase.mp h).2⟩
  calc
    2*F.card = ∑ _A∈F, (2:ℕ) := by simp [Nat.mul_comm]
    _ = ∑ A∈F, (A.erase x).card := Finset.sum_congr rfl (fun A h => by
      rw [Finset.card_erase_of_mem (common A h),triple A h])
    _ = (F.biUnion fun A => A.erase x).card := (Finset.card_biUnion dis).symm
    _ ≤ (S.erase x).card := Finset.card_le_card sub

private theorem count_through_triple {F : Finset (Finset α)} {B : Finset α} (hb : B∈F)
    (three : B.card=3) (meets : ∀ A∈F, ∀ C∈F, ∃ p∈A, p∈C)
    (star : ∀ x∈B, (F.filter fun A => x∈A).card≤3) : F.card≤7 := by
  classical
  let neighbors (x : α) := (F.filter (fun A => x∈A)).erase B
  have small (x : α) (hx : x∈B) : (neighbors x).card≤2 := by
    have h:=star x hx
    dsimp [neighbors]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb,hx⟩)]
    omega
  have sub : F.erase B ⊆ B.biUnion neighbors := by
    intro A h
    have a := Finset.mem_erase.mp h
    obtain ⟨x,xb,xa⟩ := meets B hb A a.2
    exact Finset.mem_biUnion.mpr ⟨x,xb,Finset.mem_erase.mpr ⟨a.1,Finset.mem_filter.mpr ⟨a.2,xa⟩⟩⟩
  have bound : (F.erase B).card≤6 := calc
    _ ≤ (B.biUnion neighbors).card := Finset.card_le_card sub
    _ ≤ ∑ x∈B,(neighbors x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x∈B, (2:ℕ) := Finset.sum_le_sum small
    _ = 6 := by simp [three]
  have erase := Finset.card_erase_add_one hb
  omega

/-- An intersecting linear family of triples without a common point has
at most seven members. Choose one triple and count the other triples meeting it. -/
private theorem nonpencil_bound {F : Finset (Finset α)}
    (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (meets : ∀ A∈F, ∀ B∈F, ∃ p∈A, p∈B)
    (nocenter : ¬∃ x, ∀ A∈F, x∈A) (nonempty : F.Nonempty) :
    F.card≤7 := by
  classical
  obtain ⟨B,hb⟩ := nonempty
  apply count_through_triple hb (triple B hb) meets
  intro x _
  have miss : ∃ A∈F, x∉A := by
    by_contra! h
    exact nocenter ⟨x,h⟩
  obtain ⟨A,ha,notx⟩ := miss
  exact (star_le linear meets x ha notx).trans (triple A ha).le

/-- Eight linear triples on at most twelve sites contain two disjoint triples. -/
theorem disjoint_of_eight {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  classical
  by_contra failed
  have meet (A : Finset α) (ha : A∈F) (B : Finset α) (hb : B∈F) : ∃ p∈A, p∈B := by
    by_cases eq : A=B
    · subst B
      have nonempty : A.Nonempty := Finset.card_pos.mp (by have size:=triple A ha; omega)
      obtain ⟨p,hp⟩ := nonempty
      exact ⟨p,hp,hp⟩
    · by_contra! empty
      apply failed
      refine ⟨A,ha,B,hb,eq,Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      exact empty x hx hy
  by_cases center : ∃ x, ∀ A∈F, x∈A
  · obtain ⟨x,common⟩ := center
    have bound := (pencil_bound inside triple linear x common).trans Finset.card_erase_le
    omega
  · have bound := nonpencil_bound triple linear meet center (Finset.card_pos.mp (by omega))
    omega

omit [DecidableEq α] in
/-- Each nontriple costs at least five pair replacements, whereas each triple
costs two. Thus nine large blocks within budget 23 include at least eight triples. -/
theorem triple_penalty {F : Finset (Finset α)} (large : ∀ A∈F, 3≤A.card) :
    5*F.card ≤ (∑ A∈F, (A.card.choose 2-1))+3*(F.filter fun A => A.card=3).card := by
  classical
  let T:=F.filter fun A => A.card=3
  have localCost (A : Finset α) (ha : A∈F) :
      5 ≤ (A.card.choose 2-1)+(if A.card=3 then 3 else 0) := by
    by_cases equal : A.card=3
    · rw [if_pos equal,equal] ; decide
    · rw [if_neg equal]
      have lo := large A ha
      have h := Nat.choose_le_choose 2 (show 4≤A.card by omega)
      change 6≤A.card.choose 2 at h
      omega
  have paid : 5*F.card ≤ (∑ A∈F, (A.card.choose 2-1))+3*T.card := calc
    _ = ∑ _A∈F,(5:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ A∈F,((A.card.choose 2-1)+(if A.card=3 then 3 else 0)) := Finset.sum_le_sum localCost
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        _ = ∑ _A∈T,(3:ℕ) := by simp only [T,Finset.sum_filter]
        _ = _ := by simp [Nat.mul_comm]
  exact paid

omit [DecidableEq α] in
theorem triples_within_budget {F : Finset (Finset α)}
    (large : ∀ A∈F, 3≤A.card) (budget : (∑ A∈F, (A.card.choose 2-1))≤23)
    (nine : 9≤F.card) : 8≤(F.filter fun A => A.card=3).card := by
  have paid := triple_penalty large
  omega

omit [DecidableEq α] in
theorem all_triples_of_eleven {F : Finset (Finset α)}
    (large : ∀ A∈F, 3≤A.card) (budget : (∑ A∈F, (A.card.choose 2-1))≤23)
    (eleven : F.card=11) : ∀ A∈F, A.card=3 := by
  have paid := triple_penalty large
  have cap := Finset.card_filter_le F (fun A => A.card=3)
  have equal : (F.filter fun A => A.card=3).card=F.card := by omega
  exact Finset.card_filter_eq_iff.mp equal

theorem disjoint_within_budget {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (budget : (∑ A∈F, (A.card.choose 2-1))≤23) (nine : 9≤F.card) :
    ∃ A∈F, ∃ B∈F, A.card=3 ∧ B.card=3 ∧ A≠B ∧ Disjoint A B := by
  let T := F.filter fun A => A.card=3
  have eight : 8≤T.card := triples_within_budget large budget nine
  obtain ⟨A,ha,B,hb,ne,dis⟩ := disjoint_of_eight (F:=T) sites
    (fun A h => inside A (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun A h B j => linear A (Finset.mem_filter.mp h).1 B (Finset.mem_filter.mp j).1) eight
  exact ⟨A,(Finset.mem_filter.mp ha).1,B,(Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,ne,dis⟩

/-- Six triples already force the absence of a common site on at most twelve
sites. If eight arbitrary large blocks were pairwise intersecting, all their
point degrees would then be at most three, using an avoiding triple. -/
theorem some_disjoint_of_six_triples {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (six : 6≤(F.filter fun A => A.card=3).card) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  classical
  let T:=F.filter fun A => A.card=3
  have size : 6≤T.card := six
  obtain ⟨B,hb⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  have b:=Finset.mem_filter.mp hb
  have avoid (x : α) : ∃ A∈T, x∉A := by
    by_contra! common
    have petal := pencil_bound (F:=T) (fun A h => inside A (Finset.mem_filter.mp h).1)
      (fun A h => (Finset.mem_filter.mp h).2)
      (fun A h C j => linear A (Finset.mem_filter.mp h).1 C (Finset.mem_filter.mp j).1) x common
    have xs := inside B b.1 (common B hb)
    have erase := Finset.card_erase_add_one xs
    omega
  by_contra failed
  have meets (A : Finset α) (ha : A∈F) (C : Finset α) (hc : C∈F) : ∃ p∈A, p∈C := by
    by_cases same : A=C
    · subst C
      obtain ⟨p,h⟩ := Finset.card_pos.mp (show 0<A.card by have n:=large A ha; omega)
      exact ⟨p,h,h⟩
    · by_contra! empty
      apply failed
      refine ⟨A,ha,C,hc,same,Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      exact empty x hx hy
  have cap := count_through_triple b.1 b.2 meets (fun x _ => by
    obtain ⟨A,ha,xmiss⟩ := avoid x
    have data:=Finset.mem_filter.mp ha
    exact (star_le linear meets x data.1 xmiss).trans data.2.le)
  omega

theorem disjoint_at_eight {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S) (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (budget : (∑ A∈F, (A.card.choose 2-1))≤23) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  apply some_disjoint_of_six_triples sites inside large linear _ eight
  have bound:=triple_penalty large
  omega

end E19DisjointTriples
#print axioms E19DisjointTriples.disjoint_of_eight
#print axioms E19DisjointTriples.triples_within_budget
#print axioms E19DisjointTriples.disjoint_within_budget
#print axioms E19DisjointTriples.all_triples_of_eleven
#print axioms E19DisjointTriples.disjoint_at_eight
