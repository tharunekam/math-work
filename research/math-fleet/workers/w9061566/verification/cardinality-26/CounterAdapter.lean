import CollisionBudgets
import PrefixSemantics

/-! Finset interpretation of the cutoff's collision counters. -/

namespace Erdos28.PrefixCounter

open Finset Erdos28.PrefixBudget
open Erdos28.PrefixCutoff hiding insert

def chosen (c : ℕ → Bool) (n : ℕ) : Finset ℕ := (follow c n).points.toFinset

private def selected (P : Finset ℕ) (k : ℕ → Bool) : Finset (ℕ × ℕ) :=
  (pairFin P).filter (fun p => k (value p) = true)

private def deficit (P : Finset ℕ) (k : ℕ → Bool) : ℕ :=
  (selected P k).card - ((selected P k).image value).card

private theorem mem_selected (P : Finset ℕ) (k : ℕ → Bool) (a b : ℕ) :
    (a,b) ∈ selected P k ↔ a ∈ P ∧ b ∈ P ∧ a ≤ b ∧ k (a+b) = true := by
  constructor
  · intro hp
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact ⟨ha,hb,hle,hk⟩
  · rintro ⟨ha,hb,hle,hk⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hle⟩,hk⟩

/-- Removing new, redundant inputs preserves the enlarged image, so each such
input increases the difference between domain and image sizes by at least one. -/
private theorem gain_of_redundant {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (A B H : Finset α) (ab : A ⊆ B) (hb : H ⊆ B)
    (fresh : ∀ p ∈ H, p ∉ A) (old : ∀ p ∈ H, f p ∈ A.image f) :
    A.card - (A.image f).card + H.card ≤ B.card - (B.image f).card := by
  classical
  have keep : A ⊆ B \ H := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨ab hp,fun hx => fresh p hx hp⟩
  have covered : B.image f ⊆ (B \ H).image f := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    by_cases hh : p ∈ H
    · obtain ⟨q,hq,he⟩ := Finset.mem_image.mp (old p hh)
      exact Finset.mem_image.mpr ⟨q,keep hq,he⟩
    · exact Finset.mem_image.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hh⟩,rfl⟩
  have t := image_budget f A (B \ H) (B.image f) keep covered
  have ti : (A.image f ∩ B.image f).card ≤ (A.image f).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hc := Finset.card_sdiff_add_card_eq_card hb
  have ia : (A.image f).card ≤ A.card := Finset.card_image_le
  omega

private def hits (c : ℕ → Bool) (n : ℕ) (k : ℕ → Bool) : List ℕ :=
  (follow c n).points.filter (fun a => (follow c n).sums.testBit (n+a) && k (n+a))

private theorem hit_old {c : ℕ → Bool} {n a : ℕ} {k : ℕ → Bool}
    (ha : a ∈ hits c n k) :
    a ∈ chosen c n ∧ a < n ∧ k (a+n) = true ∧
      value (a,n) ∈ (selected (chosen c n) k).image value := by
  obtain ⟨hp,he⟩ := List.mem_filter.mp ha
  have both : (follow c n).sums.testBit (n+a) = true ∧ k (n+a) = true := by
    simpa only [Bool.and_eq_true] using he
  obtain ⟨bit,hk⟩ := both
  have haN := ((points_iff c n a).mp hp).1
  have hk' : k (a+n) = true := by simpa only [Nat.add_comm a n] using hk
  refine ⟨List.mem_toFinset.mpr hp,haN,hk',?_⟩
  obtain ⟨x,hx,y,hy,hs⟩ := (sums_iff c n (n+a)).mp bit
  have hxp : x ∈ chosen c n := List.mem_toFinset.mpr hx
  have hyp : y ∈ chosen c n := List.mem_toFinset.mpr hy
  rcases le_total x y with hxy | hyx
  · have hsum : x+y = a+n := by omega
    exact Finset.mem_image.mpr ⟨(x,y),(mem_selected _ _ _ _).mpr
      ⟨hxp,hyp,hxy,by rw [hsum]; exact hk'⟩,hsum⟩
  · have hsum : y+x = a+n := by omega
    exact Finset.mem_image.mpr ⟨(y,x),(mem_selected _ _ _ _).mpr
      ⟨hyp,hxp,hyx,by rw [hsum]; exact hk'⟩,hsum⟩

private theorem one_step (c : ℕ → Bool) (n : ℕ) (k : ℕ → Bool) :
    deficit (chosen c n) k + (hits c n k).length ≤ deficit (insert n (chosen c n)) k := by
  classical
  let P := chosen c n
  let A := selected P k
  let B := selected (insert n P) k
  let L := hits c n k
  let H := L.toFinset.image (fun a => (a,n))
  have expand : A ⊆ B := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,hab,hk⟩ := (mem_selected _ _ _ _).mp hp
    exact (mem_selected _ _ _ _).mpr ⟨Finset.mem_insert_of_mem ha,
      Finset.mem_insert_of_mem hb,hab,hk⟩
  have member : H ⊆ B := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hs := hit_old (List.mem_toFinset.mp ha : a ∈ hits c n k)
    exact (mem_selected _ _ _ _).mpr ⟨Finset.mem_insert_of_mem hs.1,
      Finset.mem_insert_self _ _,hs.2.1.le,hs.2.2.1⟩
  have nn : n ∉ P := by
    intro h
    have h' := ((points_iff c n n).mp (List.mem_toFinset.mp h)).1
    omega
  have fresh : ∀ p ∈ H, p ∉ A := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    intro ha
    exact nn ((mem_selected _ _ _ _).mp ha).2.1
  have old : ∀ p ∈ H, value p ∈ A.image value := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (hit_old (List.mem_toFinset.mp ha : a ∈ hits c n k)).2.2.2
  have nodup : L.Nodup := (points_nodup c n).filter _
  have size : H.card = L.length := by
    calc
      H.card = L.toFinset.card := Finset.card_image_of_injective _
        (fun a b h => congrArg Prod.fst h)
      _ = _ := List.toFinset_card_of_nodup nodup
  have ans := gain_of_redundant value A B H expand member fresh old
  rw [size] at ans
  exact ans

/-- The counters are bounded by the collisions of their actual prefix Finsets. -/
theorem counter_bounds (c : ℕ → Bool) (n : ℕ) :
    (follow c n).totalRepeats ≤ (pairFin (chosen c n)).card - (sums (chosen c n)).card ∧
    (follow c n).oddRepeats ≤ (oddPair (chosen c n)).card - (oddSums (chosen c n)).card := by
  have aux (j : ℕ) :
      (follow c j).totalRepeats ≤ deficit (chosen c j) (fun _ => true) ∧
      (follow c j).oddRepeats ≤ deficit (chosen c j) (fun s => decide (s%2=1)) := by
    induction j with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ m ih =>
      cases h : c m with
      | false => simpa only [chosen,follow,h,Bool.false_eq_true, ↓reduceIte] using ih
      | true =>
        have points : chosen c (m+1) = insert m (chosen c m) := by
          ext a
          simp [chosen,follow,h,PrefixCutoff.insert]
        rw [points]
        constructor
        · have t := (Nat.add_le_add_right ih.1 ((hits c m (fun _ => true)).length)).trans
              (one_step c m (fun _ => true))
          simpa [follow,h,PrefixCutoff.insert,countHits_total,hits] using t
        · have t := (Nat.add_le_add_right ih.2 ((hits c m (fun s => decide (s%2=1))).length)).trans
              (one_step c m (fun s => decide (s%2=1)))
          simpa [follow,h,PrefixCutoff.insert,countHits_odd,hits] using t
  simpa [deficit,selected,sums,oddPair,oddSums] using aux n

/-- The finite search cutoff and the two Finset budgets rule out all 26-point covers. -/
theorem no_cover_26_of_closed (closed : feasible 62 0 empty = false) (T : Finset ℕ)
    (hk : T.card = 26) (cov : ∀ n ≤ 328, ∃ a ∈ T, ∃ b ∈ T, a+b=n) : False := by
  classical
  let c : ℕ → Bool := fun a => decide (a ∈ T)
  have sub : chosen c 62 ⊆ T := by
    intro a ha
    have h := ((points_iff c 62 a).mp (List.mem_toFinset.mp ha)).2
    exact of_decide_eq_true h
  have limits := collision_budgets_26 (chosen c 62) T sub hk cov
  have count := counter_bounds c 62
  have violations := violations_of_closed closed c (by
    intro i hi
    obtain ⟨a,ha,b,hb,hs⟩ := cov i (by omega)
    exact covering_step_of_sum c i ⟨a,decide_eq_true ha,b,decide_eq_true hb,hs⟩)
  omega

end Erdos28.PrefixCounter

#print axioms Erdos28.PrefixCounter.counter_bounds
#print axioms Erdos28.PrefixCounter.no_cover_26_of_closed
