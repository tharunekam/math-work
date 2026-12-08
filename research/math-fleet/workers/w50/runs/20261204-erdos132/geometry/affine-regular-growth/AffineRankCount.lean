import Mathlib

namespace Erdos132.AffineGrowth
open Finset
open scoped BigOperators

/-- Distinct nonnegative codes have total successor at least the triangular number. -/
theorem successor_sum_lower (s : Finset ℕ) : s.card*(s.card+1) ≤ 2*∑ x ∈ s, (x+1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s high ih =>
    have outside : a ∉ s := fun h => (lt_irrefl a) (high a h)
    have included : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (high x hx)
    have small : s.card ≤ a := by simpa only [Finset.card_range] using Finset.card_le_card included
    rw [Finset.card_insert_of_notMem outside,Finset.sum_insert outside]
    nlinarith only [ih,small]

def gapCode (N : ℕ) (p : ℕ × ℕ) : ℕ := (p.2-p.1-1)*N+p.1

/-- Base N recovers the first rank and the strictly positive rank difference. -/
theorem gapCode_injective {N : ℕ} {p q : ℕ × ℕ} (hp : p.1<p.2) (hq : q.1<q.2)
    (pu : p.2<N) (qu : q.2<N) (equal : gapCode N p=gapCode N q) : p=q := by
  have first : p.1=q.1 := by
    calc p.1 = gapCode N p % N := (Nat.mul_add_mod_of_lt (hp.trans pu)).symm
         _ = gapCode N q % N := congrArg (fun c => c%N) equal
         _ = q.1 := Nat.mul_add_mod_of_lt (hq.trans qu)
  unfold gapCode at equal
  rw [first] at equal
  have products := Nat.add_right_cancel equal
  have gaps := Nat.eq_of_mul_eq_mul_right (by omega : 0<N) products
  exact Prod.ext first (by omega)

theorem gapCode_cost {N : ℕ} (p : ℕ × ℕ) (h : p.1<p.2) (bound : p.2<N) :
    gapCode N p + 1 ≤ N*(p.2-p.1) := by
  have count : p.2-p.1-1+1=p.2-p.1 := by omega
  calc gapCode N p + 1 ≤ (p.2-p.1-1)*N+N := by unfold gapCode; omega
       _ = (p.2-p.1-1+1)*N := by ring
       _ = N*(p.2-p.1) := by rw [count,Nat.mul_comm]

/-- A family of distinct ordered rank pairs costs the sum of its rank differences. -/
theorem rank_pair_inequality {α : Type*} (s : Finset α) (pair : α → ℕ × ℕ) (N : ℕ)
    (asc : ∀ i ∈ s, (pair i).1 < (pair i).2)
    (bound : ∀ i ∈ s, (pair i).2 < N) (distinct : Set.InjOn pair s) :
    s.card*(s.card+1) ≤ 2*N*∑ i ∈ s, ((pair i).2-(pair i).1) := by
  classical
  let code (i : α) := gapCode N (pair i)
  have injective : Set.InjOn code s := by
    intro i hi j hj h
    exact distinct hi hj (gapCode_injective (asc i hi) (asc j hj) (bound i hi) (bound j hj) h)
  have lower := successor_sum_lower (s.image code)
  have reorder : (∑ z ∈ s.image code, (z+1)) = ∑ i ∈ s, (code i+1) := Finset.sum_image injective
  rw [Finset.card_image_of_injOn injective,reorder] at lower
  have upper : (∑ i ∈ s, (code i+1)) ≤ N*∑ i ∈ s, ((pair i).2-(pair i).1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => gapCode_cost (pair i) (asc i hi) (bound i hi))
  calc s.card*(s.card+1) ≤ 2*∑ i ∈ s, (code i+1) := lower
       _ ≤ 2*(N*∑ i ∈ s, ((pair i).2-(pair i).1)) := Nat.mul_le_mul_left 2 upper
       _ = 2*N*∑ i ∈ s, ((pair i).2-(pair i).1) := (Nat.mul_assoc _ _ _).symm

private theorem telescope (f : ℕ → ℕ) (m : ℕ) :
    (∀ j<m, f j ≤ f (j+1)) → f 0 + ∑ j ∈ Finset.range m, (f (j+1)-f j)=f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro asc
    have previous := ih (fun j hj => asc j (Nat.lt_succ_of_lt hj))
    rw [Finset.sum_range_succ,← Nat.add_assoc,previous]
    have last := asc m (Nat.lt_succ_self _)
    omega

/-- Ranks of translated consecutive products. The parameter m counts gaps, so
each represented sequence has m+1 points. No monotonicity beyond the final term is required. -/
theorem translated_rank_count {α : Type*} (b : Finset α) (m N : ℕ) (rank : α → ℕ → ℕ)
    (asc : ∀ x ∈ b, ∀ j<m, rank x j < rank x (j+1))
    (bound : ∀ x ∈ b, ∀ j≤m, rank x j < N)
    (distinct : ∀ x ∈ b, ∀ y ∈ b, ∀ i<m, ∀ j<m,
      rank x i=rank y j → rank x (i+1)=rank y (j+1) → x=y ∧ i=j) :
    (b.card*m)*(b.card*m+1) ≤ 2*N*(b.card*(N-1)) := by
  classical
  let edges := b ×ˢ Finset.range m
  let pair (p : α × ℕ) := (rank p.1 p.2,rank p.1 (p.2+1))
  have member {p : α × ℕ} (hp : p∈edges) : p.1∈b ∧ p.2<m :=
    ⟨(Finset.mem_product.mp hp).1,Finset.mem_range.mp (Finset.mem_product.mp hp).2⟩
  have valid : ∀ p ∈ edges, (pair p).1<(pair p).2 :=
    fun p hp => asc p.1 (member hp).1 p.2 (member hp).2
  have endBound : ∀ p ∈ edges, (pair p).2<N :=
    fun p hp => bound p.1 (member hp).1 _ (member hp).2
  have unique : Set.InjOn pair edges := by
    intro p hp q hq e
    obtain ⟨ef,es⟩ := distinct p.1 (member hp).1 q.1 (member hq).1
      p.2 (member hp).2 q.2 (member hq).2 (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext ef es
  have result := rank_pair_inequality edges pair N valid endBound unique
  have cost : (∑ p ∈ edges, ((pair p).2-(pair p).1)) ≤ b.card*(N-1) := by
    change (∑ p ∈ b ×ˢ Finset.range m, (rank p.1 (p.2+1)-rank p.1 p.2)) ≤ _
    rw [Finset.sum_product]
    calc (∑ x ∈ b, ∑ j ∈ Finset.range m, (rank x (j+1)-rank x j)) ≤ ∑ _x ∈ b, (N-1) := by
           apply Finset.sum_le_sum
           intro x hx
           have sum := telescope (rank x) m (fun j hj => (asc x hx j hj).le)
           have final := bound x hx m (le_refl m)
           omega
         _ = b.card*(N-1) := by simp
  have size : edges.card=b.card*m := by simp [edges]
  rw [size] at result
  exact result.trans (Nat.mul_le_mul_left (2*N) cost)

end Erdos132.AffineGrowth
#print axioms Erdos132.AffineGrowth.successor_sum_lower
#print axioms Erdos132.AffineGrowth.gapCode_injective
#print axioms Erdos132.AffineGrowth.gapCode_cost
#print axioms Erdos132.AffineGrowth.rank_pair_inequality
#print axioms Erdos132.AffineGrowth.translated_rank_count
