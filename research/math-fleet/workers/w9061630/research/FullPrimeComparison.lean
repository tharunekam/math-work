import PrimeBlockInjection

/-! Removing the first prime changes the count of short prime blocks by at most
a square-root sized initial segment. Both endpoints here obey the registered strict cutoff. -/

namespace Erdos358PrimeBlocks

open Finset

noncomputable def fullTotal (b : ℕ) : ℕ := ∑ i ∈ range b, Nat.nth Nat.Prime i
noncomputable def fullBlocks (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range x) ×ˢ (range x)).filter fun q =>
    q.1 < q.2 ∧ fullTotal q.2 - fullTotal q.1 < x

theorem full_shift (b : ℕ) : fullTotal (b+1) = Nat.nth Nat.Prime 0 + total b := by
  induction b with
  | zero => simp [fullTotal,total]
  | succ b ih =>
    have oneStep : fullTotal (b+1+1) = fullTotal (b+1) + Nat.nth Nat.Prime (b+1) := by
      exact sum_range_succ _ _
    have oddStep : total (b+1) = total b + Nat.nth Nat.Prime (b+1) := by
      exact sum_range_succ _ _
    rw [oneStep,ih,oddStep,Nat.add_assoc]

theorem square_le_twice_prefix (b : ℕ) : b*b ≤ 2*fullTotal b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have step : fullTotal (b+1) = fullTotal b + Nat.nth Nat.Prime b := sum_range_succ _ _
    rw [step]
    nlinarith only [ih,Nat.add_two_le_nth_prime b]

theorem full_weight_shift {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    fullTotal b - fullTotal a = total (b-1) - total (a-1) := by
  have shift (q : ℕ) (hq : 0<q) : fullTotal q = Nat.nth Nat.Prime 0 + total (q-1) := by
    have h := full_shift (q-1)
    rwa [show q-1+1=q by omega] at h
  rw [shift b hb,shift a ha,Nat.add_sub_add_left]

/-- With 2x < L², fewer than L possible end cuts can belong to blocks
starting at the omitted prime 2. All other blocks inject into the odd-prime blocks. -/
theorem full_count_le_odd_add (x L : ℕ) (large : 2*x < L*L) :
    (fullBlocks x).card ≤ (blocks x).card + L := by
  classical
  let pred := fun q : ℕ × ℕ => q.1=0
  let starts := (fullBlocks x).filter pred
  let rest := (fullBlocks x).filter fun q => ¬ pred q
  have firstBound : starts.card ≤ L := by
    calc
      starts.card ≤ (range L).card := by
        apply card_le_card_of_injOn (fun q : ℕ × ℕ => q.2)
        · intro q h
          obtain ⟨hb,hz⟩ := mem_filter.mp h
          have zero : q.1=0 := hz
          have wt := (mem_filter.mp hb).2.2
          change fullTotal q.2 - fullTotal q.1 < x at wt
          have t : fullTotal q.2 < x := by simpa [zero,fullTotal] using wt
          have sq := square_le_twice_prefix q.2
          apply mem_range.mpr
          by_contra! wrong
          have impossible := Nat.mul_le_mul wrong wrong
          omega
        · intro q hq r hr eq
          have hq0 : q.1=0 := (mem_filter.mp hq).2
          have hr0 : r.1=0 := (mem_filter.mp hr).2
          exact Prod.ext (hq0.trans hr0.symm) eq
      _ = L := card_range _
  have secondBound : rest.card ≤ (blocks x).card := by
    apply card_le_card_of_injOn (fun q : ℕ × ℕ => (q.1-1,q.2-1))
    · intro q h
      obtain ⟨hb,hn⟩ := mem_filter.mp h
      have neq : q.1≠0 := hn
      obtain ⟨hr,lt,wt⟩ := mem_filter.mp hb
      have hi := mem_range.mp (mem_product.mp hr).2
      have lo := mem_range.mp (mem_product.mp hr).1
      have a : 0<q.1 := by omega
      have b : 0<q.2 := by omega
      have sh := full_weight_shift a b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
        by change q.1-1<q.2-1; omega, by change total (q.2-1)-total (q.1-1)<x; omega⟩
    · intro q hq r hr eq
      have q0 : q.1≠0 := (mem_filter.mp hq).2
      have r0 : r.1≠0 := (mem_filter.mp hr).2
      have qlt := (mem_filter.mp (mem_filter.mp hq).1).2.1
      have rlt := (mem_filter.mp (mem_filter.mp hr).1).2.1
      have e1 : q.1-1 = r.1-1 := congrArg Prod.fst eq
      have e2 : q.2-1 = r.2-1 := congrArg Prod.snd eq
      exact Prod.ext (by omega) (by omega)
  have partition : starts.card + rest.card = (fullBlocks x).card :=
    card_filter_add_card_filter_not (s:=fullBlocks x) pred
  omega

/-- The strict weight cutoff also leaves room to increment both endpoint indices. -/
theorem last_prime_le_weight {a b : ℕ} (h : a < b) :
    Nat.nth Nat.Prime b ≤ total b - total a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have ha : a ≤ k := by omega
  have split := sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i+1)) ha
  change total a + _ = total k at split
  have step : total (k+1) = total k + Nat.nth Nat.Prime (k+1) := sum_range_succ _ _
  rw [step]
  omega

/-- Exactly the positive-start full-prime blocks correspond to the odd-prime blocks. -/
theorem count_positive_starts (x : ℕ) :
    ((fullBlocks x).filter (fun q => q.1 ≠ 0)).card = (blocks x).card := by
  classical
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (fun q : ℕ × ℕ => (q.1-1,q.2-1))
    · intro q h
      obtain ⟨hf,hq⟩ := mem_filter.mp h
      obtain ⟨hr,lt,wt⟩ := mem_filter.mp hf
      have hi := mem_range.mp (mem_product.mp hr).2
      have lo := mem_range.mp (mem_product.mp hr).1
      have sh := full_weight_shift (a:=q.1) (b:=q.2) (by omega) (by omega)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
        by change q.1-1<q.2-1; omega, by change total (q.2-1)-total (q.1-1)<x; omega⟩
    · intro q hq r hr h
      have q0 : q.1≠0 := (mem_filter.mp hq).2
      have r0 : r.1≠0 := (mem_filter.mp hr).2
      have qlt := (mem_filter.mp (mem_filter.mp hq).1).2.1
      have rlt := (mem_filter.mp (mem_filter.mp hr).1).2.1
      have h1 : q.1-1=r.1-1 := congrArg Prod.fst h
      have h2 : q.2-1=r.2-1 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)
  · apply card_le_card_of_injOn (fun q : ℕ × ℕ => (q.1+1,q.2+1))
    · intro q h
      obtain ⟨_,hlt,hwt⟩ := mem_filter.mp h
      have end_prime := last_prime_le_weight hlt
      have endpoint_bound := Nat.add_two_le_nth_prime q.2
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by change q.1+1<x; omega),
        mem_range.mpr (by change q.2+1<x; omega)⟩, by change q.1+1<q.2+1; omega, ?_⟩, by simp⟩
      change fullTotal (q.2+1) - fullTotal (q.1+1) < x
      rwa [full_shift,full_shift,Nat.add_sub_add_left]
    · intro q hq r hr h
      have h1 : q.1+1=r.1+1 := congrArg Prod.fst h
      have h2 : q.2+1=r.2+1 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)

/-- The entire discrepancy is counted by prefix sums which begin with 2. -/
theorem exact_prefix_correction (x : ℕ) :
    (fullBlocks x).card = (blocks x).card +
      ((range x).filter (fun b => 0<b ∧ fullTotal b<x)).card := by
  classical
  let starts := (fullBlocks x).filter (fun q => q.1=0)
  let ends := (range x).filter (fun b => 0<b ∧ fullTotal b<x)
  have exact_starts : starts.card = ends.card := by
    apply Nat.le_antisymm
    · apply card_le_card_of_injOn (fun q : ℕ × ℕ => q.2)
      · intro q hq
        obtain ⟨hf,h0⟩ := mem_filter.mp hq
        obtain ⟨hr,hlt,hwt⟩ := mem_filter.mp hf
        have hz : q.1=0 := h0
        apply mem_filter.mpr
        refine ⟨(mem_product.mp hr).2, by omega, ?_⟩
        simpa [hz,fullTotal] using hwt
      · intro q hq r hr heq
        exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) heq
    · apply card_le_card_of_injOn (fun b : ℕ => (0,b))
      · intro b hb
        obtain ⟨hr,hb,hwt⟩ := mem_filter.mp hb
        have hx := mem_range.mp hr
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by change 0<x; omega),hr⟩,hb,?_⟩,rfl⟩
        simpa [fullTotal] using hwt
      · intro b hb c hc h
        exact congrArg Prod.snd h
  have sums := card_filter_add_card_filter_not (s:=fullBlocks x) (fun q => q.1=0)
  change starts.card + ((fullBlocks x).filter (fun q => q.1≠0)).card = _ at sums
  rw [count_positive_starts,exact_starts] at sums
  change _ = _ + ends.card
  omega

end Erdos358PrimeBlocks
#print axioms Erdos358PrimeBlocks.full_count_le_odd_add
#print axioms Erdos358PrimeBlocks.exact_prefix_correction
