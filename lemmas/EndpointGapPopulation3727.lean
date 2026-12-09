module

public import EndpointGapInvolution3727
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt

/-! Counting fixed gap pairs by their common offset, orientation, and middle mark. -/

@[expose] public section

namespace EndpointGapPopulation

open Finset EndpointGapInvolution


/-- Strictly increasing pairs from `S` whose difference is at most `K`. -/
def nearPairs (S : Finset Nat) (K : Nat) : Finset (Nat × Nat) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ K)

/-- Each member of a bin except its maximum begins a close pair.
The maxima map injectively to bins of width `K + 1`. -/
theorem near_count {S : Finset Nat} {H K : Nat} (cap : ∀ d ∈ S, d ≤ H) :
    S.card ≤ (nearPairs S K).card + (H / (K + 1) + 1) := by
  classical
  let bin (x : Nat) := x / (K + 1)
  let hasLarger (x : Nat) := ∃ y ∈ S, x < y ∧ bin y = bin x
  let next (x : Nat) := if h : hasLarger x then h.choose else x
  have close {x y : Nat} (h : bin y = bin x) : y - x ≤ K := by
    apply Nat.sub_le_iff_le_add'.mpr
    change y / (K + 1) = x / (K + 1) at h
    calc
      y = y / (K + 1) * (K + 1) + y % (K + 1) := (Nat.div_add_mod' _ _).symm
      _ = x / (K + 1) * (K + 1) + y % (K + 1) := by rw [h]
      _ ≤ x + K := Nat.add_le_add (Nat.div_mul_le_self _ _)
        (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ K)))
  have pairs : (S.filter hasLarger).card ≤ (nearPairs S K).card := by
    apply card_le_card_of_injOn (fun x => (x, next x))
    · intro x hx
      obtain ⟨hxS, h⟩ := mem_filter.mp hx
      have hn : next x ∈ S ∧ x < next x ∧ bin (next x) = bin x := by
        simpa only [next, dif_pos h] using h.choose_spec
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hxS, hn.1⟩, hn.2.1, close hn.2.2⟩
    · intro x _ y _ h
      exact congrArg Prod.fst h
  have bins : (S.filter (fun x => ¬ hasLarger x)).card ≤ (range (H / (K + 1) + 1)).card := by
    apply card_le_card_of_injOn bin
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (cap x (mem_filter.mp hx).1)))
    · intro x hx y hy h
      obtain ⟨hxS, hxMax⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyMax⟩ := mem_filter.mp hy
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · exact (hxMax ⟨y, hyS, hxy, h.symm⟩).elim
      · exact hxy
      · exact (hyMax ⟨x, hxS, hxy, h⟩).elim
  rw [card_range] at bins
  calc
    S.card = (S.filter hasLarger).card + (S.filter (fun x => ¬ hasLarger x)).card :=
      (card_filter_add_card_filter_not (s := S) hasLarger).symm
    _ ≤ _ := Nat.add_le_add pairs bins


/-- The actual marked points up to a specified bound. -/
noncomputable def marksTo (b : Nat → Nat) (B : Nat) : Finset Nat := by
  classical
  exact (Icc 1 B).filter (Mark b)

theorem mem_marksTo {b : Nat → Nat} {B x : Nat} :
    x ∈ marksTo b B ↔ (1 ≤ x ∧ x ≤ B) ∧ Mark b x := by
  classical
  simp [marksTo, and_assoc]

theorem cutoff_mono (b : Nat → Nat) {i j : Nat} (le : i ≤ j) : cutoff b i ≤ cutoff b j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def fixedAt (b : Nat → Nat) (p : Nat × Nat) : Prop :=
  flip b (p.2 - p.1) p.1 = p.1

instance (b : Nat → Nat) (p : Nat × Nat) : Decidable (fixedAt b p) :=
  inferInstanceAs (Decidable (flip b (p.2 - p.1) p.1 = p.1))

private def encode (b : Nat → Nat) (p : Nat × Nat) : Nat × Bool × Nat :=
  (p.2-p.1, fixedKey b (p.2-p.1) p.1)

/-- For each admissible offset and middle mark, there are at most two fixed pairs. -/
theorem fixed_count {b : Nat → Nat} {P : Finset (Nat × Nat)} {K B : Nat}
    (code : Consistent b)
    (bound : ∀ p ∈ P, p.1 < p.2 ∧ p.2-p.1 ≤ K ∧ Remote b (p.2-p.1) p.1 ∧
        b p.1 ≤ B ∧ b p.2 ≤ B) :
    (P.filter (fixedAt b)).card ≤ K * (2 * (marksTo b B).card) := by
  classical
  let target := Icc 1 K ×ˢ (({true,false} : Finset Bool) ×ˢ marksTo b B)
  have inject : (P.filter (fixedAt b)).card ≤ target.card := by
    apply card_le_card_of_injOn (encode b)
    · rintro ⟨d,e⟩ hp
      obtain ⟨inside, _⟩ := mem_filter.mp hp
      obtain ⟨lt, off, remote, lowcap, highcap⟩ := bound (d,e) inside
      change d < e at lt
      change e-d ≤ K at off
      change b d ≤ B at lowcap
      change b e ≤ B at highcap
      have plus : d+(e-d) = e := by omega
      obtain ⟨hd, lo, hi⟩ := remote
      change cutoff b (e-d) < b d at lo
      change cutoff b (e-d) < b (d+(e-d)) at hi
      rw [plus] at hi
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨(show 1 ≤ e-d by omega),off⟩, ?_⟩
      change fixedKey b (e-d) d ∈ ({true,false} : Finset Bool) ×ˢ marksTo b B
      unfold fixedKey
      rw [plus]
      split <;> apply mem_product.mpr
      · exact ⟨by simp,mem_marksTo.mpr ⟨⟨by omega,highcap⟩,lowerMark (by omega) (by omega)⟩⟩
      · exact ⟨by simp,mem_marksTo.mpr ⟨⟨by omega,lowcap⟩,lowerMark hd (by omega)⟩⟩
    · rintro ⟨d,e⟩ hp ⟨a,c⟩ hq eq
      obtain ⟨dp,fd⟩ := mem_filter.mp hp
      obtain ⟨ap,fa⟩ := mem_filter.mp hq
      obtain ⟨de,_,rd,_,_⟩ := bound (d,e) dp
      obtain ⟨ac,_,ra,_,_⟩ := bound (a,c) ap
      change d < e at de
      change a < c at ac
      change Remote b (e-d) d at rd
      change Remote b (c-a) a at ra
      change flip b (e-d) d = d at fd
      change flip b (c-a) a = a at fa
      have heq : e-d = c-a := congrArg Prod.fst eq
      have key : fixedKey b (e-d) d = fixedKey b (c-a) a := congrArg Prod.snd eq
      rw [←heq] at ra fa key
      have same := fixedKey_injective code (by omega : 0 < e-d) rd ra fd fa key
      exact Prod.ext same (by dsimp; omega)
  simpa [target, card_product] using inject

/-- Distinct increasing pairs of marks have distinct positive differences no larger than B. -/
theorem mark_capacity {b : Nat → Nat} (code : Consistent b) (B : Nat) :
    (marksTo b B).card.choose 2 ≤ B := by
  classical
  let Y := marksTo b B
  let pairs := (Y ×ˢ Y).filter (fun p => p.1 < p.2)
  have inject : pairs.card ≤ (Icc 1 B).card := by
    apply card_le_card_of_injOn (fun p : Nat × Nat => p.2 - p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨prod,lt⟩ := mem_filter.mp hp
      have hy := mem_marksTo.mp (mem_product.mp prod).2
      apply mem_Icc.mpr
      change x < y at lt
      exact ⟨(show 1 ≤ y-x by omega), (Nat.sub_le y x).trans hy.1.2⟩
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq eq
      obtain ⟨ps,lt⟩ := mem_filter.mp hp
      obtain ⟨qs,lt'⟩ := mem_filter.mp hq
      obtain ⟨hx,hy⟩ := mem_product.mp ps
      obtain ⟨hu,hv⟩ := mem_product.mp qs
      change x < y at lt
      change u < v at lt'
      change y-x = v-u at eq
      have left := difference code (mem_marksTo.mp hx).2 (mem_marksTo.mp hy).2 lt
      have right := difference code (mem_marksTo.mp hu).2 (mem_marksTo.mp hv).2 lt'
      rw [eq,right] at left
      exact Prod.ext left.symm (by dsimp; omega)
  simpa [pairs, Y, card_product_filter_lt] using inject

/-- A finite band containing many remotely represented labels produces many nonfixed
pairs at bounded offset. Both labels of every counted pair belong to S. -/
theorem nonfixed_population {b : Nat → Nat} (code : Consistent b)
    {S : Finset Nat} {K H B : Nat}
    (band : ∀ d ∈ S, 0 < d ∧ d ≤ H ∧ cutoff b K < b d ∧ b d ≤ B) :
    S.card ≤ H/(K+1)+1 + K*(2*(marksTo b B).card) +
      ((nearPairs S K).filter (fun p => ¬ fixedAt b p)).card := by
  classical
  have near := near_count (K := K) (fun d hd => (band d hd).2.1)
  have cap := fixed_count (b := b) (P := nearPairs S K) (K := K) (B := B) code (by
    rintro ⟨d,e⟩ hp
    obtain ⟨prod,lt,short⟩ := mem_filter.mp hp
    obtain ⟨hd,he⟩ := mem_product.mp prod
    obtain ⟨pos,_,far,dcap⟩ := band d hd
    obtain ⟨_,_,farther,ecap⟩ := band e he
    change d < e at lt
    change e-d ≤ K at short
    have mono := cutoff_mono b short
    have sum : d+(e-d) = e := by omega
    refine ⟨lt,short,⟨pos,lt_of_le_of_lt mono far,?_⟩,dcap,ecap⟩
    change cutoff b (e-d) < b (d+(e-d))
    rw [sum]
    exact lt_of_le_of_lt mono farther)
  have parts := card_filter_add_card_filter_not (s := nearPairs S K) (fixedAt b)
  omega

/-- A bound expressed solely in terms of the largest allowed lower endpoint. -/
theorem marksTo_card_le {b : Nat → Nat} (code : Consistent b) (B : Nat) :
    (marksTo b B).card ≤ Nat.sqrt (2*B) + 1 := by
  have cap := mark_capacity code B
  generalize (marksTo b B).card = m at cap ⊢
  cases m with
  | zero => omega
  | succ j =>
    rw [Nat.choose_two_right] at cap
    simp only [Nat.add_one_sub_one, Nat.succ_mul] at cap
    have square : j*j ≤ 2*B := by
      by_cases hj : j = 0
      · subst j
        simp
      · omega
    have le := Nat.le_sqrt.mpr square
    omega

/-- An explicit density threshold forces a nonfixed two-element orbit whose two
original gap labels belong to S. -/
theorem exists_nonfixed {b : Nat → Nat} (code : Consistent b)
    {S : Finset Nat} {K H B : Nat}
    (band : ∀ d ∈ S, 0 < d ∧ d ≤ H ∧ cutoff b K < b d ∧ b d ≤ B)
    (many : H/(K+1)+1 + K*(2*(Nat.sqrt (2*B)+1)) < S.card) :
    ∃ d ∈ S, ∃ e ∈ S, d < e ∧ e-d ≤ K ∧
      let h := e-d
      let u := flip b h d
      u ≠ d ∧ Remote b h u ∧ flip b h u = d := by
  classical
  have count := nonfixed_population code band
  have cost := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 (marksTo_card_le code B))
  have pos : 0 < ((nearPairs S K).filter (fun p => ¬ fixedAt b p)).card := by omega
  obtain ⟨⟨d,e⟩,hp⟩ := card_pos.mp pos
  obtain ⟨inPairs, distinct⟩ := mem_filter.mp hp
  obtain ⟨prod,lt,short⟩ := mem_filter.mp inPairs
  obtain ⟨hd,he⟩ := mem_product.mp prod
  change d < e at lt
  change e-d ≤ K at short
  have mono := cutoff_mono b short
  have sum : d+(e-d) = e := by omega
  have remote : Remote b (e-d) d := by
    refine ⟨(band d hd).1,lt_of_le_of_lt mono (band d hd).2.2.1,?_⟩
    rw [sum]
    exact lt_of_le_of_lt mono (band e he).2.2.1
  exact ⟨d,hd,e,he,lt,short,distinct,exchange code (by omega) remote⟩

end EndpointGapPopulation
