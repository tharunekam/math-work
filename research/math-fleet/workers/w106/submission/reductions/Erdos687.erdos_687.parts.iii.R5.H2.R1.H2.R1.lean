import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1
import Mathlib

/-!
# Long gaps and the frequency of shorter empty intervals
For a primorial Q and length u, E(u) counts phases b modulo Q for which every
offset 1 through u agrees with b at some prime. CRT turns each ordinary
residue covering into a common phase. The two hypotheses compare the actual
frequency at length approximately x log x / (8 k (j+2) log 2) with a fixed
exponential rate. The lower comparison only concerns x admitting a gap at the
longer dyadic length. The upper comparison uses the shorter length alone.
The longer length is between fixed positive multiples of x^(1+1/k) for x≥1.
The integer comparisons include the endpoint and use no real roots or divisions
by a probability. The subquadratic covering problem remains conditional.
-/

open scoped BigOperators Classical
open Finset Filter

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1

/-- Quantitative transfer from one long gap to many shorter empty phases. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, ∀ᶠ x : ℕ in atTop,
    let P := (Finset.range (x + 1)).filter Nat.Prime
    let Q := ∏ p ∈ P, p
    let h := x * Nat.log 2 x / (8*k*(j+2))
    let E := fun u : ℕ => ((Finset.range Q).filter fun b =>
      ∀ m ∈ Finset.Icc 1 u, ∃ p ∈ P, m % p = b % p).card
    0 < E (x * 2 ^ (Nat.log 2 x / k)) →
      Q ^ (2 ^ j) < 2 ^ x * E h ^ (2 ^ j)

/-- Exponential short-window frequency at a coefficient allowed to depend on k. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ j : ℕ, ∀ᶠ x : ℕ in atTop,
    let P := (Finset.range (x + 1)).filter Nat.Prime
    let Q := ∏ p ∈ P, p
    let h := x * Nat.log 2 x / (8*k*(j+2))
    let E := fun u : ℕ => ((Finset.range Q).filter fun b =>
      ∀ m ∈ Finset.Icc 1 u, ∃ p ∈ P, m % p = b % p).card
    2 ^ x * E h ^ (2 ^ j) ≤ Q ^ (2 ^ j)

/-- An interval is coverable exactly when it has a phase modulo the primorial. -/
lemma phase_iff (x u : ℕ) :
    let P := (Finset.range (x + 1)).filter Nat.Prime
    let Q := ∏ p ∈ P, p
    (∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 u, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) ↔
      0 < ((range Q).filter fun b =>
        ∀ m ∈ Icc 1 u, ∃ p ∈ P, m % p = b % p).card := by
  classical
  let P := (range (x + 1)).filter Nat.Prime
  let Q := ∏ p ∈ P, p
  constructor
  · rintro ⟨a, ha⟩
    have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp h).2
    have hn : ∀ p ∈ P, (fun q : ℕ => q) p ≠ 0 := fun p h => (hp p h).ne_zero
    have cop : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime fun q => q) :=
      fun p h q h' hne => (Nat.coprime_primes (hp p h) (hp q h')).mpr hne
    let b := Nat.chineseRemainderOfFinset a (fun q => q) P hn cop
    have hb : (b : ℕ) < Q := Nat.chineseRemainderOfFinset_lt_prod _ _ hn cop
    apply Finset.card_pos.mpr
    refine ⟨(b : ℕ), mem_filter.mpr ⟨mem_range.mpr hb, ?_⟩⟩
    intro m hm
    obtain ⟨p, hpx, hprime, hmatch⟩ := ha m hm
    have hP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
    exact ⟨p, hP, hmatch.trans (b.2 p hP).symm⟩
  · intro h
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h
    refine ⟨fun _ => b, ?_⟩
    intro m hm
    obtain ⟨p, hp, he⟩ := (mem_filter.mp hb).2 m hm
    obtain ⟨hpx, hprime⟩ := mem_filter.mp hp
    exact ⟨p, Nat.le_of_lt_succ (mem_range.mp hpx), hprime, he⟩

/-- Dyadic rounding keeps the required test interval inside every violating interval. -/
lemma rounded_pow_le {k x : ℕ} (hx : 0 < x) :
    (x * 2 ^ (Nat.log 2 x / k)) ^ k ≤ x ^ (k+1) := by
  rw [mul_pow, ← pow_mul, pow_succ]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hx.ne')

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1.H2 := by
  intro transfer rate k hk
  obtain ⟨j, hj⟩ := rate k hk
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((transfer k hk j).and hj)
  refine ⟨X, ?_⟩
  intro x hx hxX y _ witness
  obtain ⟨a, _, ha, _⟩ := witness
  by_contra! bad
  let H := x * 2 ^ (Nat.log 2 x / k)
  have hHy : H ≤ y := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h.le k
    exact bad.not_ge (hpow.trans (rounded_pow_le (k := k) (x := x) (by omega)))
  have cover : ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 H, ∃ p ≤ x, p.Prime ∧ m % p = a p % p := by
    refine ⟨a, fun m hm => ha m ?_⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hHy⟩
  have hpositive := (phase_iff x H).mp cover
  obtain ⟨lo, hi⟩ := hX x hxX
  exact (lo hpositive).not_ge hi

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1
