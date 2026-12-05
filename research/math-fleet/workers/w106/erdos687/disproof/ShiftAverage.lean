import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Exact finite averaging for a common shift on the small prime rows. -/
namespace Fleet687.ShiftAverage
open Finset

/-- For b in [0,P), where P is the primorial, the small rows all use -b modulo p. -/
def profile (z b p : ℕ) : ℕ := if p ≤ z then primorial z - b else 0

def smallClean (z b m : ℕ) : Prop :=
  ∀ p ≤ z, Nat.Prime p → ¬ (m ≡ primorial z - b [MOD p])

/-- Every fixed prime at most z sees m+b divisible exactly when its row hits m. -/
theorem hit_iff_dvd_add {z b m p : ℕ} (hb : b ≤ primorial z)
    (hp : Nat.Prime p) (hpz : p ≤ z) :
    m ≡ primorial z - b [MOD p] ↔ p ∣ m + b := by
  have hP : primorial z ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hp.dvd_primorial_iff.mpr hpz)
  constructor
  · intro h
    have h' := h.add_right b
    rw [Nat.sub_add_cancel hb] at h'
    exact Nat.modEq_zero_iff_dvd.mp (h'.trans hP)
  · intro h
    apply Nat.ModEq.add_right_cancel' b
    rw [Nat.sub_add_cancel hb]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans hP.symm

theorem smallClean_iff {z b m : ℕ} (hb : b ≤ primorial z) :
    smallClean z b m ↔ (primorial z).Coprime (m + b) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp, hdP, hdm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpz := hp.dvd_primorial_iff.mp hdP
    exact h p hpz hp ((hit_iff_dvd_add hb hp hpz).mpr hdm)
  · intro h p hpz hp hit
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_primorial_iff.mpr hpz)
      ((hit_iff_dvd_add hb hp hpz).mp hit)) h

open Classical in
/-- For any fixed site, exactly phi(P) of the P common shifts preserve it. -/
theorem count_shifts (z m : ℕ) :
    ((range (primorial z)).filter fun b => smallClean z b m).card = (primorial z).totient := by
  classical
  let P := primorial z
  calc
    ((range P).filter fun b => smallClean z b m).card
        = ((Ico m (m + P)).filter fun k => P.Coprime k).card := by
      apply Finset.card_bij (fun b _ => m + b)
      · intro b hb
        obtain ⟨hb, hclean⟩ := mem_filter.mp hb
        have hb' := mem_range.mp hb
        exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), (smallClean_iff hb'.le).mp hclean⟩
      · intro b _ d _ he
        exact Nat.add_left_cancel he
      · intro k hk
        obtain ⟨hk, hcop⟩ := mem_filter.mp hk
        obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
        have he : m + (k - m) = k := by omega
        have hb : k - m < P := by omega
        refine ⟨k - m, mem_filter.mpr ⟨mem_range.mpr hb, (smallClean_iff hb.le).mpr ?_⟩, he⟩
        simpa only [he] using hcop
    _ = P.totient := Nat.filter_coprime_Ico_eq_totient P m

open Classical in
/-- Exact double count for any fixed collection of candidate sites, including a medium-prime fibre. -/
theorem sum_smallClean (z : ℕ) (S : Finset ℕ) :
    (∑ b ∈ range (primorial z), (S.filter fun m => smallClean z b m).card) =
      S.card * (primorial z).totient := by
  classical
  calc
    _ = ∑ m ∈ S, ∑ b ∈ range (primorial z), if smallClean z b m then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = ∑ _m ∈ S, (primorial z).totient := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.card_filter, count_shifts]
    _ = _ := by simp

/-- Divisibility by a medium prime whose earlier medium primes all miss the site. -/
def firstMedium (z q m : ℕ) : Prop :=
  q ∣ m ∧ ∀ p < q, z < p → Nat.Prime p → ¬p ∣ m

/-- The actual least-bad-prime predicate in the registered Buchstab reduction factors exactly. -/
theorem firstBad_iff {z b m q : ℕ} (hzq : z < q) :
    (m ≡ profile z b q [MOD q] ∧
       ∀ p < q, Nat.Prime p → ¬ (m ≡ profile z b p [MOD p])) ↔
      firstMedium z q m ∧ smallClean z b m := by
  have hq : profile z b q = 0 := if_neg (Nat.not_le.mpr hzq)
  rw [hq, Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, ?_⟩, ?_⟩
    · intro p hpq hzp hp hd'
      apply h p hpq hp
      simpa only [profile, if_neg (Nat.not_le.mpr hzp), Nat.modEq_zero_iff_dvd] using hd'
    · intro p hpz hp
      simpa only [profile, if_pos hpz] using h p (lt_of_le_of_lt hpz hzq) hp
  · rintro ⟨⟨hd, hmed⟩, hsmall⟩
    refine ⟨hd, ?_⟩
    intro p hpq hp
    by_cases hpz : p ≤ z
    · simpa only [profile, if_pos hpz] using hsmall p hpz hp
    · simpa only [profile, if_neg hpz, Nat.modEq_zero_iff_dvd] using
        hmed p hpq (Nat.lt_of_not_ge hpz) hp

open Classical in
/-- Exact sum of the *registered* natural-number Buchstab tail, over one full shift period. -/
theorem sum_buchstab_tail (z x y : ℕ) :
    (∑ b ∈ range (primorial z), ∑ q ∈ (Ioc z x).filter Nat.Prime,
      ((Icc 1 y).filter fun m =>
        m ≡ profile z b q [MOD q] ∧ ∀ p < q, Nat.Prime p →
        ¬ (m ≡ profile z b p [MOD p])).card) =
    (∑ q ∈ (Ioc z x).filter Nat.Prime,
      ((Icc 1 y).filter fun m => firstMedium z q m).card) * (primorial z).totient := by
  classical
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hzq := (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [← sum_smallClean]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext m
  simp only [mem_filter, firstBad_iff hzq, and_assoc]

#print axioms count_shifts
#print axioms sum_smallClean
#print axioms firstBad_iff
#print axioms sum_buchstab_tail
end Fleet687.ShiftAverage
