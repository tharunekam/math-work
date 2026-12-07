import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Pointwise arithmetic and counting for intervals supplied by a Singer crop. -/

namespace W866.SurplusDensity

open Finset
open scoped BigOperators

def cut (p : ℕ) := 50003*p/100000
def ceilingN (p : ℕ) := p^2-cut p
def band (p : ℕ) := Ioc (ceilingN p-p/100000) (ceilingN p)
def primeBlock (r : ℕ) := (Ioc r (2*r)).filter Nat.Prime

noncomputable def good (h : ℕ → ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (r^2) ((2*r)^2)).filter (fun n : ℕ => Real.sqrt (n : ℝ) + 125001/100000 ≤ (h n : ℝ))

private theorem small_cut (p : ℕ) : cut p + p/100000 ≤ p := by
  unfold cut
  omega

private theorem square_ge_self (p : ℕ) : p ≤ p^2 := by
  simpa only [pow_two] using Nat.le_mul_self p

private theorem extent {p : ℕ} (hp : 0 < p) :
    (p-1)^2 ≤ ceilingN p-p/100000 := by
  have h := small_cut p
  have hs := square_ge_self p
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have he : t^2+(t+1) ≤ (t+1)^2 := by nlinarith
  unfold ceilingN
  simp only [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one] at h hs ⊢
  omega

theorem band_card (p : ℕ) : (band p).card = p/100000 := by
  have h := small_cut p
  have hs := square_ge_self p
  simp only [band, Nat.card_Ioc]
  unfold ceilingN
  omega

theorem bands_disjoint {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ne : p ≠ q) :
    Disjoint (band p) (band q) := by
  have pair {a b : ℕ} (ab : a < b) (bpos : 0 < b) : Disjoint (band a) (band b) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have low := (extent bpos).trans_lt (Finset.mem_Ioc.mp hm).1
    have high : n ≤ a^2 := (Finset.mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)
    have order : a^2 ≤ (b-1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases lt_or_gt_of_ne ne with h | h
  · exact pair h hq
  · exact (pair h hp).symm

/-- The entire band lies above the endpoint furnished by the Singer construction. -/
theorem seed_le_first (p : ℕ) :
    (p^2+p+1)-15001*(p^2+p+1)/(10000*(p+1)) ≤ ceilingN p-p/100000+1 := by
  let total := p + cut p + p/100000
  have scaled : 10000*total ≤ 15001*p := by dsimp [total,cut]; omega
  have mult := Nat.mul_le_mul_right (p+1) scaled
  have enough : total ≤ 15001*(p^2+p+1)/(10000*(p+1)) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    nlinarith only [mult]
  have hs := square_ge_self p
  have hc := small_cut p
  dsimp [total] at enough
  unfold ceilingN
  omega

theorem pointwise {h : ℕ → ℕ} (mono : Monotone h) {p n : ℕ} (large : 10000000 ≤ p)
    (seed : p+1 ≤ h ((p^2+p+1)-15001*(p^2+p+1)/(10000*(p+1)))) (hn : n ∈ band p) :
    Real.sqrt n + 125001/100000 ≤ (h n : ℝ) := by
  have bounds := Finset.mem_Ioc.mp hn
  have reaches : p+1 ≤ h n :=
    seed.trans (mono ((seed_le_first p).trans (by omega)))
  have reaches' : (p : ℝ)+1 ≤ h n := by exact_mod_cast reaches
  have hc : cut p ≤ p^2 := (by have := small_cut p; omega : cut p ≤ p).trans (square_ge_self p)
  have high : (n : ℝ) ≤ (p : ℝ)^2-(cut p : ℝ) := by
    have x : (n : ℝ) ≤ ((p^2-cut p : ℕ) : ℝ) := by exact_mod_cast bounds.2
    simpa only [Nat.cast_sub hc, Nat.cast_pow] using x
  have floorBound : 50003*p ≤ 100000*cut p + 99999 := by unfold cut; omega
  have floorBound' : 50003*(p : ℝ) ≤ 100000*(cut p : ℝ)+99999 := by exact_mod_cast floorBound
  have big : (10000000 : ℝ) ≤ p := by exact_mod_cast large
  have sq : (n : ℝ) ≤ ((p : ℝ)-25001/100000)^2 := by nlinarith only [high,floorBound',big]
  have root := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (by linarith : 0 ≤ (p : ℝ)-25001/100000)] at root
  linarith

/-- A purely finite transfer from prime counts to counts of positive-surplus lengths. -/
theorem count_of_prime_block {h : ℕ → ℕ} (mono : Monotone h)
    (seed : ∀ p : ℕ, p.Prime → 10000000 ≤ p →
      p+1 ≤ h ((p^2+p+1)-15001*(p^2+p+1)/(10000*(p+1))))
    (r : ℕ) (hr : 10000000 ≤ r) :
    r*(primeBlock r).card ≤ 200000*(good h r).card := by
  classical
  let P := primeBlock r
  have rlt {p : ℕ} (hp : p ∈ P) : r < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have pu {p : ℕ} (hp : p ∈ P) : p ≤ 2*r := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have dis : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (band p) (band q) := by
    intro p hp q hq ne
    exact bands_disjoint (by have := rlt hp; omega) (by have := rlt hq; omega) ne
  have sub : P.biUnion band ⊆ good h r := by
    intro n hn
    obtain ⟨p,hp,hnp⟩ := mem_biUnion.mp hn
    have rp := rlt hp
    have ps := pu hp
    have big : 10000000 ≤ p := by omega
    have l1 : r^2 ≤ (p-1)^2 := Nat.pow_le_pow_left (by omega) 2
    have l2 := (extent (by omega : 0 < p)).trans_lt (mem_Ioc.mp hnp).1
    have h1 : n ≤ p^2 := (mem_Ioc.mp hnp).2.trans (Nat.sub_le _ _)
    have h2 : p^2 ≤ (2*r)^2 := Nat.pow_le_pow_left ps 2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l1.trans_lt l2,h1.trans h2⟩,
      pointwise mono big (seed p (mem_filter.mp hp).2 big) hnp⟩
  calc
    r*(primeBlock r).card = ∑ _p ∈ P, r := by simp [P,Nat.mul_comm]
    _ ≤ ∑ p ∈ P, 200000*(band p).card := by
      apply Finset.sum_le_sum
      intro p hp
      rw [band_card]
      have := rlt hp
      omega
    _ = 200000*(P.biUnion band).card := by rw [Finset.card_biUnion dis,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card sub)

end W866.SurplusDensity
