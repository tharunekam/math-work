import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Count
import Mathlib.Tactic

/-! A certified finite primality test, and rank accumulation from local tables. -/
namespace A257926Finite
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def wheel : ℕ := 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690

private theorem wheel_dvd : wheel ∣ Nat.factorial 447 := by decide
private theorem prime_dvd_wheel : ∀ i : Fin 448, i.val.Prime → i.val ∣ wheel := by decide

def smallPrime (n : ℕ) : Bool :=
  if n ≤ 447 then decide n.Prime else decide (n.gcd wheel = 1)

theorem smallPrime_spec {n : ℕ} (hn : n ≤ 200000) : smallPrime n = true ↔ n.Prime := by
  by_cases h : n ≤ 447
  · simp [smallPrime,h]
  simp only [smallPrime, if_neg h, decide_eq_true_eq]
  constructor
  · intro hg
    by_contra hc
    have hq := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hb : n.minFac < 448 := by
      by_contra! h'
      have hu := Nat.pow_le_pow_left h' 2
      omega
    have hw := prime_dvd_wheel ⟨n.minFac,hb⟩ hq
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) hw
    rw [hg] at hd
    exact hq.not_dvd_one hd
  · intro hp
    exact (hp.coprime_iff_not_dvd.mpr fun hd => h (hp.dvd_factorial.mp (hd.trans wheel_dvd))).gcd_eq_one

theorem prefix_block {start size : ℕ} (v : ℕ → ℕ) (hu : start+size ≤ 200000)
    (hstep : ∀ i : Fin size, v (i.val+1) =
      v i.val + (if smallPrime (start+i.val) then 1 else 0))
    (base : Nat.count Nat.Prime start = v 0) :
    ∀ j, j ≤ size → Nat.count Nat.Prime (start+j) = v j := by
  intro j
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro hj
    have hj' : j < size := by omega
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
    rw [hstep ⟨j,hj'⟩]
    simp only [smallPrime_spec (by omega : start+j ≤ 200000)]

end A257926Finite
