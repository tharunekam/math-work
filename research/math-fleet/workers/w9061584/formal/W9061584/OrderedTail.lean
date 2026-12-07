import W9061584.TailSound
import Sorted

namespace W9061584.Search

def geomSum (p e : ℕ) := p^e + geomTail p e

theorem geomSum_succ (p e : ℕ) : geomSum p (e+1) = geomSum p e * p + 1 := by
  have h : ∀ k, geomTail p k * p + 1 = geomTail p k + p^k := by
    intro k
    induction k with
    | zero => simp [geomTail]
    | succ k ih => simp only [geomTail, pow_succ]; nlinarith
  unfold geomSum
  simp only [geomTail,pow_succ]
  nlinarith [h e]

theorem geomSum_powSum (p e : ℕ) : geomSum p e = W9061584.Sorted.powSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail,W9061584.Sorted.powSum]
  | succ e ih => rw [geomSum_succ, W9061584.Sorted.powSum, ih]

/-- The remaining ordered prime powers, with their product and divisor sum. -/
inductive TailFactors : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (lo : ℕ) : TailFactors lo 0 1 1
  | cons {lo p e m r z : ℕ} (hp : p.Prime) (hodd : Odd p) (hl : lo ≤ p)
      (he : 1 ≤ e) (hrs : TailFactors (p+1) m r z) :
      TailFactors lo (m+1) (p^e * r) (geomSum p e * z)

theorem TailFactors.bounds {lo m r z : ℕ} (h : TailFactors lo m r z) :
    lo^m ≤ r ∧ 0 < r ∧ Odd r ∧ r ≤ z ∧ (0 < m → r < z) := by
  induction h with
  | nil lo => simp
  | @cons lo p e m r z hp hodd hl he hrs ih =>
    obtain ⟨hb,hr,ho,hz,_⟩ := ih
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
    have hpow : lo^m ≤ (p+1)^m := Nat.pow_le_pow_left (by omega) _
    have hlow : lo^(m+1) ≤ p^e*r := by
      rw [pow_succ']
      exact Nat.mul_le_mul (hl.trans hpe) (hpow.trans hb)
    have hG : p^e < geomSum p e := by
      unfold geomSum
      have : 0 < geomTail p e := by
        cases e with
        | zero => omega
        | succ e => simp [geomTail, Nat.zero_lt_of_lt (pow_pos hp.pos e)]
      omega
    have hlt := Nat.mul_lt_mul_of_pos_right hG hr
    exact ⟨hlow,Nat.mul_pos (pow_pos hp.pos _) hr,hodd.pow.mul ho,
      (hlt.trans_le (Nat.mul_le_mul_left _ hz)).le,fun _ => hlt.trans_le (Nat.mul_le_mul_left _ hz)⟩

theorem TailFactors.small_prime_free {lo m r z u : ℕ} (h : TailFactors lo m r z)
    (hu : u.Prime) (hul : u < lo) : ¬u ∣ r := by
  induction h with
  | nil => exact hu.not_dvd_one
  | @cons lo p e m r z hp ho hl he hr ih =>
    intro hd
    rcases hu.dvd_mul.mp hd with h1|h2
    · have hup : u ∣ p := hu.dvd_of_dvd_pow h1
      have : u = p := (Nat.prime_dvd_prime_iff_eq hu hp).mp hup
      omega
    · exact ih (by omega) h2

end W9061584.Search
