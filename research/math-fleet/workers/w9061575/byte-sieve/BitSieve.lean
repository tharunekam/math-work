import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

namespace A257926Finite.BitSieve
set_option maxHeartbeats 0

/-- Bits at positions p·j for 0 ≤ j < 2^r. -/
def stride (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => let b := stride p r; b ||| (b <<< (p*2^r))

theorem stride_spec {p : ℕ} (hp : 0 < p) (r n : ℕ) :
    (stride p r).testBit n = true ↔ n < p*2^r ∧ p ∣ n := by
  induction r generalizing n with
  | zero =>
    simp only [stride, pow_zero, mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨hp,dvd_zero _⟩
    · rintro ⟨h,hd⟩; by_contra! hn; exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (by omega) hd)
  | succ r ih =>
    let W := p*2^r
    have hW : p ∣ W := dvd_mul_right _ _
    have hpos : 0<W := by dsimp [W]; positivity
    have he : p*2^(r+1) = W+W := by dsimp [W]; ring
    rw [he,stride,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,ih]
    change (n<W ∧ p ∣ n) ∨ (W ≤ n ∧ n-W<W ∧ p ∣ n-W) ↔ n<W+W ∧ p ∣ n
    constructor
    · rintro (⟨h,hd⟩ | ⟨h,hl,hd⟩)
      · exact ⟨by omega,hd⟩
      · exact ⟨by omega, Nat.sub_add_cancel h ▸ dvd_add hd hW⟩
    · rintro ⟨h,hd⟩
      by_cases hle : W ≤ n
      · exact Or.inr ⟨hle,by omega,Nat.dvd_sub hd hW⟩
      · exact Or.inl ⟨by omega,hd⟩

abbrev Row := ℕ × ℕ
def crossed (q : Row) : ℕ := stride q.1 q.2 <<< (2*q.1)
def mask : List Row → ℕ
  | [] => 0
  | q::qs => crossed q ||| mask qs

theorem mask_spec (qs : List Row) (n : ℕ) :
    (mask qs).testBit n = true ↔ ∃ q ∈ qs, (crossed q).testBit n = true := by
  induction qs with
  | nil => simp [mask]
  | cons q qs ih => simp [mask,Nat.testBit_or,ih]

theorem crossed_spec {q : Row} {n : ℕ} (hp : 0<q.1) (bound : n < q.1*2^q.2) :
    (crossed q).testBit n = true ↔ 2*q.1 ≤ n ∧ q.1 ∣ n := by
  rw [crossed,Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true,decide_eq_true_eq,stride_spec hp]
  have hd : q.1 ∣ 2*q.1 := dvd_mul_left _ _
  constructor
  · rintro ⟨hle,_,hw⟩
    exact ⟨hle, Nat.sub_add_cancel hle ▸ dvd_add hw hd⟩
  · rintro ⟨hle,hw⟩
    exact ⟨hle,by omega,Nat.dvd_sub hw hd⟩

theorem primality {qs : List Row} {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 200000)
    (valid : ∀ q ∈ qs, 2≤q.1 ∧ 200000 < q.1*2^q.2)
    (cover : ∀ p : Fin 448, p.val.Prime → ∃ q ∈ qs, q.1=p.val) :
    (mask qs).testBit n = false ↔ n.Prime := by
  constructor
  · intro h; by_contra hc
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hmin : n.minFac < 448 := by
      by_contra! h';have hh := Nat.pow_le_pow_left h' 2; omega
    obtain ⟨q,hq,he⟩ := cover ⟨n.minFac,hmin⟩ hp
    obtain ⟨h2,hb⟩ := valid q hq
    have hle : 2*n.minFac ≤ n := by
      have h := hp.two_le
      nlinarith [Nat.mul_le_mul_right n.minFac h]
    have hit := (crossed_spec (q:=q) (n:=n) (by omega) (by omega)).mpr
      ⟨by simpa only [he] using hle,by simpa only [he] using Nat.minFac_dvd n⟩
    have e := (mask_spec qs n).mpr ⟨q,hq,hit⟩
    simp [h] at e
  · intro hp; by_contra! he
    have h : (mask qs).testBit n = true := by cases h' : (mask qs).testBit n <;> simp_all
    obtain ⟨q,hq,hit⟩ := (mask_spec qs n).mp h
    obtain ⟨h2,hb⟩ := valid q hq
    obtain ⟨hle,hd⟩ := (crossed_spec (q:=q) (n:=n) (by omega) (by omega)).mp hit
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega
end A257926Finite.BitSieve
