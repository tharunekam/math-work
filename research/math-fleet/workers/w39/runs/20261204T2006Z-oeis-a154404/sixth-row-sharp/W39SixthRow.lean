import Mathlib.NumberTheory.LSeries.PrimesInAP
import W39SixthRowNumbers
import WitnessLower

namespace W39SixthRow

open OMA.S_oeis_a154404 HouZengCertificate

attribute [local irreducible] OMA.S_oeis_a154404.a

theorem fib27 : Nat.fib 27 = 196418 := by
  rw [← Nat.fastFib_eq]
  decide

theorem catalan6 : catalan 6 = 132 := by
  rw [← catalanValue_eq]
  decide

theorem positive_of_witness {n p s t : ℕ} (hw : WitnessAt n (p,s,t)) : 0 < a n := by
  classical
  have card := count_ge_witnesses n ({(p,s,t)} : Finset (ℕ × ℕ × ℕ)) (by
    intro z hz
    have heq : z = (p,s,t) := Finset.mem_singleton.mp hz
    rw [heq]
    exact hw)
  have one : 1 ≤ a n := by simpa only [Finset.card_singleton] using card
  omega

theorem fixed_witness {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    WitnessAt (p+196550) (p,27,6) := by
  refine ⟨hp, hp.odd_of_ne_two (by omega), (show 2 ≤ (27 : ℕ) by decide), ?_,
    (show 1 ≤ (6 : ℕ) by decide), ?_, ?_⟩
  · change 27 ≤ p+196550+1
    omega
  · change 6 ≤ p+196550
    omega
  · change p + Nat.fib 27 + catalan 6 = p+196550
    rw [fib27, catalan6]

theorem arbitrarily_large (N : ℕ) :
    ∃ n > N, n % M = R ∧ (∃ p : ℕ, WitnessAt n (p,27,6)) ∧ 0 < a n := by
  obtain ⟨p, hb, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max N 2) modulus_ne_zero residue_coprime
  have hN : N < p := lt_of_le_of_lt (Nat.le_max_left _ _) hb
  have h2 : 2 < p := lt_of_le_of_lt (Nat.le_max_right _ _) hb
  have hw := fixed_witness hp h2
  have hn : (p+196550) % M = R := calc
    (p+196550) % M = (A+196550) % M := Nat.ModEq.add_right 196550 he
    _ = R := residue_shift
  exact ⟨p+196550, by omega, hn, ⟨p, hw⟩, positive_of_witness hw⟩

/-- A strictly increasing sequence of attained targets can dominate any specified bound. -/
theorem dominating_sequence (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ k, f k < g k ∧ g k % M = R ∧
      (∃ p : ℕ, WitnessAt (g k) (p,27,6)) ∧ 0 < a (g k) := by
  classical
  let pickTarget (b : ℕ) := Classical.choose (arbitrarily_large b)
  have spec (b : ℕ) : b < pickTarget b ∧ pickTarget b % M = R ∧
      (∃ p : ℕ, WitnessAt (pickTarget b) (p,27,6)) ∧ 0 < a (pickTarget b) :=
    Classical.choose_spec (arbitrarily_large b)
  let g : ℕ → ℕ := Nat.rec (pickTarget (f 0)) (fun k prev => pickTarget (max prev (f (k+1))))
  have g0 : g 0 = pickTarget (f 0) := rfl
  have gs (k : ℕ) : g (k+1) = pickTarget (max (g k) (f (k+1))) := rfl
  refine ⟨g, strictMono_nat_of_lt_succ (fun k => ?_), ?_⟩
  · rw [gs]
    exact lt_of_le_of_lt (Nat.le_max_left _ _) (spec _).1
  · intro k
    cases k with
    | zero =>
      rw [g0]
      exact spec _
    | succ k =>
      rw [gs]
      exact ⟨lt_of_le_of_lt (Nat.le_max_right _ _) (spec _).1, (spec _).2⟩

theorem least_index_of_bound {n : ℕ} (hw : ∃ p : ℕ, WitnessAt n (p,27,6))
    (lower : ∀ p s t : ℕ, WitnessAt n (p,s,t) → 6 ≤ t) :
    IsLeast {t : ℕ | ∃ p s : ℕ, WitnessAt n (p,s,t)} 6 := by
  obtain ⟨p,hp⟩ := hw
  refine ⟨⟨p,27,hp⟩, ?_⟩
  rintro t ⟨q,s,hq⟩
  exact lower q s t hq

end W39SixthRow
