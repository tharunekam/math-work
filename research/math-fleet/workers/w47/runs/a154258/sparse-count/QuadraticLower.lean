module

public import Positive
import all Positive

public section

namespace A154258

/-- The whole range of square terms fits below the next Fibonacci gap when
the unsquared index starts at least two steps above twice the squared index. -/
private theorem separated {s s' t : ℕ} (hgap : 2 * t + 2 ≤ s) (hnext : s < s') :
    Nat.fib s + Nat.fib t ^ 2 < Nat.fib s' := by
  have hp : 0 < Nat.fib (t + 1) ^ 2 := pow_pos (Nat.fib_pos.mpr (by omega)) _
  have hsq : Nat.fib t ^ 2 < Nat.fib (2 * t + 1) := by
    rw [Nat.fib_two_mul_add_one]
    omega
  have hsmall := hsq.trans_le (Nat.fib_mono (show 2 * t + 1 ≤ s - 1 by omega))
  have hrec := Nat.fib_add_one (show s ≠ 0 by omega)
  have hmono := Nat.fib_mono (show s + 1 ≤ s' by omega)
  omega

private theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hn' =>
    rw [Nat.fib_add_two]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)
    have he : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      omega
    omega

/-- Every inhabited class contains k² different represented integers already
below p + 2^(C + D*k), for constants independent of k. All representations
in the constructed sets use the same prime p as the starting witness. -/
theorem fixed_prime_quadratic_lower {M r p s t : ℕ} (hM : M ≠ 0)
    (hp : p.Prime) (hpo : Odd p) (hs : 1 < s) (ht : 1 < t)
    (ho : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hr : p + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) :
    ∃ C D : ℕ, 0 < D ∧ ∀ k : ℕ, ∃ A : Finset ℕ, A.card = k ^ 2 ∧
      ∀ n ∈ A, n ≤ p + 2 ^ (C + D * k) ∧ n ≡ r [MOD M] ∧
        ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ (Odd (Nat.fib u) ∨ Odd (Nat.fib v)) ∧
          p + Nat.fib u + Nat.fib v ^ 2 = n ∧ Rep n := by
  classical
  obtain ⟨d, hd, hperiod⟩ := fib_period_multiple (2 * M) (Nat.mul_ne_zero (by decide) hM)
  let c := s + d * (2 * t + 5)
  refine ⟨c + 1, 3 * d, by omega, ?_⟩
  intro k
  let u (i : Fin k) := s + d * (2 * t + 5 + 2 * k + i.val)
  let v (j : Fin k) := t + d * j.val
  let f (x : Fin k × Fin k) := p + Nat.fib (u x.1) + Nat.fib (v x.2) ^ 2
  have hu (i : Fin k) : u i = c + 2 * (d * k) + d * i.val := by
    dsimp [u, c]
    ring
  have mul_lt {a b : Fin k} (h : a < b) : d * a.val < d * b.val :=
    Nat.mul_lt_mul_of_pos_left h hd
  have hidx (i j : Fin k) : 2 * v j + 2 ≤ u i := by
    have hbase := Nat.le_mul_of_pos_left (2 * t + 5) hd
    have hj := Nat.mul_le_mul_left d j.isLt.le
    rw [hu]
    dsimp [c, v]
    omega
  have hrow (x y : Fin k × Fin k) (h : x.1 < y.1) : f x < f y := by
    have hstep := mul_lt h
    have hu' : u x.1 < u y.1 := by rw [hu, hu]; omega
    have hdis := separated (hidx x.1 x.2) hu'
    dsimp [f]
    omega
  have hinj : Function.Injective f := by
    intro x y he
    have hfirst : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact False.elim ((hrow x y h).ne he)
      · exact h
      · exact False.elim ((hrow y x h).ne he.symm)
    have hsq : Nat.fib (v x.2) ^ 2 = Nat.fib (v y.2) ^ 2 := by
      dsimp [f] at he
      rw [hfirst] at he
      exact Nat.add_left_cancel he
    have hcol {a b : Fin k} (hab : a < b) : Nat.fib (v a) ^ 2 < Nat.fib (v b) ^ 2 := by
      have hstep := mul_lt hab
      have ha : 2 ≤ v a := by dsimp [v]; omega
      have hab' : v a < v b := by dsimp [v]; omega
      exact Nat.pow_lt_pow_left ((Nat.fib_lt_fib ha).mpr hab') (by decide)
    apply Prod.ext hfirst
    rcases lt_trichotomy x.2 y.2 with h | h | h
    · exact False.elim ((hcol h).ne hsq)
    · exact h
    · exact False.elim ((hcol h).ne hsq.symm)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp [pow_two]
  · intro n hn
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hn
    have hbound : u i ≤ c + (3 * d) * k := by
      have hi := Nat.mul_le_mul_left d i.isLt.le
      rw [hu, Nat.mul_assoc]
      omega
    have hsq : Nat.fib (v j) ^ 2 ≤ Nat.fib (u i) := by
      have h := Nat.fib_mono (show 2 * v j + 1 ≤ u i by have := hidx i j; omega)
      rw [Nat.fib_two_mul_add_one] at h
      omega
    have hpow := (Nat.fib_mono hbound).trans (fib_le_two_pow _)
    have hex : 2 ^ (c + 1 + (3 * d) * k) = 2 ^ (c + (3 * d) * k) * 2 := by
      rw [show c + 1 + (3 * d) * k = (c + (3 * d) * k) + 1 by omega, pow_succ]
    have hfu : Nat.fib (u i) ≡ Nat.fib s [MOD 2 * M] := hperiod _ _
    have hfv : Nat.fib (v j) ≡ Nat.fib t [MOD 2 * M] := hperiod _ _
    have odd_of_congr {a b : ℕ} (h : a ≡ b [MOD 2 * M]) (hb : Odd b) : Odd a := by
      rw [Nat.odd_iff] at hb ⊢
      exact Eq.trans (h.of_dvd (dvd_mul_right 2 M)) hb
    have hod := ho.imp (odd_of_congr hfu) (odd_of_congr hfv)
    have hui : 1 < u i := by dsimp [u]; omega
    have hvj : 1 < v j := by dsimp [v]; omega
    refine ⟨?_, (((hfu.of_dvd (dvd_mul_left M 2)).add_left p).add
      ((hfv.of_dvd (dvd_mul_left M 2)).pow 2)).trans hr, u i, v j, hui, hvj, hod, rfl,
      p, u i, v j, hp, hpo, hui, hvj, hod, rfl⟩
    change p + Nat.fib (u i) + Nat.fib (v j) ^ 2 ≤ _
    omega

/-- The represented integers up to and including X in one residue class. -/
noncomputable def representedThrough (M r X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter fun n => n ≡ r [MOD M] ∧ Rep n

/-- A uniform lower bound at every dyadic cutoff in any nonempty residue class. -/
theorem quadratic_lower_dyadic {M r : ℕ} (hM : M ≠ 0)
    (hseed : ∃ n : ℕ, n ≡ r [MOD M] ∧ Rep n) :
    ∃ C D : ℕ, 0 < D ∧ ∀ b ≥ C,
      ((b - C) / D) ^ 2 ≤ (representedThrough M r (2 ^ b)).card := by
  classical
  obtain ⟨n, hnr, p, s, t, hp, hpo, hs, ht, ho, he⟩ := hseed
  rw [← he] at hnr
  obtain ⟨c, d, hd, hgrid⟩ := fixed_prime_quadratic_lower hM hp hpo hs ht ho hnr
  let C := c + p + 1
  refine ⟨C, d, hd, ?_⟩
  intro b hb
  let k := (b - C) / d
  obtain ⟨A, hcard, hA⟩ := hgrid k
  have hprod : d * k ≤ b - C := Nat.mul_div_le _ _
  have hex : c + d * k ≤ b - 1 := by dsimp [C] at hb hprod; omega
  have hp' : p ≤ b - 1 := by dsimp [C] at hb; omega
  have hbpos : 0 < b := by dsimp [C] at hb; omega
  have hadd : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
    calc
      _ = 2 ^ (b - 1 + 1) := by rw [Nat.sub_add_cancel hbpos]
      _ = _ := by rw [pow_succ]; omega
  have hpbd := p.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hp')
  have hbd := Nat.pow_le_pow_right (by decide : 0 < 2) hex
  rw [← hcard]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn', hnr, u, v, _, _, _, _, hrep⟩ := hA _ hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnr, hrep⟩

end A154258

#print axioms A154258.fixed_prime_quadratic_lower

#print axioms A154258.quadratic_lower_dyadic
