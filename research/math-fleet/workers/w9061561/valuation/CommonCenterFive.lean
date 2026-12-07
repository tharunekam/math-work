import TriangularPairs

namespace W9061561.CommonCenterFive
open W9061561.TriangularPairs OMA.S_oeis_a087597

private def gap (a b : ℕ) : ℕ := ((a : ℤ) - (b : ℤ)).natAbs

private def low (x : ℕ) : ℕ :=
  (gap (x % 10) (x / 10 % 10) + 10 * gap (x / 10 % 10) (x / 10 / 10 % 10)) % 100

private theorem low_spec (x : ℕ) (hx : 100 ≤ x) : a040115 x % 100 = low x := by
  have h0 : 0 < x := by omega
  have h1 : 0 < x / 10 := by omega
  have h2 : 0 < x / 10 / 10 := by omega
  have a := Nat.digits_of_two_le_of_pos (b := 10) (by decide) h0
  have b := Nat.digits_of_two_le_of_pos (b := 10) (by decide) h1
  have c := Nat.digits_of_two_le_of_pos (b := 10) (by decide) h2
  unfold a040115
  rw [a, b, c]
  change (Nat.ofDigits 10 (gap (x % 10) (x / 10 % 10) ::
    gap (x / 10 % 10) (x / 10 / 10 % 10) :: _)) % 100 = low x
  rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
  unfold low
  omega

private theorem low_period (x : ℕ) : low (x % 1000) = low x := by
  have a : x % 1000 % 10 = x % 10 := by omega
  have b : x % 1000 / 10 % 10 = x / 10 % 10 := by omega
  have c : x % 1000 / 10 / 10 % 10 = x / 10 / 10 % 10 := by omega
  simp only [low, a, b, c]

private theorem accepted_residues :
    ∀ r : Fin 1000, r.val % 25 = 3 → low r.val % 25 = 3 → r.val = 3 ∨ r.val = 503 := by
  decide +kernel

private theorem twice_triangle (n : ℕ) : 2 * triangle n = n * (n+1) := by
  have parity : n * (n+1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hn : n%2=0 ∨ n%2=1 := by omega
    rcases hn with h | h
    · simp [h]
    · have hp : (n+1)%2=0 := by omega
      simp [h, hp]
  unfold triangle
  omega

private theorem centered_square (n : ℕ) : (2*n+1)^2 = 8 * triangle n + 1 := by
  have h := twice_triangle n
  nlinarith only [h]

private theorem centered_residue (n : ℕ) (h : 5 ∣ 2*n+1) : triangle n % 25 = 3 := by
  obtain ⟨s, hs⟩ := h
  have hh := centered_square n
  rw [hs, show (5*s)^2 = 25*s^2 by ring] at hh
  omega

private theorem early : ∀ r : Fin 14, 5 ∣ 2*r.val+1 →
    a040115 (triangle r.val) % 25 ≠ 3 := by decide +kernel

/-- All exact A087597 pairs with 5 dividing both centers lie in two terminal
input words. In particular the input centered index has 5-adic valuation exactly one. -/
theorem joint (n m : ℕ) (eqn : a040115 (triangle n) = triangle m)
    (hn : 5 ∣ 2*n+1) (hm : 5 ∣ 2*m+1) :
    triangle n % 500 = 3 ∧ ¬ 25 ∣ 2*n+1 := by
  have ha := centered_residue n hn
  have hb := centered_residue m hm
  have hy : a040115 (triangle n) % 25 = 3 := by rwa [eqn]
  have big : 100 ≤ triangle n := by
    by_contra! hh
    have hnsmall : n < 14 := by
      by_contra! h14
      have hs : 14 * 14 ≤ n * n := Nat.mul_le_mul h14 h14
      nlinarith only [twice_triangle n, hs, h14, hh]
    exact early ⟨n, hnsmall⟩ hn hy
  let r : Fin 1000 := ⟨triangle n % 1000, Nat.mod_lt _ (by decide)⟩
  have hr1 : r.val % 25 = 3 := by dsimp [r]; omega
  have hr2 : low r.val % 25 = 3 := by
    change low (triangle n % 1000) % 25 = 3
    rw [low_period, ← low_spec (triangle n) big]
    omega
  have ht : triangle n % 500 = 3 := by
    obtain h | h := accepted_residues r hr1 hr2
    all_goals dsimp [r] at h
    all_goals omega
  refine ⟨ht, ?_⟩
  rintro ⟨s, hs⟩
  have hh := centered_square n
  rw [hs, show (25*s)^2 = 625*s^2 by ring] at hh
  omega

end W9061561.CommonCenterFive
