module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

public section

namespace A154258.TwoPrime

/-- An odd prime cannot divide two entries with difference two or four. -/
private theorem clash {p x d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hd : d = 2 ∨ d = 4) (hx : p ∣ x) (hxd : p ∣ x + d) : False := by
  have h := (Nat.dvd_add_right hx).mp hxd
  have h2 : p ∣ 2 := by
    rcases hd with rfl | rfl
    · exact h
    · exact hp.dvd_of_dvd_pow (by exact h : p ∣ 2 ^ 2)
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

/-- Of three consecutive odd numbers, one avoids both allowed odd prime factors of M. -/
private theorem three_odd {M u v a : ℕ}
    (hpr : ∀ l, Nat.Prime l → l ∣ M → l = 2 ∨ l = u ∨ l = v)
    (ha : a % 2 = 1) : a.Coprime M ∨ (a+2).Coprime M ∨ (a+4).Coprime M := by
  by_contra! hb
  have prime_of_bad {x : ℕ} (ho : x % 2 = 1) (h : ¬ x.Coprime M) :
      ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ x ∧ (p = u ∨ p = v) := by
    obtain ⟨p, hp, hpx, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h2 : p ≠ 2 := by rintro rfl; omega
    exact ⟨p, hp, h2, hpx, (hpr p hp hpM).resolve_left h2⟩
  obtain ⟨p, hp, hp2, hpa, hpUV⟩ := prime_of_bad ha hb.1
  obtain ⟨q, hq, hq2, hqb, hqUV⟩ := prime_of_bad (show (a+2) % 2 = 1 by omega) hb.2.1
  obtain ⟨r, _, _, hrc, hrUV⟩ := prime_of_bad (show (a+4) % 2 = 1 by omega) hb.2.2
  have hpq : p ≠ q := by rintro rfl; exact clash hp hp2 (Or.inl rfl) hpa hqb
  have hpr' : p ≠ r := by rintro rfl; exact clash hp hp2 (Or.inr rfl) hpa hrc
  have hqr : q ≠ r := by rintro rfl; exact clash hq hq2 (Or.inl rfl) hqb hrc
  rcases hpUV with h | h <;> rcases hqUV with h' | h' <;>
    rcases hrUV with h'' | h'' <;> omega

private theorem realize_shift {k : ℕ} (hk : 2 ≤ k ∧ k ≤ 7) :
    ∃ s t : ℕ, 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      Nat.fib s + Nat.fib t ^ 2 = k := by
  have : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2,2,by decide⟩
  · exact ⟨3,2,by decide⟩
  · exact ⟨4,2,by decide⟩
  · exact ⟨2,3,by decide⟩
  · exact ⟨5,2,by decide⟩
  · exact ⟨4,3,by decide⟩

/-- Every residue has a coprime residual and an admissible shift no greater than seven
when M has at most two distinct odd prime divisors. Repeated powers of two are unrestricted. -/
theorem supported {M u v : ℕ} (hM : 0 < M)
    (hpr : ∀ l, Nat.Prime l → l ∣ M → l = 2 ∨ l = u ∨ l = v) (r : ℕ) :
    ∃ a s t : ℕ, a.Coprime M ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 ≤ 7 ∧
      a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M] := by
  let N := r + 8*M
  let k := if N % 2 = 1 then 6 else 7
  let a := N - k
  have hN : 8 ≤ N := by dsimp [N]; omega
  have hke : k=6 ∨ k=7 := by dsimp [k]; split <;> simp
  have ha : a % 2 = 1 := by dsimp [a,k]; split <;> omega
  have hak : a + k = N := by dsimp [a]; omega
  have hex : ∃ b : ℕ, b.Coprime M ∧ (b=a ∨ b=a+2 ∨ b=a+4) := by
    rcases three_odd hpr ha with h | h | h
    · exact ⟨a,h,Or.inl rfl⟩
    · exact ⟨a+2,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨a+4,h,Or.inr (Or.inr rfl)⟩
  obtain ⟨b,hb,hba⟩ := hex
  have hz : 2 ≤ N - b ∧ N - b ≤ 7 := by omega
  obtain ⟨s,t,hs,ht,ho,he⟩ := realize_shift hz
  refine ⟨b,s,t,hb,hs,ht,ho,he ▸ hz.2,?_⟩
  rw [Nat.add_assoc, he, show b + (N-b) = N by omega]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_left M 8)

end A154258.TwoPrime

#print axioms A154258.TwoPrime.supported
