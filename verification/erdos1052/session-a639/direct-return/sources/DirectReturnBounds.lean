module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Fin
public import Init.ByCases
public import Init.Data.List.Basic

public section

/-! A prime in either direct-return progression must exceed every earlier row.
Each excluded row has an explicit divisor strictly between one and the row.
The congruence argument and the two bounded certificates use only Lean's core.
-/
namespace DirectReturnBounds

private theorem progression
    (q L d v b : Nat) (hq : q % L = 1) (hret : d ∣ q + 1)
    (hinv : (v * L) % d = 1) (hoff : (v * 2 + b) % d = 0) (hsmall : b < d) :
    ∃ i, q = (L * b + 1) + (L * d) * i := by
  let x := q / L
  have hx : L * x + 1 = q := by
    simpa only [x, hq] using Nat.div_add_mod q L
  have hzero : (L * x + 2) % d = 0 := by
    have hh := Nat.mod_eq_zero_of_dvd hret
    rwa [← hx] at hh
  have hb : x % d = b := calc
    x % d = ((v * L) * x + (v * 2 + b)) % d := by
      rw [← Nat.add_mod_mod _ (v * 2 + b) d, hoff, Nat.add_zero,
        ← Nat.mod_mul_mod (v * L) x d, hinv, Nat.one_mul]
    _ = (v * (L * x + 2) + b) % d := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    _ = b := by
      rw [← Nat.mod_add_mod (v * (L * x + 2)) d b, Nat.mul_mod, hzero,
        Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hsmall]
  refine ⟨x / d, ?_⟩
  have hsplit := Nat.mod_add_div x d
  rw [hb] at hsplit
  calc
    q = L * x + 1 := hx.symm
    _ = L * (b + d * (x / d)) + 1 := by rw [hsplit]
    _ = (L * b + 1) + (L * d) * (x / d) := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_right_comm]

private def proper (q d : Nat) : Prop := 1 < d ∧ d < q ∧ q % d = 0

private instance (q d : Nat) : Decidable (proper q d) :=
  inferInstanceAs (Decidable (1 < d ∧ d < q ∧ q % d = 0))

private theorem exclude_prefix (start step limit : Nat) (factor : Fin limit → Nat)
    (cert : ∀ i : Fin limit, proper (start + step * i.val) (factor i))
    {q : Nat} (hq : ∃ i, q = start + step * i) :
    start + step * limit ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q := by
  obtain ⟨i, rfl⟩ := hq
  by_cases hi : i < limit
  · let j : Fin limit := ⟨i, hi⟩
    obtain ⟨hlt, hupper, hmod⟩ := cert j
    exact Or.inr ⟨factor j, hlt, hupper, Nat.dvd_of_mod_eq_zero hmod⟩
  · exact Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_left step (Nat.le_of_not_gt hi)) start)

private def factor18 (i : Fin 23) : Nat :=
  ([47, 7, 5, 97, 43, 1489, 1783, 5, 7, 56489, 29, 17, 5, 1109, 23, 7, 307, 5, 11, 32251, 13, 73, 5] : List Nat)[i.val]?.getD 1

private theorem rows18 : ∀ i : Fin 23, proper (7581204481 + 8836349952 * i.val) (factor18 i) := by
  decide

theorem level18 (q : Nat) (hprogress : q % (3 * 2 ^ (18 + 2)) = 1)
    (hreturn : 53 ^ 2 ∣ q + 1) :
    210817253377 ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q := by
  exact exclude_prefix 7581204481 8836349952 23 factor18 rows18
    (progression q 3145728 2809 1604 2410 hprogress hreturn (by decide) (by decide) (by decide))

private def factor24 (i : Fin 6) : Nat :=
  ([1783, 59, 7, 17, 5, 11] : List Nat)[i.val]?.getD 1

private theorem rows24 : ∀ i : Fin 6, proper (60599304193 + 565526396928 * i.val) (factor24 i) := by
  decide

theorem level24 (q : Nat) (hprogress : q % (3 * 2 ^ (24 + 2)) = 1)
    (hreturn : 53 ^ 2 ∣ q + 1) :
    3453757685761 ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q := by
  exact exclude_prefix 60599304193 565526396928 6 factor24 rows24
    (progression q 201326592 2809 1254 301 hprogress hreturn (by decide) (by decide) (by decide))

theorem endpoint18 :
    210817253377 % (3 * 2 ^ (18 + 2)) = 1 ∧ 53 ^ 2 ∣ 210817253377 + 1 := by
  decide

theorem endpoint24 :
    3453757685761 % (3 * 2 ^ (24 + 2)) = 1 ∧ 53 ^ 2 ∣ 3453757685761 + 1 := by
  decide

end DirectReturnBounds
