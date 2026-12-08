module
prelude
public import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega
import Init.RCases

/-! The complementary slope 23/2 fails for every prescribed odd pair. -/
public section

namespace SunHalfOffsetExclusion

private theorem sq_switch (v k : Nat) : (v^k)^2 = (v^2)^k := by
  rw [←Nat.pow_mul, ←Nat.pow_mul, Nat.mul_comm k 2]

private theorem mod_one_pow {u m : Nat} (h : u%m=1) (hm : 1<m) (k : Nat) :
    u^k%m=1 := by
  induction k with
  | zero => simpa [Nat.pow_zero] using Nat.mod_eq_of_lt hm
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h]; exact Nat.mod_eq_of_lt hm

private theorem sq_mod_three (x : Nat) : x^2%3 = if x%3=0 then 0 else 1 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> simp [h]

private theorem nine_of_three (x y : Nat) (h : (x^2+y^2)%3=0) :
    9 ∣ x^2+y^2 := by
  rw [Nat.add_mod, sq_mod_three, sq_mod_three] at h
  have hx : x%3=0 := by split at h <;> split at h <;> omega
  have hy : y%3=0 := by split at h <;> split at h <;> omega
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hx
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero hy
  refine ⟨u^2+v^2,?_⟩
  rw [hu,hv,Nat.mul_pow,Nat.mul_pow,Nat.mul_add]

/-- Replacing the numerator 7 by 23 rules out exactly the prescribed pair. -/
theorem excluded_family (b d x y : Nat) :
    23*(((3^b)^2+(5^d)^2)/2) ≠ (3^b)^2+(5^d)^2+x^2+y^2 := by
  let S := (3^b)^2+(5^d)^2
  have h3 : S%3≠0 := by
    dsimp [S]
    rw [Nat.add_mod,sq_switch 5 d,mod_one_pow (u := 5^2) (m:=3) (by decide) (by decide),sq_mod_three]
    split <;> decide
  have h2 : S%2=0 := by
    dsimp [S]
    rw [Nat.add_mod,sq_switch 3 b,sq_switch 5 d,
      mod_one_pow (u:=3^2) (m:=2) (by decide) (by decide),
      mod_one_pow (u:=5^2) (m:=2) (by decide) (by decide)]
  change 23*(S/2) ≠ S+x^2+y^2
  intro h
  have hm : (x^2+y^2)%3=0 := by omega
  have := nine_of_three x y hm
  omega

/-- The positive and excluded inputs both belong to the seven-mod-eight stratum
when the prescribed exponents are even. -/
theorem even_exponents_stratum (i j : Nat) :
    let S := (3^(2*i))^2+(5^(2*j))^2
    (7*(S/2))%8=7 ∧ (23*(S/2))%8=7 := by
  dsimp
  have h (v k : Nat) (hv : (v^2)^2%16=1) : (v^(2*k))^2%16=1 := by
    rw [sq_switch v (2*k),Nat.pow_mul,mod_one_pow hv (by decide)]
  have hs : ((3^(2*i))^2+(5^(2*j))^2)%16=2 := by
    rw [Nat.add_mod,h 3 i (by decide), h 5 j (by decide)]
  omega

end SunHalfOffsetExclusion
