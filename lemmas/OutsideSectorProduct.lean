import Mathlib.Data.Finset.NatDivisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Ring

/-! The disjoint sector count uses the odd-divisor product for X^t+1,
with its single binary factor removed from the d=1 sector. -/
namespace OutsideSectorProduct
open Polynomial
open scoped BigOperators

private theorem all_eval_prod {t : ℕ} (ht : 0 < t) (x : ℤ) :
    (∏ d ∈ t.divisors, (cyclotomic d ℤ).eval x) = x^t-1 := by
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one ht ℤ)

private theorem divisors_two_prod {M : Type*} [CommMonoid M] {t : ℕ} (odd : Odd t) (f : ℕ → M) :
    (∏ d ∈ (2*t).divisors, f d) =
      (∏ d ∈ t.divisors, f d) * (∏ d ∈ t.divisors, f (2*d)) := by
  have step : (∏ d ∈ (2*t).divisors, f d) =
      ∏ a ∈ (2:ℕ).divisors ×ˢ t.divisors, f (a.1*a.2) := by
    rw [odd.coprime_two_left.divisors_mul, Finset.prod_map]
    exact Finset.prod_attach ((2:ℕ).divisors ×ˢ t.divisors) (fun a : ℕ × ℕ => f (a.1*a.2))
  rw [step, Finset.prod_product, show (2:ℕ).divisors = {1,2} by decide]
  simp

theorem odd_cyclotomic_eval_product {x : ℤ} {t : ℕ} (hx : 1 < x) (odd : Odd t) :
    (∏ d ∈ t.divisors, (cyclotomic (2*d) ℤ).eval x) = x^t+1 := by
  have ht : 0 < t := by obtain ⟨k,h⟩ := odd; omega
  have big := all_eval_prod (by omega : 0 < 2*t) x
  rw [divisors_two_prod odd, all_eval_prod ht, Nat.mul_comm 2 t, pow_mul, pow_two] at big
  have nonzero : x^t-1 ≠ 0 := by have := one_lt_pow₀ hx ht.ne'; omega
  apply mul_left_cancel₀ nonzero
  rw [big]
  ring

noncomputable def raw (x d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs

noncomputable def sector (x d : ℕ) : ℕ := if d = 1 then (x+1)/2 else raw x d

theorem raw_int {x : ℕ} (hx : 1 < x) (d : ℕ) :
    (raw x d : ℤ) = (cyclotomic (2*d) ℤ).eval (x:ℤ) := by
  rw [raw,Int.natCast_natAbs,abs_of_pos (cyclotomic_pos' _ (by exact_mod_cast hx))]

theorem raw_product {x t : ℕ} (hx : 1 < x) (odd : Odd t) :
    (∏ d ∈ t.divisors, raw x d) = x^t+1 := by
  have h := congrArg Int.natAbs (odd_cyclotomic_eval_product (by exact_mod_cast hx : (1:ℤ) < x) odd)
  change Int.natAbsHom _ = Int.natAbs _ at h
  rw [map_prod] at h
  change (∏ d ∈ t.divisors, raw x d) = _ at h
  exact h.trans (by exact_mod_cast (Int.natAbs_natCast (x^t+1)))

theorem one_lt_sector {x d : ℕ} (hx : 3 ≤ x) (hd : 0 < d) : 1 < sector x d := by
  by_cases one : d = 1
  · simp only [sector,if_pos one]
    omega
  · rw [sector,if_neg one]
    have := sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < 2*d) (by omega : x ≠ 1)
    exact Nat.lt_of_le_of_lt (by omega) this

theorem sector_product {x t : ℕ} (hx : 1 < x) (oddX : Odd x) (oddT : Odd t) :
    (∏ d ∈ t.divisors, sector x d) = (x^t+1)/2 := by
  have ht : t ≠ 0 := by obtain ⟨k,h⟩ := oddT; omega
  have mem := Nat.one_mem_divisors.mpr ht
  have same : (∏ d ∈ t.divisors.erase 1, sector x d) = ∏ d ∈ t.divisors.erase 1, raw x d := by
    apply Finset.prod_congr rfl
    intro d hd
    simp only [sector,if_neg (Finset.mem_erase.mp hd).1]
  have one : 2 * sector x 1 = raw x 1 := by
    simp only [sector,if_pos,raw,mul_one,cyclotomic_two,eval_add,eval_X,eval_one]
    obtain ⟨k,h⟩ := oddX
    have e : ((x:ℤ)+1).natAbs = x+1 := by exact_mod_cast Int.natAbs_natCast (x+1)
    omega
  have eq : 2*(∏ d ∈ t.divisors, sector x d) = x^t+1 := by
    rw [← Finset.mul_prod_erase _ _ mem, ← Nat.mul_assoc,one,same,Finset.mul_prod_erase _ _ mem,raw_product hx oddT]
  omega

/-- Every divisor of the odd multiplier indexes a nontrivial factor of
the normalized prime-power component at X = 53^e. -/
theorem sectors_53 {e t : ℕ} (he : 0 < e) (odd : Odd t) :
    (∏ d ∈ t.divisors, sector (53^e) d) = ((53^e)^t+1)/2 ∧
    ∀ d ∈ t.divisors, 1 < sector (53^e) d := by
  have hx : 3 ≤ 53^e := (by decide : 3 ≤ 53).trans (Nat.le_self_pow he.ne' 53)
  exact ⟨sector_product (by omega) ((by decide : Odd (53:ℕ)).pow) odd,
    fun d hd => one_lt_sector hx (Nat.pos_of_mem_divisors hd)⟩

end OutsideSectorProduct
