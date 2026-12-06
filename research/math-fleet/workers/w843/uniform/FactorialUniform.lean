import FormalConjectures.ErdosProblems.«970»
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ModEq
import Mathlib

/-! Admissible short progressions for the canonical uniform Jacobsthal function. -/

namespace Fleet687.Uniform

/-- Any positive period containing every prime up to the factor budget works.
The interval origin is an arbitrary signed integer. -/
theorem uniform_of_period {k D : ℕ} (Dpos : 0 < D)
    (includes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ D) :
    Erdos970.IsJacobsthalBound k ((k+1)*D) := by
  classical
  intro n hn card a
  have dpos : (0 : ℤ) < D := by exact_mod_cast Dpos
  let r := (1-a) % (D : ℤ)
  have rn : 0 ≤ r := Int.emod_nonneg _ dpos.ne'
  have rl : r < (D : ℤ) := Int.emod_lt_of_pos _ dpos
  let t := r.toNat
  have tr : (t : ℤ) = r := Int.toNat_of_nonneg rn
  have tl : t < D := by exact_mod_cast (show (t : ℤ) < D by rw [tr]; exact rl)
  have base : (D : ℤ) ∣ a + (t : ℤ) - 1 := by
    rw [tr]
    convert (Int.dvd_emod_sub_self (x := 1-a) (m := (D : ℤ))) using 1 <;> dsimp [r] <;> ring
  let index (j : Fin (k+1)) : ℕ := t + j.val*D
  let site (j : Fin (k+1)) : ℤ := a + ((index j : ℕ) : ℤ)
  have within (j : Fin (k+1)) : index j < (k+1)*D := by
    calc
      index j < j.val*D+D := by dsimp [index]; omega
      _ = (j.val+1)*D := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (k+1)*D := Nat.mul_le_mul_right D (Nat.succ_le_of_lt j.isLt)
  have residue (j : Fin (k+1)) : (D : ℤ) ∣ site j-1 := by
    have position : site j - 1 = (a + (t : ℤ) - 1) + (j.val : ℤ) * (D : ℤ) := by
      dsimp [site, index]
      push_cast
      ring
    rw [position]
    exact dvd_add base (dvd_mul_left (D : ℤ) (j.val : ℤ))
  by_contra no
  have factors (j : Fin (k+1)) :
      ∃ p : ℕ, p.Prime ∧ p ∣ (site j).natAbs ∧ p ∣ n := by
    apply Nat.Prime.not_coprime_iff_dvd.mp
    intro unit
    exact no ⟨index j, within j, unit⟩
  choose prime hp divides divides_n using factors
  have prime_dvd (j : Fin (k+1)) : (prime j : ℤ) ∣ site j :=
    Int.natCast_dvd.mpr (divides j)
  have no_small (j : Fin (k+1)) : ¬ prime j ∣ D := by
    intro d
    have di : (prime j : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr d
    have one := dvd_sub (prime_dvd j) (di.trans (residue j))
    have eq : site j - (site j - 1) = 1 := by ring
    rw [eq] at one
    exact (hp j).not_dvd_one (Int.natCast_dvd_natCast.mp one)
  have large (j : Fin (k+1)) : k < prime j := by
    by_contra! small
    exact no_small j (includes _ (hp j) small)
  let owner (j : Fin (k+1)) : n.primeFactors :=
    ⟨prime j, (hp j).mem_primeFactors (divides_n j) hn.ne'⟩
  have injective : Function.Injective owner := by
    intro i j eq
    have same : prime i = prime j := congrArg Subtype.val eq
    have i0 : site i ≡ 0 [ZMOD (prime i : ℤ)] := Int.modEq_zero_iff_dvd.mpr (prime_dvd i)
    have j0 : site j ≡ 0 [ZMOD (prime i : ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      simpa only [same] using prime_dvd j
    have temp : (a + (t : ℤ)) + ((i.val*D : ℕ) : ℤ) ≡
        (a + (t : ℤ)) + ((j.val*D : ℕ) : ℤ) [ZMOD (prime i : ℤ)] := by
      simpa only [site,index,Nat.cast_add,add_assoc] using i0.trans j0.symm
    have products : i.val*D ≡ j.val*D [MOD prime i] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' (a+(t : ℤ)) temp)
    have cop := (hp i).coprime_iff_not_dvd.mpr (no_small i)
    have agree := Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one products
    change i.val % prime i = j.val % prime i at agree
    rw [Nat.mod_eq_of_lt ((Nat.le_of_lt_succ i.isLt).trans_lt (large i)),
        Nat.mod_eq_of_lt ((Nat.le_of_lt_succ j.isLt).trans_lt (large i))] at agree
    exact Fin.ext agree
  have count := Fintype.card_le_of_injective owner injective
  simp only [Fintype.card_fin, Fintype.card_coe] at count
  omega

theorem primorial_uniform (k : ℕ) : Erdos970.IsJacobsthalBound k ((k+1)*primorial k) :=
  uniform_of_period (primorial_pos _) fun _ hp small => hp.dvd_primorial_iff.mpr small

/-- This specialization also appears in the OpenAI Jacobsthal release. -/
theorem factorial_uniform (k : ℕ) :
    Erdos970.IsJacobsthalBound k ((k+1)*(k+1).factorial) :=
  uniform_of_period (Nat.factorial_pos _) fun _ hp small =>
    hp.dvd_factorial.mpr (by omega)

theorem jacobsthal_le_primorial_period (k : ℕ) :
    Erdos970.jacobsthalFunction k ≤ (k+1)*primorial k := by
  change sInf {m : ℕ | Erdos970.IsJacobsthalBound k m} ≤ _
  exact csInf_le (OrderBot.bddBelow _) (primorial_uniform k)

theorem least_is_admissible (k : ℕ) :
    Erdos970.IsJacobsthalBound k (Erdos970.jacobsthalFunction k) := by
  let candidates := {m : ℕ | Erdos970.IsJacobsthalBound k m}
  change sInf candidates ∈ candidates
  exact csInf_mem ⟨(k+1)*primorial k, primorial_uniform k⟩

#print axioms uniform_of_period
#print axioms primorial_uniform
#print axioms jacobsthal_le_primorial_period
#print axioms factorial_uniform
#print axioms least_is_admissible

end Fleet687.Uniform
