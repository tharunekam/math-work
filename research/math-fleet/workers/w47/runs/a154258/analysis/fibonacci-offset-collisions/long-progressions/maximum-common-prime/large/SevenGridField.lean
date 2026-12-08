import SevenGrid
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped goldenRatio
namespace A154258.SevenGrid

noncomputable def value (i : ℕ) : ℝ := ((coeff i).1 : ℝ) + ((coeff i).2 : ℝ)*φ

private theorem coefficient_steps : ∀ k : Fin 298,
    coeff (k.val+2) = ((coeff (k.val+1)).2,(coeff (k.val+1)).1+(coeff (k.val+1)).2) := by
  decide +kernel

private theorem value_step {i : ℕ} (lo : 1≤ i) (hi : i<299) : value (i+1)=value i*φ := by
  have step := coefficient_steps ⟨i-1,by omega⟩
  change coeff (i-1+2) = ((coeff (i-1+1)).2,(coeff (i-1+1)).1+(coeff (i-1+1)).2) at step
  rw [show i-1+2=i+1 by omega, show i-1+1=i by omega] at step
  simp only [value,step,Int.cast_add]
  linear_combination -((coeff i).2 : ℝ) * Real.goldenRatio_sq

private theorem translate (i k : ℕ) (lo : 1≤ i) (hi : i+k≤299) : value (i+k) = value i*φ^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega, value_step (by omega) (by omega),
      ih (by omega),pow_succ,mul_assoc]

theorem value_zero : value 0 = 0 := by norm_num [value,coeff]

theorem value_signed {i : ℕ} (lo : 1≤ i) (hi : i≤299) : value i=φ^((i:ℤ)-39) := by
  have anchor : value 39=1 := by norm_num [value,coeff]
  by_cases h : 39≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have a := translate 39 k (by decide) hi
    rw [anchor,one_mul] at a
    rw [a,show ((39+k:ℕ):ℤ)-39=(k:ℤ) by omega,zpow_natCast]
  · let k := 39-i
    have ek : i+k=39 := by dsimp [k]; omega
    have a := translate i k lo (by omega)
    rw [ek,anchor] at a
    have diff : (i:ℤ)-39= -(k:ℤ) := by dsimp [k]; omega
    rw [diff,zpow_neg,zpow_natCast]
    rw [← one_div]
    exact (eq_div_iff (pow_ne_zero _ Real.goldenRatio_ne_zero)).2 a.symm

def basisU (i j : ℕ) : ℤ := 2*(coeff i).2-(coeff i).1+(coeff j).1
def basisV (i j : ℕ) : ℤ := 2*(coeff i).1+(coeff i).2+(coeff j).2
def scaledNum (i j : ℕ) : ℤ := 10000*(denom*basisU i j + phiNumerator*basisV i j)

theorem basis_value (i j : ℕ) : Real.sqrt 5 * value i + value j =
    (basisU i j : ℝ)+(basisV i j : ℝ)*φ := by
  have root : Real.sqrt 5=2*φ-1 := by change Real.sqrt 5=2*((1+Real.sqrt 5)/2)-1; ring
  rw [root]
  simp only [value,basisU,basisV,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination 2*((coeff i).2 : ℝ)*Real.goldenRatio_sq

#print axioms coefficient_steps
#print axioms value_signed
#print axioms basis_value
end A154258.SevenGrid
