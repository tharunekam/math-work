import TopHinge
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace MO121687.TopHinge

open Finset

/-- Choose disjoint k- and d-element subsets in either order. -/
theorem disjoint_choose (L c d : ℕ) :
    L.choose c * (L-c).choose d = L.choose d * (L-d).choose c := by
  have h₁ := Nat.choose_mul (n := L) (k := c+d) (s := c) (by omega)
  have h₂ := Nat.choose_mul (n := L) (k := c+d) (s := d) (by omega)
  rw [show c+d-c=d by omega] at h₁
  rw [show c+d-d=c by omega, ← Nat.choose_symm_add (a:=c) (b:=d)] at h₂
  exact h₁.symm.trans h₂

section Binomial

variable {K : Type*} [CommSemiring K]

/-- Mass of c in L Bernoulli trials with hit and miss weights x and y. -/
def binMass (L : ℕ) (x y : K) (c : ℕ) : K :=
  x^c * y^(L-c) * (L.choose c : K)

theorem binMass_sum (L : ℕ) (x y : K) :
    ∑ c ∈ range (L+1), binMass L x y c = (x+y)^L := (add_pow _ _ _).symm

/-- Exact factorial moment of the number of misses. -/
theorem binMass_gain (L d : ℕ) (x y : K) :
    gain (range (L+1)) (binMass L x y) id L d =
      (L.choose d : K) * y^d * (x+y)^(L-d) := by
  classical
  unfold gain binMass
  by_cases hd : d ≤ L
  · have hi (c : ℕ) :
        x^c*y^(L-c)*(L.choose c : K)*((L-c).choose d : K) =
          (L.choose d:K)*y^d*(x^c*y^(L-d-c)*((L-d).choose c : K)) := by
      by_cases hc : c ≤ L-d
      · have hpow : L-c = d+(L-d-c) := by omega
        have hchoose : (L.choose c : K)*((L-c).choose d : K) =
            (L.choose d : K)*((L-d).choose c : K) := by
          simp only [← Nat.cast_mul]
          exact congrArg (Nat.cast : ℕ → K) (disjoint_choose L c d)
        rw [mul_assoc, hchoose, hpow, pow_add]
        ring
      · by_cases hcl : L < c
        · simp [Nat.choose_eq_zero_of_lt hcl, Nat.choose_eq_zero_of_lt (show L-d<c by omega)]
        · rw [Nat.choose_eq_zero_of_lt (show L-c<d by omega),
              Nat.choose_eq_zero_of_lt (show L-d<c by omega)]
          simp
    simp only [id_eq]
    simp_rw [hi]
    rw [←mul_sum]
    congr 1
    rw [add_pow]
    symm
    apply sum_subset (range_mono (by omega))
    intro c hc hnot
    have h : L-d < c := by simpa using hnot
    simp [Nat.choose_eq_zero_of_lt h]
  · have hd' : L < d := by omega
    simp only [id_eq, Nat.choose_eq_zero_of_lt hd', Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro c hc
    simp [Nat.choose_eq_zero_of_lt (show L-c<d by omega)]

end Binomial

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I A : Type*}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem put_sub_call (S : Finset I) (w : I → K) (atom : I → ℕ) (j : ℕ) :
    put S w atom j - (∑ i ∈ S, w i * (↑(atom i-j):K)) =
      (↑j:K) * (∑ i ∈ S, w i) - ∑ i ∈ S, w i*(atom i:K) := by
  classical
  unfold put
  rw [←sum_sub_distrib, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : j ≤ atom i
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  · have h' : atom i ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h']
    ring

/-- At strikes above the second law's support, equal mass and mean imply
nonnegativity of the put difference. -/
theorem put_ge_of_support (S : Finset I) (T : Finset A)
    (w : I → K) (v : A → K) (X : I → ℕ) (Y : A → ℕ) (j : ℕ)
    (hpos : ∀ i ∈ S, 0 ≤ w i)
    (hmass : ∑ i ∈ S, w i = ∑ i ∈ T, v i)
    (hmean : ∑ i ∈ S, w i*(X i:K) = ∑ i ∈ T, v i*(Y i:K))
    (hY : ∀ i ∈ T, Y i ≤ j ∨ v i=0) :
    0 ≤ put S w X j - put T v Y j := by
  have hzero : ∑ i ∈ T, v i * (↑(Y i-j):K) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases hY i hi with hy | hz
    · simp [Nat.sub_eq_zero_of_le hy]
    · simp [hz]
  have hx := put_sub_call S w X j
  have hy := put_sub_call T v Y j
  rw [hmass,hmean] at hx
  rw [hzero,sub_zero] at hy
  have hc : 0 ≤ ∑ i ∈ S, w i*(↑(X i-j):K) :=
    sum_nonneg fun i hi => mul_nonneg (hpos i hi) (Nat.cast_nonneg _)
  linarith

end Order

end MO121687.TopHinge

#print axioms MO121687.TopHinge.binMass_gain
#print axioms MO121687.TopHinge.put_ge_of_support
