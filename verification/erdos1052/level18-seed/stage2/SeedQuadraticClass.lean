import SeedProductResidue

namespace SeedQuadraticClass

/-- Euler's residue test in the fixed field with 53 elements. -/
def negative (x : Nat) : Bool := decide (((x%53)^26)%53 = 52)

private theorem finite_law : ∀ a b : Fin 53,
    a.val ≠ 0 → b.val ≠ 0 →
      negative (a.val*b.val) = xor (negative a.val) (negative b.val) := by decide +kernel

private theorem law {a b : Nat} (ha : a%53≠0) (hb : b%53≠0) :
    negative (a*b) = xor (negative a) (negative b) := by
  have eqn := finite_law ⟨a%53,Nat.mod_lt _ (by decide)⟩
    ⟨b%53,Nat.mod_lt _ (by decide)⟩ ha hb
  unfold negative at *
  rw [Nat.mul_mod]
  simpa only [Nat.mod_mod] using eqn

private theorem prod_parity (xs : List Nat) (unit : xs.prod%53≠0) :
    negative xs.prod = decide ((xs.filter negative).length%2=1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x*xs.prod)%53≠0 at unit
    rw [Nat.mul_mod] at unit
    have a : x%53≠0 := by intro h; simp [h] at unit
    have b : xs.prod%53≠0 := by intro h; simp [h] at unit
    simp only [List.prod_cons, law a b, ih b, List.filter_cons]
    by_cases he : (xs.filter negative).length%2=1
    · have hn : ((xs.filter negative).length+1)%2≠1 := by omega
      cases negative x <;> simp [he, hn]
    · have hn : ((xs.filter negative).length+1)%2=1 := by omega
      cases negative x <;> simp [he, hn]

/-- An odd number of prime factors (with multiplicity in a factor list)
have Euler residue -1 modulo 53 in every positive-exponent seed component. -/
theorem odd_count {xs : List Nat} {m : Nat} (positive : 0<m)
    (factorization : 53^m+1=2*xs.prod) : (xs.filter negative).length%2=1 := by
  have r := SeedProductResidue.residue positive factorization
  have sign : negative xs.prod = true := by unfold negative; rw [r]; decide +kernel
  rw [prod_parity xs (by omega)] at sign
  exact of_decide_eq_true sign

private theorem squares : ∀ a : Fin 53, negative (a.val^2)=false := by decide +kernel

/-- No integer square has the same residue as a seed counted by odd_count. -/
theorem no_square {q : Nat} (h : negative q = true) (a : Nat) : q%53 ≠ (a^2)%53 := by
  intro eqn
  have no := squares ⟨a%53,Nat.mod_lt _ (by decide)⟩
  unfold negative at h no
  rw [eqn, Nat.pow_mod a] at h
  change decide (((a%53)^2%53)^26%53=52) = false at no
  rw [no] at h
  contradiction

end SeedQuadraticClass
