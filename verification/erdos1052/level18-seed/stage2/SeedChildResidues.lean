import SeedProductResidue

namespace SeedChildResidues

/-- Count factors in the residue class -3. -/
def count50 : List Nat → Nat
  | [] => 0
  | x :: xs => if x % 53 = 50 then count50 xs + 1 else count50 xs

private def signed (x y : Nat) := x % 53 = y % 53 ∨ (x % 53 + y % 53) % 53 = 0

private theorem mul_step {x t a : Nat} (h : signed x t) (ha : a % 53 = 1 ∨ a % 53 = 52) :
    signed (a*x) t := by
  unfold signed at *
  rw [Nat.mul_mod]
  rcases ha with d | d <;> rw [d] <;> omega

private theorem mul_three {x t a : Nat} (h : signed x t) (ha : a % 53 = 50) :
    signed (a*x) (t*3) := by
  unfold signed at *
  rw [Nat.mul_mod a x, Nat.mul_mod t 3, ha]
  change (50*(x%53))%53 = ((t%53)*3)%53 ∨
    ((50*(x%53))%53 + ((t%53)*3)%53)%53 = 0
  omega

private theorem product_class (xs : List Nat)
    (classes : ∀ x ∈ xs, x%53=1 ∨ x%53=52 ∨ x%53=50) :
    signed xs.prod (3^count50 xs) := by
  induction xs with
  | nil => left; rfl
  | cons x xs ih =>
    have tail := ih (fun q hq => classes q (List.mem_cons_of_mem x hq))
    simp only [count50, List.prod_cons]
    split <;> rename_i h
    · rw [Nat.pow_succ]
      exact mul_three tail h
    · apply mul_step tail
      rcases classes x (List.mem_cons_self ..) with one | neg | three
      · exact Or.inl one
      · exact Or.inr neg
      · contradiction

private theorem power_period (h : Nat) :
    3^h % 53 = 3^(h%52) % 53 := by
  have eq := Nat.mod_add_div h 52
  have unit : (3:Nat)^52 % 53 = 1 := by decide +kernel
  calc
    3^h % 53 = 3^(h%52+52*(h/52)) % 53 := congrArg (fun n : Nat => 3^n%53) eq.symm
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3^52), unit, Nat.one_pow]
      simp

private theorem residues : ∀ h : Fin 52,
    (3^h.val%53=27 ∨ 3^h.val%53=26) → h.val%26=3 := by decide +kernel

/-- If all seed primes are in 1,-1,-3, then the number in the last class is 3 modulo 26. -/
theorem count_mod {xs : List Nat} {m : Nat} (positive : 0 < m)
    (factorization : 53^m+1 = 2*xs.prod)
    (classes : ∀ q ∈ xs, q%53=1 ∨ q%53=52 ∨ q%53=50) :
    count50 xs % 26 = 3 := by
  have sig := product_class xs classes
  unfold signed at sig
  rw [SeedProductResidue.residue positive factorization] at sig
  have power : 3^count50 xs % 53 = 27 ∨ 3^count50 xs % 53 = 26 := by omega
  rw [power_period] at power
  have small := residues ⟨count50 xs%52, Nat.mod_lt _ (by decide)⟩ power
  change (count50 xs%52)%26=3 at small
  omega

/-- If every odd child of a seed is 1 or -1 modulo 53, then the seed is in
one of three classes. Positive powers of 53 give the donor class -1. -/
theorem seed_class {q s : Nat} {children : List Nat}
    (form : q+1 = 2*children.prod*53^s)
    (signs : ∀ x ∈ children, x%53=1 ∨ x%53=52) :
    q%53=1 ∨ q%53=52 ∨ q%53=50 := by
  cases s with
  | zero =>
    simp at form
    rcases SeedProductResidue.signs children signs with a | b <;> omega
  | succ s =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at form
    omega

/-- The seed exponents counted by count50 vanish. -/
theorem zero_of_class50 {q s c : Nat} (class50 : q%53=50) (form : q+1=2*c*53^s) : s=0 := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at form
    omega

/-- Either a child lies outside the two sign classes, or the number of
zero-contribution seeds in class -3 is 3 modulo 26 and hence at least three. -/
theorem child_or_three {rows : List (Nat × Nat)} {m : Nat} (positive : 0 < m)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (children : Nat × Nat → List Nat)
    (form : ∀ v ∈ rows, v.1+1 = 2*(children v).prod*53^v.2) :
    (∃ v ∈ rows, ∃ r ∈ children v, r%53≠1 ∧ r%53≠52) ∨
    (count50 (rows.map Prod.fst)%26 = 3 ∧ 3 ≤ count50 (rows.map Prod.fst)) := by
  by_cases off : ∃ v ∈ rows, ∃ r ∈ children v, r%53≠1 ∧ r%53≠52
  · exact Or.inl off
  · right
    have mod := count_mod positive factorization (by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      apply seed_class (form v hv)
      intro r hr
      by_cases one : r%53=1
      · exact Or.inl one
      · by_cases neg : r%53=52
        · exact Or.inr neg
        · exact False.elim (off ⟨v, hv, r, hr, one, neg⟩))
    exact ⟨mod, by omega⟩

end SeedChildResidues
