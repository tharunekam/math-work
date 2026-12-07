import Init

namespace A154258.PrimitiveCofactor

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

private theorem power_extension (b n k : Nat) (hb : 1 ≤ b) :
    b ^ n ≤ b ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    exact Nat.le_trans ih (by simpa using Nat.mul_le_mul_left (b ^ (n + k)) hb)

theorem lower_product (b : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, b ≤ x) : b ^ xs.length ≤ product xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    have hx : b ≤ x := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa [product, Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul hx ht

theorem factor_count (b n : Nat) (xs : List Nat) (hb : 1 ≤ b)
    (h : ∀ x ∈ xs, b ≤ x) (budget : product xs < b ^ (n+1)) :
    xs.length ≤ n := by
  by_cases hc : xs.length ≤ n
  · exact hc
  · let k := xs.length - (n+1)
    have hk : n+1+k = xs.length := by dsimp [k]; omega
    have hp := power_extension b (n+1) k hb
    rw [hk] at hp
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans hp (lower_product b xs h))) budget)

theorem upper_product_or_factor (b : Nat) (xs : List Nat) :
    product xs ≤ b ^ xs.length ∨ ∃ x ∈ xs, b < x := by
  induction xs with
  | nil => left; simp [product]
  | cons x xs ih =>
    by_cases hx : x ≤ b
    · rcases ih with ht | ⟨y, hy, hgt⟩
      · left
        simpa [product, Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul hx ht
      · right
        exact ⟨y, List.mem_cons_of_mem _ hy, hgt⟩
    · right
      exact ⟨x, by simp, by omega⟩

theorem one_large_factor (b n : Nat) (xs : List Nat) (hb : 1 ≤ b)
    (hc : xs.length ≤ n) (budget : b ^ n < product xs) :
    ∃ x ∈ xs, b < x := by
  rcases upper_product_or_factor b xs with upper | done
  · let k := n - xs.length
    have hk : xs.length + k = n := by dsimp [k]; omega
    have hp := power_extension b xs.length k hb
    rw [hk] at hp
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans upper hp)) budget)
  · exact done

end A154258.PrimitiveCofactor

#print axioms A154258.PrimitiveCofactor.lower_product
#print axioms A154258.PrimitiveCofactor.factor_count
#print axioms A154258.PrimitiveCofactor.upper_product_or_factor
#print axioms A154258.PrimitiveCofactor.one_large_factor
