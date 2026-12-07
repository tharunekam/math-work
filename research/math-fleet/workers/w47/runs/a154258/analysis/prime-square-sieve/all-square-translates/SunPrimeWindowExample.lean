module
prelude
public import SunAlternativePrime
public section
namespace SunA154258.AlternativePrime

/-- An exact Sun representation outside the preceding square interval, together with exhaustion of that interval. -/
theorem sun_representation_and_obstruction (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) :
    (∀ a b : Nat, a*b=1732051 → a=1 ∨ b=1) ∧
    2999994959677 % 2 = 1 ∧ f 19 % 2 = 1 ∧
    (∀ a b : Nat, a*b=2999994959677 → a=1 ∨ b=1) ∧
    2999994959677 + f 19 + (f 18)^2 = 1732051^2 + f 12 + (f 16)^2 ∧
    (∃ p : Nat, p>1 ∧ p%2=1 ∧ p < (1732051-1)^2 ∧
      (∀ a b : Nat, a*b=p → a=1 ∨ b=1) ∧ p+f 19+(f 18)^2=3000001640914) ∧
    (∀ p i j : Nat, 1<i → 1<j → p%2=1 → (1732051-1)^2<p → p<1732051^2 →
      p + f i + (f j)^2 = 1732051^2 + f 12 + (f 16)^2 →
      ∃ d, 1<d ∧ d<p ∧ p%d=0) := by
  have v0 := z
  have v1 := o
  have v2 : f 2 = 1 := by
    rw [show f 2 = f 0 + f 1 from rec 0, v0, v1]
  have v3 : f 3 = 2 := by
    rw [show f 3 = f 1 + f 2 from rec 1, v1, v2]
  have v4 : f 4 = 3 := by
    rw [show f 4 = f 2 + f 3 from rec 2, v2, v3]
  have v5 : f 5 = 5 := by
    rw [show f 5 = f 3 + f 4 from rec 3, v3, v4]
  have v6 : f 6 = 8 := by
    rw [show f 6 = f 4 + f 5 from rec 4, v4, v5]
  have v7 : f 7 = 13 := by
    rw [show f 7 = f 5 + f 6 from rec 5, v5, v6]
  have v8 : f 8 = 21 := by
    rw [show f 8 = f 6 + f 7 from rec 6, v6, v7]
  have v9 : f 9 = 34 := by
    rw [show f 9 = f 7 + f 8 from rec 7, v7, v8]
  have v10 : f 10 = 55 := by
    rw [show f 10 = f 8 + f 9 from rec 8, v8, v9]
  have v11 : f 11 = 89 := by
    rw [show f 11 = f 9 + f 10 from rec 9, v9, v10]
  have v12 : f 12 = 144 := by
    rw [show f 12 = f 10 + f 11 from rec 10, v10, v11]
  have v13 : f 13 = 233 := by
    rw [show f 13 = f 11 + f 12 from rec 11, v11, v12]
  have v14 : f 14 = 377 := by
    rw [show f 14 = f 12 + f 13 from rec 12, v12, v13]
  have v15 : f 15 = 610 := by
    rw [show f 15 = f 13 + f 14 from rec 13, v13, v14]
  have v16 : f 16 = 987 := by
    rw [show f 16 = f 14 + f 15 from rec 14, v14, v15]
  have v17 : f 17 = 1597 := by
    rw [show f 17 = f 15 + f 16 from rec 15, v15, v16]
  have v18 : f 18 = 2584 := by
    rw [show f 18 = f 16 + f 17 from rec 16, v16, v17]
  have v19 : f 19 = 4181 := by
    rw [show f 19 = f 17 + f 18 from rec 17, v17, v18]
  refine ⟨SquareWindowObstruction.root_irreducible, by decide, ?_, prime_factorization, ?_, ?_,
    SquareWindowObstruction.proper_divisor_in_preceding_interval f z o rec⟩
  · rw [v19]; decide
  · rw [v19,v18,v12,v16]
  · exact ⟨2999994959677, by decide, by decide, by decide, prime_factorization, by rw [v19,v18]⟩

#print axioms sun_representation_and_obstruction
end SunA154258.AlternativePrime
