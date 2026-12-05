import GreenChunk006

namespace GreenHitting

private theorem addBlueModel {f : Nat → Bool} {s : State} (h : s.OK f) {x : Nat}
    (hx : f x = false) : (blue s x).OK f := by
  refine ⟨h.1, ?_⟩
  intro j hj
  change (s.blue ||| 2 ^ x).testBit j = true at hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with hj | hj
  · exact h.2 j hj
  · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    simpa [← hj] using hx

def cut6RequiredRed : List Nat := [261, 248, 229, 165, 190, 203, 204, 169, 230, 95, 214]

theorem cut6_signedClause {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f)
    (hi : initial.OK f) (hr : ∀ x ∈ cut6RequiredRed, f x = true) :
    f 206 = true ∨ f 207 = true ∨ f 208 = true := by
  by_cases a : f 206 = true
  · exact Or.inl a
  by_cases b : f 207 = true
  · exact Or.inr (Or.inl b)
  by_cases c : f 208 = true
  · exact Or.inr (Or.inr c)
  have h₀ := assume_ok hn hi cut6RequiredRed hr
  have h₁ := addBlueModel h₀ (Bool.eq_false_iff.mpr a)
  have h₂ := addBlueModel h₁ (Bool.eq_false_iff.mpr b)
  have h₃ := addBlueModel h₂ (Bool.eq_false_iff.mpr c)
  have hsame : same (blue (blue (blue (assumeRed cut6RequiredRed) 206) 207) 208) s6 = true := by
    decide +kernel
  exact False.elim (p6 hn hp ((same_eq hsame) ▸ h₃))

end GreenHitting

#print axioms GreenHitting.cut6_signedClause
