import RankRows

/-! Recover the complete red set from its finite rank witnesses. -/
namespace Green17RedRanks
open Green17Prefix204

def Matches (f : Nat → Bool) (n : Nat) (xs : List Nat) : Prop :=
  ∀ p : Nat, p<n → (f p=true ↔ p∈xs)

theorem matches_of_covers {n k : Nat} {rules : List (Nat × Nat)} {f : Nat → Bool}
    {xs : List Nat} (m : Model n k rules f) (cov : Covers f k xs)
    (reds : ∀ p∈xs, f p=true) : Matches f n xs := by
  intro p hp
  refine ⟨?_,reds p⟩
  intro red
  have rp : Rank f (count f 0 p) p := ⟨red,rfl⟩
  have bound := monotone f (show p+1≤n by omega)
  rw [after rp,m.total] at bound
  obtain ⟨q,mem,eq⟩ := cov (count f 0 p) (by omega)
  have same : p=q := unique rp eq
  rw [same]
  exact mem

#print axioms matches_of_covers
end Green17RedRanks
