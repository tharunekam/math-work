/-! An iterative square-class parity sieve for triples of distinct coefficients.
Each feature can represent odd valuation at one prime, for one prescribed input. -/
namespace SixInputs.ParitySieve

def round {ι κ : Type} (features : ι → κ → Bool) (D : ι → Prop) (a : ι) : Prop :=
  D a ∧ ∀ f, features a f = true → ∃ b, D b ∧ b ≠ a ∧ features b f = true

def sieve {ι κ : Type} (features : ι → κ → Bool) (D : ι → Prop) :
    Nat → ι → Prop
  | 0 => D
  | n+1 => round features (sieve features D n)

/-- A parity-compatible triple of distinct coefficients survives every number of rounds. -/
theorem preserve {ι κ : Type} (features : ι → κ → Bool) (D : ι → Prop)
    {a b c : ι} (ha : D a) (hb : D b) (hc : D c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (parity : ∀ f, (features a f ^^ features b f) = features c f) (n : Nat) :
    sieve features D n a ∧ sieve features D n b ∧ sieve features D n c := by
  induction n with
  | zero => exact ⟨ha,hb,hc⟩
  | succ n ih =>
    obtain ⟨A,B,C⟩ := ih
    refine ⟨⟨A,?_⟩,⟨B,?_⟩,⟨C,?_⟩⟩
    · intro f h
      cases e : features b f with
      | true => exact ⟨b,B,Ne.symm hab,e⟩
      | false =>
        have h' := parity f
        simp [h,e] at h'
        exact ⟨c,C,Ne.symm hac, by grind⟩
    · intro f h
      cases e : features a f with
      | true => exact ⟨a,A,hab,e⟩
      | false =>
        have h' := parity f
        simp [h,e] at h'
        exact ⟨c,C,Ne.symm hbc, by grind⟩
    · intro f h
      cases e : features a f with
      | true => exact ⟨a,A,hac,e⟩
      | false =>
        have h' := parity f
        simp [h,e] at h'
        exact ⟨b,B,hbc, by grind⟩

#print axioms preserve
end SixInputs.ParitySieve
