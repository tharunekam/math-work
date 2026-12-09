prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Init.Omega

namespace Rule30SevenPhases

def period : Nat := 2199023255552

def allowed : List Nat :=
  [0, 4, 202926718980, 652835028996, 1219770712068,
   1906965479424, 1924145348608]

private def uniquePair (a b c d : Nat) : Bool :=
  decide ((a + b) % period = (c + d) % period →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c))

private theorem certified :
    allowed.all (fun a => allowed.all (fun b =>
      allowed.all (fun c => allowed.all (fun d => uniquePair a b c d)))) = true := by
  decide +kernel

/-- Unordered pairs of the seven phases have distinct sums modulo the true period. -/
theorem unique_sum {a b c d : Nat} (ha : a ∈ allowed) (hb : b ∈ allowed)
    (hc : c ∈ allowed) (hd : d ∈ allowed)
    (h : (a + b) % period = (c + d) % period) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have aa := List.all_eq_true.mp certified a ha
  have bb := List.all_eq_true.mp aa b hb
  have cc := List.all_eq_true.mp bb c hc
  have dd := List.all_eq_true.mp cc d hd
  exact (of_decide_eq_true dd) h

/-- Four corners in the phase screen force one spacing to vanish modulo the period. -/
theorem rectangle {a h k : Nat} (h₀ : a % period ∈ allowed)
    (h₁ : (a+h) % period ∈ allowed) (h₂ : (a+k) % period ∈ allowed)
    (h₃ : (a+h+k) % period ∈ allowed) : period ∣ h ∨ period ∣ k := by
  have eqn : (a % period + (a+h+k) % period) % period =
      ((a+h) % period + (a+k) % period) % period := by
    rw [← Nat.add_mod, ← Nat.add_mod]
    congr 1
    omega
  rcases unique_sum h₀ h₃ h₁ h₂ eqn with ⟨ha,_⟩ | ⟨ha,_⟩
  · left
    unfold period at *
    omega
  · right
    unfold period at *
    omega

end Rule30SevenPhases

#print axioms Rule30SevenPhases.unique_sum
#print axioms Rule30SevenPhases.rectangle
