module
public import Mathlib
public section

/-! Adaptive finite-domain certificates for geometric rank searches.
The branching induction follows CoverageCubes. Geometry supplies sound
rejection and domain-restriction checks. -/
namespace Erdos132.DomainTrace

abbrev Domains (n k : Nat) := Fin n → Finset (Fin k)

@[expose] def Fits {n k : Nat} (domains : Domains n k)
    (actual : Fin n → Fin k) : Prop :=
  ∀ i, actual i ∈ domains i

@[expose] def pin {n k : Nat} (domains : Domains n k)
    (i : Fin n) (colour : Fin k) : Domains n k :=
  fun j => if j = i then {colour} else domains j

theorem fits_pin {n k : Nat} {domains : Domains n k}
    {actual : Fin n → Fin k} (agrees : Fits domains actual) (i : Fin n) :
    Fits (pin domains i (actual i)) actual := by
  intro j
  by_cases same : j = i
  · subst j
    simp [pin]
  · simpa [pin, same] using agrees j

inductive Certificate (n k : Nat) where
  | reject (rule : Nat)
  | restrict (rule : Nat) (next : Domains n k) (tail : Certificate n k)
  | branch (edge : Fin n) (children : Fin k → Certificate n k)

@[expose] def verify {n k : Nat}
    (rejectCheck : Domains n k → Nat → Bool)
    (restrictCheck : Domains n k → Domains n k → Nat → Bool) :
    Certificate n k → Domains n k → Bool
  | .reject rule, domains => rejectCheck domains rule
  | .restrict rule next tail, domains =>
      restrictCheck domains next rule && verify rejectCheck restrictCheck tail next
  | .branch edge children, domains =>
      decide (∀ colour : Fin k, colour ∈ domains edge →
        verify rejectCheck restrictCheck (children colour) (pin domains edge colour) = true)

/-- Every passing certificate excludes every physical assignment in its
initial domains, provided both geometric checks have their stated semantics. -/
theorem sound {n k : Nat}
    (rejectCheck : Domains n k → Nat → Bool)
    (restrictCheck : Domains n k → Domains n k → Nat → Bool)
    (Physical : (Fin n → Fin k) → Prop)
    (rejectSound : ∀ domains rule actual, rejectCheck domains rule = true →
      Physical actual → Fits domains actual → False)
    (restrictSound : ∀ domains next rule actual, restrictCheck domains next rule = true →
      Physical actual → Fits domains actual → Fits next actual)
    (certificate : Certificate n k) (actual : Fin n → Fin k)
    (valid : Physical actual) (domains : Domains n k)
    (pass : verify rejectCheck restrictCheck certificate domains = true)
    (agrees : Fits domains actual) : False := by
  induction certificate generalizing domains with
  | reject rule =>
    exact rejectSound domains rule actual pass valid agrees
  | restrict rule next tail inductionHypothesis =>
    have checks := Bool.and_eq_true_iff.mp pass
    exact inductionHypothesis next checks.2
      (restrictSound domains next rule actual checks.1 valid agrees)
  | branch edge children inductionHypothesis =>
    have branches : ∀ colour : Fin k, colour ∈ domains edge →
        verify rejectCheck restrictCheck (children colour) (pin domains edge colour) = true :=
      of_decide_eq_true pass
    exact inductionHypothesis (actual edge) (pin domains edge (actual edge))
      (branches (actual edge) (agrees edge)) (fits_pin agrees edge)

theorem excludes {n k : Nat}
    (rejectCheck : Domains n k → Nat → Bool)
    (restrictCheck : Domains n k → Domains n k → Nat → Bool)
    (Physical : (Fin n → Fin k) → Prop)
    (rejectSound : ∀ domains rule actual, rejectCheck domains rule = true →
      Physical actual → Fits domains actual → False)
    (restrictSound : ∀ domains next rule actual, restrictCheck domains next rule = true →
      Physical actual → Fits domains actual → Fits next actual)
    (certificate : Certificate n k) (domains : Domains n k)
    (pass : verify rejectCheck restrictCheck certificate domains = true) :
    ¬ ∃ actual, Physical actual ∧ Fits domains actual := by
  rintro ⟨actual, valid, agrees⟩
  exact sound rejectCheck restrictCheck Physical rejectSound restrictSound
    certificate actual valid domains pass agrees

/-- Join independently checked colour branches at an adaptively selected edge. -/
theorem join_branch {n k : Nat}
    (rejectCheck : Domains n k → Nat → Bool)
    (restrictCheck : Domains n k → Domains n k → Nat → Bool)
    (domains : Domains n k) (edge : Fin n)
    (children : Fin k → Certificate n k)
    (checked : ∀ colour : Fin k, colour ∈ domains edge →
      verify rejectCheck restrictCheck (children colour) (pin domains edge colour) = true) :
    verify rejectCheck restrictCheck (.branch edge children) domains = true := by
  change decide (∀ colour : Fin k, colour ∈ domains edge →
    verify rejectCheck restrictCheck (children colour) (pin domains edge colour) = true) = true
  simpa only [decide_eq_true_eq] using checked

/-- Join one checked domain restriction to an independently checked subtree. -/
theorem join_restriction {n k : Nat}
    (rejectCheck : Domains n k → Nat → Bool)
    (restrictCheck : Domains n k → Domains n k → Nat → Bool)
    (domains next : Domains n k) (rule : Nat) (tail : Certificate n k)
    (restriction_checked : restrictCheck domains next rule = true)
    (tail_checked : verify rejectCheck restrictCheck tail next = true) :
    verify rejectCheck restrictCheck (.restrict rule next tail) domains = true :=
  Bool.and_eq_true_iff.mpr ⟨restriction_checked, tail_checked⟩

end Erdos132.DomainTrace

#print axioms Erdos132.DomainTrace.fits_pin
#print axioms Erdos132.DomainTrace.sound
#print axioms Erdos132.DomainTrace.excludes
#print axioms Erdos132.DomainTrace.join_branch
#print axioms Erdos132.DomainTrace.join_restriction
