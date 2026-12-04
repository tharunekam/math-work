module

public import Positive
import all Positive
public import PeriodicHoles

@[expose] public section

namespace A154258.Criterion

/-- No admissible Fibonacci shift leaves a unit residual in the class r modulo M. -/
def Unsupported (M r : ℕ) : Prop :=
  ¬ ∃ a s t : ℕ, a.Coprime M ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
    a + Nat.fib s + Nat.fib t^2 ≡ r [MOD M]

/-- All members of this infinite progression are counterexamples in the n ≥ 5 domain. -/
def CounterexampleProgression (b d : ℕ) : Prop :=
  5 ≤ b ∧ 0 < d ∧ ∀ j : ℕ, ¬ Rep (b + d*j)

/-- A progression consisting entirely of counterexamples admits no unit residual. -/
theorem unsupported_of_progression {b d : ℕ} (h : CounterexampleProgression b d) :
    Unsupported d b := by
  obtain ⟨_, hd, hh⟩ := h
  rintro ⟨a,s,t,ha,hs,ht,ho,hr⟩
  obtain ⟨n,hn,hm,hrep⟩ := unbounded_of_coprime_shift hd.ne' ha hs ht ho hr b
  obtain ⟨j, rfl⟩ := (Nat.modEq_iff_exists_eq_add hn.le).mp hm.symm
  exact hh j hrep

/-- An unsupported class contains a subprogression consisting entirely of counterexamples. -/
theorem progression_of_unsupported {M r : ℕ} (hM : 0 < M) (hu : Unsupported M r) :
    ∃ b d, CounterexampleProgression b d ∧ M ∣ d ∧ b ≡ r [MOD M] := by
  obtain ⟨b,d,hd,hMd,hb,havoid⟩ :=
    Period.subprogression_of_local_cover (r := r) hM (Finset.range (M+1)) (by
      intro n p s t hnr hp _ hs ht ho he
      have hbad : ¬ p.Coprime M := fun hc =>
        hu ⟨p,s,t,hc,hs,ht,ho,he.symm ▸ hnr⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_dvd hM (hp.dvd_iff_not_coprime.mpr hbad))))
  have hmod : d*5 ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hMd _)
  refine ⟨b+d*5,d,⟨by omega,hd,?_⟩,hMd,?_⟩
  · intro j hr
    apply havoid (5+j)
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact hr
  · simpa only [Nat.add_zero] using hb.add hmod

/-- Existence of a complete counterexample progression is equivalent to the existence of
some unsupported residue class. The progression extracted in the reverse direction may
have a larger modulus than the unsupported class. -/
theorem exists_progression_iff_exists_unsupported :
    (∃ b d, CounterexampleProgression b d) ↔ (∃ M r, 0 < M ∧ Unsupported M r) := by
  constructor
  · rintro ⟨b,d,h⟩
    exact ⟨d,b,h.2.1,unsupported_of_progression h⟩
  · rintro ⟨M,r,hM,hu⟩
    obtain ⟨b,d,h,_,_⟩ := progression_of_unsupported hM hu
    exact ⟨b,d,h⟩

end A154258.Criterion

#print axioms A154258.Criterion.exists_progression_iff_exists_unsupported
