import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas

namespace ProfiniteDomain.Reducedness

/-- A reduced special fiber lifts across a regular element of a Noetherian local ring
when that element generates a proper ideal. -/
theorem reduced_of_regular_local_quotient {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (r : A) (hr : Function.Injective (fun x : A ↦ r * x))
    (hproper : Ideal.span {r} ≠ ⊤) [IsReduced (A ⧸ Ideal.span {r})] : IsReduced A := by
  let I : Ideal A := Ideal.span {r}
  have reg_pow (n : ℕ) : Function.Injective (fun x : A ↦ r ^ n * x) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using (Function.injective_id : Function.Injective (id : A → A))
    | succ n ih =>
      intro x y h
      exact ih (hr (by simpa only [pow_succ', mul_assoc] using h))
  have divide (a : A) (ha : IsNilpotent a) : ∃ b, a = r * b ∧ IsNilpotent b := by
    have hq : Ideal.Quotient.mk I a = 0 := (ha.map (Ideal.Quotient.mk I)).eq_zero
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    refine ⟨b, hb, ?_⟩
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, reg_pow n ?_⟩
    simpa only [hb, mul_pow, mul_zero] using hn
  have membership (n : ℕ) : ∀ a : A, IsNilpotent a → a ∈ I ^ n := by
    induction n with
    | zero => intro a ha; simp
    | succ n ih =>
      intro a ha
      obtain ⟨b, hb, hbn⟩ := divide a ha
      rw [hb, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r) (ih b hbn)
  constructor
  intro a ha
  apply (I.iInf_pow_eq_bot_of_isLocalRing hproper).le
  exact Submodule.mem_iInf.mpr fun n ↦ membership n a ha

end ProfiniteDomain.Reducedness
