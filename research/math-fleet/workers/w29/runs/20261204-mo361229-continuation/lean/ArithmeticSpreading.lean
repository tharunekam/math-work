import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

namespace ProfiniteDomain.Reducedness

/-- The ideal of elements killed by some nonzero rational integer. -/
def integerTorsion (A : Type*) [CommRing A] : Ideal A where
  carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n : A) * x = 0}
  zero_mem' := ⟨1, one_ne_zero, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    calc
      ((m * n : ℕ) : A) * (a + b) = (n : A) * ((m : A) * a) + (m : A) * ((n : A) * b) := by
        rw [Nat.cast_mul]
        ring
      _ = 0 := by rw [ha, hb, mul_zero, mul_zero, zero_add]
  smul_mem' := by
    rintro a b ⟨n, hn, hb⟩
    refine ⟨n, hn, ?_⟩
    change (n : A) * (a * b) = 0
    rw [mul_left_comm, hb, mul_zero]

/-- A Noetherian ring has bounded additive integer torsion, even when its
underlying abelian group is infinitely generated. -/
theorem integer_torsion_bounded (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ integerTorsion A, (N : A) * x = 0 := by
  classical
  let T := integerTorsion A
  have finite_bound (s : Finset A) (h : ∀ x ∈ s, x ∈ T) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ s, (N : A) * x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert a s hs ih =>
      obtain ⟨m, hm, ham⟩ := h a (Finset.mem_insert_self _ _)
      obtain ⟨n, hn, hall⟩ := ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Nat.cast_mul, mul_comm (m : A) n, mul_assoc, ham, mul_zero]
      · rw [Nat.cast_mul, mul_assoc, hall x hx, mul_zero]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  have hmem : ∀ x ∈ s, x ∈ T := fun x hx ↦ hs ▸ Submodule.subset_span hx
  obtain ⟨N, hN, hn⟩ := finite_bound s hmem
  refine ⟨N, hN, ?_⟩
  intro x hx
  change x ∈ T at hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact hn a ha
  | zero => exact mul_zero _
  | add a b ha hb ha' hb' => rw [mul_add, ha', hb', zero_add]
  | smul a b hb hb' =>
    change (N : A) * (a * b) = 0
    rw [mul_left_comm, hb', mul_zero]

/-- At all but finitely many rational primes, integer multiplication acts regularly
on an arbitrary Noetherian ring. -/
theorem integer_regular_away (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ↦ (p : A) * x) := by
  obtain ⟨N, hN, hann⟩ := integer_torsion_bounded A
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let x := a - b
  change (p : A) * a = (p : A) * b at hab
  have hp0 : (p : A) * x = 0 := by
    change (p : A) * (a - b) = 0
    rw [mul_sub, hab, sub_self]
  have hN0 := hann x ⟨p, hp.ne_zero, hp0⟩
  have hg : p.gcd N = 1 := (hp.coprime_iff_not_dvd.mpr hpd).gcd_eq_one
  have hz := Nat.gcd_eq_gcd_ab p N
  rw [hg, Nat.cast_one] at hz
  have he : (1 : A) = (p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun i : ℤ ↦ (i : A)) hz
  apply sub_eq_zero.mp
  change x = 0
  calc
    x = (1 : A) * x := (one_mul _).symm
    _ = ((p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ)) * x := by rw [← he]
    _ = (p.gcdA N : ℤ) * ((p : A) * x) + (p.gcdB N : ℤ) * ((N : A) * x) := by ring
    _ = 0 := by rw [hp0, hN0, mul_zero, mul_zero, zero_add]

/-- The reduction of a regular element stays regular outside a finite set of
rational primes. Apply the preceding torsion bound to the quotient by that element. -/
theorem regular_element_spreads (A : Type*) [CommRing A] [IsNoetherianRing A]
    (h : A) (reg : Function.Injective (fun x : A ↦ h * x)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x) := by
  let J := Ideal.span {h}
  let q := Ideal.Quotient.mk J
  obtain ⟨N, hN, hgood⟩ := integer_regular_away (A ⧸ J)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let I := Ideal.span {(p : A)}
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk I h * Ideal.Quotient.mk I x =
    Ideal.Quotient.mk I h * Ideal.Quotient.mk I y at hab
  have hm : h * (x - y) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, mul_sub, hab, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
  have ht0 : q t = 0 := by
    apply hgood p hp hpd
    have hq : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have he := congrArg q ht
    simpa only [map_mul, map_natCast, hq, zero_mul, mul_zero] using he.symm
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht0)
  have hxy : x - y = (p : A) * v := by
    apply reg
    change h * (x - y) = h * ((p : A) * v)
    rw [ht, hv, mul_left_comm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v, hxy⟩)

end ProfiniteDomain.Reducedness
