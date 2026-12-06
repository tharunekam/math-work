import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! The vertex of an affine complex cone. When k+1 polynomial functions
vanishing at the vertex cut out only that point, Krull's height theorem
bounds the height of its ideal in the coordinate ring by k+1. -/
namespace W863ConeVertex

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

variable {n k : ℕ}

noncomputable def vertex (I : Ideal (Poly n)) : Ideal (Poly n ⧸ I) :=
  (MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)

theorem vertex_eq_span (I : Ideal (Poly n)) : vertex I =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [vertex, MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

noncomputable def originMap (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (Poly n ⧸ I) →+* ℂ :=
  Ideal.Quotient.lift I (MvPolynomial.eval 0) origin

theorem vertex_eq_ker (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    vertex I = RingHom.ker (originMap I origin) := by
  rw [vertex, idealOfVars_eq_ker, originMap]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : Poly n) :
    Ideal.Quotient.mk I f ∈ vertex I ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, originMap, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal (Poly n))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (vertex I).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal (Poly n)) (Q : Fin (k+1) → Poly n)
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (vertex I).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal (Poly n) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : Poly n)^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset (Poly n ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal (Poly n ⧸ I) := Ideal.span (s : Set (Poly n ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ vertex I := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal (Poly n ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : vertex I ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : Poly n)^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : vertex I ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (vertex I).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)

end W863ConeVertex
