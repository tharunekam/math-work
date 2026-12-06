import Mathlib

namespace Erdos132.AlgebraicProfileReconstruction

open Polynomial

noncomputable def ev (z : ℝ) (p : Polynomial ℚ) : ℝ :=
  aeval z p

/-- A nonzero rational polynomial witness is precisely what is needed here;
the specialized root need not be a simple root. Simplicity belongs to the
preceding existence argument, not this algebraicity argument. -/
theorem algebraic_root (z : ℝ) (p : Polynomial ℚ) (hp : p ≠ 0)
    (hz : ev z p = 0) : IsAlgebraic ℚ z :=
  ⟨p, hp, hz⟩

theorem algebraic_eval (z : ℝ) (hz : IsAlgebraic ℚ z)
    (p : Polynomial ℚ) : IsAlgebraic ℚ (ev z p) := by
  let L := algebraicClosure ℚ ℝ
  have hzL : z ∈ L := mem_algebraicClosure_iff.mpr hz
  apply mem_algebraicClosure_iff.mp
  change ev z p ∈ L
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [ev, map_add] using L.add_mem hp hq
  | monomial n a =>
    have ha : (algebraMap ℚ ℝ) a ∈ L := L.algebraMap_mem a
    have hzpow : ∀ k : ℕ, z ^ k ∈ L := by
      intro k
      induction k with
      | zero => simpa only [pow_zero] using L.one_mem
      | succ k ih => rw [pow_succ]; exact L.mul_mem ih hzL
    simpa only [ev, Polynomial.aeval_monomial] using
      L.mul_mem ha (hzpow n)

theorem algebraic_fraction (z : ℝ) (hz : IsAlgebraic ℚ z)
    (p h : Polynomial ℚ) (_hn : ev z h ≠ 0) :
    IsAlgebraic ℚ (ev z p / ev z h) := by
  let L := algebraicClosure ℚ ℝ
  have hp : ev z p ∈ L := mem_algebraicClosure_iff.mpr (algebraic_eval z hz p)
  have hh : ev z h ∈ L := mem_algebraicClosure_iff.mpr (algebraic_eval z hz h)
  exact mem_algebraicClosure_iff.mp (L.div_mem hp hh)

/-- Equalities known at a root of its minimal polynomial yield an actual
polynomial divisibility witness. This is at a fixed specialization, not yet
the primitive-element presentation over a rational function field. -/
theorem minpoly_divides_difference (z : ℝ) (p q : Polynomial ℚ)
    (he : ev z p = ev z q) : minpoly ℚ z ∣ p - q := by
  apply minpoly.dvd ℚ z
  change aeval z (p - q) = 0
  change aeval z p = aeval z q at he
  simpa only [map_sub, sub_eq_zero] using he

/-- A cleared polynomial divisibility identity survives *any* coefficient
specialization and any selected real root, provided the clearing factor
does not vanish. No assumption that the specialized map is injective. -/
theorem mapped_guarded_difference {R : Type*} [CommRing R]
    (ψ : R →+* ℚ) (z : ℝ) (f h u v : Polynomial R)
    (hd : f ∣ h * (u - v)) (hr : ev z (f.map ψ) = 0)
    (hn : ev z (h.map ψ) ≠ 0) :
    ev z (u.map ψ) = ev z (v.map ψ) := by
  obtain ⟨q, hq⟩ := hd
  let e : Polynomial R →+* ℝ :=
    (aeval z : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom.comp (Polynomial.mapRingHom ψ)
  have hr' : e f = 0 := hr
  have hn' : e h ≠ 0 := hn
  have he := congrArg e hq
  simp only [map_mul, map_sub, hr', zero_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn')

/-- Coordinates are reconstructed with one common denominator. -/
noncomputable def placement {V : Type*} (z : ℝ) (H : Polynomial ℚ)
    (N : V → Fin 2 → Polynomial ℚ) (i : V) (k : Fin 2) : ℝ :=
  ev z (N i k) / ev z H

noncomputable def numeratorSq {V : Type*} (N : V → Fin 2 → Polynomial ℚ)
    (i j : V) : Polynomial ℚ :=
  (N i 0 - N j 0)^2 + (N i 1 - N j 1)^2

noncomputable def sq {V : Type*} (P : V → Fin 2 → ℝ) (i j : V) : ℝ :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

theorem sq_scaled {V : Type*} (z : ℝ) (H : Polynomial ℚ)
    (N : V → Fin 2 → Polynomial ℚ) (hn : ev z H ≠ 0) (i j : V) :
    sq (placement z H N) i j * (ev z H)^2 = ev z (numeratorSq N i j) := by
  simp only [sq, placement, numeratorSq, ev, map_add, map_sub, map_pow] at *
  field_simp

/-- Common positive scaling does not change the exact strict/equal profile,
including zero lengths, because the profile includes the diagonal labels. -/
theorem reconstruct {V : Type*} (P : V → Fin 2 → ℝ)
    (z : ℝ) (f H : Polynomial ℚ) (N : V → Fin 2 → Polynomial ℚ)
    (hf : f ≠ 0) (hz : ev z f = 0) (hn : ev z H ≠ 0)
    (hprofile : ∀ i j k l,
      (ev z (numeratorSq N i j) < ev z (numeratorSq N k l) ↔ sq P i j < sq P k l) ∧
      (ev z (numeratorSq N i j) = ev z (numeratorSq N k l) ↔ sq P i j = sq P k l)) :
    (∀ i k, IsAlgebraic ℚ (placement z H N i k)) ∧
    (∀ i j k l,
      (sq (placement z H N) i j < sq (placement z H N) k l ↔ sq P i j < sq P k l) ∧
      (sq (placement z H N) i j = sq (placement z H N) k l ↔ sq P i j = sq P k l)) ∧
    (∀ i j, sq (placement z H N) i j = 0 ↔ sq P i j = 0) := by
  have hpositive : 0 < (ev z H)^2 := sq_pos_of_ne_zero hn
  have halg := algebraic_root z f hf hz
  have horder (i j k l : V) :
      (sq (placement z H N) i j < sq (placement z H N) k l ↔ sq P i j < sq P k l) ∧
      (sq (placement z H N) i j = sq (placement z H N) k l ↔ sq P i j = sq P k l) := by
    have h := hprofile i j k l
    rw [← sq_scaled z H N hn i j, ← sq_scaled z H N hn k l] at h
    constructor
    · constructor
      · intro hlt
        exact h.1.mp (mul_lt_mul_of_pos_right hlt hpositive)
      · intro hlt
        by_contra! hnlt
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hnlt hpositive.le)) (h.1.mpr hlt)
    · constructor
      · intro he
        exact h.2.mp (congrArg (fun x : ℝ => x * (ev z H)^2) he)
      · intro he
        exact mul_right_cancel₀ (ne_of_gt hpositive) (h.2.mpr he)
  refine ⟨fun i k => algebraic_fraction z halg (N i k) H hn, horder, ?_⟩
  intro i j
  simpa only [sq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using (horder i j i i).2

/-- Injectivity of a placement is recovered from its zero-distance profile. -/
theorem injective_of_zero_profile {V : Type*} (P Q : V → Fin 2 → ℝ)
    (hp : Function.Injective P)
    (h : ∀ i j, sq Q i j = 0 ↔ sq P i j = 0) : Function.Injective Q := by
  intro i j he
  have hq : sq Q i j = 0 := by simp [sq, he]
  have hp0 := (h i j).mp hq
  unfold sq at hp0
  have h0 : P i 0 = P j 0 := by nlinarith [sq_nonneg (P i 0 - P j 0), sq_nonneg (P i 1 - P j 1)]
  have h1 : P i 1 = P j 1 := by nlinarith [sq_nonneg (P i 0 - P j 0), sq_nonneg (P i 1 - P j 1)]
  apply hp
  funext k
  fin_cases k
  · exact h0
  · exact h1

/-- Exact multiplicity of every realized squared-distance label on ordered
distinct pairs. This is independent of orientation or sign of H. -/
theorem frequency_preserved {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : V → Fin 2 → ℝ)
    (h : ∀ i j k l, sq Q i j = sq Q k l ↔ sq P i j = sq P k l)
    (i j : V) :
    ((Finset.univ : Finset (V × V)).filter
      (fun e => e.1 ≠ e.2 ∧ sq Q e.1 e.2 = sq Q i j)).card =
    ((Finset.univ : Finset (V × V)).filter
      (fun e => e.1 ≠ e.2 ∧ sq P e.1 e.2 = sq P i j)).card := by
  classical
  congr 1
  ext e
  simp only [Finset.mem_filter, h e.1 e.2 i j]

end Erdos132.AlgebraicProfileReconstruction

#print axioms Erdos132.AlgebraicProfileReconstruction.algebraic_root
#print axioms Erdos132.AlgebraicProfileReconstruction.algebraic_eval
#print axioms Erdos132.AlgebraicProfileReconstruction.algebraic_fraction
#print axioms Erdos132.AlgebraicProfileReconstruction.minpoly_divides_difference
#print axioms Erdos132.AlgebraicProfileReconstruction.mapped_guarded_difference
#print axioms Erdos132.AlgebraicProfileReconstruction.sq_scaled
#print axioms Erdos132.AlgebraicProfileReconstruction.reconstruct
#print axioms Erdos132.AlgebraicProfileReconstruction.injective_of_zero_profile
#print axioms Erdos132.AlgebraicProfileReconstruction.frequency_preserved
