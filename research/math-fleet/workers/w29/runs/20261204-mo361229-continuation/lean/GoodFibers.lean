import SpecialFiberTransfer
import Mathlib.RingTheory.Jacobson.Ring

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- When multiplication by p is regular and the p-fiber is reduced, every nilpotent
is p times another nilpotent. -/
theorem nilradical_le_integer_smul (A : Type) [CommRing A] (p : ℕ)
    (reg : Function.Injective (fun x : A ↦ (p : A) * x))
    [IsReduced (A ⧸ Ideal.span {(p : A)})] :
    nilradical A ≤ Ideal.span {(p : A)} • nilradical A := by
  intro x hx
  have hn := mem_nilradical.mp hx
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hn.map q).eq_zero)
  have powreg (n : ℕ) : Function.Injective (fun a : A ↦ (p : A) ^ n * a) := by
    induction n with
    | zero => intro a b h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro a b h
      exact ih (reg (by simpa only [pow_succ', mul_assoc] using h))
  obtain ⟨n, he⟩ := hn
  have hy0 : y ^ n = 0 := powreg n (by simpa only [hy, mul_pow, mul_zero] using he)
  rw [hy]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (mem_nilradical.mpr ⟨n, hy0⟩)

/-- Over a finite-type integer algebra without additive integer torsion, a reduced
fiber at every prime outside one fixed integer suffices for reducedness of the ring.
The annihilator of the nilradical and Nakayama's determinant trick avoid any assertion
about formal fibers or the formal completion at an exceptional prime. -/
theorem reduced_of_good_special_fibers (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (reg : ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : A ↦ (n : A) * x))
    (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (A ⧸ Ideal.span {(p : A)})) :
    IsReduced A := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  let N := nilradical A
  have jac : (d : A) ∈ N.annihilator.jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hann, hmax⟩
    by_contra hbad
    let m : MaximalSpectrum A := ⟨J, hmax⟩
    letI := Ideal.Quotient.field m.1
    letI : Finite (A ⧸ m.1) := ProfiniteDomain.Arithmetic.finite_closed_residue A m
    let p := ringChar (A ⧸ m.1)
    have hp : p.Prime := CharP.prime_ringChar (A ⧸ m.1)
    have hpJ : (p : A) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_natCast] using (CharP.cast_eq_zero (A ⧸ m.1) p)
    have hpd : ¬ p ∣ d := by
      rintro ⟨b, hb⟩
      apply hbad
      rw [hb, Nat.cast_mul]
      exact J.mul_mem_right _ hpJ
    letI : IsReduced (A ⧸ Ideal.span {(p : A)}) := good p hp hpd
    let I : Ideal A := Ideal.span {(p : A)}
    have hN : N ≤ I • N := nilradical_le_integer_smul A p (reg p hp.ne_zero)
    obtain ⟨r, hr, hmul⟩ :=
      Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N (IsNoetherian.noetherian _) hN
    have hij : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ)
    have hrJ : r ∈ J := hij hr
    have ha : 1 - r ∈ N.annihilator := by
      apply Submodule.mem_annihilator.mpr
      intro x hx
      rw [sub_smul, one_smul, hmul x hx, sub_self]
    have h1 : (1 : A) ∈ J := by simpa only [sub_add_cancel] using J.add_mem (hann ha) hrJ
    exact hmax.ne_top ((Ideal.eq_top_iff_one J).mpr h1)
  rw [← Ideal.radical_eq_jacobson] at jac
  obtain ⟨k, hk⟩ := jac
  constructor
  intro x hx
  have h := Submodule.mem_annihilator.mp hk x (mem_nilradical.mpr hx)
  have hx0 : ((d ^ k : ℕ) : A) * x = 0 := by simpa only [Nat.cast_pow, smul_eq_mul] using h
  exact reg (d ^ k) (pow_ne_zero _ hd) (by simpa only [mul_zero] using hx0)

/-- Characteristic-zero reducedness descent is reduced to a good-fiber statement
on the source alone. Every subsequent descent step is expressed for the registered
profinite completion. -/
theorem reduced_of_source_good_fibers {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (R ⧸ Ideal.span {(p : R)})) :
    IsReduced S := by
  refine reduced_of_good_special_fibers S ?_ d hd ?_
  · intro n hn
    simpa only [Int.cast_natCast] using
      (charZero_int_mul_injective e (n : ℤ) (Int.natCast_ne_zero.mpr hn))
  · intro p hp hpd
    letI : Fact p.Prime := ⟨hp⟩
    letI : IsReduced (R ⧸ Ideal.span {(p : R)}) := good p hp hpd
    exact reduced_special_fiber_of_equiv e p

end ProfiniteDomain.Reducedness
