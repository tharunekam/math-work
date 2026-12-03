import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace MobiusAlignment

open Polynomial Finset
open scoped Polynomial BigOperators

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def nodePoly (x : Fin n → R) : R[X] := Lagrange.nodal univ x

def omitPoly (x : Fin n → R) (i : Fin n) : R[X] := Lagrange.nodal (univ.erase i) x

def centeredNumer (x y : Fin n → R) : R[X] :=
  ∑ i, C ((n : R) * y i - ∑ j, y j) * omitPoly x i

def gram (x : Fin n → R) : R[X] :=
  C (n : R) * (∑ i, (omitPoly x i)^2) - (∑ i, omitPoly x i)^2

def criticalPoly (x y : Fin n → R) : R[X] :=
  C (2 : R) * (centeredNumer x y).derivative * gram x -
    centeredNumer x y * (gram x).derivative

theorem nodePoly_factor (x : Fin n → R) (i : Fin n) :
    nodePoly x = (X - C (x i)) * omitPoly x i :=
  Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)

theorem nodePoly_derivative (x : Fin n → R) :
    (nodePoly x).derivative = ∑ i, omitPoly x i :=
  Lagrange.derivative_nodal

theorem omitPoly_eval_self (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) :=
  Lagrange.eval_nodal

theorem omitPoly_eval_other (x : Fin n → R) {i j : Fin n} (h : j ≠ i) :
    (omitPoly x i).eval (x j) = 0 :=
  Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨h, mem_univ j⟩)

theorem node_mul_omit_derivative (x : Fin n → R) (i : Fin n) :
    nodePoly x * (omitPoly x i).derivative =
      (nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2 := by
  rw [nodePoly_factor x i, derivative_mul, derivative_X_sub_C]
  ring

theorem node_mul_second_derivative (x : Fin n → R) :
    nodePoly x * (nodePoly x).derivative.derivative =
      (nodePoly x).derivative^2 - ∑ i, (omitPoly x i)^2 := by
  calc
    _ = ∑ i, nodePoly x * (omitPoly x i).derivative := by
      rw [nodePoly_derivative, map_sum, mul_sum]
    _ = ∑ i, ((nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2) := by
      exact sum_congr rfl fun i _ => node_mul_omit_derivative x i
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← nodePoly_derivative, pow_two]

theorem gram_identity (x : Fin n → R) :
    gram x = (C (n : R) - 1) * (nodePoly x).derivative^2 -
      C (n : R) * nodePoly x * (nodePoly x).derivative.derivative := by
  rw [gram, ← nodePoly_derivative, mul_assoc, node_mul_second_derivative]
  ring

variable {K : Type*} [Field K] [CharZero K]

theorem exists_centeredNumer_eq (hn : 2 ≤ n) (x : Fin n → K) (hx : Function.Injective x)
    (f : K[X]) (hf : f.natDegree ≤ n - 2) : ∃ y : Fin n → K, centeredNumer x y = f := by
  classical
  let w : Fin n → K := fun i => f.eval (x i) / (omitPoly x i).eval (x i)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : f.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show f.natDegree < n by omega))
  have hcoeff := Lagrange.coeff_eq_sum hx.injOn hd
  have hzero : ∑ i, w i = 0 := by
    simpa [w, omitPoly_eval_self, coeff_eq_zero_of_natDegree_lt (show f.natDegree < n - 1 by omega)] using hcoeff.symm
  refine ⟨fun i => w i / n, ?_⟩
  have hsum : ∑ j, w j / (n : K) = 0 := by simp only [div_eq_mul_inv, ← Finset.sum_mul, hzero, zero_mul]
  calc
    centeredNumer x (fun i => w i / n) = ∑ i, C (w i) * omitPoly x i := by
      simp [centeredNumer, hsum, mul_div_cancel₀ _ hnK]
    _ = Lagrange.interpolate univ x (fun i => f.eval (x i)) := by
      rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
      refine sum_congr rfl fun i _ => ?_
      rw [← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
      simp only [w, omitPoly, div_eq_mul_inv, map_mul]
      ring
    _ = f := (Lagrange.eq_interpolate hx.injOn hd).symm

theorem omit_monic_degree [Nontrivial R] (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).IsMonicOfDegree (n-1) :=
  ⟨by simp [omitPoly, card_erase_of_mem], Lagrange.nodal_monic⟩

theorem shifted_omit_degree [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) (i : Fin n) :
    (omitPoly x i - X ^ (n-1)).natDegree ≤ n-2 := by
  have h := (omit_monic_degree x i).natDegree_sub_X_pow (by omega : n-1 ≠ 0)
  omega

theorem centeredNumer_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x y : Fin n → R) :
    (centeredNumer x y).natDegree ≤ n-2 := by
  let w := fun i => (n : R) * y i - ∑ j, y j
  have hw : ∑ i, w i = 0 := by simp [w, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  have hx : centeredNumer x y = ∑ i, C (w i) * (omitPoly x i - X ^ (n-1)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum, hw, map_zero, zero_mul, sub_zero]
    rfl
  rw [hx]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le ..).trans (shifted_omit_degree hn x i)

theorem variance_translation {S : Type*} [CommRing S] (a : Fin n → S) (b : S) :
    (n : S) * (∑ i, (a i - b)^2) - (∑ i, (a i - b))^2 =
      (n : S) * (∑ i, (a i)^2) - (∑ i, a i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem gram_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) :
    (gram x).natDegree ≤ 2 * (n-2) := by
  let u := fun i => omitPoly x i - X ^ (n-1)
  have du : ∀ i, (u i).natDegree ≤ n-2 := shifted_omit_degree hn x
  have hx : gram x = (n : R[X]) * (∑ i, (u i)^2) - (∑ i, u i)^2 := by
    simpa only [gram, map_natCast, u] using (variance_translation (omitPoly x) (X^(n-1))).symm
  have ds : (∑ i, u i).natDegree ≤ n-2 := natDegree_sum_le_of_forall_le _ _ fun i _ => du i
  have ds2 : (∑ i, (u i)^2).natDegree ≤ 2*(n-2) :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_pow_le).trans (by nlinarith [du i])
  rw [hx]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · have h := natDegree_C_mul_le (n : R) (∑ i, (u i)^2)
    rw [map_natCast] at h
    exact h.trans ds2
  · exact (natDegree_pow_le).trans (by nlinarith)

theorem weighted_derivative_natDegree_le (L Q : R[X]) (d : ℕ) (hd : 1 ≤ d)
    (hL : L.natDegree ≤ d) (hQ : Q.natDegree ≤ 2*d) :
    (C 2 * L.derivative * Q - L * Q.derivative).natDegree ≤ 3*d-2 := by
  have da : L.derivative.natDegree ≤ d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hL _)
  have db : Q.derivative.natDegree ≤ 2*d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hQ _)
  have A := (natDegree_C_mul_le (2:R) L.derivative).trans da
  have B₁ := natDegree_mul_le.trans (Nat.add_le_add A hQ)
  have B₂ := natDegree_mul_le.trans (Nat.add_le_add hL db)
  have B := (natDegree_sub_le (C (2:R) * L.derivative * Q) (L * Q.derivative)).trans
    (max_le (le_trans B₁ (by omega : d-1+2*d ≤ 3*d-1))
      (le_trans B₂ (by omega : d+(2*d-1) ≤ 3*d-1)))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases eq_or_lt_of_le (show 3*d-1 ≤ k by omega) with rfl | hl
  · rw [coeff_sub]
    rw [show 3*d-1 = (d-1)+(2*d) by omega, coeff_mul_add_eq_of_natDegree_le A hQ,
      show d-1+2*d = d+(2*d-1) by omega, coeff_mul_add_eq_of_natDegree_le hL db,
      coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [show d-1+1 = d by omega, show 2*d-1+1 = 2*d by omega, Nat.cast_sub hd,
      Nat.cast_sub (show 1 ≤ 2*d by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · exact coeff_eq_zero_of_natDegree_lt (B.trans_lt hl)

theorem criticalPoly_natDegree_le [Nontrivial R] (hn : 4 ≤ n) (x y : Fin n → R) :
    (criticalPoly x y).natDegree ≤ 3*n-8 := by
  have h := weighted_derivative_natDegree_le (centeredNumer x y) (gram x) (n-2)
    (by omega) (centeredNumer_natDegree_le (by omega) x y) (gram_natDegree_le (by omega) x)
  simpa only [criticalPoly, show 3*(n-2)-2 = 3*n-8 by omega] using h



theorem resultant_ne_zero_iff_coprime_of_bound {K : Type*} [Field K]
    (f g : K[X]) (N : ℕ) (hf : f ≠ 0) (hg : g.natDegree ≤ N) :
    f.resultant g f.natDegree N ≠ 0 ↔ IsCoprime f g := by
  have hpad := Polynomial.resultant_add_right_deg f g f.natDegree g.natDegree
    (N - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at hpad
  rw [hpad, Polynomial.coeff_natDegree, mul_ne_zero_iff]
  have hl : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  constructor
  · intro h
    by_contra hc
    exact h.2 (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf,hc⟩)
  · intro h
    exact ⟨pow_ne_zero _ hl, Polynomial.resultant_ne_zero f g h⟩

def goodParameterCertificate {A : Type*} [CommRing A] (F G : A[X]) (d : ℕ) : A :=
  F.coeff d * F.resultant F.derivative d F.derivative.natDegree *
    F.resultant G d G.natDegree

theorem map_goodParameterCertificate_ne_zero_iff {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (F G : A[X]) (d : ℕ)
    (hDeg : (F.map φ).natDegree ≤ d) (hd : 0 < d) :
    φ (goodParameterCertificate F G d) ≠ 0 ↔
      (F.map φ).natDegree = d ∧ (F.map φ).Separable ∧ IsCoprime (F.map φ) (G.map φ) := by
  rw [goodParameterCertificate, map_mul, map_mul, ← Polynomial.coeff_map,
    ← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map,
    ← Polynomial.derivative_map, mul_ne_zero_iff, mul_ne_zero_iff]
  have hn : (F.map φ).natDegree = d → F.map φ ≠ 0 := fun h hz => by simp [hz] at h; omega
  have hd_bound : (F.map φ).derivative.natDegree ≤ F.derivative.natDegree := by
    rw [Polynomial.derivative_map]
    exact Polynomial.natDegree_map_le
  constructor
  · rintro ⟨⟨hc,hs⟩,hg⟩
    have h := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDeg hc
    refine ⟨h, ?_, ?_⟩
    · exact (Polynomial.separable_def _).mpr
        ((resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mp (h.symm ▸ hs))
    · exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mp
        (h.symm ▸ hg)
  · rintro ⟨h,hs,hg⟩
    have hc : (F.map φ).coeff d ≠ 0 := by
      rw [← h, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hn h)
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mpr
        ((Polynomial.separable_def _).mp hs)
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mpr hg


theorem map_nodePoly {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) :
    (nodePoly x).map φ = nodePoly (φ ∘ x) := by
  simp [nodePoly, Lagrange.nodal, Polynomial.map_prod]

theorem map_omitPoly {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).map φ = omitPoly (φ ∘ x) i := by
  simp [omitPoly, Lagrange.nodal, Polynomial.map_prod]

theorem map_centeredNumer {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (centeredNumer x y).map φ = centeredNumer (φ ∘ x) (φ ∘ y) := by
  simp [centeredNumer, Polynomial.map_sum, map_omitPoly]

theorem map_gram {S : Type*} [CommRing S] (φ : R →+* S) (x : Fin n → R) :
    (gram x).map φ = gram (φ ∘ x) := by
  simp [gram, Polynomial.map_sum, map_omitPoly]

theorem map_criticalPoly {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (criticalPoly x y).map φ = criticalPoly (φ ∘ x) (φ ∘ y) := by
  simp [criticalPoly, ← Polynomial.derivative_map, map_centeredNumer, map_gram, map_ofNat]

def forbiddenPoly (x y : Fin n → R) : R[X] := nodePoly x * centeredNumer x y * gram x

theorem map_forbiddenPoly {S : Type*} [CommRing S] (φ : R →+* S) (x y : Fin n → R) :
    (forbiddenPoly x y).map φ = forbiddenPoly (φ ∘ x) (φ ∘ y) := by
  simp [forbiddenPoly, map_nodePoly, map_centeredNumer, map_gram]

def RegularCriticalData (x y : Fin n → ℂ) : Prop :=
  ((criticalPoly x y).natDegree = 3*n-8 ∧ (criticalPoly x y).Separable ∧
      IsCoprime (criticalPoly x y) (forbiddenPoly x y)) ∧
  ((gram x).natDegree = 2*(n-2) ∧ (gram x).Separable ∧ IsCoprime (gram x) (centeredNumer x y))

abbrev ParameterRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℝ

def genericX (n : ℕ) (i : Fin n) : ParameterRing n := MvPolynomial.X (.inl i)
def genericY (n : ℕ) (i : Fin n) : ParameterRing n := MvPolynomial.X (.inr i)

def criticalCertificate (n : ℕ) : ParameterRing n :=
  goodParameterCertificate (criticalPoly (genericX n) (genericY n))
    (forbiddenPoly (genericX n) (genericY n)) (3*n-8) *
  goodParameterCertificate (gram (genericX n)) (centeredNumer (genericX n) (genericY n)) (2*(n-2))

theorem specialize_criticalCertificate (hn : 4 ≤ n) (φ : ParameterRing n →+* ℂ) :
    φ (criticalCertificate n) ≠ 0 ↔ RegularCriticalData (φ ∘ genericX n) (φ ∘ genericY n) := by
  let x := genericX n
  let y := genericY n
  have hH : ((criticalPoly x y).map φ).natDegree ≤ 3*n-8 :=
    Polynomial.natDegree_map_le.trans (criticalPoly_natDegree_le hn x y)
  have hQ : ((gram x).map φ).natDegree ≤ 2*(n-2) :=
    Polynomial.natDegree_map_le.trans (gram_natDegree_le (by omega) x)
  rw [criticalCertificate, map_mul, mul_ne_zero_iff,
    map_goodParameterCertificate_ne_zero_iff φ _ _ _ hH (by omega),
    map_goodParameterCertificate_ne_zero_iff φ _ _ _ hQ (by omega)]
  simp only [x, y, RegularCriticalData, map_criticalPoly, map_forbiddenPoly, map_gram, map_centeredNumer]

theorem exists_real_certificate_of_witness (hn : 4 ≤ n)
    (hw : ∃ x y : Fin n → ℂ, RegularCriticalData x y) :
    ∃ p : ParameterRing n, p ≠ 0 ∧ ∀ x y : Fin n → ℝ,
      p.eval (Sum.elim x y) ≠ 0 → RegularCriticalData (fun i => x i) (fun i => y i) := by
  obtain ⟨xw,yw,hw⟩ := hw
  let ψ : ParameterRing n →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Sum.elim xw yw)
  have hx : ψ ∘ genericX n = xw := by funext i; simp [ψ, genericX]
  have hy : ψ ∘ genericY n = yw := by funext i; simp [ψ, genericY]
  have hp : ψ (criticalCertificate n) ≠ 0 :=
    (specialize_criticalCertificate hn ψ).mpr (by simpa [hx,hy] using hw)
  refine ⟨criticalCertificate n, fun hz => hp (by rw [hz,map_zero]), ?_⟩
  intro x y hg
  let φ : ParameterRing n →+* ℂ := (algebraMap ℝ ℂ).comp (MvPolynomial.eval (Sum.elim x y))
  have hφ : φ (criticalCertificate n) ≠ 0 := by simpa [φ] using hg
  have hx : (φ ∘ genericX n) = fun i => (x i : ℂ) := by funext i; simp [φ, genericX]
  have hy : (φ ∘ genericY n) = fun i => (y i : ℂ) := by funext i; simp [φ, genericY]
  simpa [hx,hy] using (specialize_criticalCertificate hn φ).mp hφ

theorem exists_nodes_of_separable_monic (P : ℂ[X]) (hm : P.Monic) (hs : P.Separable)
    (hd : P.natDegree = n) : ∃ x : Fin n → ℂ, Function.Injective x ∧ nodePoly x = P := by
  classical
  let s := P.roots.toFinset
  have hcard : Fintype.card s = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin n → ℂ := fun i => (e i).val
  refine ⟨x, Subtype.val_injective.comp e.injective, ?_⟩
  calc
    nodePoly x = ∏ i : s, (X - C (i : ℂ)) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = ∏ z ∈ s, (X - C z) := Finset.prod_coe_sort s (fun z : ℂ => (X : ℂ[X])-C z)
    _ = (P.roots.map (fun z => X - C z)).prod := by
      change (s.val.map (fun z => (X : ℂ[X]) - C z)).prod = _
      rw [show s.val = P.roots by exact (Multiset.toFinset_val _).trans (Polynomial.nodup_roots hs).dedup]
    _ = P := ((IsAlgClosed.splits P).eq_prod_roots_of_monic hm).symm

theorem exists_regularCriticalData_of_polynomials (hn : 4 ≤ n) (P L Q H : ℂ[X])
    (hPm : P.Monic) (hPd : P.natDegree = n) (hPs : P.Separable)
    (hLd : L.natDegree ≤ n-2)
    (hQdef : Q = (C (n : ℂ)-1) * P.derivative^2 - C (n : ℂ)*P*P.derivative.derivative)
    (hHdef : H = C 2 * L.derivative * Q - L * Q.derivative)
    (hQd : Q.natDegree = 2*(n-2)) (hQs : Q.Separable)
    (hHd : H.natDegree = 3*n-8) (hHs : H.Separable)
    (hHP : IsCoprime H P) (hHQ : IsCoprime H Q) (hHL : IsCoprime H L) :
    ∃ x y : Fin n → ℂ, RegularCriticalData x y := by
  obtain ⟨x,hx,hP⟩ := exists_nodes_of_separable_monic P hPm hPs hPd
  obtain ⟨y,hL⟩ := exists_centeredNumer_eq (by omega) x hx L hLd
  have hQ : gram x = Q := by rw [gram_identity, hP, hQdef]
  have hH : criticalPoly x y = H := by rw [criticalPoly, hL, hQ, hHdef]
  have hQL : IsCoprime Q L := by
    obtain ⟨a,b,hab⟩ := hHQ
    refine ⟨a * C 2 * L.derivative + b, -(a * Q.derivative), ?_⟩
    rw [hHdef] at hab
    calc
      _ = a * (C 2 * L.derivative * Q - L * Q.derivative) + b * Q := by ring
      _ = 1 := hab
  refine ⟨x,y,?_⟩
  rw [RegularCriticalData, forbiddenPoly, hH, hP, hL, hQ]
  exact ⟨⟨hHd, hHs, (hHP.mul_right hHL).mul_right hHQ⟩, hQd, hQs, hQL⟩

end

end MobiusAlignment
