module
public import NativeRunStep
public import Mathlib.FieldTheory.Minpoly.ConjRootClass
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace A401119.MinpolyWeights

open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

/-- This parametrization uses polynomials over the ground field. -/
def conjugates (x : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F y = minpoly F x)

theorem mem_conjugates (x y : L) :
    y ∈ conjugates F x ↔ minpoly F y = minpoly F x := by
  simp [conjugates]

/-- Normality places every root of the minimal polynomial in L and
separability ensures that the degree counts distinct elements. -/
theorem card_conjugates (x : L) :
    (conjugates F x).card = (minpoly F x).natDegree := by
  classical
  let c := ConjRootClass.mk F x
  letI : Fintype c.carrier := Fintype.ofFinite _
  have he : conjugates F x = c.carrier.toFinset := by
    ext u
    simp [mem_conjugates, c, isConjRoot_def]
  rw [he, Finset.card, ← c.aroots_minpoly_eq_carrier_val]
  change (c.minpoly.map (algebraMap F L)).roots.card = _
  rw [← c.splits_minpoly.natDegree_eq_card_roots, Polynomial.natDegree_map] <;> rfl

def fibre (P : F[X]) (x b : L) : Finset L :=
  (conjugates F x).filter (fun y => aeval y P=b)

theorem mem_fibre (P : F[X]) (x b y : L) :
    y ∈ fibre F P x b ↔ minpoly F y = minpoly F x ∧ aeval y P=b := by
  simp only [fibre, Finset.mem_filter, mem_conjugates]

/-- Transport of every projected fibre under a ground-field automorphism. -/
theorem conjugate_fibre_card (P : F[X]) (x b : L) (σ : L ≃ₐ[F] L) :
    (fibre F P x b).card = (fibre F P x (σ b)).card := by
  classical
  have hmap (τ : L ≃ₐ[F] L) (z y : L) (hy : y ∈ fibre F P x z) :
      τ y ∈ fibre F P x (τ z) := by
    obtain ⟨hm, he⟩ := (mem_fibre F P x z y).mp hy
    apply (mem_fibre F P x (τ z) (τ y)).mpr
    exact ⟨(minpoly.algEquiv_eq τ y).trans hm, by rw [Polynomial.aeval_algHom_apply, he]⟩
  apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
  · exact fun a ha => hmap σ b a ha
  · intro a ha
    simpa using hmap σ.symm (σ b) a ha
  · intro a _
    exact σ.symm_apply_apply a
  · intro a _
    exact σ.apply_symm_apply a

/-- A source irreducible contributes exactly degree(source)/degree(image)
parameters above each root of the projected minimal polynomial. This
field-theoretic theorem requires neither a chosen Frobenius generator nor an
enumerated list of roots. -/
theorem fibre_card_eq_degree_ratio (P : F[X]) (x b : L)
    (hb : minpoly F b = minpoly F (aeval x P)) :
    (fibre F P x b).card = (minpoly F x).natDegree / (minpoly F b).natDegree := by
  classical
  have hmaps : ∀ y ∈ conjugates F x, aeval y P ∈ conjugates F b := by
    intro y hy
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F x y).mp hy))
    rw [← hσ, Polynomial.aeval_algHom_apply]
    exact (mem_conjugates F b _).mpr ((minpoly.algEquiv_eq _ _).trans hb.symm)
  have hconstant (z : L) (hz : z ∈ conjugates F b) :
      (fibre F P x z).card = (fibre F P x b).card := by
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F b z).mp hz))
    rw [← hσ]
    exact (conjugate_fibre_card F P x b σ).symm
  have hcount : (conjugates F x).card = (conjugates F b).card * (fibre F P x b).card := by
    calc
      _ = ∑ z ∈ conjugates F b, (fibre F P x z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _z ∈ conjugates F b, (fibre F P x b).card :=
          Finset.sum_congr rfl hconstant
      _ = _ := by simp
  have hpos : 0 < (conjugates F b).card :=
    Finset.card_pos.mpr ⟨b, (mem_conjugates F b b).mpr rfl⟩
  rw [← card_conjugates F x, ← card_conjugates F b, hcount, Nat.mul_div_cancel_left _ hpos]

end
end A401119.MinpolyWeights

namespace A401119.GcdFibres

open Classical Polynomial A401119.MinpolyWeights
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

def fullFibre (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => aeval y P=b)

def classPreimage (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F (aeval y P)=minpoly F b)

theorem imageClass_card (P : F[X]) (b : L) :
    (classPreimage F P b).card =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  have transport (σ : L ≃ₐ[F] L) :
      (fullFibre F P b).card = (fullFibre F P (σ b)).card := by
    apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
    · intro a ha
      have h : aeval a P=b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · intro a ha
      have h : aeval a P=σ b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · exact fun a _ => σ.symm_apply_apply a
    · exact fun a _ => σ.apply_symm_apply a
  have hmaps : ∀ y ∈ classPreimage F P b, aeval y P ∈ conjugates F b :=
    fun y hy => (mem_conjugates F b _).mpr (Finset.mem_filter.mp hy).2
  have hc (z : L) (hz : z ∈ conjugates F b) :
      ((classPreimage F P b).filter (fun y => aeval y P=z)).card =
          (fullFibre F P b).card := by
    have hm := (mem_conjugates F b z).mp hz
    have hf : (classPreimage F P b).filter (fun y => aeval y P=z) = fullFibre F P z := by
      ext y
      by_cases he : aeval y P=z <;> simp [fullFibre, classPreimage, he, hm]
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp (isConjRoot_def.mpr hm)
    rw [hf, ← hσ]
    exact (transport σ).symm
  calc
    _ = ∑ z ∈ conjugates F b, ((classPreimage F P b).filter (fun y => aeval y P=z)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _z ∈ conjugates F b, (fullFibre F P b).card := Finset.sum_congr rfl hc
    _ = _ := by simp [card_conjugates]

/-- The polynomial computation uses only coefficients in the ground field.
The only datum involving b is its irreducible minimal polynomial. -/
def obstructionPoly (q : ℕ) (h P : F[X]) : F[X] :=
  EuclideanDomain.gcd (X^q-X) (h.comp P)

theorem gcd_degree_eq_fibre_card (P : F[X]) (b : L) :
    (obstructionPoly F (Fintype.card L) (minpoly F b) P).natDegree =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  let q := Fintype.card L
  let g := obstructionPoly F q (minpoly F b) P
  let c := algebraMap F L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVR : (X^q-X : L[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X L
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [hVR, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  have hd : g.map c ∣ (X^q-X : L[X]) := by
    have hd0 : g ∣ (X^q-X : F[X]) :=
      EuclideanDomain.gcd_dvd_left (X^q-X : F[X]) ((minpoly F b).comp P)
    simpa [c] using Polynomial.map_dvd (algebraMap F L) hd0
  have h0 : g.map c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hV0 hd
  have hn : (g.map c).roots.Nodup := by
    apply Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hV0 hd)
    rw [hVR]
    exact Finset.univ.nodup
  have hz (y : L) : aeval y g = 0 ↔ aeval (aeval y P) (minpoly F b)=0 := by
    rw [← Polynomial.aeval_comp, ← minpoly.dvd_iff, ← minpoly.dvd_iff]
    constructor
    · exact fun h => h.trans (EuclideanDomain.gcd_dvd_right _ _)
    · intro h
      refine EuclideanDomain.dvd_gcd ?_ h
      apply minpoly.dvd_iff.mpr
      simp [q, FiniteField.pow_card]
  have he : (g.map c).roots.toFinset = classPreimage F P b := by
    ext y
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def,
      c, Polynomial.eval_map_algebraMap, hz, classPreimage, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral b)).symm.trans
      (isConjRoot_def.trans eq_comm)
  calc
    _ = (g.map c).natDegree := (Polynomial.natDegree_map c).symm
    _ = (g.map c).roots.card := (hVS.of_dvd hV0 hd).natDegree_eq_card_roots
    _ = (g.map c).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hn).symm
    _ = _ := by rw [he, imageClass_card]

/-- The right side is a predicate entirely on polynomials over F and the
integer cardinality q. It quantifies over no elements of L. -/
def arithmeticBound (q : ℕ) (P : F[X]) (B : ℕ) : Prop :=
  ∀ h : F[X], h.Monic → Irreducible h → h ∣ X^q-X →
    (obstructionPoly F q h P).natDegree ≤ h.natDegree * B

theorem fibre_bound_iff_arithmetic (P : F[X]) (B : ℕ) :
    (∀ b : L, (fullFibre F P b).card ≤ B) ↔
      arithmeticBound F (Fintype.card L) P B := by
  classical
  let q := Fintype.card L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [FiniteField.roots_X_pow_card_sub_X L,
      FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  constructor
  · intro H h hm hi hd
    have hd' : h.map (algebraMap F L) ∣ (X^q-X : L[X]) := by
      simpa using Polynomial.map_dvd (algebraMap F L) hd
    have hdn : (h.map (algebraMap F L)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hi).ne'
    obtain ⟨b, hb⟩ := (hVS.of_dvd hV0 hd').exists_eval_eq_zero hdn
    have he := minpoly.eq_of_irreducible_of_monic hi
      (show aeval b h = 0 by simpa only [Polynomial.eval_map_algebraMap] using hb) hm
    rw [he, gcd_degree_eq_fibre_card F P b]
    exact Nat.mul_le_mul_left _ (H b)
  · intro H b
    have hb := Algebra.IsIntegral.isIntegral (R:=F) b
    have hd : minpoly F b ∣ (X^q-X : F[X]) :=
      minpoly.dvd_iff.mpr (by simp [q, FiniteField.pow_card])
    have h := H (minpoly F b) (minpoly.monic hb) (minpoly.irreducible hb) hd
    rw [gcd_degree_eq_fibre_card F P b] at h
    exact Nat.le_of_mul_le_mul_left h (minpoly.natDegree_pos hb)

end
end A401119.GcdFibres

namespace A401119.CanonicalGcd

open Classical Polynomial A401119.GcdFibres MathFleet.W23.A401119 OMA.S_oeis_a401119
open scoped Polynomial

noncomputable section

def normalizedPolynomial (d : ℕ) : (ZMod 2)[X] := (X+1)^d+X^d

/-- The arithmetic right-hand side quantifies only over binary monic
irreducible polynomials dividing X^(2^n)-X. -/
theorem diffUnif_le_iff_binary_gcd (n d B : ℕ) (hn : n ≠ 0) :
    diffUnif n d ≤ B ↔ arithmeticBound (ZMod 2) (2^n) (normalizedPolynomial d) B := by
  classical
  let K := GaloisField 2 n
  letI : NeZero n := ⟨hn⟩
  letI : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2^n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n hn
  have hc (b : K) : (fullFibre (ZMod 2) (normalizedPolynomial d) b).card =
      Set.ncard {x : K | (x+1)^d+x^d=b} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [fullFibre, normalizedPolynomial]
  rw [← hq, ← fibre_bound_iff_arithmetic (ZMod 2) (L:=K) (normalizedPolynomial d) B]
  constructor
  · intro h b
    rw [hc]
    exact (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro m ⟨b, rfl⟩
      exact (hc b) ▸ h b

end
end A401119.CanonicalGcd

open OMA.S_oeis_a401119 A401119.CanonicalGcd MathFleet.W104.Mersenne

theorem OMA.solution : OMA.R_oeis_a401119_R1_H4_R1_H2_R1.H1 := by
  intro n k d j hn he hk hkn hj hdr hu hrot
  classical
  let V : Polynomial (ZMod 2) := Polynomial.X^(2^n)-Polynomial.X
  let bd := fun (d B : ℕ) => ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
    (EuclideanDomain.gcd V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
  have bridge (B : ℕ) : diffUnif n d ≤ B ↔ bd d B := by
    let criterion (dec : DecidableEq (Polynomial (ZMod 2))) : Prop :=
      ∀ h : Polynomial (ZMod 2), h.Monic → Irreducible h → h ∣ V →
        (@EuclideanDomain.gcd _ _ dec V (h.comp ((Polynomial.X+1)^d+Polynomial.X^d))).natDegree ≤ h.natDegree*B
    let i : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (fun x y => Classical.propDecidable (x=y))
    let j : DecidableEq (Polynomial (ZMod 2)) :=
      @Polynomial.instDecidableEq (ZMod 2) _ (ZMod.decidableEq 2)
    have hij : i = j := Subsingleton.elim _ _
    have same : criterion i ↔ criterion j := by rw [hij]
    exact (diffUnif_le_iff_binary_gcd n d B (by omega)).trans same
  change bd d 4 → ¬ bd d 3 → orbit n d=orbit n (2^n-2)
  intro hfour hthree
  have upper := (bridge 4).mpr hfour
  have lower : ¬ diffUnif n d ≤ 3 := fun h => hthree ((bridge 3).mp h)
  have uniform : diffUnif n d = 4 := by omega
  apply canonical_orbit_of_registered_run hn he hk hkn hj hrot
  exact Finset.mem_filter.mpr ⟨hdr, hu, uniform⟩


#print axioms OMA.solution
