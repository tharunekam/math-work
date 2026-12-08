import TrueOriginalMarkNetwork
import GenuineFourierConstraintTests

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- One original mark at each common probe, two target copies on each side,
and two summands per common probe on each of the two sides. -/
abbrev HiddenProbeSite (n : ℕ) := Sum (Fin n) (Bool × Sum Bool (Fin n × Bool))

def sharedProbeSite {n : ℕ} (j : Fin n) : HiddenProbeSite n := Sum.inl j
def targetProbeSite {n : ℕ} (s k : Bool) : HiddenProbeSite n := Sum.inr (s,Sum.inl k)
def pairProbeSite {n : ℕ} (s : Bool) (j : Fin n) (k : Bool) : HiddenProbeSite n := Sum.inr (s,Sum.inr (j,k))

private def probeCoordinate {n : ℕ} {V : Type*} [AddCommGroup V] (j : HiddenProbeSite n) :
    (HiddenProbeSite n → V) →+ V where
  toFun w := w j
  map_zero' := rfl
  map_add' _ _ := rfl

private def duplicateForm {n : ℕ} {V : Type*} [AddCommGroup V] (s : Bool) : (HiddenProbeSite n → V) →+ V :=
  probeCoordinate (targetProbeSite s false)-probeCoordinate (targetProbeSite s true)

private def pairForm {n : ℕ} {V : Type*} [AddCommGroup V] (s : Bool) (j : Fin n) : (HiddenProbeSite n → V) →+ V :=
  probeCoordinate (pairProbeSite s j false)+probeCoordinate (pairProbeSite s j true)-
    probeCoordinate (sharedProbeSite j)-probeCoordinate (targetProbeSite s false)

noncomputable def jointOriginalProbeTest {n : ℕ} {V K : Type*} [AddCommGroup V] [AddCommGroup K]
    [DecidableEq K] (a : V →+ K) (b : K) (I : Finset K) (w : HiddenProbeSite n → V) : ℂ :=
  ∏ s : Bool, ((if duplicateForm s w=0 then (1:ℂ) else 0)*
    (∏ j : Fin n, if pairForm s j w=0 then (1:ℂ) else 0)*
    (bandTriangle I (a (w (targetProbeSite s false))-b):ℂ))


theorem joint_original_probe_test_values {n : ℕ} {V K : Type*} [AddCommGroup V] [AddCommGroup K]
    [DecidableEq K] (a : V →+ K) (b : K) (I : Finset K) (w : HiddenProbeSite n → V) :
    jointOriginalProbeTest a b I w =
      ∏ s : Bool, ((if w (targetProbeSite s false)=w (targetProbeSite s true) then (1:ℂ) else 0)*
        (∏ j : Fin n, if w (pairProbeSite s j false)+w (pairProbeSite s j true)=
          w (sharedProbeSite j)+w (targetProbeSite s false) then (1:ℂ) else 0)*
        (bandTriangle I (a (w (targetProbeSite s false))-b):ℂ)) := by
  classical
  have dupl (s : Bool) : duplicateForm s w=0 ↔ w (targetProbeSite s false)=w (targetProbeSite s true) := sub_eq_zero
  have law (s : Bool) (j : Fin n) : pairForm s j w=0 ↔
      w (pairProbeSite s j false)+w (pairProbeSite s j true)=w (sharedProbeSite j)+w (targetProbeSite s false) := by
    change _-w (sharedProbeSite j)-w (targetProbeSite s false)=0 ↔ _
    rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm (w (targetProbeSite s false))]
  simp only [jointOriginalProbeTest,dupl,law]

/-- The whole repeated-label test for both ends of the physical correlation
costs one unit of Fourier algebra, including the shared probes and all pair sums. -/
theorem joint_original_probe_test_algebra {n : ℕ} {V K : Type*} [Fintype V] [AddCommGroup V]
    [Fintype K] [AddCommGroup K] [DecidableEq K] (a : V →+ K) (b : K) (I : Finset K) (hit : I.Nonempty) :
    physicalFourierAlgebra (jointOriginalProbeTest (n:=n) a b I) ≤ 1 := by
  classical
  apply original_fourier_algebra_finprod univ
  intro s _
  let dupl (w : HiddenProbeSite n → V) : ℂ := if duplicateForm s w=0 then 1 else 0
  let pair (j : Fin n) (w : HiddenProbeSite n → V) : ℂ := if pairForm s j w=0 then 1 else 0
  let win (w : HiddenProbeSite n → V) : ℂ := bandTriangle I (a (w (targetProbeSite s false))-b)
  have dc : physicalFourierAlgebra dupl ≤ 1 := genuine_affine_equation_test (duplicateForm s) 0
  have pc : physicalFourierAlgebra (fun w => ∏ j, pair j w) ≤ 1 :=
    original_fourier_algebra_finprod univ pair (fun j _ => genuine_affine_equation_test (pairForm s j) 0)
  have wc : physicalFourierAlgebra win ≤ 1 := (original_fourier_algebra_affine
    (fun x => (bandTriangle I x:ℂ)) (a.comp (probeCoordinate (targetProbeSite s false))) (-b)).trans_eq
      (genuine_band_fourier_algebra I hit)
  have pos (f : (HiddenProbeSite n → V) → ℂ) : 0 ≤ physicalFourierAlgebra f :=
    sum_nonneg (fun _ _ => norm_nonneg _)
  have both : physicalFourierAlgebra (fun w => dupl w*(∏ j, pair j w)) ≤ 1 :=
    (original_fourier_algebra_product _ _).trans (by simpa using mul_le_mul dc pc (pos _) zero_le_one)
  exact (original_fourier_algebra_product _ _).trans
    (by simpa using mul_le_mul both wc (pos _) zero_le_one)

def originalProbeHeights {n : ℕ} {Z : Type*} [AddCommGroup Z] (u : Fin n → Z) (z t : Z)
    (q : Bool → Fin n → Z) : HiddenProbeSite n → Z
  | Sum.inl j => u j
  | Sum.inr (s,Sum.inl _) => if s then z+t else z
  | Sum.inr (s,Sum.inr (j,k)) =>
      if k then u j+(if s then z+t else z)-q s j else q s j

noncomputable def expandedOriginalProbe {G Z V K : Type*} [Fintype G] [AddCommGroup G]
    [Fintype Z] [AddCommGroup Z] [Fintype V] [AddCommGroup V] [AddCommGroup K] [DecidableEq K]
    {m n : ℕ} (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) (h : Fin m → G)
    (u : Fin n → Z) (a : V →+ K) (b : K) (I : Finset K) (t : Z) : ℂ :=
  𝔼 z : Z, 𝔼 q : Bool → Fin n → Z, ∑ w : HiddenProbeSite n → V,
    (∏ j, (originalMarkWeight A F h (originalProbeHeights u z t q j,w j):ℂ))*jointOriginalProbeTest a b I w

/-- All independently sampled summand heights and original rectangular
origins have been integrated on both sides of the same shared-label test. -/
theorem expanded_original_probe_transverse_bound {G Z V K : Type*} [Fintype G] [AddCommGroup G]
    [Fintype Z] [AddCommGroup Z] [Fintype V] [AddCommGroup V] [Fintype K] [AddCommGroup K]
    [DecidableEq K] {m n : ℕ} (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (i : Fin m) (u : Fin n → Z) (a : V →+ K) (b : K) (I : Finset K) (hit : I.Nonempty) (t : Z) :
    physicalFourierAlgebra (fun e => expandedOriginalProbe A F (Function.update h i e) u a b I t) ≤ 1 := by
  classical
  unfold expandedOriginalProbe
  apply (original_fourier_algebra_expect _).trans
  apply le_trans _ (show (𝔼 _z : Z, (1:ℝ))=1 by simp).le
  apply expect_le_expect
  intro z _
  apply (original_fourier_algebra_expect _).trans
  apply le_trans _ (show (𝔼 _q : Bool → Fin n → Z, (1:ℝ))=1 by simp).le
  apply expect_le_expect
  intro q _
  exact (original_mark_network_inequality A F h i (originalProbeHeights u z t q) (jointOriginalProbeTest a b I)).trans
    (joint_original_probe_test_algebra a b I hit)

end E138Regularity.PhysicalProbeSampling
