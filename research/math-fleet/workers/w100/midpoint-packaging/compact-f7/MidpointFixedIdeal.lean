import OMAStatements.S_arxiv_2609_07551
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cubicSubspace (d : ℕ) :
    Submodule ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) where
  carrier := {B | (∀ u v, B u v = B v u) ∧
    ∀ u v w, ⟪B u v, w⟫_ℝ = ⟪v, B u w⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    rintro B D ⟨hB, hB'⟩ ⟨hD, hD'⟩
    exact ⟨fun u v ↦ by simp [hB u v, hD u v],
      fun u v w ↦ by simp [inner_add_left, inner_add_right, hB', hD']⟩
  smul_mem' := by
    rintro a B ⟨hB, hB'⟩
    exact ⟨fun u v ↦ by simp [hB u v],
      fun u v w ↦ by simp [real_inner_smul_left, real_inner_smul_right, hB']⟩

abbrev Cubic (d : ℕ) : Type := cubicSubspace d

section

instance cubicNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Cubic d) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicNormedSpace (d : ℕ) : NormedSpace ℝ (Cubic d) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicMulAction (d : ℕ) : MulAction ℝ (Cubic d) :=
  (cubicNormedSpace d).toModule.toDistribMulAction.toMulAction

end

variable {d : ℕ}

def K (c : (Cubic d)) (u v : (Space d)) : (Space d) := c.val u v

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

@[simp] theorem K_neg_coeff (c : Cubic d) (u v : Space d) : K (-c) u v = -K c u v := rfl

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

@[simp] theorem K_smul_left (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c (r • u) v = r • K c u v := by simp [K]

@[simp] theorem K_smul_right (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c u (r • v) = r • K c u v := by simp [K]

@[simp] theorem K_neg_left (c : (Cubic d)) (u v : (Space d)) : K c (-u) v = -K c u v := by simp [K]

@[simp] theorem K_neg_right (c : (Cubic d)) (u v : (Space d)) : K c u (-v) = -K c u v := by simp [K]

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem hasDerivAt_K {C : ℝ → (Cubic d)} {u v : ℝ → (Space d)} {t : ℝ} {C' : (Cubic d)} {u' v' : (Space d)}
    (hc : HasDerivAt C C' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ K (C s) (u s) (v s))
      (K C' (u t) (v t) + K (C t) u' (v t) + K (C t) (u t) v') t := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C t) inc
  have hc' : HasDerivAt (inc ∘ C) (inc C') t :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (F := (Cubic d)) t hinc hc
  exact ((hc'.clm_apply hu).clm_apply hv)

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem unitize {v : (Space d)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem norm_le_of_unit_tests {v : (Space d)} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ w : (Space d), ‖w‖ = 1 → ⟪v,w⟫_ℝ ≤ b) : ‖v‖ ≤ b := by
  by_cases hz : v = 0
  · simpa [hz] using hb
  have h := hs _ (unitize hz)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖v‖⁻¹ * ‖v‖^2 = ‖v‖ := by field_simp
  rwa [hnorm] at h

private theorem attaining_vector {x w : (Space d)} {m : ℝ} (hm : 0 ≤ m)
    (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ m) (hpair : ⟪x,w⟫_ℝ = m) : x = m • w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real x (m • w)
  rw [real_inner_smul_right, hpair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, hw, mul_one] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, norm_nonneg (x-m • w)]

private theorem unit_pair_to_quadratic {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {w : (Space d)} (hw : ‖w‖ = 1) (v : (Space d)) : ⟪K c v v,w⟫_ℝ ≤ m*‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz, K]
  have hu := h _ w (unitize hz) hw
  simp only [K_smul_left, K_smul_right, real_inner_smul_left] at hu
  have hn := norm_pos_iff.mpr hz
  field_simp [hn.ne'] at hu
  linarith only [hu]

private theorem unit_pair_to_triple {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {u v w : (Space d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪K c u v,w⟫_ℝ ≤ m := by
  have h₁ := unit_pair_to_quadratic h hw (u+v)
  have h₂ := unit_pair_to_quadratic h (show ‖-w‖=1 by simpa using hw) (u-v)
  rw [norm_add_sq_real, hu, hv] at h₁
  rw [norm_sub_sq_real, hu, hv] at h₂
  simp only [sub_eq_add_neg, K_add_left, K_add_right, K_neg_left, K_neg_right,
    K_symm c v u, inner_add_left, inner_neg_right, inner_neg_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem cubic_diagonal_norm_bound (c : (Cubic d)) (a : ℝ) (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a) (z : (Space d)) :
    ‖K c z z‖ ≤ a*‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz,K]
  let S : Set (Space d) := sphere (0:(Space d)) 1
  let f := fun p : (Space d) × (Space d) ↦ ⟪K c p.1 p.1,p.2⟫_ℝ
  let g := fun p : (Space d) × (Space d) ↦ ⟪p.1,p.2⟫_ℝ
  have hf : Continuous f := by
    exact (((c.val.continuous.comp continuous_fst).clm_apply continuous_fst).inner continuous_snd)
  have hg : Continuous g := continuous_fst.inner continuous_snd
  have memS (v : (Space d)) : v ∈ S ↔ ‖v‖ = 1 := by simp [S]
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := ⟨_, (memS _).mpr (unitize hz)⟩
  obtain ⟨p,hp,hm⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne) hf.continuousOn
  let m := f p
  let T := (S ×ˢ S) ∩ {q | f q = m}
  have hT : IsCompact T := (hS.prod hS).inter_right (isClosed_eq hf continuous_const)
  obtain ⟨⟨v,w⟩,hwit,halign⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hg.continuousOn
  have hv := (memS _).mp hwit.1.1
  have hw := (memS _).mp hwit.1.2
  have hpair : ⟪K c v v,w⟫_ℝ = m := hwit.2
  have hub (i j : (Space d)) (hi : ‖i‖=1) (hj : ‖j‖=1) : ⟪K c i i,j⟫_ℝ ≤ m :=
    hm (show (i,j) ∈ S ×ˢ S from ⟨(memS _).mpr hi, (memS _).mpr hj⟩)
  have hm₀ : 0 ≤ m := by
    have hn := hub v (-w) hv (by simpa using hw)
    rw [inner_neg_right, hpair] at hn
    linarith
  have hvv : K c v v = m • w := attaining_vector hm₀ hw
    (norm_le_of_unit_tests hm₀ (fun j hj ↦ hub v j hv hj)) hpair
  have hvw : K c v w = m • v := by
    apply attaining_vector hm₀ hv (norm_le_of_unit_tests hm₀ (fun j hj ↦ unit_pair_to_triple hub hv hw hj))
    rw [K_selfAdjoint, real_inner_comm (K c v v) w, hpair]
  have han : 0 ≤ ⟪v,w⟫_ℝ := by
    have hn : (-v,w) ∈ T := ⟨⟨(memS _).mpr (by simpa using hv),hwit.1.2⟩, by simpa [f] using hpair⟩
    have h := halign hn
    change ⟪-v,w⟫_ℝ ≤ ⟪v,w⟫_ℝ at h
    rw [inner_neg_left] at h
    linarith
  let R := ‖v+w‖
  have hR : R^2 = 2 + 2*⟪v,w⟫_ℝ := by rw [norm_add_sq_real, hv, hw]; ring
  have hR₀ : 0 < R := by nlinarith [show 0 ≤ R from norm_nonneg _]
  let u := R⁻¹ • (v+w)
  have hunit : ‖u‖ = 1 := unitize (norm_pos_iff.mp hR₀)
  have hprod : K c v u = m • u := by
    simp only [u, K_smul_right, K_add_right, hvv, hvw]
    module
  have hnew : (u,v) ∈ T := by
    refine ⟨⟨(memS u).mpr hunit,(memS v).mpr hv⟩, ?_⟩
    change ⟪K c u u,v⟫_ℝ = m
    rw [K_selfAdjoint, K_symm c u v, hprod, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  have hmono := halign hnew
  change ⟪R⁻¹ • (v+w),v⟫_ℝ ≤ ⟪v,w⟫_ℝ at hmono
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm v w, ← div_eq_inv_mul] at hmono
  have hlt := (div_le_iff₀ hR₀).mp hmono
  have hRle : R ≤ 2*⟪v,w⟫_ℝ := by
    apply le_of_mul_le_mul_right (a := R) _ hR₀
    nlinarith only [hR,hlt]
  have hupper := real_inner_le_norm v w
  rw [hv,hw,one_mul] at hupper
  have heq : ⟪v,w⟫_ℝ = 1 := by
    have hp := pow_le_pow_left₀ hR₀.le hRle 2
    by_contra hne'
    have hlt' := lt_of_le_of_ne hupper hne'
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2*⟪v,w⟫_ℝ +1 by linarith) (sub_neg.mpr hlt')]
  have hvw' : v = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real v w, show 0 ≤ ‖v-w‖ from norm_nonneg _]
  have hma : m ≤ a := by simpa [← hvw', ← hpair] using diag v hv
  apply norm_le_of_unit_tests (mul_nonneg ha (sq_nonneg _))
  intro i hi
  exact (unit_pair_to_quadratic hub hi z).trans (mul_le_mul_of_nonneg_right hma (sq_nonneg _))

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def directionProfile (z : (Space d)) : (Cubic d) →L[ℝ] ℝ :=
  (innerSL ℝ z).comp (((ContinuousLinearMap.apply ℝ (Space d) z).comp
    (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) z)).comp (cubicSubspace d).subtypeL)

theorem directionProfile_apply (z : (Space d)) (c : (Cubic d)) :
    directionProfile z c = ⟪K c z z,z⟫_ℝ := by
  change ⟪z,K c z z⟫_ℝ = _
  exact real_inner_comm _ _

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

theorem exists_maximizing_direction (c : (Cubic d)) :
    ∃ z ∈ closedBall (0:(Space d)) 1, amplitude c=directionProfile z c ∧
      ∀ w ∈ closedBall (0:(Space d)) 1, directionProfile w c ≤ directionProfile z c := by
  apply (isCompact_closedBall (0:(Space d)) 1).exists_sSup_image_eq_and_ge
    ⟨0,mem_closedBall_self zero_le_one⟩
  exact (continuous_directionProfile.comp (Continuous.prodMk_right c)).continuousOn

theorem directionProfile_le_amplitude {z : (Space d)} (hz : z ∈ closedBall (0:(Space d)) 1) (c : (Cubic d)) :
    directionProfile z c ≤ amplitude c := by
  obtain ⟨w,_,hw,hm⟩ := exists_maximizing_direction c
  rw [hw]
  exact hm z hz

theorem amplitude_eq_zero_iff (c : (Cubic d)) : amplitude c=0 ↔ c=0 := by
  constructor
  · intro ha
    have hub (z : (Space d)) (hz : ‖z‖=1) : ⟪K c z z,z⟫_ℝ ≤ 0 := by
      rw [← ha,← directionProfile_apply]
      exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c
    have hz (z : (Space d)) : K c z z=0 := by
      apply norm_le_zero_iff.mp
      simpa using cubic_diagonal_norm_bound c 0 le_rfl hub z
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h := hz (u+v)
    simp only [K_add_left,K_add_right,hz u,hz v,K_symm c v u,zero_add,add_zero] at h
    change K c u v=0
    simpa using (show (2:ℝ) • K c u v=0 by simpa [two_smul] using h)
  · rintro rfl
    obtain ⟨z,_,he,_⟩ := exists_maximizing_direction (0:(Cubic d))
    simpa [directionProfile_apply,K] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev SpatialForm (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ U) V

def symmetricPart {n : ℕ} (B : SpatialForm U V n) : SpatialForm U V n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), B.domDomCongr σ

theorem symmetricPart_apply {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U) :
    symmetricPart B v = (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), B (v ∘ σ) := by
  classical
  simp [symmetricPart, ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def]

def listForm (B : ∀ k, SpatialForm U V k) (vs : List U) : V :=
  symmetricPart (B vs.length) vs.get

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Term.value (m : Term) (f : Tree → V) (t : ℝ) : V :=
  ((m.coeff:ℝ)*t^m.power) • f m.tree

def value (p : TimePolynomial) (f : Tree → V) (t : ℝ) : V :=
  (p.map (fun m ↦ m.value f t)).sum

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

def canonical : Tree → Tree
  | .direction => .direction
  | t@(.k u v) => (product [] (canonical u) (canonical v)).getD t
  | t@(.j p u v) => (product [canonical p] (canonical u) (canonical v)).getD t
  | t@(.hess p q u v) => (product [canonical p,canonical q] (canonical u) (canonical v)).getD t
  | t@(.third p q r u v) =>
    (product [canonical p,canonical q,canonical r] (canonical u) (canonical v)).getD t
  | t@(.fourth p q r s u v) =>
    (product [canonical p,canonical q,canonical r,canonical s] (canonical u) (canonical v)).getD t

def literal (rows : List (ℚ × Tree)) : TimePolynomial :=
  rows.map fun (q,t) ↦ ⟨canonical t,0,q⟩

def affineSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let l := Tree.k h k
  let m := Tree.k h l
  let n := Tree.k k k
  let L := Tree.k h
  let U := Tree.j h k h
  let V := Tree.j k h h
  let T := Tree.j h h h
  scale (1/180) (literal [
    (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
    (2,L (.k k T)), (4,L (.j h l h)), (12,L (.j h k k)),
    (-18,L (.j k k h)), (-6,L (.j l h h)),
    (12,.k k (L T)), (-16,.k k U), (26,.k k V), (-12,.k l T),
    (24,.j h m h), (-8,.j h n h), (-4,.j h l k),
    (-32,.j k l h), (9,.j k k k), (12,.j l k h),
    (-22,.j m h h), (14,.j n h h)])

def higherSixth : TimePolynomial :=
  let h := Tree.direction
  let k := Tree.k h h
  let U := Tree.j h h h
  let V := Tree.hess h h h h
  let W := Tree.third h h h h h
  literal [
    (1/90,.k h W), (-1/45,.j h h V), (7/180,.j V h h),
    (-1/180,.hess h h h U), (1/60,.hess h U h h),
    (-1/45,.third h h h h k), (1/40,.third h h k h h)]

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}
abbrev Derivatives (d : ℕ) := ∀ k, SpatialForm (Space d) (Cubic d) k

def Tree.realize (D : Derivatives d) (z : (Space d)) : Tree → (Space d)
  | .direction => z
  | .k u v => K (listForm D []) (u.realize D z) (v.realize D z)
  | .j p u v => K (listForm D [p.realize D z]) (u.realize D z) (v.realize D z)
  | .hess p q u v => K (listForm D [p.realize D z,q.realize D z]) (u.realize D z) (v.realize D z)
  | .third p q r u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z])
      (u.realize D z) (v.realize D z)
  | .fourth p q r s u v => K (listForm D [p.realize D z,q.realize D z,r.realize D z,s.realize D z])
      (u.realize D z) (v.realize D z)

def fieldDerivatives (C : (Space d) → (Cubic d)) (p : (Space d)) : Derivatives d :=
  fun k ↦ iteratedFDeriv ℝ k C p

end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def directional (f : E → F) (w : E) (p : E) := fderiv ℝ f p w

def directions (f : E → F) : List E → E → F
  | [] => f
  | w::ws => directional (directions f ws) w

namespace directions

theorem append (f : E → F) (xs ys : List E) : directions f (xs++ys)=directions (directions f ys) xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.cons_append,directions,ih]

theorem congr_germ {p : E} {f g : E → F} (h : f =ᶠ[𝓝 p] g) (xs : List E) :
    directions f xs =ᶠ[𝓝 p] directions g xs := by
  induction xs with
  | nil => exact h
  | cons w ws ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ he ↦ DFunLike.congr_fun he w

theorem smooth {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (xs : List E) :
    ContDiffOn ℝ ∞ (directions f xs) W := by
  induction xs with
  | nil => exact hf
  | cons w ws ih => exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem linear_map {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (L : F →L[ℝ] G) (xs : List E) : EqOn (directions (L ∘ f) xs) (L ∘ directions f xs) W := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    have hd := L.hasFDerivAt.comp p (((smooth hW hf ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn).trans hd.fderiv) w

theorem perm {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {xs ys : List E} (h : xs.Perm ys) : EqOn (directions f xs) (directions f ys) W := by
  induction h with
  | nil => exact fun _ _ ↦ rfl
  | cons w h ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn) w
  | swap a b xs =>
    intro p hp
    let g := directions f xs
    let H := fderiv ℝ (fderiv ℝ g) p
    have hg : ContDiffAt ℝ ∞ g p := (smooth hW hf xs).contDiffAt (hW.mem_nhds hp)
    have he (v w : E) : directional (directional g v) w p=H w v := by
      let L := ContinuousLinearMap.apply ℝ F v
      have hF := L.hasFDerivAt.comp p ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun hF.fderiv w
    change directional (directional g a) b p=directional (directional g b) a p
    rw [he,he]; exact (hg.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) b a
  | trans h₁ h₂ ih₁ ih₂ => exact fun x hx ↦ (ih₁ hx).trans (ih₂ hx)

theorem zero (xs : List E) : directions (fun _ : E ↦ (0:F)) xs=fun _ ↦ 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih => funext p; simp [directions,ih,directional]

end directions
end EuclideanMidpointRigidity

end
end

section

open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

structure MidpointJetEquations (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop where
  quartic : QuarticOn Ω C
  sixth : ∀ ⦃p⦄, p ∈ Ω → ∀ z : Space d,
    let f := Tree.realize (fieldDerivatives C p) z
    value affineSixth f 0 + value higherSixth f 0 = 0

theorem MidpointJetEquations.mono {Ω V : Set (Space d)} {C : Space d → Cubic d}
    (h : MidpointJetEquations Ω C) (hV : V ⊆ Ω) : MidpointJetEquations V C :=
  ⟨fun _ hp ↦ h.quartic (hV hp),fun _ hp ↦ h.sixth (hV hp)⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic

variable {d : ℕ}

def term (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out i j k l : (Space d)) : ℝ :=
  2*⟪K c i (K (J j) k l),out⟫_ℝ +5*⟪K (J (K c i j)) k l,out⟫_ℝ -
    4*⟪K (J i) j (K c k l),out⟫_ℝ

private theorem term_diagonal (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out z : (Space d)) :
    term c J out z z z z=⟪obstruction c J z,out⟫_ℝ := by
  simp only [term,obstruction,inner_sub_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left]
  norm_num

private theorem term_add₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o a b j k l : (Space d)) :
    term c J o (a+b) j k l=term c J o a j k l+term c J o b j k l := by
  simp only [term,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i a b k l : (Space d)) :
    term c J o i (a+b) k l=term c J o i a k l+term c J o i b k l := by
  simp only [term,K_add_right,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j a b l : (Space d)) :
    term c J o i j (a+b) l=term c J o i j a l+term c J o i j b l := by
  simp only [term,K_add_right,K_add_left,inner_add_left]; ring

private theorem term_add₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k a b : (Space d)) :
    term c J o i j k (a+b)=term c J o i j k a+term c J o i j k b := by
  simp only [term,K_add_right,inner_add_left]; ring

private theorem term_neg₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o (-i) j k l= -term c J o i j k l := by
  simp only [term,K_neg_left,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i (-j) k l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j (-k) l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,inner_neg_left]; ring

private theorem term_neg₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j k (-l)= -term c J o i j k l := by
  simp only [term,K_neg_right,inner_neg_left]; ring

def row22 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a b b+F a b a b+F a b b a+F b a a b+F b a b a+F b b a a

def row211 {V : Type*} (F : V → V → V → V → ℝ) (a b c : V) :=
  F a a b c+F a a c b+F a b a c+F a c a b+F a b c a+F a c b a+
  F b a a c+F c a a b+F b a c a+F c a b a+F b c a a+F c b a a

theorem row22_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row22 (term c J o) a b=0 := by
  have h (w : (Space d)) : term c J o w w w w=0 := by rw [term_diagonal,hE,inner_zero_left]
  have h₁ := h (a+b)
  have h₂ := h (a+(-b))
  simp only [term_add₁,term_add₂,term_add₃,term_add₄,term_neg₁,term_neg₂,term_neg₃,term_neg₄] at h₁ h₂
  dsimp only [row22]
  linear_combination h₁/2+h₂/2-h a-h b

theorem row211_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b w : (Space d)) :
    row211 (term c J o) a b w=0 := by
  have h₁ := row22_zero hE o a (b+w)
  have h₂ := row22_zero hE o a b
  have h₃ := row22_zero hE o a w
  simp only [row22,term_add₁,term_add₂,term_add₃,term_add₄] at h₁ h₂ h₃
  dsimp only [row211]
  linear_combination h₁-h₂-h₃

def cubicEntry (c : (Cubic d)) (i j k : (Space d)) := ⟪K c i j,k⟫_ℝ
def jetEntry (J : (Space d) →L[ℝ] (Cubic d)) (i j k l : (Space d)) := cubicEntry (J i) j k l

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

theorem cubicEntry_swap₁ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c j i k := by
  simp only [cubicEntry,K_symm c i j]

theorem cubicEntry_swap₂ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c i k j := by
  simp only [cubicEntry,K_selfAdjoint c i j k]
  exact real_inner_comm _ _

theorem jetEntry_swap₁ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l j i k :=
  cubicEntry_swap₁ _ _ _ _

theorem jetEntry_swap₂ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l i k j :=
  cubicEntry_swap₂ _ _ _ _

def row31 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a a b+F a a b a+F a b a a+F b a a a

theorem row31_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row31 (term c J o) a b=0 := by
  have h := row211_zero hE o a a b
  dsimp only [row211,row31] at h ⊢
  linear_combination h/3

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

theorem hasDerivAt_profile {c : ℝ → (Cubic d)} {h : ℝ → (Space d)} {t : ℝ} {b : (Cubic d)} {v : (Space d)}
    (hc : HasDerivAt c b t) (hh : HasDerivAt h v t) : HasDerivAt (fun s ↦ directionProfile (h s) (c s))
      (directionProfile (h t) b+3*⟪v,K (c t) (h t) (h t)⟫_ℝ) t := by
  simp only [directionProfile_apply]
  convert! (hasDerivAt_K hc hh hh).inner ℝ hh using 1
  simp only [inner_add_left,K_symm (c t) v (h t),K_selfAdjoint (c t) (h t) v (h t)]
  linarith only [real_inner_comm (K (c t) (h t) (h t)) v]

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

structure AnalyticLineFamily (W : Set Y) (f : Y → ℝ → V) where
  Parameter : Type
  [group : NormedAddCommGroup Parameter]
  [space : NormedSpace ℝ Parameter]
  parameter : Y → Parameter
  smooth : ContDiffOn ℝ ∞ parameter W
  evaluate : Parameter × ℝ → V
  analytic : ContDiff ℝ ω evaluate
  equals : ∀ y ∈ W, ∀ s, f y s=evaluate (parameter y,s)

instance catalog_parameter_group {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedAddCommGroup L.Parameter := L.group
instance catalog_parameter_space {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedSpace ℝ L.Parameter := L.space

namespace AnalyticLineFamily
variable {W : Set Y} {f : Y → ℝ → V} {g : Y → ℝ → Z}

def spatial {p : Y → V} (hp : ContDiffOn ℝ ∞ p W) : AnalyticLineFamily W (fun y _ ↦ p y) where
  Parameter := V
  parameter := p
  smooth := hp
  evaluate := Prod.fst
  analytic := contDiff_fst
  equals _ _ _ := rfl

def time (W : Set Y) : AnalyticLineFamily W (fun _ s ↦ s) where
  Parameter := ℝ
  parameter := fun _ ↦ 0
  smooth := contDiffOn_const
  evaluate := Prod.snd
  analytic := contDiff_snd
  equals _ _ _ := rfl

def const (W : Set Y) (v : V) : AnalyticLineFamily W (fun _ _ ↦ v) := spatial (contDiffOn_const (c := v))

def prod (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y s ↦ (f y s,g y s)) where
  Parameter := F.Parameter × G.Parameter
  parameter := fun y ↦ (F.parameter y,G.parameter y)
  smooth := F.smooth.prodMk G.smooth
  evaluate := fun v ↦ (F.evaluate (v.1.1,v.2),G.evaluate (v.1.2,v.2))
  analytic := (F.analytic.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
    (G.analytic.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  equals y hy s := Prod.ext (F.equals y hy s) (G.equals y hy s)

def map (F : AnalyticLineFamily W f) (a : V → Z) (ha : ContDiff ℝ ω a) :
    AnalyticLineFamily W (fun y s ↦ a (f y s)) where
  Parameter := F.Parameter
  parameter := F.parameter
  smooth := F.smooth
  evaluate := a ∘ F.evaluate
  analytic := ha.comp F.analytic
  equals y hy s := congrArg a (F.equals y hy s)

theorem analytic_time (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) : ContDiff ℝ ω (f y) := by
  rw [show f y=fun s ↦ F.evaluate (F.parameter y,s) from funext (F.equals y hy)]
  exact F.analytic.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_space (F : AnalyticLineFamily W f) (s : ℝ) : ContDiffOn ℝ ∞ (fun y ↦ f y s) W := by
  apply (F.analytic.of_le (show (∞:WithTop ℕ∞)≤ω by simp) |>.contDiffOn.comp (F.smooth.prodMk contDiffOn_const)
    (t := univ) (fun _ _ ↦ mem_univ _)).congr
  exact fun y hy ↦ F.equals y hy s

def spatialDerivative (F : AnalyticLineFamily W f) (hW : IsOpen W) :
    AnalyticLineFamily W (fun y s ↦ fderiv ℝ (fun z ↦ f z s) y) where
  Parameter := F.Parameter × (Y →L[ℝ] F.Parameter)
  parameter := fun y ↦ (F.parameter y,fderiv ℝ F.parameter y)
  smooth := F.smooth.prodMk (F.smooth.fderiv_of_isOpen hW (by simp))
  evaluate := fun q ↦ (fderiv ℝ F.evaluate (q.1.1,q.2)).comp (q.1.2.prod 0)
  analytic := by
    have hd : ContDiff ℝ ω (fderiv ℝ F.evaluate) := F.analytic.fderiv_right (by simp)
    have h₁ : ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ fderiv ℝ F.evaluate (q.1.1,q.2)) :=
      hd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    apply ContDiff.clm_comp h₁
    change ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ q.1.2.prod (0 : Y →L[ℝ] ℝ))
    have he (L : Y →L[ℝ] F.Parameter) : L.prod (0 : Y →L[ℝ] ℝ)=(ContinuousLinearMap.inl ℝ F.Parameter ℝ).comp L := by ext v : 1; rfl
    simp_rw [he]
    exact contDiff_const.clm_comp (contDiff_snd.comp contDiff_fst)
  equals y hy s := by
    let g := fun z ↦ (F.parameter z,s)
    have he : (fun z ↦ f z s)=ᶠ[𝓝 y] F.evaluate ∘ g :=
      (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy).mono (fun z hz ↦ F.equals z hz s)
    have hp := ((F.smooth.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have dg : HasFDerivAt g ((fderiv ℝ F.parameter y).prod 0) y := hp.prodMk (hasFDerivAt_const s y)
    exact he.fderiv_eq.trans (((F.analytic.differentiable (by simp) _).hasFDerivAt.comp y dg).fderiv)

theorem extend_zero (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) {s : ℝ} (he : f y =ᶠ[𝓝 s] (fun _ ↦ 0)) :
    ∀ t, f y t=0 := by
  have eq := (F.analytic_time hy).analyticOnNhd.eq_of_eventuallyEq (contDiff_const (c := (0:V)) (n := ω)).analyticOnNhd he
  exact fun t ↦ congrFun eq t

end AnalyticLineFamily
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.AnalyticLineFamily
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {W : Set Y}

def add {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t+g y t) :=
  (F.prod G).map _ (contDiff_fst.add contDiff_snd)

def sub {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t-g y t) :=
  (F.prod G).map _ (contDiff_fst.sub contDiff_snd)

def smul {a : Y → ℝ → ℝ} {f : Y → ℝ → V} (A : AnalyticLineFamily W a) (F : AnalyticLineFamily W f) :
    AnalyticLineFamily W (fun y t ↦ a y t • f y t) :=
  (A.prod F).map _ (contDiff_fst.smul contDiff_snd)

def pow {a : Y → ℝ → ℝ} (A : AnalyticLineFamily W a) (n : ℕ) :
    AnalyticLineFamily W (fun y t ↦ (a y t)^n) := A.map _ (contDiff_id.pow n)

def linear {f : Y → ℝ → V} (F : AnalyticLineFamily W f) (L : V →L[ℝ] Z) :
    AnalyticLineFamily W (fun y t ↦ L (f y t)) := F.map L L.contDiff

def applyCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t (g y t)) := (F.prod G).map _ (contDiff_fst.clm_apply contDiff_snd)

def composeCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → (T →L[ℝ] V)} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).comp (g y t)) := (F.prod G).map _ (contDiff_fst.clm_comp contDiff_snd)

def smulRight {f : Y → ℝ → (V →L[ℝ] ℝ)} {g : Y → ℝ → Z} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).smulRight (g y t)) := (F.prod G).map _ (contDiff_fst.smulRight contDiff_snd)

end EuclideanMidpointRigidity.AnalyticLineFamily

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure LineChart (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  domain : Set E
  isOpen : IsOpen domain
  position : ℝ → E → E
  jacobian : E → ℝ → (E →L[ℝ] E)
  hasJacobian : ∀ p ∈ domain, ∀ t, HasFDerivAt (position t) (jacobian p t) p
  determinant : E → ℝ → ℝ
  detFamily : AnalyticLineFamily domain determinant
  adjugate : E → ℝ → (E →L[ℝ] E)
  adjFamily : AnalyticLineFamily domain adjugate
  adjIdentity : ∀ y ∈ domain, ∀ t v, jacobian y t (adjugate y t v)=determinant y t • v
  field : E → ℝ → V
  fieldFamily : AnalyticLineFamily domain field

structure ClearedExpression (A : LineChart E V) (expr : (E → V) → E → Z) where
  weight : ℕ
  numerator : E → ℝ → Z
  family : AnalyticLineFamily A.domain numerator
  smooth : ∀ {Ω : Set E} {G : E → V}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ (expr G) Ω
  correct : ∀ {Ω : Set E} {G : E → V} {y : E} {t : ℝ}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → y ∈ A.domain →
    A.position t y ∈ Ω → (fun z ↦ A.field z t) =ᶠ[𝓝 y] (G ∘ A.position t) →
    numerator y t=A.determinant y t^weight • expr G (A.position t y)

namespace ClearedExpression
variable {A : LineChart E V} {f g : (E → V) → E → Z} {v : (E → V) → E → T}

def field (A : LineChart E V) : ClearedExpression A (fun G ↦ G) where
  weight := 0
  numerator := A.field
  family := A.fieldFamily
  smooth _ h := h
  correct _ _ _ _ h := by simpa only [pow_zero,one_smul,Function.comp_apply] using h.eq_of_nhds

def const (A : LineChart E V) (z : Z) : ClearedExpression A (fun _ _ ↦ z) where
  weight := 0
  numerator := fun _ _ ↦ z
  family := AnalyticLineFamily.const _ _
  smooth _ _ := contDiffOn_const
  correct _ _ _ _ _ := by simp

def linear (F : ClearedExpression A f) (L : Z →L[ℝ] H) : ClearedExpression A (fun G x ↦ L (f G x)) where
  weight := F.weight
  numerator := fun y t ↦ L (F.numerator y t)
  family := F.family.linear L
  smooth hΩ hG := L.contDiff.comp_contDiffOn (F.smooth hΩ hG)
  correct hΩ hG hy hx he := by rw [F.correct hΩ hG hy hx he,map_smul]

def bilinear (F : ClearedExpression A f) (G : ClearedExpression A v) (L : Z →L[ℝ] T →L[ℝ] H) :
    ClearedExpression A (fun C x ↦ L (f C x) (v C x)) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ L (F.numerator y t) (G.numerator y t)
  family := (F.family.linear L).applyCLM G.family
  smooth hΩ hC := (L.contDiff.comp_contDiffOn (F.smooth hΩ hC)).clm_apply (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    simp only [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,map_smul,smul_apply,smul_smul,pow_add,mul_comm]

def add (F : ClearedExpression A f) (G : ClearedExpression A g) : ClearedExpression A (fun C x ↦ f C x+g C x) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ A.determinant y t^G.weight • F.numerator y t+A.determinant y t^F.weight • G.numerator y t
  family := ((A.detFamily.pow G.weight).smul F.family).add ((A.detFamily.pow F.weight).smul G.family)
  smooth hΩ hC := (F.smooth hΩ hC).add (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    rw [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,pow_add,smul_add,smul_smul,smul_smul,mul_comm (_^G.weight) (_^F.weight)]

def applyCLM {L : (E → V) → E → (T →L[ℝ] H)} (F : ClearedExpression A L) (G : ClearedExpression A v) :
    ClearedExpression A (fun C x ↦ L C x (v C x)) := F.bilinear G (ContinuousLinearMap.id ℝ (T →L[ℝ] H))

def scale (F : ClearedExpression A f) (c : ℝ) : ClearedExpression A (fun C x ↦ c • f C x) :=
  F.linear (c • ContinuousLinearMap.id ℝ Z)

def derivative (F : ClearedExpression A f) : ClearedExpression A (fun G x ↦ fderiv ℝ (f G) x) := by
  let M := fun y t ↦ A.determinant y t^F.weight
  let MF := A.detFamily.pow F.weight
  let dM := fun y t ↦ fderiv ℝ (fun z ↦ M z t) y
  let dN := fun y t ↦ fderiv ℝ (fun z ↦ F.numerator z t) y
  let N := fun y t ↦ (M y t • dN y t-(dM y t).smulRight (F.numerator y t)).comp (A.adjugate y t)
  refine ⟨F.weight+(F.weight+1),N,((MF.smul (F.family.spatialDerivative A.isOpen)).sub
    ((MF.spatialDerivative A.isOpen).smulRight F.family)).composeCLM A.adjFamily,
    fun hΩ hG ↦ (F.smooth hΩ hG).fderiv_of_isOpen hΩ (by simp),?_⟩
  intro Ω G y t hΩ hG hy hx he
  have hj := A.hasJacobian y hy t
  have hnear : (fun z ↦ F.numerator z t) =ᶠ[𝓝 y] (fun z ↦ M z t • f G (A.position t z)) := by
    filter_upwards [A.isOpen.mem_nhds hy,hj.continuousAt (hΩ.mem_nhds hx),eventually_eventually_nhds.mpr he] with z hz hv heq
    exact F.correct hΩ hG hz hv heq
  have hM : HasFDerivAt (fun z ↦ M z t) (dM y t) y := (((MF.smooth_space t).contDiffAt (A.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (f G) (fderiv ℝ (f G) (A.position t y)) (A.position t y) := (((F.smooth hΩ hG).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdn : dN y t=M y t • (fderiv ℝ (f G) (A.position t y)).comp (A.jacobian y t)+(dM y t).smulRight (f G (A.position t y)) :=
    hnear.fderiv_eq.trans ((hM.smul (hf.comp y hj)).fderiv)
  ext b : 1
  change M y t • (dN y t (A.adjugate y t b))-(dM y t (A.adjugate y t b)) • F.numerator y t=_
  rw [hdn,F.correct hΩ hG hy hx he]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,A.adjIdentity y hy,map_smul,smul_add,smul_smul,pow_add,pow_succ,M]
  module

end ClearedExpression
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T]

abbrev Represented (A : LineChart E V) (f : (E → V) → E → Z) := Nonempty (ClearedExpression A f)

namespace Represented
variable {A : LineChart E V} {f g : (E → V) → E → Z}

theorem congr (H : Represented A f) (he : ∀ C x, f C x=g C x) : Represented A g :=
  (show f=g from funext (fun C ↦ funext (he C))) ▸ H

theorem linear (H : Represented A f) (L : Z →L[ℝ] T) : Represented A (fun C x ↦ L (f C x)) :=
  ⟨H.some.linear L⟩

theorem scale (H : Represented A f) (r : ℝ) : Represented A (fun C x ↦ r • f C x) := ⟨H.some.scale r⟩

theorem add (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x+g C x) :=
  ⟨H.some.add J.some⟩

theorem sub (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x-g C x) :=
  (H.add (J.scale (-1))).congr (by intro C x; simp [sub_eq_add_neg])

theorem applyCLM {L : (E → V) → E → (Z →L[ℝ] T)} (H : Represented A L) (J : Represented A f) :
    Represented A (fun C x ↦ L C x (f C x)) := ⟨H.some.applyCLM J.some⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → (E → V) → E → Z) (H : ∀ i, Represented A (f i)) :
    Represented A (fun C x ↦ ∑ i ∈ s, f i C x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Represented A (fun _ _ ↦ (0:Z)) from ⟨ClearedExpression.const A 0⟩)
  | insert i s hi ih =>
    exact ((H i).add ih).congr (fun C x ↦ (Finset.sum_insert (f := fun i ↦ f i C x) hi).symm)

theorem jet (A : LineChart E V) (n : ℕ) : Represented A (fun C x ↦ iteratedFDeriv ℝ n C x) := by
  induction n with
  | zero =>
    exact ⟨(ClearedExpression.field A).linear (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
    exact ⟨ih.some.derivative.linear (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

theorem evaluate {n : ℕ} {m : (E → V) → E → SpatialForm T Z n} (H : Represented A m)
    (v : Fin n → (E → V) → E → T) (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ m C x (fun i ↦ v i C x)) := by
  induction n with
  | zero =>
    apply (H.linear (continuousMultilinearCurryFin0 ℝ T Z).toContinuousLinearEquiv.toContinuousLinearMap).congr
    intro C x
    change m C x 0=_
    rw [show (0 : Fin 0 → T)=(fun i ↦ v i C x) from Subsingleton.elim _ _]
  | succ n ih =>
    let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ T) Z).toContinuousLinearEquiv.toContinuousLinearMap
    have h := (H.linear curry).applyCLM (hv 0)
    apply (ih h (fun i ↦ v i.succ) (fun i ↦ hv i.succ)).congr
    intro C x
    change (m C x).curryLeft (v 0 C x) (fun i ↦ v i.succ C x)=_
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    exact Fin.cons_self_tail (fun i ↦ v i C x)

theorem symmetricJet (A : LineChart E V) {n : ℕ} (v : Fin n → (E → V) → E → E)
    (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ symmetricPart (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)) := by
  let term := fun (σ : Equiv.Perm (Fin n)) (C : E → V) (x : E) ↦ iteratedFDeriv ℝ n C x (fun i ↦ v (σ i) C x)
  have H (σ : Equiv.Perm (Fin n)) : Represented A (term σ) := (jet A n).evaluate _ (fun i ↦ hv (σ i))
  exact ((sum Finset.univ term H).scale (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹).congr
    (fun C x ↦ (symmetricPart_apply (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)).symm)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Jet
namespace Represented
variable {d : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem cubicProduct {A : LineChart (Space d) (Cubic d)} {c : (Space d → Cubic d) → Space d → Cubic d}
    {u v : (Space d → Cubic d) → Space d → Space d}
    (hc : Represented A c) (hu : Represented A u) (hv : Represented A v) :
    Represented A (fun G x ↦ K (c G x) (u G x) (v G x)) := by
  let L : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hl : Represented A (fun G x ↦ L (c G x)) := Represented.linear («E» := Space d) (V := Cubic d) (Z := Cubic d) (T := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (A := A) (f := c) hc L
  have h₂ := Represented.applyCLM hl hu
  exact Represented.applyCLM h₂ hv

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem quartic (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun G x ↦ obstruction (G x) (fderiv ℝ G x) z) := by
  let F := ClearedExpression.field A
  have C : Represented A (fun G ↦ G) := ⟨F⟩
  have J : Represented A (fun G x ↦ fderiv ℝ G x) := ⟨F.derivative⟩
  have Z : Represented A (fun _ _ ↦ z) := ⟨ClearedExpression.const A z⟩
  have b := cubicProduct C Z Z
  have j := J.applyCLM Z
  have l := cubicProduct C Z (cubicProduct j Z Z)
  have m := cubicProduct (J.applyCLM b) Z Z
  have r := cubicProduct j Z b
  apply (((l.scale 2).add (m.scale 5)).sub (r.scale 4)).congr
  intro G x
  simp only [obstruction,← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem realized (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (tree : Tree) :
    Represented A (fun C x ↦ tree.realize (fieldDerivatives C x) z) := by
  induction tree with
  | direction => exact ⟨ClearedExpression.const A z⟩
  | k u v hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 0) A (fun i C x ↦ ([] : List (Space d)).get i)
    intro i
    exact Fin.elim0 i
  | j a u v ha hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 1) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i; assumption
  | hess a b u v ha hb hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 2) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | third a b c u v ha hb hc hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 3) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | fourth a b c e u v ha hb hc he hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 4) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z,e.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem timePolynomial (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (t : ℝ) (P : TimePolynomial) :
    Represented A (fun C x ↦ value P (Tree.realize (fieldDerivatives C x) z) t) := by
  induction P with
  | nil => exact ⟨ClearedExpression.const A 0⟩
  | cons m ms ih => exact ((realized A z m.tree).scale ((m.coeff:ℝ)*t^m.power)).add ih

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem sixth (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun C x ↦ value affineSixth (Tree.realize (fieldDerivatives C x) z) 0+
      value higherSixth (Tree.realize (fieldDerivatives C x) z) 0) :=
  (timePolynomial A z 0 affineSixth).add (timePolynomial A z 0 higherSixth)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial
namespace EuclideanMidpointRigidity

def PolynomialGerm (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], f =ᶠ[𝓝 0] P.eval

namespace PolynomialGerm

theorem eval_constant_of_bounded (P : ℝ[X]) (M : ℝ) (hb : ∀ t, |P.eval t|≤ M) (t : ℝ) : P.eval t=P.eval 0 := by
  have h : P.natDegree≤0 := by
    by_contra! h
    have hd := natDegree_pos_iff_degree_pos.mp h
    rcases le_total 0 P.leadingCoeff with hp|hn
    · obtain ⟨x,hx⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg hd hp).eventually_gt_atTop M).exists
      exact (not_lt_of_ge ((le_abs_self _).trans (hb x))) hx
    · obtain ⟨x,hx⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos hd hn).eventually_lt_atBot (-M)).exists
      linarith [neg_le_abs (P.eval x),hb x]
  rw [eq_C_of_natDegree_le_zero h,eval_C,eval_C]

end PolynomialGerm
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem inner_slot (c : (Cubic d)) (x y z : (Space d)) : ⟪K c x y,z⟫_ℝ =⟪K c z x,y⟫_ℝ :=
  (cubicEntry_swap₂ c x y z).trans (cubicEntry_swap₁ c x z y)

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def sliceMap (u : (Space d)) : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d)) := (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) u).comp (cubicSubspace d).subtypeL

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem factor_rows {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y o : (Space d)) :
    let B := K c u
    ⟪K (J y) y y,B y⟫_ℝ =0 ∧
    2*⟪K (J y) y y,B o⟫_ℝ +10*jetEntry J (B y) y y o-8*jetEntry J y y (B y) o=0 := by
  have hlast (l x z : (Space d)) : ⟪K (J l) x z,u⟫_ℝ =0 := by rw [inner_slot,hJ,inner_zero_left]
  have hK (x z : (Space d)) : K (0:(Cubic d)) x z=0 := rfl
  have hzero (x : (Space d)) : K c x 0=0 := map_zero _
  have hscalar := congrArg (fun z : (Space d) ↦ ⟪z,u⟫_ℝ) (hQ y)
  simp only [obstruction,inner_add_left,inner_sub_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,
    inner_zero_left,hlast,K_selfAdjoint c y _ u,K_symm c y u] at hscalar
  have hv := row31_zero hQ o y u
  simp only [row31,term,hu,hK,K_symm (J _) y u,hJ,hzero,K_symm c y u,K_selfAdjoint c u _ o,
    inner_zero_left,mul_zero,zero_add,add_zero,sub_zero] at hv
  dsimp only [jetEntry,cubicEntry]
  constructor
  · norm_num at hscalar
    linarith only [hscalar]
  · linarith only [hv]

theorem weighted_killing {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y : (Space d)) :
    directionProfile y (J (K c u y))=0 := by
  obtain ⟨h₁,h₂⟩ := factor_rows hQ hu hJ y y
  rw [jetEntry_swap₂ J y y (K c u y) y] at h₂
  dsimp only [jetEntry,cubicEntry] at h₂
  rw [directionProfile_apply]
  linarith only [h₁,h₂]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem polarize_killing_jet {J : (Space d) →L[ℝ] (Cubic d)} (he : ∀ v, directionProfile v (J v)=0) (h l : (Space d)) :
    directionProfile h (J l)+3*⟪l,K (J h) h h⟫_ℝ =0 := by
  let v := fun t : ℝ ↦ h+t • l
  have hv : HasDerivAt v l 0 := by simpa only [v,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add h
  have h₀ : v 0=h := by simp [v]
  have hd := Horizontal.hasDerivAt_profile (J.hasFDerivAt.comp_hasDerivAt 0 hv) hv
  have hz : HasDerivAt (fun t ↦ directionProfile (v t) (J (v t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ he (v t))
  simpa only [Function.comp_apply,h₀] using hd.unique hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

def symJet (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :=
  jetEntry J w x y z+jetEntry J x w y z+jetEntry J y w x z+jetEntry J z w x y

private theorem rotate (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) : symJet J w x y z=symJet J x y z w := by
  simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem add_first (J : (Space d) →L[ℝ] (Cubic d)) (a b x y z : (Space d)) :
    symJet J (a+b) x y z=symJet J a x y z+symJet J b x y z := by
  simp only [symJet,jetEntry,cubicEntry,map_add,K_add_coeff,K_add_left,inner_add_left]; ring

private theorem add_second (J : (Space d) →L[ℝ] (Cubic d)) (w a b y z : (Space d)) :
    symJet J w (a+b) y z=symJet J w a y z+symJet J w b y z := by
  rw [rotate,add_first,← rotate J w a y z,← rotate J w b y z]

private theorem add_third (J : (Space d) →L[ℝ] (Cubic d)) (w x a b z : (Space d)) :
    symJet J w x (a+b) z=symJet J w x a z+symJet J w x b z := by
  rw [rotate,add_second,← rotate J w x a z,← rotate J w x b z]

private theorem add_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y a b : (Space d)) :
    symJet J w x y (a+b)=symJet J w x y a+symJet J w x y b := by
  rw [rotate,add_third,← rotate J w x y a,← rotate J w x y b]

private theorem swap_middle (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w y x z := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem swap_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w x z y := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

theorem symJet_of_killing {J : (Space d) →L[ℝ] (Cubic d)} (h : ∀ v, directionProfile v (J v)=0) (w x y z : (Space d)) :
    symJet J w x y z=0 := by
  have diag (v : (Space d)) : symJet J w v v v=0 := by
    have hh := polarize_killing_jet h v w
    have hslot : ⟪w,K (J v) v v⟫_ℝ =jetEntry J v w v v := by
      exact (real_inner_comm _ _).trans ((jetEntry_swap₂ J v v v w).trans (jetEntry_swap₁ J v v w v))
    rw [directionProfile_apply,hslot] at hh
    dsimp only [symJet,jetEntry,cubicEntry] at hh ⊢
    linarith only [hh]
  have e := diag (x+y+z)
  have exy := diag (x+y)
  have exz := diag (x+z)
  have eyz := diag (y+z)
  simp only [add_second,add_third,add_last,swap_middle,swap_last] at e exy exz eyz ⊢
  linarith only [e,exy,exz,eyz,diag x,diag y,diag z]

end EuclideanMidpointRigidity.Quartic

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def fixedDirections (C : (Space d) → (Cubic d)) (W : Set (Space d)) : Submodule ℝ (Space d) where
  carrier := {z | ∀ p ∈ W, fderiv ℝ C p z=0 ∧ ∀ l v, K (fderiv ℝ C p l) z v=0}
  zero_mem' := by simp [K]
  add_mem' := by
    intro a b ha hb p hp
    obtain ⟨h₁,h₂⟩ := ha p hp
    obtain ⟨h₃,h₄⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).add_mem h₁ h₃, fun l v ↦ by rw [K_add_left,h₂,h₄,add_zero]⟩
  smul_mem' := by
    intro a b hb p hp
    obtain ⟨h₁,h₂⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).smul_mem a h₁, fun l v ↦ by rw [K_smul_left,h₂,smul_zero]⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Quartic
variable {d : ℕ}

theorem weighted_killing_order {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W)
    (B : (Space d) →L[ℝ] (Space d)) (hk : ∀ p ∈ W, ∀ z, directionProfile z (fderiv ℝ C p (B z))=0)
    {p : (Space d)} (hp : p ∈ W) (v : (Space d)) : directions C [B v,B v,B v,B v] p=0 := by
  have jet (xs : List (Space d)) (z : (Space d)) : directionProfile z (fderiv ℝ (directions C xs) p (B z))=0 := by
    let g := directions C [B z]
    have he : directionProfile z ∘ g =ᶠ[𝓝 p] (fun _ ↦ 0) :=
      (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun q hq ↦ hk q hq z
    have hh := (directions.congr_germ he xs).eq_of_nhds
    rw [directions.zero,directions.linear_map hW (directions.smooth hW hC [B z]) (directionProfile z) xs hp] at hh
    have perm : (B z::xs).Perm (xs++[B z]) := (List.perm_append_singleton _ _).symm
    have eq := directions.perm hW hC perm hp
    rw [directions.append] at eq
    exact (congrArg (directionProfile z) eq).trans hh
  have sym (xs : List (Space d)) (a b c e : (Space d)) :=
    symJet_of_killing (J := (fderiv ℝ (directions C xs) p).comp B) (jet xs) a b c e
  apply (amplitude_eq_zero_iff _).mp
  obtain ⟨z,_,hz,_⟩ := exists_maximizing_direction (directions C [B v,B v,B v,B v] p)
  rw [hz]
  let w := B v
  let q := B z
  have h₁ := sym [w,w,w] v z z z
  have h₂ := sym [q,w,w] v v z z
  have h₃ := sym [q,q,w] v v v z
  have h₄ := sym [q,q,q] v v v v
  have s₁ : directions C (w::q::[w,w]) p=directions C (q::w::[w,w]) p :=
    directions.perm hW hC (List.Perm.swap q w _) hp
  have s₂ : directions C [w,q,q,w] p=directions C [q,q,w,w] p :=
    directions.perm hW hC ((List.Perm.swap q w _).trans ((List.Perm.swap q w _).cons q)) hp
  have s₃ : directions C [w,q,q,q] p=directions C [q,q,q,w] p :=
    directions.perm hW hC (List.perm_append_singleton w [q,q,q]).symm hp
  have val (xs : List (Space d)) (a b c e : (Space d)) :
      jetEntry ((fderiv ℝ (directions C xs) p).comp B) a b c e=cubicEntry (directions C (B a::xs) p) b c e := rfl
  simp only [symJet,val] at h₁ h₂ h₃ h₄
  rw [directionProfile_apply]
  change cubicEntry (directions C [w,w,w,w] p) z z z=0
  simp only [show B v=w from rfl,show B z=q from rfl,s₁,s₂,s₃,cubicEntry_swap₁,cubicEntry_swap₂] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

def cubicTranslate (C : E → V) (w : E) (x : E) (s : ℝ) :=
  C x+s • directions C [w] x+(s^2/2) • directions C [w,w] x+(s^3/6) • directions C [w,w,w] x

theorem cubicTranslate_zero (C : E → V) (w x : E) : cubicTranslate C w x 0=C x := by simp [cubicTranslate]

def cubicTranslateFamily {W : Set E} {C : E → V} (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W) (w : E) :
    AnalyticLineFamily W (cubicTranslate C w) := by
  let j := fun xs : List E ↦ AnalyticLineFamily.spatial (directions.smooth hW hC xs)
  let t := AnalyticLineFamily.time W
  let t₂ := t.map (fun s ↦ s^2/2) ((contDiff_id.pow 2).div_const 2)
  let t₃ := t.map (fun s ↦ s^3/6) ((contDiff_id.pow 3).div_const 6)
  exact (((AnalyticLineFamily.spatial hC).add (t.smul (j [w]))).add (t₂.smul (j [w,w]))).add (t₃.smul (j [w,w,w]))

theorem cubicTranslate_transport {W : Set E} {C : E → V} (hW : IsOpen W) (hc : Convex ℝ W)
    (hC : ContDiffOn ℝ ∞ C W) (w : E) (hz : ∀ x ∈ W, directions C [w,w,w,w] x=0)
    {x : E} {t : ℝ} (hx : x ∈ W) (ht : x+t • w ∈ W) (s : ℝ) :
    cubicTranslate C w (x+t • w) (s-t)=cubicTranslate C w x s := by
  let X := fun a : ℝ ↦ x+a • (t • w)
  let f := fun a : ℝ ↦ s-a*t
  have hX (a : ℝ) (ha : a ∈ Icc 0 1) : X a ∈ W := by
    have h := hc hx ht (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    convert h using 1; dsimp [X]; module
  have hd (a : ℝ) (ha : a ∈ Icc 0 1) (xs : List E) :
      HasDerivAt (fun b ↦ directions C xs (X b)) (t • directions C (w::xs) (X a)) a := by
    have hh := (((directions.smooth hW hC xs).contDiffAt (hW.mem_nhds (hX a ha))).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt X (t • w) a := by simpa [X] using ((hasDerivAt_id a).smul_const (t • w)).const_add x
    simpa only [map_smul,directions,directional,Function.comp_def] using hh.comp_hasDerivAt a hl
  have df (a : ℝ) : HasDerivAt f (-t) a := by
    simpa [f] using ((hasDerivAt_id a).mul_const t).const_sub s
  let G := fun a ↦ cubicTranslate C w (X a) (f a)
  have dG (a : ℝ) (ha : a ∈ Icc 0 1) : HasDerivAt G 0 a := by
    have h₁ := (hd a ha []).add ((df a).smul (hd a ha [w]))
    have h₂ := h₁.add ((((df a).pow 2).div_const 2).smul (hd a ha [w,w]))
    have hh := h₂.add ((((df a).pow 3).div_const 6).smul (hd a ha [w,w,w]))
    convert hh using 1
    · funext b
      rfl
    · rw [hz _ (hX a ha),smul_zero,smul_zero]
      simp only [smul_smul,Pi.pow_apply]
      norm_num; module
  have hh := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn dG)
    (fun a ha ↦ (dG a (Ico_subset_Icc_self ha)).hasDerivWithinAt) 1 (right_mem_Icc.mpr (by norm_num))
  simpa only [G,X,f,one_smul,zero_smul,add_zero,one_mul,zero_mul,sub_zero] using hh

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology Polynomial
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private def translationChart {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W) (w : (Space d)) :
    LineChart (Space d) (Cubic d) where
  domain := W
  isOpen := hW
  position t x := x+t • w
  jacobian _ _ := ContinuousLinearMap.id ℝ (Space d)
  hasJacobian y _ t := (hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • w)
  determinant _ _ := 1
  detFamily := AnalyticLineFamily.const _ 1
  adjugate _ _ := ContinuousLinearMap.id ℝ (Space d)
  adjFamily := AnalyticLineFamily.const _ _
  adjIdentity _ _ _ _ := (one_smul _ _).symm
  field := cubicTranslate C w
  fieldFamily := cubicTranslateFamily hW hC w

def JetScalarAmplitudeLaw : Prop :=
  ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a

theorem polynomial_coordinate_stationary (scalarAmplitude : JetScalarAmplitudeLaw) {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hv : Convex ℝ W)
    (hC : ContDiffOn ℝ ∞ C W) (hQ : MidpointJetEquations W C) (w : (Space d)) (hz : ∀ x ∈ W, directions C [w,w,w,w] x=0)
    {p : (Space d)} (hp : p ∈ W) : fderiv ℝ C p w=0 := by
  let F := cubicTranslate C w
  let A := translationChart hW hC w
  have transport := fun {x : (Space d)} {t : ℝ} (hx : x ∈ W) (ht : x+t • w ∈ W) ↦ cubicTranslate_transport hW hv hC w hz hx ht
  have F₀ (x : (Space d)) : F x 0=C x := cubicTranslate_zero C w x
  have germ (x : (Space d)) (hx : x ∈ W) (t : ℝ) (ht : x+t • w ∈ W) : F x t=C (x+t • w) := by
    have hh := transport hx ht t
    simpa only [sub_self,← show ∀ y s, F y s=cubicTranslate C w y s from fun _ _ ↦ rfl,F₀] using hh.symm
  have small (x : (Space d)) (hx : x ∈ W) : ∀ᶠ t in 𝓝 (0:ℝ), x+t • w ∈ W :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt (hW.mem_nhds (by simpa using hx : x+(0:ℝ) • w ∈ W))
  have extend {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : ((Space d) → (Cubic d)) → (Space d) → Z}
      (R : ClearedExpression A g) (hg : ∀ x ∈ W, g C x=0) (x : (Space d)) (hx : x ∈ W) : ∀ t, R.numerator x t=0 := by
    apply R.family.extend_zero hx
    filter_upwards [small x hx] with t ht
    have near : ∀ᶠ y in 𝓝 x, y+t • w ∈ W := (continuous_id.add continuous_const).continuousAt (hW.mem_nhds ht)
    have he : (fun z ↦ A.field z t) =ᶠ[𝓝 x] C ∘ A.position t :=
      ((show ∀ᶠ z in 𝓝 x, z ∈ W from hW.mem_nhds hx).and near).mono fun y hy ↦ germ y hy.1 t hy.2
    rw [R.correct hW hC hx ht he,hg (A.position t x) ht,smul_zero]
  have localAmp (t : ℝ) : (fun s ↦ amplitude (F p s)) =ᶠ[𝓝 t] (fun _ ↦ amplitude (F p t)) := by
    let V := (fun z : (Space d) ↦ z-t • w) ⁻¹' W
    let G := fun z : (Space d) ↦ F (z-t • w) t
    have hV : IsOpen V := hW.preimage (continuous_id.sub continuous_const)
    have hG : ContDiffOn ℝ ∞ G V := ((cubicTranslateFamily hW hC w).smooth_space t).comp
      ((contDiff_id.sub contDiff_const).contDiffOn) (fun _ h ↦ h)
    have transfer {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : ((Space d) → (Cubic d)) → (Space d) → Z}
        (hR : Represented A g) (hg : ∀ x ∈ W, g C x=0) (z : (Space d)) (hzV : z ∈ V) : g G z=0 := by
      let R := hR.some
      have he (y : (Space d)) : A.field y t=G (A.position t y) := by change F y t=F (y+t • w-t • w) t; rw [add_sub_cancel_right]
      have hm : A.position t (z-t • w)=z := sub_add_cancel _ _
      have hh := R.correct hV hG hzV (hm.symm ▸ hzV) (Eventually.of_forall he)
      rw [extend R hg _ hzV t,hm] at hh
      simpa only [A,translationChart,one_pow,one_smul] using hh.symm
    have eq : MidpointJetEquations V G :=
      ⟨fun z hzV v ↦ transfer (Represented.quartic A v) (fun y hy ↦ hQ.quartic hy v) z hzV,
       fun z hzV v ↦ transfer (Represented.sixth A v) (fun y hy ↦ hQ.sixth hy v) z hzV⟩
    have hpt : p+t • w ∈ V := by change p+t • w-t • w ∈ W; rwa [add_sub_cancel_right]
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpt)
    obtain ⟨b,hb⟩ := scalarAmplitude _ _ _ isOpen_ball (convex_ball _ _).isPreconnected (hG.mono hrV) (eq.mono hrV)
    have hnear : ∀ᶠ s in 𝓝 t, p+s • w ∈ ball (p+t • w) r :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt (ball_mem_nhds _ hr)
    filter_upwards [hnear] with s hs
    have pos : p+s • w-t • w=p+(s-t) • w := by rw [sub_smul]; abel
    have hw := hrV hs
    change p+s • w-t • w ∈ W at hw
    rw [pos] at hw
    have h := transport hp hw s
    change F (p+(s-t) • w) (s-(s-t))=F p s at h
    rw [sub_sub_cancel] at h
    have eqAmp := (hb _ hs).trans (hb _ (mem_ball_self hr)).symm
    change amplitude (F (p+s • w-t • w) t)=amplitude (F (p+t • w-t • w) t) at eqAmp
    rwa [pos,h,add_sub_cancel_right] at eqAmp
  have hd (t : ℝ) : HasDerivAt (fun s ↦ amplitude (F p s)) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq (localAmp t)
  obtain ⟨b,hb⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun {t} _ ↦ (hd t).deriv)
  have same (s : ℝ) : F p s=F p 0 := by
    apply sub_eq_zero.mp
    apply (amplitude_eq_zero_iff _).mp
    obtain ⟨z,hz,he,_⟩ := exists_maximizing_direction (F p s-F p 0)
    let L := directionProfile z
    let P : ℝ[X] := Polynomial.C (L (C p))+Polynomial.X*Polynomial.C (L (directions C [w] p))+
      Polynomial.X^2*Polynomial.C (L (directions C [w,w] p)/2)+Polynomial.X^3*Polynomial.C (L (directions C [w,w,w] p)/6)
    have hP (t : ℝ) : P.eval t=L (F p t) := by simp [P,F,cubicTranslate]; ring
    have hbd (t : ℝ) : |P.eval t|≤ b := by
      rw [hP]
      have hneg : -z ∈ closedBall (0:(Space d)) 1 := by simpa only [mem_closedBall,dist_zero_right,norm_neg] using hz
      have hl := directionProfile_le_amplitude hneg (F p t)
      have hr := directionProfile_le_amplitude hz (F p t)
      rw [hb t (mem_univ _)] at hl hr
      have he' : directionProfile (-z) (F p t)= -L (F p t) := by simp [L,directionProfile_apply,K]
      rw [he'] at hl
      exact abs_le.mpr ⟨by linarith,hr⟩
    rw [he,map_sub,← show L (F p s)=directionProfile z (F p s) from rfl,← show L (F p 0)=directionProfile z (F p 0) from rfl,
      ← hP,← hP,PolynomialGerm.eval_constant_of_bounded P b hbd s,sub_self]
  have he : (fun t : ℝ ↦ C (p+t • w)) =ᶠ[𝓝 0] (fun _ ↦ C p) :=
    (small p hp).mono fun t ht ↦ (germ p hp t ht).symm.trans ((same t).trans (F₀ p))
  have dl : HasDerivAt (fun t : ℝ ↦ p+t • w) w 0 := by simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p
  have hC' := ((hC.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  exact (hC'.comp_hasDerivAt_of_eq 0 dl (by simp)).unique ((hasDerivAt_const (0:ℝ) (C p)).congr_of_eventuallyEq he)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

private theorem scalar_row_rate {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (h : ∀ y, ⟪K (J y) y y,K c u y⟫_ℝ =0) (y l : (Space d)) :
    jetEntry J l y y (K c u y)+2*jetEntry J y y (K c u y) l+jetEntry J y y y (K c u l)=0 := by
  let X := fun t : ℝ ↦ y+t • l
  have dx : HasDerivAt X l 0 := by simpa only [X,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add y
  have h₀ : X 0=y := by simp [X]
  have ht := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dx) dx dx).inner ℝ ((c.val u).hasFDerivAt.comp_hasDerivAt 0 dx)
  have H := ht.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ h (X t)))
  rw [add_comm] at H
  change ⟪K (J l) (X 0) (X 0)+K (J (X 0)) l (X 0)+K (J (X 0)) (X 0) l,K c u (X 0)⟫_ℝ +
    ⟪K (J (X 0)) (X 0) (X 0),K c u l⟫_ℝ =0 at H
  simp only [h₀,inner_add_left] at H
  change jetEntry J l y y (K c u y)+jetEntry J y l y (K c u y)+jetEntry J y y l (K c u y)+jetEntry J y y y (K c u l)=0 at H
  simp only [jetEntry_swap₁,jetEntry_swap₂] at H ⊢
  linarith only [H]

theorem slice_decoupling {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (hQ : ∀ v, obstruction c J v=0)
    (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (hB : ∀ v, J (K c u v)=0) (y l : (Space d)) :
    jetEntry J y y y (K c u l)=0 ∧ jetEntry J l y y (K c u y)=0 := by
  let B := c.val u
  let U := K (J y) y y
  have rate := scalar_row_rate (fun v ↦ (factor_rows hQ hu hJ v v).1) y
  have row (o : (Space d)) : 2*jetEntry J y y y (B o)-8*jetEntry J y y (B y) o=0 := by
    have h := (factor_rows hQ hu hJ y o).2
    change 2*jetEntry J y y y (B o)+10*jetEntry J (B y) y y o-8*jetEntry J y y (B y) o=0 at h
    have he : jetEntry J (B y) y y o=0 := by
      change cubicEntry (J (K c u y)) y y o=0
      rw [hB]; simp [cubicEntry,K]
    simpa only [he,mul_zero,add_zero] using h
  have zero (o : (Space d)) : jetEntry J (B o) y y (B y)=0 := by
    change cubicEntry (J (K c u o)) y y (B y)=0
    rw [hB]; simp [cubicEntry,K]
  have active (o : (Space d)) : jetEntry J y y y (B (B o))=0 := by
    have h := rate (B o)
    change jetEntry J (B o) y y (B y)+2*jetEntry J y y (B y) (B o)+jetEntry J y y y (B (B o))=0 at h
    rw [zero] at h
    linarith only [h,row (B o)]
  have hU : B U=0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact (K_selfAdjoint c u U (B U)).trans (active U)
  have hr (v : (Space d)) : jetEntry J y y y (B v)=0 := by
    change ⟪U,K c u v⟫_ℝ =0
    rw [← K_selfAdjoint c u U v]
    change ⟪B U,v⟫_ℝ =0
    rw [hU,inner_zero_left]
  refine ⟨hr l,?_⟩
  have h := rate l
  change jetEntry J l y y (B y)+2*jetEntry J y y (B y) l+jetEntry J y y y (B l)=0 at h
  change jetEntry J l y y (B y)=0
  linarith only [h,hr l,row l]

theorem square_killing {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (hQ : ∀ v, obstruction c J v=0)
    (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (hB : ∀ v, J (K c u v)=0) (l v : (Space d)) :
    jetEntry J l (K c u v) (K c u v) l=0 := by
  let a := K c u v
  let X := fun t : ℝ ↦ l+t • a
  have dx : HasDerivAt X a 0 := by simpa only [X,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add l
  have h₀ : X 0=l := by simp [X]
  have dt := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dx) dx dx).inner ℝ (hasDerivAt_const (0:ℝ) a)
  have h := dt.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (slice_decoupling hQ hu hJ hB (X t) v).1))
  have ha : J a=0 := hB v
  have hzero (x y : (Space d)) : K (0:(Cubic d)) x y=0 := rfl
  simp only [Function.comp_apply,h₀,ha,hzero,zero_add,inner_zero_right,inner_add_left] at h
  change jetEntry J l a l a+jetEntry J l l a a=0 at h
  change jetEntry J l a a l=0
  simp only [jetEntry_swap₁,jetEntry_swap₂] at h ⊢
  linarith only [h]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private theorem skew_of_diagonal (L : (Space d) →L[ℝ] (Space d)) (h : ∀ v, ⟪L v,v⟫_ℝ =0) (a b : (Space d)) :
    ⟪L a,b⟫_ℝ +⟪L b,a⟫_ℝ =0 := by
  have he := h (a+b)
  simp only [map_add,inner_add_left,inner_add_right,h,zero_add,add_zero] at he
  simpa only [add_comm] using he

theorem parallel_killing_vector {W : Set (Space d)} {N : (Space d) → (Space d)} (hW : IsOpen W) (hN : ContDiffOn ℝ ∞ N W)
    (hk : ∀ x ∈ W, ∀ v, ⟪fderiv ℝ N x v,v⟫_ℝ =0) (ha : ∀ x ∈ W, fderiv ℝ N x (N x)=0)
    {p : (Space d)} (hp : p ∈ W) : fderiv ℝ N p=0 := by
  let J := fderiv ℝ N
  let H := fderiv ℝ J p
  have hn := hN.contDiffAt (hW.mem_nhds hp)
  have hj : HasFDerivAt J H p := ((hn.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym (v w : (Space d)) : H v w=H w v := hn.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) v w
  have hdiag (v a : (Space d)) : ⟪H v a,a⟫_ℝ =0 := by
    let L := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ (Space d) a)
    have he : L ∘ J =ᶠ[𝓝 p] (fun _ ↦ 0) :=
      (show ∀ᶠ x in 𝓝 p, x ∈ W from hW.mem_nhds hp).mono fun x hx ↦ (real_inner_comm _ _).trans (hk x hx a)
    have hz := (L.hasFDerivAt.comp p hj).unique ((hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq he)
    exact (real_inner_comm _ _).trans (DFunLike.congr_fun hz v)
  have hs (v : (Space d)) : H v v=0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let w := H v v
    have h := skew_of_diagonal (H v) (hdiag v) v w
    rw [hsym v w,hdiag,add_zero] at h
    exact h
  have hH (v w : (Space d)) : H v w=0 := by
    have hh := hs (v+w)
    simp only [map_add,add_apply,hs,zero_add,add_zero,← hsym v w] at hh
    have he : (2:ℝ) • H v w=0 := by rwa [two_smul]
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have he : (fun x ↦ J x (N x)) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
    (show ∀ᶠ x in 𝓝 p, x ∈ W from hW.mem_nhds hp).mono fun x hx ↦ ha x hx
  have hz := (hj.clm_apply (hn.differentiableAt (by simp)).hasFDerivAt).unique ((hasFDerivAt_const (0:(Space d)) p).congr_of_eventuallyEq he)
  ext v : 1
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have h := DFunLike.congr_fun hz v
  change J p (J p v)+H v (N p)=0 at h
  rw [hH,add_zero] at h
  have h' := skew_of_diagonal (J p) (hk p hp) v (J p v)
  simpa only [h,inner_zero_left,add_zero] using h'

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Quartic FixedAxis
variable {d : ℕ}

theorem fixed_slice_constant {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hv : IsPreconnected W) (hC : ContDiffOn ℝ ∞ C W)
    {u : (Space d)} (hu : u ∈ fixedDirections C W) {p x : (Space d)} (hp : p ∈ W) (hx : x ∈ W) :
    sliceMap u (C x)=sliceMap u (C p) := by
  let L := sliceMap u
  have hd (y : (Space d)) (hy : y ∈ W) : HasFDerivAt (𝕜 := ℝ) (L ∘ C) 0 y := by
    have h := L.hasFDerivAt.comp y ((hC.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have he : L.comp (fderiv ℝ C y)=0 := by
      ext l v : 2
      exact (hu y hy).2 l v
    rwa [he] at h
  exact hW.is_const_of_fderiv_eq_zero hv (fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt)
    (fun {y} hy ↦ (hd y hy).fderiv) hx hp

private theorem kernel_entry {j : (Cubic d)} (B : (Space d) →L[ℝ] (Space d)) (h : ∀ y, cubicEntry j y y (B y)=0) {z : (Space d)} (hz : B z=0) (v : (Space d)) :
    cubicEntry j z z (B v)=0 := by
  let X := fun t : ℝ ↦ z+t • v
  have dx : HasDerivAt X v 0 := by simpa only [X,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have h₀ : X 0=z := by simp [X]
  have dt := (hasDerivAt_K (hasDerivAt_const (0:ℝ) j) dx dx).inner ℝ (B.hasFDerivAt.comp_hasDerivAt 0 dx)
  have he := dt.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ h (X t)))
  simpa only [Function.comp_apply,h₀,hz,inner_zero_right,add_zero,cubicEntry] using he

theorem fixed_product_from_scalar_amplitude (scalarAmplitude : JetScalarAmplitudeLaw) {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W) (hv : Convex ℝ W) (hC : ContDiffOn ℝ ∞ C W)
    (hQ : MidpointJetEquations W C) {u : (Space d)} (hu : u ∈ fixedDirections C W) {p : (Space d)} (hp : p ∈ W) (v : (Space d)) :
    K (C p) u v ∈ fixedDirections C W := by
  let B := sliceMap u (C p)
  have hB (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : K (C x) u l=B l :=
    DFunLike.congr_fun (fixed_slice_constant hW hv.isPreconnected hC hu hp hx) l
  have hkill (x : (Space d)) (hx : x ∈ W) (y : (Space d)) : directionProfile y (fderiv ℝ C x (B y))=0 :=
    hB x hx y ▸ weighted_killing (hQ.quartic hx) (hu x hx).1 (hu x hx).2 y
  have hsp (x : (Space d)) (hx : x ∈ W) (a : (Space d)) : fderiv ℝ C x (B a)=0 :=
    polynomial_coordinate_stationary scalarAmplitude hW hv hC hQ (B a) (fun _ hy ↦ weighted_killing_order hW hC B hkill hy a) hx
  have hs (x : (Space d)) (hx : x ∈ W) (a : (Space d)) : fderiv ℝ C x (K (C x) u a)=0 := by rw [hB x hx,hsp x hx]
  have sq (x : (Space d)) (hx : x ∈ W) (l a : (Space d)) : K (fderiv ℝ C x l) (B a) (B a)=0 := by
    let b := B a
    let L := (ContinuousLinearMap.apply ℝ (Space d) b).comp (sliceMap b)
    let N := L ∘ C
    have hd (y : (Space d)) (hy : y ∈ W) : fderiv ℝ N y=L.comp (fderiv ℝ C y) :=
      (L.hasFDerivAt.comp y ((hC.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hk (y : (Space d)) (hy : y ∈ W) (w : (Space d)) : ⟪fderiv ℝ N y w,w⟫_ℝ =0 := by
      rw [hd y hy]
      change jetEntry (fderiv ℝ C y) w (B a) (B a) w=0
      rw [← hB y hy]
      exact square_killing (hQ.quartic hy) (hu y hy).1 (hu y hy).2 (hs y hy) w a
    have ha (y : (Space d)) (hy : y ∈ W) : fderiv ℝ N y (N y)=0 := by
      rw [hd y hy]
      change K (fderiv ℝ C y (K (C y) b b)) b b=0
      have eq := hQ.quartic hy b
      have hb : fderiv ℝ C y b=0 := hsp y hy a
      have hzero (v w : (Space d)) : K (0:(Cubic d)) v w=0 := rfl
      simp only [obstruction,hb,hzero,show ∀ v, K (C y) v 0=0 from fun _ ↦ map_zero _,nsmul_zero,zero_add,sub_zero] at eq
      have eq' : (5:ℝ) • K (fderiv ℝ C y (K (C y) b b)) b b=0 := by simpa only [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat] using eq
      exact (smul_eq_zero.mp eq').resolve_left (by norm_num)
    have h := DFunLike.congr_fun (parallel_killing_vector hW (L.contDiff.comp_contDiffOn hC) hk ha hx) l
    rw [hd x hx] at h
    exact h
  intro x hx
  refine ⟨hsp x hx v,?_⟩
  intro l w
  let j := fderiv ℝ C x l
  have pair (a b : (Space d)) : K j (B a) (B b)=0 := by
    have h := sq x hx l (a+b)
    simp only [map_add,K_add_left,K_add_right,sq x hx l,zero_add,add_zero,K_symm _ (B b) (B a)] at h
    have hh : (2:ℝ) • K j (B a) (B b)=0 := by rwa [two_smul]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hc (y : (Space d)) : cubicEntry j y y (B y)=0 := by
    rw [← hB x hx]
    exact (slice_decoupling (hQ.quartic hx) (hu x hx).1 (hu x hx).2 (hs x hx) y l).2
  have diag (y : (Space d)) : ⟪K j (B v) y,y⟫_ℝ =0 := by
    obtain ⟨_,⟨a,rfl⟩,z,hz,he⟩ := B.toLinearMap.range.exists_add_mem_mem_orthogonal y
    have hk : B z=0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have h := (Submodule.mem_orthogonal _ _).mp hz (B (B z)) ⟨B z,rfl⟩
      exact (K_selfAdjoint (C p) u (B z) z).symm.trans h
    have hzz : ⟪K j (B v) z,z⟫_ℝ =0 := (inner_slot j z z (B v)).symm.trans (kernel_entry B hc hk v)
    have hza : ⟪K j (B v) z,B a⟫_ℝ =0 := by rw [K_selfAdjoint,pair,inner_zero_right]
    change y=B a+z at he
    rw [he,K_add_right,pair,zero_add,inner_add_right,hza,hzz,add_zero]
  have h := diag (w+K j (B v) w)
  let n := K j (B v) w
  change ⟪K j (B v) (w+n),w+n⟫_ℝ =0 at h
  rw [K_add_right,inner_add_left,inner_add_right,inner_add_right,diag,diag,zero_add,add_zero,
    K_selfAdjoint j (B v) n w] at h
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪n,n⟫_ℝ =0
  change ⟪n,n⟫_ℝ +⟪n,n⟫_ℝ =0 at h
  linarith only [h]

end EuclideanMidpointRigidity

end
end

