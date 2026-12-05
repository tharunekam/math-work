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

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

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

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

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


noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
def JetScalarAmplitudeLaw : Prop :=
  ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a


end EuclideanMidpointRigidity
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor)
open EuclideanMidpointRigidity (Cubic)
namespace MidpointCatalogBridge.FixedProduct
private theorem linear_readout_calculus {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (read : F → G) (hadd : ∀ x y, read (x+y) = read x + read y)
    (hsmul : ∀ (a : ℝ) x, read (a • x) = a • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) {Ω : Set V} {C : V → F} (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ read (C q)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : V, read (fderiv ℝ C y v) = fderiv ℝ (fun q ↦ read (C q)) y v := by
  let A : F →ₗ[ℝ] G := { toFun := read, map_add' := hadd, map_smul' := hsmul }
  let L := A.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)
  refine ⟨L.contDiff.comp_contDiffOn smooth, ?_⟩
  intro y near v
  have hy := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (L.hasFDerivAt.comp y hy).fderiv.symm v

theorem cubic_readout {n d : ℕ} {Ω : Set (Space n)} {C : Space n → Cubic d}
    (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : Space n,
      ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) =
        fderiv ℝ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) y v :=
  @linear_readout_calculus (Space n) (Cubic d) (ConnectionTensor d) _ _
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) Ω C smooth



end MidpointCatalogBridge.FixedProduct
end

noncomputable section
open Set
open scoped ContDiff
namespace MidpointCatalogJets

/-- Symmetrized spatial derivative at a list of directions. -/
def symmetricJet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V) (p : E) (dirs : List E) : V :=
  (Fintype.card (Equiv.Perm (Fin dirs.length)) : ℝ)⁻¹ •
    ∑ π : Equiv.Perm (Fin dirs.length), iteratedFDeriv ℝ dirs.length F p (dirs.get ∘ π)

/-- Sixth-order vector for the four operation arities in the midpoint expansion. -/
def sixthValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (node : List E → E → E → E) (h : E) : E :=
  let opK := node []
  let opJ := fun p ↦ node [p]
  let opH := fun p q ↦ node [p,q]
  let opT := fun p q r ↦ node [p,q,r]
  let affineRows : List (ℚ × E) :=
    let k := opK h h
    let l := opK h k
    let m := opK h l
    let n := opK k k
    let L := opK h
    let U := opJ h k h
    let V := opJ k h h
    let T := opJ h h h
    [
      (-12,L (L (L T))), (16,L (L U)), (-26,L (L V)),
      (2,L (opK k T)), (4,L (opJ h l h)), (12,L (opJ h k k)),
      (-18,L (opJ k k h)), (-6,L (opJ l h h)),
      (12,opK k (L T)), (-16,opK k U), (26,opK k V), (-12,opK l T),
      (24,opJ h m h), (-8,opJ h n h), (-4,opJ h l k),
      (-32,opJ k l h), (9,opJ k k k), (12,opJ l k h),
      (-22,opJ m h h), (14,opJ n h h)]
  let higherRows : List (ℚ × E) :=
    let k := opK h h
    let U := opJ h h h
    let V := opH h h h h
    let W := opT h h h h h
    [
      (1/90,opK h W), (-1/45,opJ h h V), (7/180,opJ V h h),
      (-1/180,opH h h h U), (1/60,opH h U h h),
      (-1/45,opT h h h h k), (1/40,opT h h k h h)]

  ((1 / 180 : ℚ) : ℝ) • (affineRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
    (higherRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum

def sixthTensor {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (p h : OMA.S_arxiv_2609_07551.Space d) : OMA.S_arxiv_2609_07551.Space d :=
  sixthValue (fun dirs u v ↦ symmetricJet B p dirs u v) h

end MidpointCatalogJets
end
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K MidpointJetEquations amplitude directionProfile_apply
  JetScalarAmplitudeLaw cubicNormedAddCommGroup cubicNormedSpace)
namespace MidpointCatalogJets

def quarticTensor {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) : Space d :=
  2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h -
    4 • (fderiv ℝ B p h) h (B p h h)

/-- The universal scalar amplitude law stated with the catalog's unbundled tensors. -/
def RawScalarJetAmplitudeLaw : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsPreconnected Ω → ContDiffOn ℝ ∞ B Ω → (∀ p ∈ Ω, CubicSymmetric (B p)) →
    (∀ p ∈ Ω, ∀ h : Space d, quarticTensor B p h = 0) →
    (∀ p ∈ Ω, ∀ h : Space d, sixthTensor B p h = 0) →
    ∃ a : ℝ, ∀ p ∈ Ω, sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) = a

private def boundedReadout {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (read : F → G)
    (add : ∀ x y, read (x+y) = read x + read y)
    (smul : ∀ (r : ℝ) x, read (r • x) = r • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) : F →L[ℝ] G :=
  let L : F →ₗ[ℝ] G := { toFun := read, map_add' := add, map_smul' := smul }
  L.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)

private def tensorMap (d : ℕ) : Cubic d →L[ℝ] ConnectionTensor d :=
  @boundedReadout (Cubic d) (ConnectionTensor d) (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

theorem native_scalar_law_of_readout (raw : RawScalarJetAmplitudeLaw)
    (sixth : ∀ {d : ℕ} (F : Space d → Cubic d) (p h : Space d), ContDiffAt ℝ ∞ F p →
      EuclideanMidpointRigidity.Jet.value EuclideanMidpointRigidity.Jet.affineSixth
        (EuclideanMidpointRigidity.Jet.Tree.realize (EuclideanMidpointRigidity.Jet.fieldDerivatives F p) h) 0 +
      EuclideanMidpointRigidity.Jet.value EuclideanMidpointRigidity.Jet.higherSixth
        (EuclideanMidpointRigidity.Jet.Tree.realize (EuclideanMidpointRigidity.Jet.fieldDerivatives F p) h) 0 =
        sixthTensor (tensorMap d ∘ F) p h) : JetScalarAmplitudeLaw := by
  intro d Ω F hΩ connected smooth jets
  let L := tensorMap d
  let B : Space d → ConnectionTensor d := L ∘ F
  have read (c : Cubic d) : L c = c.val := rfl
  have smoothB : ContDiffOn ℝ ∞ B Ω :=
    (MidpointCatalogBridge.FixedProduct.cubic_readout smooth).1
  have coeff (p : Space d) (hp : p ∈ Ω) (v : Space d) :
      fderiv ℝ B p v = (fderiv ℝ F p v : Cubic d).val :=
    ((MidpointCatalogBridge.FixedProduct.cubic_readout smooth).2 p (hΩ.mem_nhds hp) v).symm
  have sym (p : Space d) (_ : p ∈ Ω) : CubicSymmetric (B p) := by
    intro u v w
    change ⟪K (F p) u v,w⟫_ℝ = ⟪K (F p) v u,w⟫_ℝ ∧
      ⟪K (F p) u v,w⟫_ℝ = ⟪K (F p) u w,v⟫_ℝ
    exact ⟨congrArg (fun a : Space d ↦ ⟪a,w⟫_ℝ) ((F p).property.1 u v),
      ((F p).property.2 u v w).trans (real_inner_comm _ _)⟩
  have fourth (p : Space d) (hp : p ∈ Ω) (h : Space d) : quarticTensor B p h = 0 := by
    simp only [quarticTensor, coeff p hp]
    exact jets.quartic hp h
  have sixthB (p : Space d) (hp : p ∈ Ω) (h : Space d) : sixthTensor B p h = 0 :=
    (sixth F p h (smooth.contDiffAt (hΩ.mem_nhds hp))).symm.trans (jets.sixth hp h)
  obtain ⟨a, height⟩ := raw d Ω B hΩ connected smoothB sym fourth sixthB
  refine ⟨a, ?_⟩
  intro p hp
  have level : amplitude (F p) = sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, K, B, Function.comp_apply, read]
  exact level.trans (height p hp)


#print axioms native_scalar_law_of_readout
end MidpointCatalogJets
end
