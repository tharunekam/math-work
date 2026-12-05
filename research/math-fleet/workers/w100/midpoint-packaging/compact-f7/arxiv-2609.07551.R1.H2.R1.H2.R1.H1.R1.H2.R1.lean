import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1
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

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Polynomial
open OMA.S_arxiv_2609_07551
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

def quarticTensor {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) : Space d :=
  2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h -
    4 • (fderiv ℝ B p h) h (B p h h)

end MidpointCatalogJets

namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1_H2_R1
open MidpointCatalogJets

/-- Each point of a polynomial tensor path has a neighborhood on which the path
is the restriction of a smooth symmetric field satisfying the two midpoint jet identities. -/
def HasJetNeighborhoods {d : ℕ} (p w : Space d) (P : ℝ → ConnectionTensor d) : Prop :=
  ∀ t : ℝ, ∃ (U : Set (Space d)) (G : Space d → ConnectionTensor d),
    IsOpen U ∧ IsPreconnected U ∧ ContDiffOn ℝ ∞ G U ∧
    (∀ y ∈ U, CubicSymmetric (G y)) ∧
    (∀ y ∈ U, ∀ h : Space d, quarticTensor G y h = 0) ∧
    (∀ y ∈ U, ∀ h : Space d, sixthTensor G y h = 0) ∧
    ∀ᶠ s in 𝓝 t, p+s • w ∈ U ∧ G (p+s • w) = P s

/-- Vanishing of the fourth derivative constructs a global polynomial extension of
the line germ. The translated tensors satisfy the jet equations at every real parameter. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → ∀ (p : Space d) (s : ℝ), 0 < s → ball p s ⊆ Ω →
    ∀ w : Space d, (∀ q ∈ ball p s,
      let D := fun (F : Space d → ConnectionTensor d) (x : Space d) ↦ fderiv ℝ F x w
      D (D (D (D B))) q = 0) → ∀ q ∈ ball p s, ∃ P : ℝ → ConnectionTensor d,
      (∀ᶠ t in 𝓝 (0:ℝ), P t = B (q+t • w)) ∧
      (∀ z : Space d, ∃ f : ℝ[X], ∀ t, f.eval t = inner ℝ (P t z z) z) ∧
      HasJetNeighborhoods q w P

/-- A polynomial tensor path with local jet neighborhoods has constant value on the real line. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p w : Space d) (P : ℝ → ConnectionTensor d),
    (∀ z : Space d, ∃ f : ℝ[X], ∀ t, f.eval t = inner ℝ (P t z z) z) →
    HasJetNeighborhoods p w P → ∀ t, P t = P 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro extend rigid d Ω B hΩ smooth symmetric midpoint p s hs sub w fourth q hq
  obtain ⟨P, fit, polynomial, neighborhoods⟩ :=
    extend d Ω B hΩ smooth symmetric midpoint p s hs sub w fourth q hq
  have same := rigid d q w P polynomial neighborhoods
  have atZero : P 0 = B q := by simpa using fit.self_of_nhds
  have localLine : (fun t : ℝ ↦ B (q+t • w)) =ᶠ[𝓝 0] fun _ ↦ B q :=
    fit.mono fun t ht ↦ ht.symm.trans ((same t).trans atZero)
  have dl : HasDerivAt (fun t : ℝ ↦ q+t • w) w 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add q
  have hd := ((smooth.contDiffAt (hΩ.mem_nhds (sub hq))).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 dl (by simp)).unique
    ((hasDerivAt_const (0:ℝ) (B q)).congr_of_eventuallyEq localLine)

end OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1_H2_R1
end
