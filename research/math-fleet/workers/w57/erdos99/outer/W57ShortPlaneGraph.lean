import W57ShortEdges
import Reduction.Core01

/-! The drawing uses the plane-graph interface from Naveen Stewart's Erdős 99
development, preserved in the pinned Reduction.Core01. -/

open Set Metric EstablishedExternalResults
open scoped Classical
namespace W57.ShortEdges

/-- Every subset of the straight edges of length strictly less than √2 in a
one-separated planar set is a plane graph in the pinned Euler development. -/
theorem isPlaneGraph_of_short {X : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (sep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (edges : ∀ a b, s(a,b) ∈ E → a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ dist a b^2 < 2) :
    IsPlaneGraph X E where
  mem_V e he v hv := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (edges _ _ he).1
      · exact (edges _ _ he).2.1
  not_diag e he := by
    induction e using Sym2.ind with
    | _ a b => exact fun h => (edges a b he).2.2.1 (Sym2.mk_isDiag_iff.mp h)
  vertex_mem e he v hv hz := by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,_,hshort⟩ := edges a b he
      by_contra hn
      rw [Sym2.mem_iff,not_or] at hn
      exact no_third (by nlinarith [sq_nonneg (dist a b-2)]) (sep a ha v hv (Ne.symm hn.1))
        (sep v hv b hb hn.2) hz
  inter e he f hf hne z hz hz' := by
    induction e using Sym2.ind with | _ a b =>
    induction f using Sym2.ind with | _ c d =>
    obtain ⟨ha,hb,hab,h₁⟩ := edges a b he
    obtain ⟨hc,hd,hcd,h₂⟩ := edges c d hf
    rw [edgeSeg_mk] at hz hz'
    have h₁' : dist a b < 2 := by nlinarith [sq_nonneg (dist a b-2)]
    have h₂' : dist c d < 2 := by nlinarith [sq_nonneg (dist c d-2)]
    by_cases hac : a=c
    · subst c
      have hbd : b ≠ d := fun h => hne (by rw [h])
      rw [common_vertex (sep _ ha _ hb hab) (sep _ ha _ hd hcd) (sep _ hb _ hd hbd) h₁' h₂' hz hz']
      exact Sym2.mem_mk_left _ _
    by_cases had : a=d
    · subst d
      have hbc : b ≠ c := fun h => hne (by rw [h,Sym2.eq_swap])
      rw [segment_symm] at hz'
      rw [dist_comm] at h₂'
      rw [common_vertex (sep _ ha _ hb hab) (sep _ ha _ hc hac) (sep _ hb _ hc hbc) h₁' h₂' hz hz']
      exact Sym2.mem_mk_left _ _
    by_cases hbc : b=c
    · subst c
      rw [segment_symm] at hz
      rw [dist_comm] at h₁'
      rw [common_vertex (sep _ hb _ ha hab.symm) (sep _ hb _ hd hcd) (sep _ ha _ hd had) h₁' h₂' hz hz']
      exact Sym2.mem_mk_right _ _
    by_cases hbd : b=d
    · subst d
      rw [segment_symm] at hz hz'
      rw [dist_comm] at h₁' h₂'
      rw [common_vertex (sep _ hb _ ha hab.symm) (sep _ hb _ hc hbc) (sep _ ha _ hc hac) h₁' h₂' hz hz']
      exact Sym2.mem_mk_right _ _
    exact ((Set.disjoint_left.mp (disjoint_segments (by linarith only [h₁,h₂])
      (sep _ ha _ hc hac) (sep _ ha _ hd had) (sep _ hb _ hc hbc) (sep _ hb _ hd hbd))) hz hz').elim

#print axioms isPlaneGraph_of_short
end W57.ShortEdges
