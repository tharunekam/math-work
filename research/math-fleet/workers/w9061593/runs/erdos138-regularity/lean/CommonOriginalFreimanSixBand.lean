import CommonTranslatedOriginalBand
import ManySeparatingOriginalProbes
import SelectedVectorBandFreiman

open scoped BigOperators Pointwise
open Finset Classical
open OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

/-- One common output form and intercept produce genuine Freiman-six functions
on the entire selected physical projections. The filtration uses only the
original marked atoms, and at most the stated relative contamination survives. -/
theorem common_original_freiman_six_band {H G I : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] [Fintype I] {p : ℕ} [Fact p.Prime] (D : Finset H)
    (C : H → Finset (G × (I → ZMod p))) (Y : H → G × (I → ZMod p) → ℝ)
    {N L : ℕ} (short : L ≤ p) (lp : 0 < L) (scale : 4*N*(24*L+1) ≤ p)
    (count : ∀ h, (horizontalFiber (6 • C h-6 • C h) 0).card ≤ N)
    {ε : ℝ} (ep : 0 < ε) (np : ∀ h ∈ D, ∀ x, 0 ≤ Y h x)
    (one : ∀ h ∈ D, (∑ x, Y h x)=1)
    (loss : ∀ h ∈ D, (∑ x, if x ∈ C h then 0 else Y h x) ≤ ε) :
    let W := scalarWindow p L
    let κ := (L:ℝ)/p
    ∃ (a : I → ZMod p) (b : ZMod p) (B : Finset H), B ⊆ D ∧ 3*κ*(D.card:ℝ)/8 ≤ B.card ∧
      ∀ h ∈ B,
        let k (x : G × (I → ZMod p)) := bandTriangle W (markProbeEval a x.2-b)
        let mass := ∑ x, Y h x*k x
        let S := (C h).filter (fun x => 0 < k x)
        κ/4 ≤ mass ∧ (∑ x, (if x ∈ C h then 0 else Y h x)*k x) ≤ 8*ε*mass ∧
          ∃ f : G → (I → ZMod p), IsAddFreimanHom 6 (S.image Prod.fst : Set G) Set.univ f ∧
            ∀ x ∈ S, f x.1=x.2 := by
  classical
  intro W κ
  let Q := W-W
  let V (h : H) := horizontalFiber (6 • C h-6 • C h) 0
  have forms (h : H) := many_separating_original_probes (V h) N L (count h) scale
  let A (h : H) := Classical.choose (forms h)
  have aStats (h : H) := Classical.choose_spec (forms h)
  have card : W.card=L := scalar_window_size short
  have live : W.Nonempty := card_pos.mp (by simpa only [card] using lp)
  let outside (h : H) (x : G × (I → ZMod p)) := if x ∈ C h then 0 else Y h x
  have op (h : H) (hh : h ∈ D) (x : G × (I → ZMod p)) : 0 ≤ outside h x := by
    dsimp only [outside]
    split_ifs
    · exact le_rfl
    · exact np h hh x
  let label (a : I → ZMod p) (x : G × (I → ZMod p)) := markProbeEval a x.2
  obtain ⟨a,b,B,sub,size,row⟩ :=
    common_translated_original_band D W live A Y outside label ep np op one loss
      (fun h _ => (aStats h).1)
  refine ⟨a,b,B,sub,?_,?_⟩
  · simpa only [κ,ZMod.card,card] using size
  · intro h hh
    intro k mass S
    obtain ⟨ha,hMass,hBad⟩ := row h hh
    refine ⟨by simpa only [κ,k,mass,label,ZMod.card,card] using hMass,hBad,?_⟩
    apply separated_original_band_freiman (n := 5) (C h) S (filter_subset _ _) (markProbeEval a) b Q
    · intro x hx
      exact band_triangle_support W (mem_filter.mp hx).2
    · exact (aStats h).2 a ha

end E138Regularity.PhysicalProbeSampling
