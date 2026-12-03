import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

theorem OMA.regularToSRG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card V = k + 2) (hreg : G.IsRegularOfDegree k) :
    G.IsSRGWith (k + 2) k (k - 2) k := by
  have hone : Gᶜ.IsRegularOfDegree 1 := by
    have h := hreg.compl
    rwa [hcard, show k + 2 - 1 - k = 1 by omega] at h
  have hcommon {u v : V} (huv : u ≠ v) :
      Fintype.card (Gᶜ.commonNeighbors u v) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨huw, hvw⟩ := Gᶜ.mem_commonNeighbors.mp hw
    have hsize : (Gᶜ.neighborFinset w).card ≤ 1 := (hone w).le
    exact huv (Finset.card_le_one_iff.mp hsize
      ((Gᶜ.mem_neighborFinset w u).mpr huw.symm)
      ((Gᶜ.mem_neighborFinset w v).mpr hvw.symm))
  have hs : Gᶜ.IsSRGWith (k + 2) 1 0 0 :=
    ⟨hcard, hone, fun _ _ h => hcommon h.ne, fun _ _ h _ => hcommon h⟩
  have h := hs.compl
  simpa only [compl_compl, Nat.mul_one, Nat.sub_zero,
    show k + 2 - 1 - 1 = k by omega, Nat.add_sub_cancel] using h

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1 := by
  intro k hk hkEven G inst hreg
  have hSRG := OMA.regularToSRG G (by simp) hreg
  have hEvenOrder : Even (k + 2) := hkEven.add ⟨1, rfl⟩
  exact OMA.R_arxiv_1810_06660_R2.srg_multipartite_colorable
    G hSRG hk (by omega) hEvenOrder rfl
