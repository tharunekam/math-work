import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R2
import RegularToSRG

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1 := by
  intro k hk hkEven G inst hreg
  have hSRG := OMA.regularToSRG G (by simp) hreg
  have hEvenOrder : Even (k + 2) := hkEven.add ⟨1, rfl⟩
  exact OMA.R_arxiv_1810_06660_R2.srg_multipartite_colorable
    G hSRG hk (by omega) hEvenOrder rfl
