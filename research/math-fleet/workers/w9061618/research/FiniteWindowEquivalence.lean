import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1
import NormalizeDensity

namespace DenseSidon

/-- Every genuine solution supplies all finite Sidon witnesses with uniform
thresholds and constant one. The finite-window condition is therefore
equivalent to the parent, after the compactness theorem is discharged. -/
theorem finite_windows_of_solution (s : OMA.R_Erdos39_erdos_39_R3.H2) :
    OMA.R_Erdos39_erdos_39_R3_H2_R1.H2 := by
  classical
  obtain ⟨A,_,sidon,bounds⟩ := s
  let D (N : ℕ) := (Set.Icc 1 N ∩ A).ncard
  have norm := remove_constant D bounds
  let T (k : ℕ) := if h : 2<k then Classical.choose (norm k h) else 0
  refine ⟨T,?_⟩
  intro m
  let S := (Finset.Icc 1 m).filter (·∈A)
  have member {x : ℕ} : x∈S ↔ (1≤x ∧ x≤m) ∧ x∈A := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨S,fun x hx => Finset.mem_Icc.mpr (member.mp hx).1,?_,?_⟩
  · intro a ha b hb c hc d hd eq
    exact sidon _ (member.mp ha).2 _ (member.mp hb).2 _ (member.mp hc).2 _ (member.mp hd).2 eq
  · intro k N hk _ hn below
    have small : Classical.choose (norm k hk)≤N := by simpa [T,hk] using hn
    have same : Set.Icc 1 N ∩ (S : Set ℕ)=Set.Icc 1 N ∩ A := by
      ext t
      constructor
      · rintro ⟨ht,hS⟩
        exact ⟨ht,(member.mp hS).2⟩
      · rintro ⟨ht,hA⟩
        exact ⟨ht,member.mpr ⟨⟨ht.1,ht.2.trans below⟩,hA⟩⟩
    rw [same]
    exact Classical.choose_spec (norm k hk) N small

theorem finite_windows_iff (compact : OMA.R_Erdos39_erdos_39_R3_H2_R1.H1) :
    OMA.R_Erdos39_erdos_39_R3_H2_R1.H2 ↔ OMA.R_Erdos39_erdos_39_R3.H2 :=
  ⟨OMA.R_Erdos39_erdos_39_R3_H2_R1.main compact,finite_windows_of_solution⟩

end DenseSidon
#print axioms DenseSidon.finite_windows_of_solution
#print axioms DenseSidon.finite_windows_iff
