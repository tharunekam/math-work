import FiniteFive
import FivePairs
import H4Prefix
import AllowedCounts

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1.H4 := by
  classical
  apply Erdos28.FinsetCollision.H4_of_lower_prefix
  intro T bound h0 h1 hk _hmax cov cap
  apply Erdos28.FiniteFive.contradiction_of_accounts
    Erdos28.FiveRows.feature Erdos28.FiveRows.pair_bound T bound hk _ cap
  intro s hs
  obtain ⟨hr, covered, evenCount, lowerEdge, upperEdge⟩ :=
    Erdos28.FinsetCollision.allowed_count T bound cov cap s hs
  obtain ⟨rz, ro, rt⟩ := Erdos28.FinsetCollision.initial_counts T h0 h1
  unfold Erdos28.FiveRows.allowed
  apply decide_eq_true
  refine ⟨hr, ?_, ?_, lowerEdge, upperEdge, ?_, ?_, ?_⟩
  · by_cases hh : s ≤ 328
    · exact Or.inr (covered hh)
    · exact Or.inl (by omega)
  · by_cases hh : s % 2 = 0
    · exact Or.inl hh
    · exact Or.inr (evenCount (by omega))
  · by_cases hh : s = 0
    · exact Or.inr (by simpa [hh] using rz)
    · exact Or.inl hh
  · by_cases hh : s = 1
    · exact Or.inr (by simpa [hh] using ro)
    · exact Or.inl hh
  · by_cases hh : s = 2
    · exact Or.inr (by simpa [hh] using rt)
    · exact Or.inl hh
