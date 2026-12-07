import GhostH1Assembly
import GhostStageRace

noncomputable section
namespace WastlundGhostH1Result

/-- The physical random-assignment integral satisfies the cleared
triangular recurrence, for every feasible rectangular board and throughout
the proposed open disk. No finite-rate or limit hypothesis is assumed. -/
theorem result : WastlundGhostH1Assembly.H1 := by
  apply WastlundGhostH1Assembly.fromRates
  intro k m n hk hm hn z hz j d hj hd h hh
  exact WastlundGhostStageRace.succ (hj.trans hm)
    (show j ≤ n-k+j by omega) (⟨0,Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z d
    (WastlundGhostBoardStages.stageTilt hj hm hn z hz) hh

end WastlundGhostH1Result
