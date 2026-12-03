
namespace FleetResearchReplay

theorem h3_bounds (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Erdos1013.h3 k ∧ Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1) :=
  Erdos1013Ratio.bounds k hk

theorem h3_attained (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = k :=
  Nat.sInf_mem (Erdos1013Ratio.exists_witness k hk)

end FleetResearchReplay
