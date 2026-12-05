module
prelude
public import Optimal15RootedBase

@[expose] public section
namespace Erdos41.Optimal15Rooted

theorem allBits_mono {p q : Nat → Bool} (h : ∀ i, p i=true → q i=true)
    (d lo m : Nat) (hp : FrontierSearch.allBits p d lo m=true) :
    FrontierSearch.allBits q d lo m=true := by
  induction d generalizing lo m with
  | zero =>
    by_cases hz : m=0
    · simp [FrontierSearch.allBits,hz]
    · simpa [FrontierSearch.allBits,hz] using h lo (by simpa [FrontierSearch.allBits,hz] using hp)
  | succ d ih =>
    by_cases hz : m=0
    · simp [FrontierSearch.allBits,hz]
    · simp only [FrontierSearch.allBits,hz,if_false,Bool.and_eq_true_iff] at hp ⊢
      exact ⟨ih _ _ hp.1, ih _ _ hp.2⟩

end Erdos41.Optimal15Rooted
