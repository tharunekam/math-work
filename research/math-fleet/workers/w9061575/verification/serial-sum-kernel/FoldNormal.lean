import FoldRank

namespace A257926Finite.Legendre.FoldNormal

/-- Add one ordinary arithmetic tile to a separately proved cumulative prefix. -/
theorem extend {x s u : ℕ} (n v : ℕ) (prev : FoldRank.Packet x 0 s u)
    (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
      FoldRank.collect (fun j => FoldRank.eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) :
    FoldRank.Packet x 0 (s+n) (u+v) := by
  have next : FoldRank.Packet x s n v := FoldRank.tested h
  exact FoldRank.combine prev (by simpa only [Nat.zero_add] using next)

end A257926Finite.Legendre.FoldNormal
