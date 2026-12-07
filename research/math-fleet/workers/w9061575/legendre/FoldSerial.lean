import FoldStrict

namespace A257926Finite.Legendre.FoldSerial

/-- Extend an already established prefix by one checked scalar interval.
Both totals remain numerals in the next theorem's type. -/
theorem extend {x s u : ℕ} (n v : ℕ) (prev : FoldRank.Packet x 0 s u)
    (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
      FoldStrict.collect (fun j => FoldStrict.eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) :
    FoldRank.Packet x 0 (s+n) (u+v) := by
  have next : FoldRank.Packet x s n v := FoldStrict.tested h
  exact FoldRank.combine prev (by simpa only [Nat.zero_add] using next)

end A257926Finite.Legendre.FoldSerial
