import W390SevenStats

namespace W390SevenStats

/-- Each kernel decision covers 1024 consecutive 15-bit links. -/
def linkBlock (h chunk : ℕ) : Bool :=
  (List.range 1024).all fun r =>
    let l := 1024 * chunk + r
    !(linkEligible h l) || decide (0 ≤ sevenWeight h l)

theorem extension_of_blocks {h l : ℕ} (blocks : ∀ i : Fin 32, linkBlock h i.val = true)
    (bound : l < 2^15) (ok : linkEligible h l = true) : 0 ≤ sevenWeight h l := by
  have lim : l / 1024 < 32 := by
    change l < 32768 at bound
    omega
  have chunk := blocks ⟨l / 1024, lim⟩
  have tab := List.all_eq_true.mp chunk (l % 1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : 1024 * (l / 1024) + l % 1024 = l := by omega
  change (!(linkEligible h (1024 * (l / 1024) + l % 1024)) ||
    decide (0 ≤ sevenWeight h (1024 * (l / 1024) + l % 1024))) = true at tab
  rw [reconstruct] at tab
  simpa [ok] using tab

end W390SevenStats
