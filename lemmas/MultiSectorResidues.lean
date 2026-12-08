import Init

/-! Arithmetic of the index 702 for the dyadic deficit table. -/
namespace MultiSectorResidues

/-- The inverse congruence to `w + 4021*d = 702*b`. -/
theorem residue {d b w : Nat} (h : w + 4021*d = 702*b) :
    (419*w)%702 = d%702 := by
  have h' : 419*w + (2400*d)*702 = d + (419*b)*702 := by omega
  calc
    _ = (419*w + (2400*d)*702)%702 := by omega
    _ = (d + (419*b)*702)%702 := congrArg (· % 702) h'
    _ = _ := by omega

theorem cost_le {d b w : Nat} (h : w + 4021*d = 702*b) :
    (419*w)%702 ≤ d := (residue h) ▸ Nat.mod_le d 702

/-- The first totals of weight 16 are 386, 1088, 1790 and 2492.
The smaller power estimate through 1790 therefore suffices up to 2491. -/
theorem low_budget {d b w : Nat} (h : w + 4021*d = 702*b)
    (h₁ : w ≤ 16) (h₂ : d ≤ 1790 → w ≤ 15) (h₃ : d < 2492) : w ≤ 15 := by
  by_cases hneg : w ≤ 15
  · exact hneg
  have hw : w = 16 := by omega
  have hd := residue h
  rw [hw] at hd
  change 386 = d%702 at hd
  omega

/-- If the raw dyadic powers have strict individual gaps, a positive integral
weight can be assigned to every pair without losing any part of the sums. -/
theorem decompose (xs : List (Nat × Nat))
    (hpos : ∀ x ∈ xs, 4021*x.1 < 702*x.2) :
    ∃ ws : List Nat, ws.length = xs.length ∧
      (∀ w ∈ ws, 0 < w) ∧
      ws.sum + 4021*(xs.map Prod.fst).sum = 702*(xs.map Prod.snd).sum ∧
      (ws.map (fun w => (419*w)%702)).sum ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ws, hl, hp, he, hc⟩ := ih (fun y hy => hpos y (by simp [hy]))
    let w := 702*x.2 - 4021*x.1
    have hx := hpos x (by simp)
    have hw : 0 < w := by dsimp [w]; omega
    have hsum : w + 4021*x.1 = 702*x.2 := by dsimp [w]; omega
    refine ⟨w :: ws, by simpa using hl, ?_, ?_, ?_⟩
    · simpa using And.intro hw hp
    · simp only [List.sum_cons,List.map_cons,Nat.mul_add]
      omega
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (cost_le hsum) hc

end MultiSectorResidues
