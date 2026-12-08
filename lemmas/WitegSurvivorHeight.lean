module
prelude
public import WitegPrimeMask
public import Init.Data.List.Lemmas
public import Init.Omega
public section

namespace WitegSurvivorHeight
open WitegMaskTables

private theorem check512 : (List.range 49).all (fun k =>
    let w := 512*k+1
    !eligible w || !kept w || decide
      (w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361)) = true := by
  decide +kernel

theorem surviving_height {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) := by
  by_cases h8 : 8 ≤ s
  · have hd512 : 512 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 9≤s+1)) hd
    obtain ⟨k,hk⟩ := hd512
    have eqw : w = 512*k+1 := by omega
    have eligiblew : eligible w = true := decide_eq_true ⟨lo,
      WitegBoundedPrimeRank.residue_of_height (by omega) hs hd,
      (WitegPrimeMask.prime_iff_gcd lo hi).mp hp⟩
    have pass := List.all_eq_true.mp check512 k (List.mem_range.mpr (by omega))
    dsimp only at pass
    rw [← eqw, eligiblew, survives] at pass
    have candidates : w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361 := of_decide_eq_true pass
    have bad (h10 : 10 ≤ s) : False := by
      have h2048 : 2048 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 11≤s+1)) hd
      rcases candidates with h|h|h|h <;> rw [h] at h2048 <;> revert h2048 <;> decide +kernel
    refine ⟨Nat.le_of_not_gt bad, fun _ => ?_, fun h9 => ?_⟩
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using candidates
    · have h1024 : 1024 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 10≤s+1)) hd
      rcases candidates with h|h|h|h
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 7681-1) h1024)
      · rw [h] at h1024
        exact False.elim ((by decide : ¬1024 ∣ 11777-1) h1024)
      · exact Or.inl h
      · exact Or.inr h
  · exact ⟨by omega, fun h => (h8 h).elim, fun h => (h8 (by omega)).elim⟩

/-- Surviving the finite exclusion tables supplies the original registered
rank bit and all three height restrictions at once. -/
theorem registered_survivor {w s : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hp : w.Prime) (hs : 1 ≤ s) (hd : 2^(s+1) ∣ w-1) (survives : kept w = true) :
    registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime))) = true ∧
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List Nat)) ∧
    (9 ≤ s → w = 13313 ∨ w = 15361) :=
  ⟨(WitegPrimeMask.at_registered_height lo hi hp hs hd).trans survives,
    surviving_height lo hi hp hs hd survives⟩

#print axioms registered_survivor
end WitegSurvivorHeight
