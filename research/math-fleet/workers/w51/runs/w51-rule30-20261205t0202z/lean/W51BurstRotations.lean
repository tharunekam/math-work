import W51BurstPeriods

namespace W51.BurstGate
open W51.Word13

/-- Reindexing a periodic word preserves the exclusion for every possible
choice of its starting phase, including rotations larger than the period. -/
theorem excludes_rotated_long (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (p N rotation : Nat) (large : 13≤p) :
    ¬ (∀ t : Nat, s (N+t) 0=decide ((t+rotation)%p=0 ∨
      (t+rotation)%p=2 ∨ (t+rotation)%p=3)) := by
  intro follows
  let shift := p-rotation%p
  have rem := Nat.mod_lt rotation (by omega : 0<p)
  have div := Nat.mod_add_div rotation p
  have distance : shift+rotation=p*(rotation/p+1) := by
    rw [Nat.mul_succ]
    dsimp [shift]
    omega
  apply excludes_all_long s start update p (N+shift) large
  intro t
  have h := follows (shift+t)
  have phase : (shift+t+rotation)%p=t%p := by
    rw [show shift+t+rotation=t+p*(rotation/p+1) by omega]
    simp
  simpa only [show N+(shift+t)=N+shift+t by omega,phase] using h

#print axioms excludes_rotated_long
end W51.BurstGate
