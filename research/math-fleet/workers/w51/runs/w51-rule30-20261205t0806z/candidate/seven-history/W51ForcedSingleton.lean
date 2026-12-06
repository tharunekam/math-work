import W51ForcedWordTree
import W51ForcedPrefixes

/-! Reduce every singleton position to a finite interval determined by
the witness deadline for the empty western seed. -/
namespace W51.ForcedSingleton

open W51.ForcedPacked W51.ForcedWordTree W51.ForcedWordReduction

theorem beyond (w : Nat → Bool) (j t : Nat) (distant : t<j) :
    cells w (2^j) t 0=cells w 0 t 0 := by
  apply W51.ForcedPrefixes.prefix_local (W51.ForcedPacked.physical w (2^j))
    (W51.ForcedPacked.physical w 0) (t+1) _ t 0 (by omega)
  intro i early
  change (2^j).testBit i=(0:Nat).testBit i
  rw [Nat.testBit_two_pow_of_ne (by omega : j≠i),Nat.zero_testBit]

/-- Only the finitely many positions up to the empty-seed deadline
need direct finite checks. All others share its first witness. -/
theorem every_singleton (p a last : Nat) (pos : 0<p) (time : p-1≤a) (bounded : a≤last)
    (initial : W51.ForcedWordTree.check p 0 (a+1-(p-1))=true)
    (localRows : ∀ j, j≤a → W51.ForcedWordTree.check p (2^j) (last+1-(p-1))=true)
    (w : Nat → Bool) (periodic : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (j : Nat) : ∃ t, t≤last ∧ w t=true ∧ cells w (2^j) t 0=w (t+1) := by
  by_cases near : j≤a
  · obtain ⟨t,early,on,read⟩ := complete_words p (2^j) _ pos (localRows j near) w periodic black
    exact ⟨t,by omega,on,read⟩
  · obtain ⟨t,early,on,read⟩ := complete_words p 0 _ pos initial w periodic black
    exact ⟨t,by omega,on,(beyond w j t (by omega)).trans read⟩

#print axioms beyond
#print axioms every_singleton
end W51.ForcedSingleton
