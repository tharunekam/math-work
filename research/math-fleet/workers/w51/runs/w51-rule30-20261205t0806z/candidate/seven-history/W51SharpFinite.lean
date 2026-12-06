import W51SharpForbidden
import W51BlackWave

/-! The incompatible pair of twenty-bit transitions is already excluded
by seventeen black boundary ticks. No later driver observations occur
in the conclusion. -/

namespace W51.SharpFinite
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.SharpForbidden

private theorem finite_delay (w : Nat) : delay w=delay (w%1048576) := by
  have divides : 128 ∣ (1048576 : Nat) := ⟨8192,by decide⟩
  rw [delay_mod w,delay_mod (w%1048576),Nat.mod_mod_of_dvd _ divides]

private theorem word_bound (s : Nat → Int → Bool) (A : Nat) (c : Int) :
    snapshot 22 s A c<8589934592 :=
  packed_bound (fun j => s A (c+((j+1 : Nat) : Int))) 33 0

theorem seventeen (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<17 → s (A+h) c=true)
    (first : snapshot 22 s A c%1048576=978515)
    (second : snapshot 22 s (A+9) (c+2)%1048576=537004) :
    snapshot 22 s (A+17) (c+4)%1048576≠672563 := by
  intro third
  have delayA : delay (sample s A c)=9 := by
    rw [←snapshot_delay 22 s A c,finite_delay (snapshot 22 s A c),first] <;> decide +kernel
  have delayB : delay (sample s (A+9) (c+2))=8 := by
    rw [←snapshot_delay 22 s (A+9) (c+2),finite_delay (snapshot 22 s (A+9) (c+2)),second] <;> decide +kernel
  have wall (h : Nat) (early : h<9) : s (A+9+h) (c+2)=true := by
    rw [show A+9+h=A+h+9 by omega]
    exact (W51.BlackWave.pair_nine s update (A+h) c (fun i hi => by
      rw [show A+h+i=A+(h+i) by omega]
      exact black (h+i) (by omega))).2
  have ab := next_prefix 22 s update A c (fun h hh => black h (by omega))
  rw [delayA] at ab
  have bc := next_prefix 22 s update (A+9) (c+2) wall
  rw [delayB,show A+9+8=A+17 by omega,show c+2+2=c+4 by omega] at bc
  exact incompatible _ _ _ (word_bound s A c) (word_bound s (A+9) (c+2)) first second third ab bc

#print axioms seventeen
end W51.SharpFinite
