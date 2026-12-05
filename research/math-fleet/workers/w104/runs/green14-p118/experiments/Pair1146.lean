import RowExclusions
import SplitPins
namespace Green14Packed.Sweep.RowExclusions.Witness1146
open Green14Packed.Sweep.Iteration
def pins : List (Fin 218 × Bool) := [(118,true),(217,true),(108,false),(109,false),(110,false),(111,false),(112,false),(113,false),(114,false),(115,false),(116,false),(117,false),(103,true),(90,false),(92,false),(94,false),(96,false),(98,false),(100,true),(84,false),(85,true),(72,false),(74,false),(76,true),(43,false),(61,true),(127,false),(142,false),(148,true)]
theorem edge80_83 {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (fixed : agrees c pins) : Incompatible c 80 83 := by
  have pin61 : c 61 = true := fixed (61,true) (by decide +kernel)
  have pin72 : c 72 = false := fixed (72,false) (by decide +kernel)
  have pin76 : c 76 = true := fixed (76,true) (by decide +kernel)
  have pin84 : c 84 = false := fixed (84,false) (by decide +kernel)
  have pin85 : c 85 = true := fixed (85,true) (by decide +kernel)
  have pin90 : c 90 = false := fixed (90,false) (by decide +kernel)
  have pin96 : c 96 = false := fixed (96,false) (by decide +kernel)
  have pin100 : c 100 = true := fixed (100,true) (by decide +kernel)
  have pin103 : c 103 = true := fixed (103,true) (by decide +kernel)
  intro sel80 sel83
  obtain ⟨j, hit⟩ := nb 57 3 (by decide) (by decide)
  have casesRow : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 := by omega
  rcases casesRow with atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset | atOffset
  · have h : c 57 = true := by simpa [atOffset] using hit
    exact nr 57 23 (by decide) (by decide) ⟨h,sel80,pin103⟩
  · have h : c 60 = true := by simpa [atOffset] using hit
    exact nr 60 20 (by decide) (by decide) ⟨h,sel80,pin100⟩
  · have h : c 63 = true := by simpa [atOffset] using hit
    exact nr 63 20 (by decide) (by decide) ⟨h,sel83,pin103⟩
  · have h : c 66 = true := by simpa [atOffset] using hit
    exact nr 66 17 (by decide) (by decide) ⟨h,sel83,pin100⟩
  · have h : c 69 = true := by simpa [atOffset] using hit
    exact nr 69 7 (by decide) (by decide) ⟨h,pin76,sel83⟩
  · have h : c 72 = true := by simpa [atOffset] using hit
    rw [pin72] at h
    contradiction
  · have h : c 75 = true := by simpa [atOffset] using hit
    exact nr 75 5 (by decide) (by decide) ⟨h,sel80,pin85⟩
  · have h : c 78 = true := by simpa [atOffset] using hit
    exact nr 76 2 (by decide) (by decide) ⟨pin76,h,sel80⟩
  · have h : c 81 = true := by simpa [atOffset] using hit
    exact nr 81 2 (by decide) (by decide) ⟨h,sel83,pin85⟩
  · have h : c 84 = true := by simpa [atOffset] using hit
    rw [pin84] at h
    contradiction
  · have h : c 87 = true := by simpa [atOffset] using hit
    exact nr 83 2 (by decide) (by decide) ⟨sel83,pin85,h⟩
  · have h : c 90 = true := by simpa [atOffset] using hit
    rw [pin90] at h
    contradiction
  · have h : c 93 = true := by simpa [atOffset] using hit
    exact nr 83 10 (by decide) (by decide) ⟨sel83,h,pin103⟩
  · have h : c 96 = true := by simpa [atOffset] using hit
    rw [pin96] at h
    contradiction
  · have h : c 99 = true := by simpa [atOffset] using hit
    exact nr 61 19 (by decide) (by decide) ⟨pin61,sel80,h⟩
#print axioms edge80_83
end Green14Packed.Sweep.RowExclusions.Witness1146
