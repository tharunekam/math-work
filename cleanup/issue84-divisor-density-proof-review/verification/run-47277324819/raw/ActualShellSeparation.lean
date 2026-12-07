import Separation
import SmoothPartCells

namespace A071324.PrimeShell

theorem cutoff_smoothPart {Y n : ℕ} (hn : 0 < n) :
    cutoff Y n = cutoff Y (smoothPart Y n) := by
  exact cutoff_congr (fun _ hd hy => dvd_smoothPart_iff hd hy hn)

theorem cutoff_on_smooth_cell {Y n s : ℕ} (hn : 0 < n) (hs : smoothPart Y n = s) :
    cutoff Y n = cutoff Y s := (cutoff_smoothPart hn).trans (congrArg (cutoff Y) hs)

/-- The choice is made once per small-prime cell. -/
def selectedShell (empty : Bool) (Y U V n : ℕ) : Prop :=
  if empty then shellZero Y (32*V) n else shellOne Y U V (32*V) n

theorem actual_shell_separation {Y U V s : ℕ} (hV : 0 < V) (hs : 0 < s)
    (hYU : Y ≤ U) (hsU : s ≤ U) (t : ℝ) :
    ∃ empty : Bool, ∀ n, 0 < n → smoothPart Y n = s →
      selectedShell empty Y U V n →
      cutoff Y n = cutoff Y s ∧ 3 * shellUnit V ≤ |normalizedValue n - t| := by
  rcases select_shell_arm hV hs t with he | hp
  · refine ⟨true, ?_⟩
    intro n hn hcell hzero
    have hz : shellZero Y (32*V) n := by simpa [selectedShell] using hzero
    refine ⟨cutoff_on_smooth_cell hn hcell, he n hn ?_⟩
    intro d hd hZ
    simpa only [hcell] using (dvd_iff_empty_shell hd hZ hn hz)
  · refine ⟨false, ?_⟩
    intro n hn hcell hone
    have ho : shellOne Y U V (32*V) n := by simpa [selectedShell] using hone
    obtain ⟨p,hpMem,hagree⟩ := singletonShell_dvd_witness hn hYU ho
    have prime := (Finset.mem_filter.mp hpMem).2
    obtain ⟨hUp,hpV⟩ := Finset.mem_Ioc.mp ((Finset.mem_filter.mp hpMem).1)
    refine ⟨cutoff_on_smooth_cell hn hcell, hp p prime (lt_of_le_of_lt hsU hUp) hpV n hn ?_⟩
    intro d hd hZ
    simpa only [hcell] using hagree d hd hZ

end A071324.PrimeShell
