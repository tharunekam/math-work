module
prelude
public import PrefixData
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrefixRectangle

theorem every_pair (rows : ∀ j, j < 465 → certRow j = true) {s t : Nat} (hs : 2 ≤ s ∧ s ≤ 32) (ht : 2 ≤ t ∧ t ≤ 16)
    (ok : allowed s t = true) : ∃ i, i < 394 ∧ entry i = value s t := by
  let k := 15*(s-2)+(t-2)
  have hk : k < 465 := by dsimp [k]; omega
  have sidx : k/15+2 = s := by dsimp [k]; omega
  have tidx : k%15+2 = t := by dsimp [k]; omega
  have hw := (Bool.and_eq_true_iff.mp (rows k hk)).1
  simp only [testPair,sidx,tidx,ok,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,
    decide_eq_true_eq,beq_iff_eq] at hw
  exact ⟨indexOfPair k,hw⟩

private theorem entry_info (rows : ∀ j, j < 465 → certRow j = true) (i : Nat) (hi : i < 394) :
    testEntry i = true ∧ (i == 393 || decide (entry i < entry (i+1))) = true ∧
    (List.range 48).all (gapTest i) = true := by
  have hw := (Bool.and_eq_true_iff.mp (rows i (by omega))).2
  simp only [decide_eq_false (Nat.not_le_of_lt hi),Bool.false_or,Bool.and_eq_true_iff] at hw
  exact ⟨hw.1.1,hw.1.2,hw.2⟩

theorem every_entry (rows : ∀ j, j < 465 → certRow j = true) (i : Nat) (hi : i < 394) : ∃ s t, 2 ≤ s ∧ s ≤ 32 ∧
    2 ≤ t ∧ t ≤ 16 ∧ allowed s t = true ∧ entry i = value s t := by
  have h := (entry_info rows i hi).1
  obtain ⟨s,t,e⟩ : ∃ s t, representative i = (s,t) :=
    ⟨(representative i).1,(representative i).2,rfl⟩
  simp only [testEntry,e,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨s,t,h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem adjacent (rows : ∀ j, j < 465 → certRow j = true) (i : Nat) (hi : i < 393) : entry i < entry (i+1) := by
  have h := (entry_info rows i (by omega)).2.1
  have x : (i == 393) = false := beq_eq_false_iff_ne.mpr (by omega)
  simpa only [x,Bool.false_or,decide_eq_true_eq] using h

theorem increasing (rows : ∀ j, j < 465 → certRow j = true) {i j : Nat} (hij : i < j) (hj : j < 394) : entry i < entry j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := adjacent rows j (by omega)
    exact if e : i = j then by simpa [e] using last else Nat.lt_trans (ih (by omega) (by omega)) last

theorem gap_dominance (rows : ∀ j, j < 465 → certRow j = true) {i k : Nat} (hi : i+k < 394) (hk : k < 48) :
    entry i + entry k ≤ entry (i+k)+2 := by
  have h := (List.all_eq_true.mp (entry_info rows i (by omega)).2.2) k (List.mem_range.mpr hk)
  simpa only [gapTest,decide_eq_false (Nat.not_le_of_lt hi),Bool.false_or,decide_eq_true_eq] using h

theorem endpoint_values : entry 0 = 2 ∧ entry 47 = 203 := by decide +kernel

theorem prefix_fits (rows : ∀ j, j < 465 → certRow j = true) {i k H : Nat} (bound : H ≤ 190) (hi : i+k < 394)
    (hw : entry (i+k) < entry i + H) : entry k < 2+H := by
  have hk : k < 47 := by
    apply Classical.byContradiction
    intro x
    have hg := gap_dominance rows (i:=i) (k:=47) (by omega) (by decide)
    have le : entry (i+47) ≤ entry (i+k) :=
      if e : i+47 = i+k then Nat.le_of_eq (congrArg entry e) else Nat.le_of_lt (increasing rows (by omega) hi)
    have v := endpoint_values.2
    omega
  have hg := gap_dominance rows hi (by omega : k < 48)
  omega

#print axioms every_pair
#print axioms every_entry
#print axioms prefix_fits
end SunA154258.ConsecutiveShifts.PrefixRectangle
