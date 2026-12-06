import W390MiddleLaws

/-! Restricted five-bit choices and numerical gap certificates. -/
namespace W390WeightedBoundary

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096

private def choices_72_658 : Fin 3 → Fin 32 := ![11,20,31]
private theorem cover_72_658 : ∀ m : Fin 32, PairCompatible 72 658 m →
    ∃ i, m = choices_72_658 i := by decide +kernel

private def choices_72_914 : Fin 4 → Fin 32 := ![15,20,27,31]
private theorem cover_72_914 : ∀ m : Fin 32, PairCompatible 72 914 m →
    ∃ i, m = choices_72_914 i := by decide +kernel

private def choices_72_121 : Fin 1 → Fin 32 := ![2]
private theorem cover_72_121 : ∀ m : Fin 32, PairCompatible 72 121 m →
    ∃ i, m = choices_72_121 i := by decide +kernel

private def choices_658_914 : Fin 1 → Fin 32 := ![4]
private theorem cover_658_914 : ∀ m : Fin 32, PairCompatible 658 914 m →
    ∃ i, m = choices_658_914 i := by decide +kernel

private def choices_658_121 : Fin 2 → Fin 32 := ![11,29]
private theorem cover_658_121 : ∀ m : Fin 32, PairCompatible 658 121 m →
    ∃ i, m = choices_658_121 i := by decide +kernel

private def choices_914_121 : Fin 3 → Fin 32 := ![25,27,29]
private theorem cover_914_121 : ∀ m : Fin 32, PairCompatible 914 121 m →
    ∃ i, m = choices_914_121 i := by decide +kernel

private def choices_445_658 : Fin 2 → Fin 32 := ![19,27]
private theorem cover_445_658 : ∀ m : Fin 32, PairCompatible 445 658 m →
    ∃ i, m = choices_445_658 i := by decide +kernel

private def choices_445_914 : Fin 3 → Fin 32 := ![9,19,27]
private theorem cover_445_914 : ∀ m : Fin 32, PairCompatible 445 914 m →
    ∃ i, m = choices_445_914 i := by decide +kernel

private def choices_445_121 : Fin 1 → Fin 32 := ![24]
private theorem cover_445_121 : ∀ m : Fin 32, PairCompatible 445 121 m →
    ∃ i, m = choices_445_121 i := by decide +kernel

private def choices_487_658 : Fin 2 → Fin 32 := ![19,27]
private theorem cover_487_658 : ∀ m : Fin 32, PairCompatible 487 658 m →
    ∃ i, m = choices_487_658 i := by decide +kernel

private def choices_487_914 : Fin 3 → Fin 32 := ![10,19,27]
private theorem cover_487_914 : ∀ m : Fin 32, PairCompatible 487 914 m →
    ∃ i, m = choices_487_914 i := by decide +kernel

private def choices_487_121 : Fin 3 → Fin 32 := ![5,28,29]
private theorem cover_487_121 : ∀ m : Fin 32, PairCompatible 487 121 m →
    ∃ i, m = choices_487_121 i := by decide +kernel

private def choices_492_658 : Fin 3 → Fin 32 := ![19,23,27]
private theorem cover_492_658 : ∀ m : Fin 32, PairCompatible 492 658 m →
    ∃ i, m = choices_492_658 i := by decide +kernel

private def choices_492_121 : Fin 2 → Fin 32 := ![5,7]
private theorem cover_492_121 : ∀ m : Fin 32, PairCompatible 492 121 m →
    ∃ i, m = choices_492_121 i := by decide +kernel

private def choices_658_658 : Fin 1 → Fin 32 := ![0]
private theorem cover_658_658 : ∀ m : Fin 32, PairCompatible 658 658 m →
    ∃ i, m = choices_658_658 i := by decide +kernel

private def choices_492_914 : Fin 3 → Fin 32 := ![11,19,27]
private theorem cover_492_914 : ∀ m : Fin 32, PairCompatible 492 914 m →
    ∃ i, m = choices_492_914 i := by decide +kernel

private def choices_492_72 : Fin 2 → Fin 32 := ![7,24]
private theorem cover_492_72 : ∀ m : Fin 32, PairCompatible 492 72 m →
    ∃ i, m = choices_492_72 i := by decide +kernel

private def choices_658_72 : Fin 3 → Fin 32 := ![11,20,31]
private theorem cover_658_72 : ∀ m : Fin 32, PairCompatible 658 72 m →
    ∃ i, m = choices_658_72 i := by decide +kernel

private def choices_914_72 : Fin 4 → Fin 32 := ![15,20,27,31]
private theorem cover_914_72 : ∀ m : Fin 32, PairCompatible 914 72 m →
    ∃ i, m = choices_914_72 i := by decide +kernel

private def choices_492_126 : Fin 3 → Fin 32 := ![4,7,28]
private theorem cover_492_126 : ∀ m : Fin 32, PairCompatible 492 126 m →
    ∃ i, m = choices_492_126 i := by decide +kernel

private def choices_658_126 : Fin 2 → Fin 32 := ![11,28]
private theorem cover_658_126 : ∀ m : Fin 32, PairCompatible 658 126 m →
    ∃ i, m = choices_658_126 i := by decide +kernel

private def choices_914_126 : Fin 3 → Fin 32 := ![24,27,28]
private theorem cover_914_126 : ∀ m : Fin 32, PairCompatible 914 126 m →
    ∃ i, m = choices_914_126 i := by decide +kernel

private def choices_492_694 : Fin 3 → Fin 32 := ![19,20,23]
private theorem cover_492_694 : ∀ m : Fin 32, PairCompatible 492 694 m →
    ∃ i, m = choices_492_694 i := by decide +kernel

private def choices_492_950 : Fin 1 → Fin 32 := ![19]
private theorem cover_492_950 : ∀ m : Fin 32, PairCompatible 492 950 m →
    ∃ i, m = choices_492_950 i := by decide +kernel

private def choices_694_950 : Fin 2 → Fin 32 := ![4,19]
private theorem cover_694_950 : ∀ m : Fin 32, PairCompatible 694 950 m →
    ∃ i, m = choices_694_950 i := by decide +kernel

private def choices_694_121 : Fin 2 → Fin 32 := ![21,29]
private theorem cover_694_121 : ∀ m : Fin 32, PairCompatible 694 121 m →
    ∃ i, m = choices_694_121 i := by decide +kernel

private def choices_950_121 : Fin 3 → Fin 32 := ![21,25,29]
private theorem cover_950_121 : ∀ m : Fin 32, PairCompatible 950 121 m →
    ∃ i, m = choices_950_121 i := by decide +kernel

private def choices_914_914 : Fin 2 → Fin 32 := ![0,4]
private theorem cover_914_914 : ∀ m : Fin 32, PairCompatible 914 914 m →
    ∃ i, m = choices_914_914 i := by decide +kernel

private theorem certificate_0 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 4, ∀ i2 : Fin 1, ∀ i3 : Fin 1, ∀ i4 : Fin 2, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_72_658 i0) (choices_72_914 i1) (choices_72_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_72_658 i0) (choices_72_914 i1) (choices_72_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_0 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 72)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_72_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_72_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_72_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_0 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_1 :
    ∀ i0 : Fin 2, ∀ i1 : Fin 3, ∀ i2 : Fin 1, ∀ i3 : Fin 1, ∀ i4 : Fin 2, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_445_658 i0) (choices_445_914 i1) (choices_445_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_445_658 i0) (choices_445_914 i1) (choices_445_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_1 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 445)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_445_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_445_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_445_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_1 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_2 :
    ∀ i0 : Fin 2, ∀ i1 : Fin 3, ∀ i2 : Fin 3, ∀ i3 : Fin 1, ∀ i4 : Fin 2, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_487_658 i0) (choices_487_914 i1) (choices_487_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_487_658 i0) (choices_487_914 i1) (choices_487_121 i2) (choices_658_914 i3) (choices_658_121 i4) (choices_914_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_2 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 487)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_487_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_487_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_487_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_2 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_3 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 3, ∀ i2 : Fin 2, ∀ i3 : Fin 1, ∀ i4 : Fin 2, ∀ i5 : Fin 2,
    MiddleGap (middleTotal (choices_492_658 i0) (choices_492_658 i1) (choices_492_121 i2) (choices_658_658 i3) (choices_658_121 i4) (choices_658_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_492_658 i0) (choices_492_658 i1) (choices_492_121 i2) (choices_658_658 i3) (choices_658_121 i4) (choices_658_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_3 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 492)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 658)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_492_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_492_658 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_492_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_658 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_658_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_3 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_4 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 3, ∀ i2 : Fin 2, ∀ i3 : Fin 1, ∀ i4 : Fin 3, ∀ i5 : Fin 4,
    MiddleGap (middleTotal (choices_492_658 i0) (choices_492_914 i1) (choices_492_72 i2) (choices_658_914 i3) (choices_658_72 i4) (choices_914_72 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_492_658 i0) (choices_492_914 i1) (choices_492_72 i2) (choices_658_914 i3) (choices_658_72 i4) (choices_914_72 i5) x y z t := by
  decide +kernel

theorem profile_gap_4 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 492)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 72)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_492_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_492_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_492_72 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_72 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_72 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_4 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_5 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 3, ∀ i2 : Fin 3, ∀ i3 : Fin 1, ∀ i4 : Fin 2, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_492_658 i0) (choices_492_914 i1) (choices_492_126 i2) (choices_658_914 i3) (choices_658_126 i4) (choices_914_126 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_492_658 i0) (choices_492_914 i1) (choices_492_126 i2) (choices_658_914 i3) (choices_658_126 i4) (choices_914_126 i5) x y z t := by
  decide +kernel

theorem profile_gap_5 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 492)
    (r1 : rowMask e 1 = 658)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 126)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_492_658 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_492_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_492_126 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_658_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_658_126 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_126 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_5 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_6 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 1, ∀ i2 : Fin 2, ∀ i3 : Fin 2, ∀ i4 : Fin 2, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_492_694 i0) (choices_492_950 i1) (choices_492_121 i2) (choices_694_950 i3) (choices_694_121 i4) (choices_950_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_492_694 i0) (choices_492_950 i1) (choices_492_121 i2) (choices_694_950 i3) (choices_694_121 i4) (choices_950_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_6 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 492)
    (r1 : rowMask e 1 = 694)
    (r2 : rowMask e 2 = 950)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_492_694 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_492_950 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_492_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_694_950 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_694_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_950_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_6 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

private theorem certificate_7 :
    ∀ i0 : Fin 3, ∀ i1 : Fin 3, ∀ i2 : Fin 2, ∀ i3 : Fin 2, ∀ i4 : Fin 3, ∀ i5 : Fin 3,
    MiddleGap (middleTotal (choices_492_914 i0) (choices_492_914 i1) (choices_492_121 i2) (choices_914_914 i3) (choices_914_121 i4) (choices_914_121 i5)) ∨
      ∀ x y z t : Fin 2, ¬ InnerLegal (choices_492_914 i0) (choices_492_914 i1) (choices_492_121 i2) (choices_914_914 i3) (choices_914_121 i4) (choices_914_121 i5) x y z t := by
  decide +kernel

theorem profile_gap_7 (e : Signal) (law : W390LinkVC.CleanLaw e)
    (r0 : rowMask e 0 = 492)
    (r1 : rowMask e 1 = 914)
    (r2 : rowMask e 2 = 914)
    (r3 : rowMask e 3 = 121)
    : MiddleGap (middleTotal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)) := by
  obtain ⟨i0,h0⟩ := cover_492_914 (middleMask e 0) (by
    have h := clean_pair e law 0
    change PairCompatible (rowMask e 0) (rowMask e 1) (middleMask e 0) at h
    simpa only [r0,r1] using h)
  obtain ⟨i1,h1⟩ := cover_492_914 (middleMask e 1) (by
    have h := clean_pair e law 1
    change PairCompatible (rowMask e 0) (rowMask e 2) (middleMask e 1) at h
    simpa only [r0,r2] using h)
  obtain ⟨i2,h2⟩ := cover_492_121 (middleMask e 2) (by
    have h := clean_pair e law 2
    change PairCompatible (rowMask e 0) (rowMask e 3) (middleMask e 2) at h
    simpa only [r0,r3] using h)
  obtain ⟨i3,h3⟩ := cover_914_914 (middleMask e 3) (by
    have h := clean_pair e law 3
    change PairCompatible (rowMask e 1) (rowMask e 2) (middleMask e 3) at h
    simpa only [r1,r2] using h)
  obtain ⟨i4,h4⟩ := cover_914_121 (middleMask e 4) (by
    have h := clean_pair e law 4
    change PairCompatible (rowMask e 1) (rowMask e 3) (middleMask e 4) at h
    simpa only [r1,r3] using h)
  obtain ⟨i5,h5⟩ := cover_914_121 (middleMask e 5) (by
    have h := clean_pair e law 5
    change PairCompatible (rowMask e 2) (rowMask e 3) (middleMask e 5) at h
    simpa only [r2,r3] using h)
  rcases certificate_7 i0 i1 i2 i3 i4 i5 with bound | impossible
  · simpa only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] using bound
  · have actual := clean_inner e law
    rw [h0, h1, h2, h3, h4, h5] at actual
    exact (impossible _ _ _ _ actual).elim

end W390WeightedBoundary
