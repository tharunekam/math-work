import MarkedChartMoments

namespace QuadraticChartBound

open MarkedChartMoments

abbrev Profile := Int × Int × Int

def counts (h : Histogram) : Profile :=
  (h.x9 + h.x12 + h.x15 + h.x18, h.x10 + h.x13 + h.x16, h.x8 + h.x11 + h.x14 + h.x17)

def layerWeight (h : Histogram) : Int :=
  10 * h.x10 + 13 * h.x13 + 16 * h.x16

/-- Adding a signed square over F₃ leaves the residue fixed once and shifts it twice. -/
def addSquare (negative : Bool) (x : Profile) : Profile :=
  let (a,b,c) := x
  if negative then (a+2*b,b+2*c,c+2*a) else (a+2*c,b+2*a,c+2*b)

def rotations (x : Profile) : List Profile :=
  let (a,b,c) := x
  [(a,b,c),(c,a,b),(b,c,a)]

/-- Value counts of translated diagonal forms of ranks 0 through 6, together
with the balanced alternative for a linear part nonzero on the radical. -/
def profiles : List Profile :=
  ((243,243,243) :: (List.range 7).flatMap (fun r =>
    let root : Profile := ((3 : Int) ^ (6-r),0,0)
    if r=0 then rotations root else
      let partialCounts := (List.range (r-1)).foldl (fun x _ => addSquare false x) root
      rotations (addSquare false partialCounts) ++ rotations (addSquare true partialCounts))).eraseDups

private theorem cut1 (h : Histogram) (a : Admissible h) :
    810 * (counts h).1 + 806 * (counts h).2.1 + 796 * (counts h).2.2 - 194 * 7776 + 33 * 40176 ≤ 3 * 133920 := by
  have identity : (810 * (counts h).1 + 806 * (counts h).2.1 + 796 * (counts h).2.2 - 194 * 7776 + 33 * 40176) + (9 * h.x10 + 18 * h.x11 + 9 * h.x14 + 18 * h.x16 + 54 * h.x17 + 81 * h.x18) + 81 * h.ell = 3 * 133920 := by
    rw [← a.m1, ← a.m2, ← a.m3]
    simp only [counts]
    omega
  have positive : 0 ≤ 9 * h.x10 + 18 * h.x11 + 9 * h.x14 + 18 * h.x16 + 54 * h.x17 + 81 * h.x18 := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) a.nonneg10) (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) a.nonneg11)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) a.nonneg14)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) a.nonneg16)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 54) a.nonneg17)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 81) a.nonneg18))
  have ell := a.nonnegTriple
  omega

private theorem cut2 (h : Histogram) (a : Admissible h) :
    3780 * (counts h).1 + 3757 * (counts h).2.1 + 3752 * (counts h).2.2 - 931 * 7776 + 162 * 40176 ≤ 15 * 133920 := by
  have identity : (3780 * (counts h).1 + 3757 * (counts h).2.1 + 3752 * (counts h).2.2 - 931 * 7776 + 162 * 40176) + (27 * h.x9 + 63 * h.x10 + 54 * h.x11 + 99 * h.x16 + 243 * h.x17 + 432 * h.x18) + 405 * h.ell = 15 * 133920 := by
    rw [← a.m1, ← a.m2, ← a.m3]
    simp only [counts]
    omega
  have positive : 0 ≤ 27 * h.x9 + 63 * h.x10 + 54 * h.x11 + 99 * h.x16 + 243 * h.x17 + 432 * h.x18 := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 27) a.nonneg9) (Int.mul_nonneg (by decide : (0 : Int) ≤ 63) a.nonneg10)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 54) a.nonneg11)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 99) a.nonneg16)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 243) a.nonneg17)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 432) a.nonneg18))
  have ell := a.nonnegTriple
  omega

private theorem cut3 (h : Histogram) (a : Admissible h) :
    612 * (counts h).1 + 611 * (counts h).2.1 + 616 * (counts h).2.2 - 161 * 7776 + 30 * 40176 ≤ 3 * 133920 := by
  have identity : (612 * (counts h).1 + 611 * (counts h).2.1 + 616 * (counts h).2.2 - 161 * 7776 + 30 * 40176) + (9 * h.x9 + 9 * h.x10 + 18 * h.x15 + 45 * h.x16 + 81 * h.x17 + 144 * h.x18) + 81 * h.ell = 3 * 133920 := by
    rw [← a.m1, ← a.m2, ← a.m3]
    simp only [counts]
    omega
  have positive : 0 ≤ 9 * h.x9 + 9 * h.x10 + 18 * h.x15 + 45 * h.x16 + 81 * h.x17 + 144 * h.x18 := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) a.nonneg9) (Int.mul_nonneg (by decide : (0 : Int) ≤ 9) a.nonneg10)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 18) a.nonneg15)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 45) a.nonneg16)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 81) a.nonneg17)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 144) a.nonneg18))
  have ell := a.nonnegTriple
  omega

private theorem cut4 (h : Histogram) (a : Admissible h) :
    0 * (counts h).1 + 1040 * (counts h).2.1 + 952 * (counts h).2.2 - 224 * 7776 + 36 * 40176 - 6 * layerWeight h ≤ 3 * 133920 := by
  have identity : (0 * (counts h).1 + 1040 * (counts h).2.1 + 952 * (counts h).2.2 - 224 * 7776 + 36 * 40176 - 6 * layerWeight h) + (972 * h.x9 + 27 * h.x11 + 972 * h.x12 + 945 * h.x15 + 972 * h.x18) + 81 * h.ell = 3 * 133920 := by
    rw [← a.m1, ← a.m2, ← a.m3]
    simp only [counts, layerWeight]
    omega
  have positive : 0 ≤ 972 * h.x9 + 27 * h.x11 + 972 * h.x12 + 945 * h.x15 + 972 * h.x18 := (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 972) a.nonneg9) (Int.mul_nonneg (by decide : (0 : Int) ≤ 27) a.nonneg11)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 972) a.nonneg12)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 945) a.nonneg15)) (Int.mul_nonneg (by decide : (0 : Int) ≤ 972) a.nonneg18))
  have ell := a.nonnegTriple
  omega

def passes (x : Profile) : Bool :=
  decide (810 * x.1 + 806 * x.2.1 + 796 * x.2.2 - 194 * 7776 + 33 * 40176 ≤ 3 * 133920 ∧
    3780 * x.1 + 3757 * x.2.1 + 3752 * x.2.2 - 931 * 7776 + 162 * 40176 ≤ 15 * 133920 ∧
    612 * x.1 + 611 * x.2.1 + 616 * x.2.2 - 161 * 7776 + 30 * 40176 ≤ 3 * 133920)

theorem profile_count : profiles.length = 40 := by decide

theorem filtered_profiles : profiles.filter passes = [(0,243,486)] := by decide

theorem forced_counts (h : Histogram) (a : Admissible h) (hm : counts h ∈ profiles) :
    counts h = (0,243,486) := by
  have good : passes (counts h) = true :=
    decide_eq_true ⟨cut1 h a, cut2 h a, cut3 h a⟩
  have mem := List.mem_filter.mpr ⟨hm,good⟩
  rw [filtered_profiles] at mem
  simpa using mem

theorem layer_at_least (h : Histogram) (a : Admissible h) (hm : counts h ∈ profiles) :
    3024 ≤ layerWeight h := by
  have cut := cut4 h a
  rw [forced_counts h a hm] at cut
  simp only at cut
  omega

/-- The geometric affine-hyperplane slice has at most 2754 incidences. -/
theorem no_compatible_chart_histogram (h : Histogram) (a : Admissible h)
    (hm : counts h ∈ profiles) (hs : layerWeight h ≤ 2754) : False := by
  have lower := layer_at_least h a hm
  omega

end QuadraticChartBound
