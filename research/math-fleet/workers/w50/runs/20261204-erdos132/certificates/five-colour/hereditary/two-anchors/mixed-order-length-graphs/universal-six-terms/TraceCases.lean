import CyclotomicTracePhysical
import TriangleTrace
import Mathlib.Data.Int.ModEq

open Erdos132
open Erdos132.WeightedTrace
open Erdos132.CyclotomicTracePhysical

namespace Erdos132.TraceCases

private theorem trace60 {k j : ℤ} (h : k ≡ j [ZMOD 60]) : trace 60 k=trace 60 j := by
  have eq (q : ℤ) (hd : q∣60) : k%q=j%q := Int.ModEq.of_dvd hd h
  simp only [trace,positiveCycles,negativeCycles,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.cast_ofNat,eq 60 (by norm_num),eq 30 (by norm_num),
    eq 20 (by norm_num),eq 12 (by norm_num),eq 10 (by norm_num),eq 6 (by norm_num),
    eq 4 (by norm_num),eq 2 (by norm_num)]

private theorem weighted60 (t : ℕ) (v : ℤ) {k j : ℤ} (h : k ≡ j [ZMOD 60]) :
    weighted t 60 v k=weighted t 60 v j := by
  induction t generalizing k j with
  | zero => exact trace60 h
  | succ t ih =>
    simp only [weighted,ih h,ih (Int.ModEq.add_right v h),ih (Int.ModEq.sub_right v h)]

private theorem stored_sound (h : ℕ) (hh : h∈([1,7,11,13,17,19,23,29]:List ℕ)) (k : ℤ) :
    stored h k=weighted 4 60 (inverse 60 h:ℤ) k := by
  let l := (k%60).toNat
  have coe : (l:ℤ) = k%60 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have lt : l<60 := by
    have b := Int.emod_lt_of_pos k (by decide : (0:ℤ)<60)
    omega
  have row := List.all_eq_true.mp correct_bank h hh
  have tested : stored h (l:ℤ) = weighted 4 60 (inverse 60 h:ℤ) (l:ℤ) := by
    simpa using List.all_eq_true.mp row l (List.mem_range.mpr lt)
  have same : (l:ℤ) ≡ k [ZMOD 60] := by rw [coe]; exact Int.mod_modEq k 60
  calc
    _ = stored h (l:ℤ) := by simp [stored,coe]
    _ = _ := tested.trans (weighted60 4 (inverse 60 h : ℤ) same)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem stars_complete :
    (AbsoluteStar.census.zip AbsoluteStar.certificates).map Prod.fst = AbsoluteStar.census := by
  decide +kernel

private theorem actual_h :
    AbsoluteStar.certificates.all (fun c => ([1,7,11,13,17,19,23,29]:List ℕ).contains (c/64)) =
      true := by decide +kernel

/-- All 714 true complex star charts contain an actual longer conjugate pair
than their forced middle contact. No trigonometric evaluation is needed. -/
theorem strict_star (row : AbsoluteStar.Row) (hr : row ∈ AbsoluteStar.census)
    {z : ℂ} (hz : IsPrimitiveRoot z 60) :
    ∃ code : ℕ, ∃ i : Index 60,
      ‖amplitude (by decide) z hz i (AbsoluteStar.displacement (AbsoluteStar.sites row) 5
        (if row.q1>0 then 3 else 1))‖ <
      ‖amplitude (by decide) z hz i (AbsoluteStar.displacement (AbsoluteStar.sites row)
        ((code/8)%8) (code%8))‖ := by
  rw [← stars_complete] at hr
  obtain ⟨⟨a,code⟩,mem,h⟩ := List.mem_map.mp hr
  change a=row at h
  subst a
  have chosen : code ∈ AbsoluteStar.certificates := (List.of_mem_zip mem).2
  have good : code/64∈([1,7,11,13,17,19,23,29]:List ℕ) := by
    simpa using List.all_eq_true.mp actual_h code chosen
  have score : 20 ≤ starGap row code := by
    simpa using List.all_eq_true.mp every_strict_star (row,code) mem
  have fn : stored (code/64) = weighted 4 60 (inverse 60 (code/64):ℤ) :=
    funext (stored_sound _ good)
  unfold starGap at score
  rw [fn] at score
  exact ⟨code,exists_longer (by decide) (by decide) hz _ 4 _ _ (by omega)⟩

private theorem all_mirror_data :
    MirrorSectors.witnesses.all (fun w =>
      ([12,18,24,30,42,60]:List ℕ).contains w.n && decide (0<w.n ∧ 0<mirrorGap w)) =
      true := by decide +kernel

/-- All seven residual cubic tags violate an actual conjugate diameter. -/
theorem mirror (w : MirrorSectors.Witness) (hm : w ∈ MirrorSectors.witnesses)
    (hn : 0<w.n) {z : ℂ} (hz : IsPrimitiveRoot z w.n) :
    ∃ i : Index w.n,
      ‖amplitude hn z hz i ((MirrorSectors.pair (MirrorSectors.sites w.n w.a) w.n 4 2).map Int.ofNat)‖ <
      ‖amplitude hn z hz i ((MirrorSectors.pair (MirrorSectors.sites w.n w.a) w.n w.i w.j).map Int.ofNat)‖ := by
  have facts : w.n∈([12,18,24,30,42,60]:List ℕ) ∧ (0<w.n ∧ 0<mirrorGap w) := by
    simpa using List.all_eq_true.mp all_mirror_data w hm
  exact exists_longer facts.1 hn hz (inverse w.n w.h:ℤ) 1 _ _ facts.2.2

/-- For the 28 norm-obstructed first-triangle rows, the numerical witness
already contradicts conjugate maximality of the recorded nonunit pair. -/
theorem first_triangle (c : TriangleTrace.Case) (hc : c ∈ TriangleTrace.cases)
    (nonunit : c.norm ≠ 1) {z : ℂ} (hz : IsPrimitiveRoot z 30) :
    ∃ i : Index 30,
      ‖amplitude (by decide) z hz i (TriangleTrace.diff c c.wi c.wj)‖ <
      ‖amplitude (by decide) z hz i (TriangleTrace.diff c c.i c.j)‖ := by
  have cert := List.all_eq_true.mp TriangleTrace.all_32_obstructions c hc
  simp only [TriangleTrace.check,nonunit,if_false,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at cert
  apply exists_longer (by decide) (by decide) hz c.v c.t
  omega

end Erdos132.TraceCases

#print axioms Erdos132.TraceCases.strict_star
#print axioms Erdos132.TraceCases.mirror
#print axioms Erdos132.TraceCases.first_triangle
