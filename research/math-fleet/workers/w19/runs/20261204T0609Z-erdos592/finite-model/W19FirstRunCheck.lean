import W19FirstRunInvariant
namespace W19FirstRunCheck
open W19FirstRunInvariant
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem icheck0 : (List.range 4).all (fun i => icheck (0+i)) = true := by decide
private theorem icheck1 : (List.range 4).all (fun i => icheck (4+i)) = true := by decide
private theorem icheck2 : (List.range 4).all (fun i => icheck (8+i)) = true := by decide
private theorem icheck3 : (List.range 4).all (fun i => icheck (12+i)) = true := by decide
private theorem icheck4 : (List.range 4).all (fun i => icheck (16+i)) = true := by decide
private theorem icheck5 : (List.range 4).all (fun i => icheck (20+i)) = true := by decide
private theorem icheck6 : (List.range 4).all (fun i => icheck (24+i)) = true := by decide
private theorem icheck7 : (List.range 4).all (fun i => icheck (28+i)) = true := by decide
private theorem icheck8 : (List.range 4).all (fun i => icheck (32+i)) = true := by decide
private theorem icheck9 : (List.range 4).all (fun i => icheck (36+i)) = true := by decide
private theorem icheck10 : (List.range 4).all (fun i => icheck (40+i)) = true := by decide
private theorem icheck11 : (List.range 4).all (fun i => icheck (44+i)) = true := by decide
private theorem icheck12 : (List.range 4).all (fun i => icheck (48+i)) = true := by decide
private theorem icheck13 : (List.range 4).all (fun i => icheck (52+i)) = true := by decide
private theorem icheck14 : (List.range 2).all (fun i => icheck (56+i)) = true := by decide
theorem icheck_ok (i : Nat) (hi : i<58) : icheck i = true := by
  have hb : i/4 < 15 := by omega
  interval_cases h : i/4
  · have hh := List.all_eq_true.mp icheck0 (i%4) (List.mem_range.mpr (by omega))
    have he : 0+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck1 (i%4) (List.mem_range.mpr (by omega))
    have he : 4+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck2 (i%4) (List.mem_range.mpr (by omega))
    have he : 8+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck3 (i%4) (List.mem_range.mpr (by omega))
    have he : 12+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck4 (i%4) (List.mem_range.mpr (by omega))
    have he : 16+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck5 (i%4) (List.mem_range.mpr (by omega))
    have he : 20+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck6 (i%4) (List.mem_range.mpr (by omega))
    have he : 24+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck7 (i%4) (List.mem_range.mpr (by omega))
    have he : 28+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck8 (i%4) (List.mem_range.mpr (by omega))
    have he : 32+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck9 (i%4) (List.mem_range.mpr (by omega))
    have he : 36+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck10 (i%4) (List.mem_range.mpr (by omega))
    have he : 40+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck11 (i%4) (List.mem_range.mpr (by omega))
    have he : 44+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck12 (i%4) (List.mem_range.mpr (by omega))
    have he : 48+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck13 (i%4) (List.mem_range.mpr (by omega))
    have he : 52+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp icheck14 (i%4) (List.mem_range.mpr (by omega))
    have he : 56+i%4 = i := by omega
    simpa only [he] using hh
private theorem rcheck0 : (List.range 4).all (fun i => rcheck (0+i)) = true := by decide
private theorem rcheck1 : (List.range 4).all (fun i => rcheck (4+i)) = true := by decide
private theorem rcheck2 : (List.range 4).all (fun i => rcheck (8+i)) = true := by decide
private theorem rcheck3 : (List.range 4).all (fun i => rcheck (12+i)) = true := by decide
private theorem rcheck4 : (List.range 4).all (fun i => rcheck (16+i)) = true := by decide
private theorem rcheck5 : (List.range 4).all (fun i => rcheck (20+i)) = true := by decide
private theorem rcheck6 : (List.range 4).all (fun i => rcheck (24+i)) = true := by decide
private theorem rcheck7 : (List.range 4).all (fun i => rcheck (28+i)) = true := by decide
private theorem rcheck8 : (List.range 4).all (fun i => rcheck (32+i)) = true := by decide
private theorem rcheck9 : (List.range 4).all (fun i => rcheck (36+i)) = true := by decide
private theorem rcheck10 : (List.range 4).all (fun i => rcheck (40+i)) = true := by decide
private theorem rcheck11 : (List.range 4).all (fun i => rcheck (44+i)) = true := by decide
private theorem rcheck12 : (List.range 4).all (fun i => rcheck (48+i)) = true := by decide
private theorem rcheck13 : (List.range 4).all (fun i => rcheck (52+i)) = true := by decide
theorem rcheck_ok (i : Nat) (hi : i<56) : rcheck i = true := by
  have hb : i/4 < 14 := by omega
  interval_cases h : i/4
  · have hh := List.all_eq_true.mp rcheck0 (i%4) (List.mem_range.mpr (by omega))
    have he : 0+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck1 (i%4) (List.mem_range.mpr (by omega))
    have he : 4+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck2 (i%4) (List.mem_range.mpr (by omega))
    have he : 8+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck3 (i%4) (List.mem_range.mpr (by omega))
    have he : 12+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck4 (i%4) (List.mem_range.mpr (by omega))
    have he : 16+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck5 (i%4) (List.mem_range.mpr (by omega))
    have he : 20+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck6 (i%4) (List.mem_range.mpr (by omega))
    have he : 24+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck7 (i%4) (List.mem_range.mpr (by omega))
    have he : 28+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck8 (i%4) (List.mem_range.mpr (by omega))
    have he : 32+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck9 (i%4) (List.mem_range.mpr (by omega))
    have he : 36+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck10 (i%4) (List.mem_range.mpr (by omega))
    have he : 40+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck11 (i%4) (List.mem_range.mpr (by omega))
    have he : 44+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck12 (i%4) (List.mem_range.mpr (by omega))
    have he : 48+i%4 = i := by omega
    simpa only [he] using hh
  · have hh := List.all_eq_true.mp rcheck13 (i%4) (List.mem_range.mpr (by omega))
    have he : 52+i%4 = i := by omega
    simpa only [he] using hh
end W19FirstRunCheck
