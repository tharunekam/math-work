module

prelude
public import TwoMAggregate
public import TwoMRange00
public import TwoMRange01
public import TwoMRange02
public import TwoMRange03
public import TwoMRange04
public import TwoMRange05
public import TwoMRange06
public import TwoMRange07
public import TwoMRange08
public import TwoMRange09
public import TwoMRange10
public import TwoMRange11
public import TwoMRange12
public import TwoMRange13
public import TwoMRange14
public import TwoMRange15
public import TwoMRange16
public import TwoMRange17
public import TwoMRange18
public import TwoMRange19
public import TwoMRange20
public import TwoMRange21
public import TwoMRange22
public import TwoMRange23
public import TwoMRange24
public import TwoMRange25
public import TwoMRange26
public import TwoMRange27
public import TwoMRange28
public import TwoMRange29
public import TwoMRange30
public import TwoMRange31
public import TwoMRange32
public import TwoMRange33
public import TwoMRange34
public import TwoMRange35
public import TwoMRange36
public import TwoMRange37
public import TwoMRange38
public import TwoMRange39
public import TwoMRange40
public import TwoMRange41
public import TwoMRange42
public import TwoMRange43
public import TwoMRange44

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checked_factors : (List.range 1415).all (factorTest P 2000000) = true := by
  apply all_factors_of_basis _ _ _ allDivisors
  · decide +kernel
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 704) (n := 711) (join (s := 0) (m := 352) (n := 352) (join (s := 0) (m := 160) (n := 192) (join (s := 0) (m := 64) (n := 96) (join (s := 0) (m := 32) (n := 32) width0 width1) (join (s := 64) (m := 32) (n := 64) width2 (join (s := 96) (m := 32) (n := 32) width3 width4))) (join (s := 160) (m := 96) (n := 96) (join (s := 160) (m := 32) (n := 64) width5 (join (s := 192) (m := 32) (n := 32) width6 width7)) (join (s := 256) (m := 32) (n := 64) width8 (join (s := 288) (m := 32) (n := 32) width9 width10)))) (join (s := 352) (m := 160) (n := 192) (join (s := 352) (m := 64) (n := 96) (join (s := 352) (m := 32) (n := 32) width11 width12) (join (s := 416) (m := 32) (n := 64) width13 (join (s := 448) (m := 32) (n := 32) width14 width15))) (join (s := 512) (m := 96) (n := 96) (join (s := 512) (m := 32) (n := 64) width16 (join (s := 544) (m := 32) (n := 32) width17 width18)) (join (s := 608) (m := 32) (n := 64) width19 (join (s := 640) (m := 32) (n := 32) width20 width21))))) (join (s := 704) (m := 352) (n := 359) (join (s := 704) (m := 160) (n := 192) (join (s := 704) (m := 64) (n := 96) (join (s := 704) (m := 32) (n := 32) width22 width23) (join (s := 768) (m := 32) (n := 64) width24 (join (s := 800) (m := 32) (n := 32) width25 width26))) (join (s := 864) (m := 96) (n := 96) (join (s := 864) (m := 32) (n := 64) width27 (join (s := 896) (m := 32) (n := 32) width28 width29)) (join (s := 960) (m := 32) (n := 64) width30 (join (s := 992) (m := 32) (n := 32) width31 width32)))) (join (s := 1056) (m := 192) (n := 167) (join (s := 1056) (m := 96) (n := 96) (join (s := 1056) (m := 32) (n := 64) width33 (join (s := 1088) (m := 32) (n := 32) width34 width35)) (join (s := 1152) (m := 32) (n := 64) width36 (join (s := 1184) (m := 32) (n := 32) width37 width38))) (join (s := 1248) (m := 96) (n := 71) (join (s := 1248) (m := 32) (n := 64) width39 (join (s := 1280) (m := 32) (n := 32) width40 width41)) (join (s := 1344) (m := 32) (n := 39) width42 (join (s := 1376) (m := 32) (n := 7) width43 width44))))))
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 704) (n := 711) (join (s := 0) (m := 352) (n := 352) (join (s := 0) (m := 160) (n := 192) (join (s := 0) (m := 64) (n := 96) (join (s := 0) (m := 32) (n := 32) hit0 hit1) (join (s := 64) (m := 32) (n := 64) hit2 (join (s := 96) (m := 32) (n := 32) hit3 hit4))) (join (s := 160) (m := 96) (n := 96) (join (s := 160) (m := 32) (n := 64) hit5 (join (s := 192) (m := 32) (n := 32) hit6 hit7)) (join (s := 256) (m := 32) (n := 64) hit8 (join (s := 288) (m := 32) (n := 32) hit9 hit10)))) (join (s := 352) (m := 160) (n := 192) (join (s := 352) (m := 64) (n := 96) (join (s := 352) (m := 32) (n := 32) hit11 hit12) (join (s := 416) (m := 32) (n := 64) hit13 (join (s := 448) (m := 32) (n := 32) hit14 hit15))) (join (s := 512) (m := 96) (n := 96) (join (s := 512) (m := 32) (n := 64) hit16 (join (s := 544) (m := 32) (n := 32) hit17 hit18)) (join (s := 608) (m := 32) (n := 64) hit19 (join (s := 640) (m := 32) (n := 32) hit20 hit21))))) (join (s := 704) (m := 352) (n := 359) (join (s := 704) (m := 160) (n := 192) (join (s := 704) (m := 64) (n := 96) (join (s := 704) (m := 32) (n := 32) hit22 hit23) (join (s := 768) (m := 32) (n := 64) hit24 (join (s := 800) (m := 32) (n := 32) hit25 hit26))) (join (s := 864) (m := 96) (n := 96) (join (s := 864) (m := 32) (n := 64) hit27 (join (s := 896) (m := 32) (n := 32) hit28 hit29)) (join (s := 960) (m := 32) (n := 64) hit30 (join (s := 992) (m := 32) (n := 32) hit31 hit32)))) (join (s := 1056) (m := 192) (n := 167) (join (s := 1056) (m := 96) (n := 96) (join (s := 1056) (m := 32) (n := 64) hit33 (join (s := 1088) (m := 32) (n := 32) hit34 hit35)) (join (s := 1152) (m := 32) (n := 64) hit36 (join (s := 1184) (m := 32) (n := 32) hit37 hit38))) (join (s := 1248) (m := 96) (n := 71) (join (s := 1248) (m := 32) (n := 64) hit39 (join (s := 1280) (m := 32) (n := 32) hit40 hit41)) (join (s := 1344) (m := 32) (n := 39) hit42 (join (s := 1376) (m := 32) (n := 7) hit43 hit44))))))
  · exact tests

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.checked_factors
