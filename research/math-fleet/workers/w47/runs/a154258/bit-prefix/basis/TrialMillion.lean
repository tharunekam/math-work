module

prelude
public import BasisAggregate
public import BasisRange00
public import BasisRange01
public import BasisRange02
public import BasisRange03
public import BasisRange04
public import BasisRange05
public import BasisRange06
public import BasisRange07
public import BasisRange08
public import BasisRange09
public import BasisRange10
public import BasisRange11
public import BasisRange12
public import BasisRange13
public import BasisRange14
public import BasisRange15
public import BasisRange16
public import BasisRange17
public import BasisRange18
public import BasisRange19
public import BasisRange20
public import BasisRange21
public import BasisRange22
public import BasisRange23
public import BasisRange24
public import BasisRange25
public import BasisRange26
public import BasisRange27
public import BasisRange28
public import BasisRange29
public import BasisRange30
public import BasisRange31

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem checked_factors : (List.range 1001).all (factorTest P 1000000) = true := by
  apply all_factors_of_basis _ _ _ allDivisors
  · decide +kernel
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 512) (n := 489) (join (s := 0) (m := 256) (n := 256) (join (s := 0) (m := 128) (n := 128) (join (s := 0) (m := 64) (n := 64) (join (s := 0) (m := 32) (n := 32) width0 width1) (join (s := 64) (m := 32) (n := 32) width2 width3)) (join (s := 128) (m := 64) (n := 64) (join (s := 128) (m := 32) (n := 32) width4 width5) (join (s := 192) (m := 32) (n := 32) width6 width7))) (join (s := 256) (m := 128) (n := 128) (join (s := 256) (m := 64) (n := 64) (join (s := 256) (m := 32) (n := 32) width8 width9) (join (s := 320) (m := 32) (n := 32) width10 width11)) (join (s := 384) (m := 64) (n := 64) (join (s := 384) (m := 32) (n := 32) width12 width13) (join (s := 448) (m := 32) (n := 32) width14 width15)))) (join (s := 512) (m := 256) (n := 233) (join (s := 512) (m := 128) (n := 128) (join (s := 512) (m := 64) (n := 64) (join (s := 512) (m := 32) (n := 32) width16 width17) (join (s := 576) (m := 32) (n := 32) width18 width19)) (join (s := 640) (m := 64) (n := 64) (join (s := 640) (m := 32) (n := 32) width20 width21) (join (s := 704) (m := 32) (n := 32) width22 width23))) (join (s := 768) (m := 128) (n := 105) (join (s := 768) (m := 64) (n := 64) (join (s := 768) (m := 32) (n := 32) width24 width25) (join (s := 832) (m := 32) (n := 32) width26 width27)) (join (s := 896) (m := 64) (n := 41) (join (s := 896) (m := 32) (n := 32) width28 width29) (join (s := 960) (m := 32) (n := 9) width30 width31)))))
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 512) (n := 489) (join (s := 0) (m := 256) (n := 256) (join (s := 0) (m := 128) (n := 128) (join (s := 0) (m := 64) (n := 64) (join (s := 0) (m := 32) (n := 32) hit0 hit1) (join (s := 64) (m := 32) (n := 32) hit2 hit3)) (join (s := 128) (m := 64) (n := 64) (join (s := 128) (m := 32) (n := 32) hit4 hit5) (join (s := 192) (m := 32) (n := 32) hit6 hit7))) (join (s := 256) (m := 128) (n := 128) (join (s := 256) (m := 64) (n := 64) (join (s := 256) (m := 32) (n := 32) hit8 hit9) (join (s := 320) (m := 32) (n := 32) hit10 hit11)) (join (s := 384) (m := 64) (n := 64) (join (s := 384) (m := 32) (n := 32) hit12 hit13) (join (s := 448) (m := 32) (n := 32) hit14 hit15)))) (join (s := 512) (m := 256) (n := 233) (join (s := 512) (m := 128) (n := 128) (join (s := 512) (m := 64) (n := 64) (join (s := 512) (m := 32) (n := 32) hit16 hit17) (join (s := 576) (m := 32) (n := 32) hit18 hit19)) (join (s := 640) (m := 64) (n := 64) (join (s := 640) (m := 32) (n := 32) hit20 hit21) (join (s := 704) (m := 32) (n := 32) hit22 hit23))) (join (s := 768) (m := 128) (n := 105) (join (s := 768) (m := 64) (n := 64) (join (s := 768) (m := 32) (n := 32) hit24 hit25) (join (s := 832) (m := 32) (n := 32) hit26 hit27)) (join (s := 896) (m := 64) (n := 41) (join (s := 896) (m := 32) (n := 32) hit28 hit29) (join (s := 960) (m := 32) (n := 9) hit30 hit31)))))
  · exact tests

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.checked_factors
