module

prelude
public import FourMAggregate
public import FourMRange00
public import FourMRange01
public import FourMRange02
public import FourMRange03
public import FourMRange04
public import FourMRange05
public import FourMRange06
public import FourMRange07
public import FourMRange08
public import FourMRange09
public import FourMRange10
public import FourMRange11
public import FourMRange12
public import FourMRange13
public import FourMRange14
public import FourMRange15
public import FourMRange16
public import FourMRange17
public import FourMRange18
public import FourMRange19
public import FourMRange20
public import FourMRange21
public import FourMRange22
public import FourMRange23
public import FourMRange24
public import FourMRange25
public import FourMRange26
public import FourMRange27
public import FourMRange28
public import FourMRange29
public import FourMRange30
public import FourMRange31
public import FourMRange32
public import FourMRange33
public import FourMRange34
public import FourMRange35
public import FourMRange36
public import FourMRange37
public import FourMRange38
public import FourMRange39
public import FourMRange40
public import FourMRange41
public import FourMRange42
public import FourMRange43
public import FourMRange44
public import FourMRange45
public import FourMRange46
public import FourMRange47
public import FourMRange48
public import FourMRange49
public import FourMRange50
public import FourMRange51
public import FourMRange52
public import FourMRange53
public import FourMRange54
public import FourMRange55
public import FourMRange56
public import FourMRange57
public import FourMRange58
public import FourMRange59
public import FourMRange60
public import FourMRange61
public import FourMRange62

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem checked_factors : (List.range 2001).all (factorTest P 4004000) = true := by
  apply all_factors_of_basis _ _ _ allDivisors
  · decide +kernel
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 992) (n := 1009) (join (s := 0) (m := 480) (n := 512) (join (s := 0) (m := 224) (n := 256) (join (s := 0) (m := 96) (n := 128) (join (s := 0) (m := 32) (n := 64) width0 (join (s := 32) (m := 32) (n := 32) width1 width2)) (join (s := 96) (m := 64) (n := 64) (join (s := 96) (m := 32) (n := 32) width3 width4) (join (s := 160) (m := 32) (n := 32) width5 width6))) (join (s := 224) (m := 128) (n := 128) (join (s := 224) (m := 64) (n := 64) (join (s := 224) (m := 32) (n := 32) width7 width8) (join (s := 288) (m := 32) (n := 32) width9 width10)) (join (s := 352) (m := 64) (n := 64) (join (s := 352) (m := 32) (n := 32) width11 width12) (join (s := 416) (m := 32) (n := 32) width13 width14)))) (join (s := 480) (m := 256) (n := 256) (join (s := 480) (m := 128) (n := 128) (join (s := 480) (m := 64) (n := 64) (join (s := 480) (m := 32) (n := 32) width15 width16) (join (s := 544) (m := 32) (n := 32) width17 width18)) (join (s := 608) (m := 64) (n := 64) (join (s := 608) (m := 32) (n := 32) width19 width20) (join (s := 672) (m := 32) (n := 32) width21 width22))) (join (s := 736) (m := 128) (n := 128) (join (s := 736) (m := 64) (n := 64) (join (s := 736) (m := 32) (n := 32) width23 width24) (join (s := 800) (m := 32) (n := 32) width25 width26)) (join (s := 864) (m := 64) (n := 64) (join (s := 864) (m := 32) (n := 32) width27 width28) (join (s := 928) (m := 32) (n := 32) width29 width30))))) (join (s := 992) (m := 512) (n := 497) (join (s := 992) (m := 256) (n := 256) (join (s := 992) (m := 128) (n := 128) (join (s := 992) (m := 64) (n := 64) (join (s := 992) (m := 32) (n := 32) width31 width32) (join (s := 1056) (m := 32) (n := 32) width33 width34)) (join (s := 1120) (m := 64) (n := 64) (join (s := 1120) (m := 32) (n := 32) width35 width36) (join (s := 1184) (m := 32) (n := 32) width37 width38))) (join (s := 1248) (m := 128) (n := 128) (join (s := 1248) (m := 64) (n := 64) (join (s := 1248) (m := 32) (n := 32) width39 width40) (join (s := 1312) (m := 32) (n := 32) width41 width42)) (join (s := 1376) (m := 64) (n := 64) (join (s := 1376) (m := 32) (n := 32) width43 width44) (join (s := 1440) (m := 32) (n := 32) width45 width46)))) (join (s := 1504) (m := 256) (n := 241) (join (s := 1504) (m := 128) (n := 128) (join (s := 1504) (m := 64) (n := 64) (join (s := 1504) (m := 32) (n := 32) width47 width48) (join (s := 1568) (m := 32) (n := 32) width49 width50)) (join (s := 1632) (m := 64) (n := 64) (join (s := 1632) (m := 32) (n := 32) width51 width52) (join (s := 1696) (m := 32) (n := 32) width53 width54))) (join (s := 1760) (m := 128) (n := 113) (join (s := 1760) (m := 64) (n := 64) (join (s := 1760) (m := 32) (n := 32) width55 width56) (join (s := 1824) (m := 32) (n := 32) width57 width58)) (join (s := 1888) (m := 64) (n := 49) (join (s := 1888) (m := 32) (n := 32) width59 width60) (join (s := 1952) (m := 32) (n := 17) width61 width62))))))
  · rw [List.range_eq_range']
    exact (join (s := 0) (m := 992) (n := 1009) (join (s := 0) (m := 480) (n := 512) (join (s := 0) (m := 224) (n := 256) (join (s := 0) (m := 96) (n := 128) (join (s := 0) (m := 32) (n := 64) hit0 (join (s := 32) (m := 32) (n := 32) hit1 hit2)) (join (s := 96) (m := 64) (n := 64) (join (s := 96) (m := 32) (n := 32) hit3 hit4) (join (s := 160) (m := 32) (n := 32) hit5 hit6))) (join (s := 224) (m := 128) (n := 128) (join (s := 224) (m := 64) (n := 64) (join (s := 224) (m := 32) (n := 32) hit7 hit8) (join (s := 288) (m := 32) (n := 32) hit9 hit10)) (join (s := 352) (m := 64) (n := 64) (join (s := 352) (m := 32) (n := 32) hit11 hit12) (join (s := 416) (m := 32) (n := 32) hit13 hit14)))) (join (s := 480) (m := 256) (n := 256) (join (s := 480) (m := 128) (n := 128) (join (s := 480) (m := 64) (n := 64) (join (s := 480) (m := 32) (n := 32) hit15 hit16) (join (s := 544) (m := 32) (n := 32) hit17 hit18)) (join (s := 608) (m := 64) (n := 64) (join (s := 608) (m := 32) (n := 32) hit19 hit20) (join (s := 672) (m := 32) (n := 32) hit21 hit22))) (join (s := 736) (m := 128) (n := 128) (join (s := 736) (m := 64) (n := 64) (join (s := 736) (m := 32) (n := 32) hit23 hit24) (join (s := 800) (m := 32) (n := 32) hit25 hit26)) (join (s := 864) (m := 64) (n := 64) (join (s := 864) (m := 32) (n := 32) hit27 hit28) (join (s := 928) (m := 32) (n := 32) hit29 hit30))))) (join (s := 992) (m := 512) (n := 497) (join (s := 992) (m := 256) (n := 256) (join (s := 992) (m := 128) (n := 128) (join (s := 992) (m := 64) (n := 64) (join (s := 992) (m := 32) (n := 32) hit31 hit32) (join (s := 1056) (m := 32) (n := 32) hit33 hit34)) (join (s := 1120) (m := 64) (n := 64) (join (s := 1120) (m := 32) (n := 32) hit35 hit36) (join (s := 1184) (m := 32) (n := 32) hit37 hit38))) (join (s := 1248) (m := 128) (n := 128) (join (s := 1248) (m := 64) (n := 64) (join (s := 1248) (m := 32) (n := 32) hit39 hit40) (join (s := 1312) (m := 32) (n := 32) hit41 hit42)) (join (s := 1376) (m := 64) (n := 64) (join (s := 1376) (m := 32) (n := 32) hit43 hit44) (join (s := 1440) (m := 32) (n := 32) hit45 hit46)))) (join (s := 1504) (m := 256) (n := 241) (join (s := 1504) (m := 128) (n := 128) (join (s := 1504) (m := 64) (n := 64) (join (s := 1504) (m := 32) (n := 32) hit47 hit48) (join (s := 1568) (m := 32) (n := 32) hit49 hit50)) (join (s := 1632) (m := 64) (n := 64) (join (s := 1632) (m := 32) (n := 32) hit51 hit52) (join (s := 1696) (m := 32) (n := 32) hit53 hit54))) (join (s := 1760) (m := 128) (n := 113) (join (s := 1760) (m := 64) (n := 64) (join (s := 1760) (m := 32) (n := 32) hit55 hit56) (join (s := 1824) (m := 32) (n := 32) hit57 hit58)) (join (s := 1888) (m := 64) (n := 49) (join (s := 1888) (m := 32) (n := 32) hit59 hit60) (join (s := 1952) (m := 32) (n := 17) hit61 hit62))))))
  · exact tests

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.checked_factors
