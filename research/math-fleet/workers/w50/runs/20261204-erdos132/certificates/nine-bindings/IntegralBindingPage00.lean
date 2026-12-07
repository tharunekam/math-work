import IntegralReference
import NineProjectivePage00
import IntegralProjectionPage00
import IntegralChartPage00
import IntegralChartPage01
import NineProjectivePage01
import IntegralChartPage02

namespace Erdos132.IntegralReference.Page00
set_option maxRecDepth 80000
set_option maxHeartbeats 1800000

theorem row1_consistent :
    consistent Erdos132.NineProjective.Page00.row1
      Erdos132.IntegralProjection.Page00.model1 Erdos132.IntegralProjection.Page00.old1
      Erdos132.IntegralAnchor.Page00.row1 ⟨1,3,48⟩ = true := by decide +kernel
#print axioms row1_consistent

theorem row2_consistent :
    consistent Erdos132.NineProjective.Page00.row2
      Erdos132.IntegralProjection.Page00.model2 Erdos132.IntegralProjection.Page00.old2
      Erdos132.IntegralAnchor.Page00.row2 ⟨1,2,180⟩ = true := by decide +kernel
#print axioms row2_consistent

theorem row3_consistent :
    consistent Erdos132.NineProjective.Page00.row3
      Erdos132.IntegralProjection.Page00.model3 Erdos132.IntegralProjection.Page00.old3
      Erdos132.IntegralAnchor.Page00.row3 ⟨1,2,1440⟩ = true := by decide +kernel
#print axioms row3_consistent

theorem row4_consistent :
    consistent Erdos132.NineProjective.Page00.row4
      Erdos132.IntegralProjection.Page00.model4 Erdos132.IntegralProjection.Page00.old4
      Erdos132.IntegralAnchor.Page00.row4 ⟨1,2,1260⟩ = true := by decide +kernel
#print axioms row4_consistent

theorem row5_consistent :
    consistent Erdos132.NineProjective.Page00.row5
      Erdos132.IntegralProjection.Page00.model5 Erdos132.IntegralProjection.Page00.old5
      Erdos132.IntegralAnchor.Page00.row5 ⟨1,2,12⟩ = true := by decide +kernel
#print axioms row5_consistent

theorem row6_consistent :
    consistent Erdos132.NineProjective.Page00.row6
      Erdos132.IntegralProjection.Page00.model6 Erdos132.IntegralProjection.Page00.old6
      Erdos132.IntegralAnchor.Page01.row6 ⟨1,2,1260⟩ = true := by decide +kernel
#print axioms row6_consistent

theorem row7_consistent :
    consistent Erdos132.NineProjective.Page00.row7
      Erdos132.IntegralProjection.Page00.model7 Erdos132.IntegralProjection.Page00.old7
      Erdos132.IntegralAnchor.Page01.row7 ⟨1,2,12⟩ = true := by decide +kernel
#print axioms row7_consistent

theorem row13_consistent :
    consistent Erdos132.NineProjective.Page00.row13
      Erdos132.IntegralProjection.Page00.model13 Erdos132.IntegralProjection.Page00.old13
      Erdos132.IntegralAnchor.Page01.row13 ⟨1,2,1260⟩ = true := by decide +kernel
#print axioms row13_consistent

theorem row15_consistent :
    consistent Erdos132.NineProjective.Page00.row15
      Erdos132.IntegralProjection.Page00.model15 Erdos132.IntegralProjection.Page00.old15
      Erdos132.IntegralAnchor.Page01.row15 ⟨1,2,16380⟩ = true := by decide +kernel
#print axioms row15_consistent

theorem row16_consistent :
    consistent Erdos132.NineProjective.Page00.row16
      Erdos132.IntegralProjection.Page00.model16 Erdos132.IntegralProjection.Page00.old16
      Erdos132.IntegralAnchor.Page01.row16 ⟨1,2,16380⟩ = true := by decide +kernel
#print axioms row16_consistent

theorem row19_consistent :
    consistent Erdos132.NineProjective.Page01.row19
      Erdos132.IntegralProjection.Page00.model19 Erdos132.IntegralProjection.Page00.old19
      Erdos132.IntegralAnchor.Page02.row19 ⟨1,2,1260⟩ = true := by decide +kernel
#print axioms row19_consistent

theorem row20_consistent :
    consistent Erdos132.NineProjective.Page01.row20
      Erdos132.IntegralProjection.Page00.model20 Erdos132.IntegralProjection.Page00.old20
      Erdos132.IntegralAnchor.Page02.row20 ⟨1,2,1440⟩ = true := by decide +kernel
#print axioms row20_consistent

theorem row21_consistent :
    consistent Erdos132.NineProjective.Page01.row21
      Erdos132.IntegralProjection.Page00.model21 Erdos132.IntegralProjection.Page00.old21
      Erdos132.IntegralAnchor.Page02.row21 ⟨1,2,90⟩ = true := by decide +kernel
#print axioms row21_consistent

theorem row22_consistent :
    consistent Erdos132.NineProjective.Page01.row22
      Erdos132.IntegralProjection.Page00.model22 Erdos132.IntegralProjection.Page00.old22
      Erdos132.IntegralAnchor.Page02.row22 ⟨1,2,16380⟩ = true := by decide +kernel
#print axioms row22_consistent

theorem row24_consistent :
    consistent Erdos132.NineProjective.Page01.row24
      Erdos132.IntegralProjection.Page00.model24 Erdos132.IntegralProjection.Page00.old24
      Erdos132.IntegralAnchor.Page02.row24 ⟨1,3,30⟩ = true := by decide +kernel
#print axioms row24_consistent
end Erdos132.IntegralReference.Page00
