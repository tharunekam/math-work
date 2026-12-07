import IntegralFreeFrame
import IntegralLowerAlignment
import NineBindingPage00
import IntegralChartPage00
import IntegralProjectionPage00

namespace Erdos132.NineQuartetCensus.Lower00
set_option maxHeartbeats 24000000
set_option maxRecDepth 130000

theorem row1_checked : (Erdos132.NineQuartetCensus.Binding00.geometry1.lowerChecked && Erdos132.IntegralReference.aligned Erdos132.IntegralProjection.Page00.model1.D (Erdos132.IntegralReference.refit Erdos132.IntegralProjection.Page00.model1 Erdos132.NineQuartetCensus.Binding00.geometry1).D Erdos132.IntegralAnchor.Page00.row1 Erdos132.NineQuartetCensus.Binding00.geometry1 ⟨1,3,48⟩)=true := by decide +kernel
#print axioms row1_checked

theorem row2_checked : (Erdos132.NineQuartetCensus.Binding00.geometry2.lowerChecked && Erdos132.IntegralReference.aligned Erdos132.IntegralProjection.Page00.model2.D (Erdos132.IntegralReference.refit Erdos132.IntegralProjection.Page00.model2 Erdos132.NineQuartetCensus.Binding00.geometry2).D Erdos132.IntegralAnchor.Page00.row2 Erdos132.NineQuartetCensus.Binding00.geometry2 ⟨1,2,360⟩)=true := by decide +kernel
#print axioms row2_checked

theorem row3_checked : (Erdos132.NineQuartetCensus.Binding00.geometry3.lowerChecked && Erdos132.IntegralReference.aligned Erdos132.IntegralProjection.Page00.model3.D (Erdos132.IntegralReference.refit Erdos132.IntegralProjection.Page00.model3 Erdos132.NineQuartetCensus.Binding00.geometry3).D Erdos132.IntegralAnchor.Page00.row3 Erdos132.NineQuartetCensus.Binding00.geometry3 ⟨1,2,1440⟩)=true := by decide +kernel
#print axioms row3_checked

theorem row4_checked : (Erdos132.NineQuartetCensus.Binding00.geometry4.lowerChecked && Erdos132.IntegralReference.aligned Erdos132.IntegralProjection.Page00.model4.D (Erdos132.IntegralReference.refit Erdos132.IntegralProjection.Page00.model4 Erdos132.NineQuartetCensus.Binding00.geometry4).D Erdos132.IntegralAnchor.Page00.row4 Erdos132.NineQuartetCensus.Binding00.geometry4 ⟨1,2,1260⟩)=true := by decide +kernel
#print axioms row4_checked

theorem row5_checked : (Erdos132.NineQuartetCensus.Binding00.geometry5.lowerChecked && Erdos132.IntegralReference.aligned Erdos132.IntegralProjection.Page00.model5.D (Erdos132.IntegralReference.refit Erdos132.IntegralProjection.Page00.model5 Erdos132.NineQuartetCensus.Binding00.geometry5).D Erdos132.IntegralAnchor.Page00.row5 Erdos132.NineQuartetCensus.Binding00.geometry5 ⟨1,2,12⟩)=true := by decide +kernel
#print axioms row5_checked

end Erdos132.NineQuartetCensus.Lower00
