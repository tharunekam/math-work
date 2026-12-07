module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.LongCubicRefinements
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def rank27 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,5090,7553,8950,11616,14731,15659,18942,21849,25127,28238,31369]

theorem attains27 : GlobalCubicCertificate.Attains rank27 27 25127 15625 24 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper27 : FrontierMinimax.numerator 15625 27≤25127 :=
  GlobalCubicValue.upper (by decide) attains27

def rank29 : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,2084,2726,3118,3865,5518,6294,8087,13386,14595,16933,19866,23420,28010,30390,35620,39362,42987]

theorem attains29 : GlobalCubicCertificate.Attains rank29 29 35620 19683 26 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper29 : FrontierMinimax.numerator 19683 29≤35620 :=
  GlobalCubicValue.upper (by decide) attains29

def rank30 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,3513,5354,5989,8310,9766,13216,18353,22792,25266,29155,33122,36893,40308,44807,51044]

theorem attains30 : GlobalCubicCertificate.Attains rank30 30 12761 6750 29 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper30 : FrontierMinimax.numerator 6750 30≤12761 :=
  GlobalCubicValue.upper (by decide) attains30

end Erdos41.LongCubicRefinements
#print axioms Erdos41.LongCubicRefinements.attains27
#print axioms Erdos41.LongCubicRefinements.upper27
#print axioms Erdos41.LongCubicRefinements.attains29
#print axioms Erdos41.LongCubicRefinements.upper29
#print axioms Erdos41.LongCubicRefinements.attains30
#print axioms Erdos41.LongCubicRefinements.upper30
