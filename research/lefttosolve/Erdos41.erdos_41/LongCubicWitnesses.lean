module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.LongCubicWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def rank27 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,5090,6467,8974,11858,13892,16663,19837,20624,24601,28274,31500]

theorem attains27 : GlobalCubicCertificate.Attains rank27 27 19837 12167 22 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper27 : FrontierMinimax.numerator 12167 27≤19837 :=
  GlobalCubicValue.upper (by decide) attains27

def rank28 : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,5087,6024,6415,8607,10486,13314,15428,19141,22498,26191,30005,34169,37772]

theorem attains28 : GlobalCubicCertificate.Attains rank28 28 34169 19683 26 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper28 : FrontierMinimax.numerator 19683 28≤34169 :=
  GlobalCubicValue.upper (by decide) attains28

def rank29 : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,2084,2726,3118,3865,5518,6294,8087,9013,11492,13764,17909,21780,24084,30522,35211,40208,43075]

theorem attains29 : GlobalCubicCertificate.Attains rank29 29 359 196 27 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper29 : FrontierMinimax.numerator 196 29≤359 :=
  GlobalCubicValue.upper (by decide) attains29

def rank30 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,3513,5354,5989,8310,9766,12103,17867,20868,26370,28791,31756,37796,40785,44731,51238]

theorem attains30 : GlobalCubicCertificate.Attains rank30 30 37796 19683 26 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem upper30 : FrontierMinimax.numerator 19683 30≤37796 :=
  GlobalCubicValue.upper (by decide) attains30

end Erdos41.LongCubicWitnesses
#print axioms Erdos41.LongCubicWitnesses.attains27
#print axioms Erdos41.LongCubicWitnesses.upper27
#print axioms Erdos41.LongCubicWitnesses.attains28
#print axioms Erdos41.LongCubicWitnesses.upper28
#print axioms Erdos41.LongCubicWitnesses.attains29
#print axioms Erdos41.LongCubicWitnesses.upper29
#print axioms Erdos41.LongCubicWitnesses.attains30
#print axioms Erdos41.LongCubicWitnesses.upper30
