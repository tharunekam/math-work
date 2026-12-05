module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.RootedTwelveUpperFirst

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def row13 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1573]

theorem attained13 : GlobalCubicCertificate.Attains row13 13 121 169 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row14 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1600,2006]

theorem attained14 : GlobalCubicCertificate.Attains row14 14 1003 1372 13 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row15 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1601,2007,2545]

theorem attained15 : GlobalCubicCertificate.Attains row15 15 509 675 14 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row16 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1601,2055,2664,3244]

theorem attained16 : GlobalCubicCertificate.Attains row16 16 811 1024 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row17 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1877,2283,2821,3430,4139]

theorem attained17 : GlobalCubicCertificate.Attains row17 17 1877 2197 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row18 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1686,2266,3029,3638,4674,5093]

theorem attained18 : GlobalCubicCertificate.Attains row18 18 4674 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row19 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,2006,2615,3195,4006,4425,5358,6275]

theorem attained19 : GlobalCubicCertificate.Attains row19 19 2003 2048 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

/-- Explicit unrestricted upper bound at rank nineteen. -/
theorem global_upper19 : FrontierMinimax.numerator 2048 19≤2003 :=
  GlobalCubicValue.upper (by decide) attained19

end Erdos41.RootedTwelveUpperFirst
#print axioms Erdos41.RootedTwelveUpperFirst.attained13
#print axioms Erdos41.RootedTwelveUpperFirst.attained14
#print axioms Erdos41.RootedTwelveUpperFirst.attained15
#print axioms Erdos41.RootedTwelveUpperFirst.attained16
#print axioms Erdos41.RootedTwelveUpperFirst.attained17
#print axioms Erdos41.RootedTwelveUpperFirst.attained18
#print axioms Erdos41.RootedTwelveUpperFirst.attained19
#print axioms Erdos41.RootedTwelveUpperFirst.global_upper19
