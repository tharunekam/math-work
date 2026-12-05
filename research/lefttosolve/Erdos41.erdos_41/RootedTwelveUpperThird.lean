module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.RootedTwelveUpperThird

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def row13 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1484]

theorem attained13 : GlobalCubicCertificate.Attains row13 13 1484 2197 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row14 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1615,1964]

theorem attained14 : GlobalCubicCertificate.Attains row14 14 1615 2197 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row15 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1596,2117,2661]

theorem attained15 : GlobalCubicCertificate.Attains row15 15 887 1125 14 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row16 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1596,2117,2661,3530]

theorem attained16 : GlobalCubicCertificate.Attains row16 16 1765 2048 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row17 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1648,2169,3070,3711,4498]

theorem attained17 : GlobalCubicCertificate.Attains row17 17 4498 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row18 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1981,2502,3235,3779,4697,5606]

theorem attained18 : GlobalCubicCertificate.Attains row18 18 2803 2916 17 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row19 : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,2083,2604,3245,4109,4653,5661,6867]

theorem attained19 : GlobalCubicCertificate.Attains row19 19 4109 4096 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

end Erdos41.RootedTwelveUpperThird
#print axioms Erdos41.RootedTwelveUpperThird.attained13
#print axioms Erdos41.RootedTwelveUpperThird.attained14
#print axioms Erdos41.RootedTwelveUpperThird.attained15
#print axioms Erdos41.RootedTwelveUpperThird.attained16
#print axioms Erdos41.RootedTwelveUpperThird.attained17
#print axioms Erdos41.RootedTwelveUpperThird.attained18
#print axioms Erdos41.RootedTwelveUpperThird.attained19
