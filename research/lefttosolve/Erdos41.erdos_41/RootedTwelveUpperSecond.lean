module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.RootedTwelveUpperSecond

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def row13 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1589]

theorem attained13 : GlobalCubicCertificate.Attains row13 13 1589 2197 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row14 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1617,1937]

theorem attained14 : GlobalCubicCertificate.Attains row14 14 1617 2197 12 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row15 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1589,2132,2668]

theorem attained15 : GlobalCubicCertificate.Attains row15 15 2668 3375 14 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row16 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1589,2132,2668,3366]

theorem attained16 : GlobalCubicCertificate.Attains row16 16 1683 2048 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row17 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1703,2239,2782,3293,4302]

theorem attained17 : GlobalCubicCertificate.Attains row17 17 4302 4913 16 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row18 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,1907,2198,2996,3504,4556,5536]

theorem attained18 : GlobalCubicCertificate.Attains row18 18 692 729 17 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row19 : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,2002,2545,3358,3649,4681,5636,6787]

theorem attained19 : GlobalCubicCertificate.Attains row19 19 3358 3375 14 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

end Erdos41.RootedTwelveUpperSecond
#print axioms Erdos41.RootedTwelveUpperSecond.attained13
#print axioms Erdos41.RootedTwelveUpperSecond.attained14
#print axioms Erdos41.RootedTwelveUpperSecond.attained15
#print axioms Erdos41.RootedTwelveUpperSecond.attained16
#print axioms Erdos41.RootedTwelveUpperSecond.attained17
#print axioms Erdos41.RootedTwelveUpperSecond.attained18
#print axioms Erdos41.RootedTwelveUpperSecond.attained19
