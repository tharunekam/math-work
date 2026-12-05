module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.RootedTwelveAtTwenty

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def firstRow : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864,1842,2296,3412,3831,4941,6042,6986,8190]

theorem first : GlobalCubicCertificate.Attains firstRow 20 1007 972 17 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def secondRow : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868,2221,2363,3395,3715,5125,5664,6991,8374]

theorem second : GlobalCubicCertificate.Attains secondRow 20 4187 4000 19 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

def thirdRow : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879,1720,2271,3364,4345,4889,5758,6826,8450]

theorem third : GlobalCubicCertificate.Attains thirdRow 20 4345 4096 15 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 972 20≤1007 :=
  GlobalCubicValue.upper (by decide) first

end Erdos41.RootedTwelveAtTwenty
#print axioms Erdos41.RootedTwelveAtTwenty.first
#print axioms Erdos41.RootedTwelveAtTwenty.second
#print axioms Erdos41.RootedTwelveAtTwenty.third
#print axioms Erdos41.RootedTwelveAtTwenty.global_upper
