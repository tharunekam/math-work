module
prelude
public import GlobalCubicCertificate

@[expose] public section
namespace Erdos41.GlobalRankUpper

def row9 : List Nat := [0,2,8,21,45,54,122,194,278]

theorem attained9 : GlobalCubicCertificate.Attains row9 9 278 729 8 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row10 : List Nat := [0,2,5,14,34,47,143,215,303,406]

theorem attained10 : GlobalCubicCertificate.Attains row10 10 215 512 7 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),
    by decide,by decide,by decide⟩

def row11 : List Nat := [0,1,7,29,38,55,144,238,311,451,607]

theorem attained11 : GlobalCubicCertificate.Attains row11 11 119 256 7 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),
    by decide,by decide,by decide⟩

end Erdos41.GlobalRankUpper
#print axioms Erdos41.GlobalRankUpper.attained9
#print axioms Erdos41.GlobalRankUpper.attained10
#print axioms Erdos41.GlobalRankUpper.attained11
