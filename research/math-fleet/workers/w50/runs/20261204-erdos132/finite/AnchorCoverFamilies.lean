import AnchorCoverCore

namespace Erdos132.AnchorCovers

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def family00 : List (Triple 9) := [⟨0,1,3⟩,⟨2,4,5⟩]
theorem family00_checked : covers 8 family00=true := by decide

def family01 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩]
theorem family01_checked : covers 8 family01=true := by decide

def family02 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,6⟩,⟨1,4,7⟩,⟨2,5,8⟩,⟨0,1,5⟩,⟨0,2,4⟩,⟨1,2,3⟩]
theorem family02_checked : covers 6 family02=true := by decide

def family03 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,6⟩]
theorem family03_checked : covers 8 family03=true := by decide

def family04 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,6⟩,⟨1,4,7⟩,⟨2,5,8⟩,⟨0,1,8⟩,⟨0,2,7⟩,⟨1,2,3⟩]
theorem family04_checked : covers 6 family04=true := by decide

def family05 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,6⟩,⟨1,4,8⟩,⟨2,5,7⟩,⟨0,1,5⟩,⟨0,2,4⟩,⟨1,2,3⟩]
theorem family05_checked : covers 6 family05=true := by decide

def family06 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,6⟩,⟨1,5,7⟩,⟨2,4,8⟩,⟨0,1,4⟩,⟨0,2,5⟩,⟨1,2,3⟩]
theorem family06_checked : covers 6 family06=true := by decide

def family07 : List (Triple 9) := [⟨0,1,4⟩,⟨2,3,5⟩]
theorem family07_checked : covers 8 family07=true := by decide

def family08 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,6⟩,⟨1,4,7⟩,⟨1,5,8⟩,⟨0,2,4⟩,⟨1,2,3⟩,⟨0,2,3⟩]
theorem family08_checked : covers 6 family08=true := by decide

def family09 : List (Triple 9) := [⟨0,1,3⟩,⟨2,4,6⟩]
theorem family09_checked : covers 8 family09=true := by decide

def family10 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨0,6,7⟩,⟨1,6,8⟩,⟨2,7,8⟩,⟨0,3,8⟩,⟨1,2,6⟩,⟨0,4,8⟩]
theorem family10_checked : covers 6 family10=true := by decide

def family11 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,8⟩,⟨1,4,6⟩,⟨0,5,7⟩,⟨1,2,3⟩,⟨0,2,4⟩,⟨1,2,4⟩]
theorem family11_checked : covers 6 family11=true := by decide

def family12 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,7⟩,⟨1,4,6⟩,⟨2,5,8⟩,⟨0,1,5⟩,⟨0,2,4⟩,⟨1,2,3⟩]
theorem family12_checked : covers 6 family12=true := by decide

def family13 : List (Triple 9) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨0,6,7⟩,⟨2,6,8⟩,⟨1,3,7⟩,⟨0,4,8⟩,⟨1,4,5⟩,⟨0,3,5⟩]
theorem family13_checked : covers 6 family13=true := by decide

def family14 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩]
theorem family14_checked : covers 8 family14=true := by decide

def family15 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,9⟩,⟨1,4,9⟩,⟨2,5,6⟩,⟨2,7,8⟩,⟨0,4,6⟩,⟨1,3,5⟩,⟨0,5,9⟩,⟨2,3,6⟩,⟨0,1,4⟩]
theorem family15_checked : covers 6 family15=true := by decide

def family16 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,9⟩]
theorem family16_checked : covers 8 family16=true := by decide

def family17 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨0,6,7⟩,⟨1,8,9⟩,⟨2,6,8⟩,⟨2,7,9⟩,⟨0,3,8⟩,⟨1,4,6⟩,⟨5,6,9⟩,⟨4,7,8⟩,⟨0,4,9⟩,⟨1,2,3⟩,⟨0,1,3⟩,⟨1,3,6⟩]
theorem family17_checked : covers 6 family17=true := by decide

def family18 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,6⟩,⟨5,7,8⟩]
theorem family18_checked : covers 8 family18=true := by decide

def family19 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,9⟩,⟨1,5,9⟩,⟨2,4,6⟩,⟨2,7,8⟩,⟨0,5,6⟩,⟨1,3,4⟩,⟨0,4,9⟩,⟨2,3,6⟩,⟨0,1,5⟩]
theorem family19_checked : covers 6 family19=true := by decide

def family20 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨0,6,7⟩,⟨1,8,9⟩,⟨2,6,8⟩,⟨2,7,9⟩,⟨0,3,8⟩,⟨1,4,6⟩,⟨0,5,9⟩,⟨5,7,8⟩,⟨1,3,7⟩,⟨3,6,9⟩]
theorem family20_checked : covers 6 family20=true := by decide

def family21 : List (Triple 10) := [⟨0,1,3⟩,⟨2,4,5⟩,⟨6,7,8⟩]
theorem family21_checked : covers 8 family21=true := by decide

def family22 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨0,6,7⟩,⟨1,2,6⟩]
theorem family22_checked : covers 8 family22=true := by decide

def family23 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,4,9⟩,⟨1,3,9⟩,⟨2,5,6⟩,⟨2,7,8⟩,⟨0,3,6⟩,⟨1,4,5⟩,⟨0,5,9⟩,⟨2,4,6⟩,⟨0,1,3⟩]
theorem family23_checked : covers 6 family23=true := by decide

def family24 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,9⟩,⟨1,4,9⟩,⟨2,5,6⟩,⟨2,7,8⟩,⟨1,3,6⟩,⟨0,4,5⟩,⟨2,4,6⟩,⟨1,5,7⟩,⟨0,1,8⟩,⟨1,2,3⟩]
theorem family24_checked : covers 6 family24=true := by decide

def family25 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,9⟩,⟨1,4,9⟩,⟨2,5,7⟩,⟨0,4,6⟩,⟨1,3,8⟩,⟨2,6,9⟩,⟨0,5,8⟩,⟨1,5,6⟩,⟨2,4,7⟩]
theorem family25_checked : covers 6 family25=true := by decide

def family26 : List (Triple 10) := [⟨0,1,2⟩,⟨3,4,5⟩,⟨6,7,8⟩,⟨0,3,9⟩,⟨1,4,9⟩,⟨2,5,6⟩,⟨2,7,8⟩,⟨0,4,6⟩,⟨1,3,5⟩,⟨2,3,6⟩,⟨0,5,7⟩,⟨0,1,8⟩,⟨0,2,4⟩]
theorem family26_checked : covers 6 family26=true := by decide

def family27 : List (Triple 10) := [⟨0,1,3⟩,⟨2,4,5⟩,⟨6,7,9⟩]
theorem family27_checked : covers 8 family27=true := by decide

end Erdos132.AnchorCovers
#print axioms Erdos132.AnchorCovers.family00_checked
#print axioms Erdos132.AnchorCovers.family01_checked
#print axioms Erdos132.AnchorCovers.family02_checked
#print axioms Erdos132.AnchorCovers.family03_checked
#print axioms Erdos132.AnchorCovers.family04_checked
#print axioms Erdos132.AnchorCovers.family05_checked
#print axioms Erdos132.AnchorCovers.family06_checked
#print axioms Erdos132.AnchorCovers.family07_checked
#print axioms Erdos132.AnchorCovers.family08_checked
#print axioms Erdos132.AnchorCovers.family09_checked
#print axioms Erdos132.AnchorCovers.family10_checked
#print axioms Erdos132.AnchorCovers.family11_checked
#print axioms Erdos132.AnchorCovers.family12_checked
#print axioms Erdos132.AnchorCovers.family13_checked
#print axioms Erdos132.AnchorCovers.family14_checked
#print axioms Erdos132.AnchorCovers.family15_checked
#print axioms Erdos132.AnchorCovers.family16_checked
#print axioms Erdos132.AnchorCovers.family17_checked
#print axioms Erdos132.AnchorCovers.family18_checked
#print axioms Erdos132.AnchorCovers.family19_checked
#print axioms Erdos132.AnchorCovers.family20_checked
#print axioms Erdos132.AnchorCovers.family21_checked
#print axioms Erdos132.AnchorCovers.family22_checked
#print axioms Erdos132.AnchorCovers.family23_checked
#print axioms Erdos132.AnchorCovers.family24_checked
#print axioms Erdos132.AnchorCovers.family25_checked
#print axioms Erdos132.AnchorCovers.family26_checked
#print axioms Erdos132.AnchorCovers.family27_checked
