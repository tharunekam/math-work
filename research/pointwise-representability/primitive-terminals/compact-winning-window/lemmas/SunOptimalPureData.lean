module
prelude
public import lemmas.SunOptimalWindow

@[expose] public section

/-! The verified residue and square-sum certificates for the offset 1·9^b + 1·25^d. -/
set_option maxRecDepth 10000

namespace SunOptimalPure
open SunOptimalWindow

def nine3 : List Nat := [1,0]
def fiveSq3 : List Nat := [1]
def nine7 : List Nat := [1,2,4]
def fiveSq7 : List Nat := [1,4,2]
def nine11 : List Nat := [1,9,4,3,5]
def fiveSq11 : List Nat := [1,3,9,5,4]
def nine19 : List Nat := [1,9,5,7,6,16,11,4,17]
def fiveSq19 : List Nat := [1,6,17,7,4,5,11,9,16]
def nine21 : List Nat := [1,9,18,15]
def fiveSq21 : List Nat := [1,4,16]
def nine23 : List Nat := [1,9,12,16,6,8,3,4,13,2,18]
def fiveSq23 : List Nat := [1,2,4,8,16,9,18,13,3,6,12]
def nine31 : List Nat := [1,9,19,16,20,25,8,10,28,4,5,14,2,18,7]
def fiveSq31 : List Nat := [1,25,5]
def nine33 : List Nat := [1,9,15,3,27,12]
def fiveSq33 : List Nat := [1,25,31,16,4]
def nine57 : List Nat := [1,9,24,45,6,54,30,42,36,39]
def fiveSq57 : List Nat := [1,25,55,7,4,43,49,28,16]
def nine69 : List Nat := [1,9,12,39,6,54,3,27,36,48,18,24]
def fiveSq69 : List Nat := [1,25,4,31,16,55,64,13,49,52,58]
def nine93 : List Nat := [1,9,81,78,51,87,39,72,90,66,36,45,33,18,69,63]
def fiveSq93 : List Nat := [1,25,67]
def nine133 : List Nat := [1,9,81,64,44,130,106,23,74]
def fiveSq133 : List Nat := [1,25,93,64,4,100,106,123,16]
def nine217 : List Nat := [1,9,81,78,51,25,8,72,214,190,191,200,64,142,193]
def fiveSq217 : List Nat := [1,25,191]
def nine341 : List Nat := [1,9,81,47,82,56,163,103,245,159,67,262,312,80,38]
def fiveSq341 : List Nat := [1,25,284,280,180,67,311,273,5,125,56,36,218,335,191]
def nine399 : List Nat := [1,9,81,330,177,396,372,156,207,267]
def fiveSq399 : List Nat := [1,25,226,64,4,100,106,256,16]
def nine589 : List Nat := [1,9,81,140,82,149,163,289,245,438,408,138,64,576,472,125,536,112,419,237,366,349,196,586,562,346,169,343,142,100,311,443,453,543,175,397,39,351,214,159,253,510,467,80,131]
def fiveSq589 : List Nat := [1,25,36,311,118,5,125,180,377]
def nine2387 : List Nat := [1,9,81,729,1787,1761,1527,1808,1950,841,408,1285,2017,1444,1061]
def fiveSq2387 : List Nat := [1,25,625,1303,1544,408,652,1978,1710,2171,1761,1059,218,676,191]

/-- Packed moduli and residues for the obstruction rows. -/
def params : Nat := 0x10b24d0299530f815508718f06108501008500808502808504208500905d0d50d904a0d90630d90b40d904f0d90980d909b0d90830d90580d902e0d90a70d90ae0d906e0d90220d90550d90260d90480d90ba0d90360d90a90d90820d909e0d900304509018f01d08501805d03905d01e05d05105d05405d02405d0c80d903e0d907c0d904a0850d40d908e0d901f0d900101f01d01f00603902108500c05d00c04500f03902a03900b01f03003901203900005d01502101e02100302100f02101802100001700001300301500f01500601500000b000007002003

end SunOptimalPure
