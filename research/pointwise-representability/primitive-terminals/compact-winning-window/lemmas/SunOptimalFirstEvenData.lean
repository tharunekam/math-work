module
prelude
public import lemmas.SunOptimalWindow

@[expose] public section

/-! The verified residue and square-sum certificates for the offset 4·9^b + 1·25^d. -/
set_option maxRecDepth 10000

namespace SunOptimalFirstEven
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
def nine2387 : List Nat := [1,9,81,729,1787,1761,1527,1808,1950,841,408,1285,2017,1444,1061]
def fiveSq2387 : List Nat := [1,25,625,1303,1544,408,652,1978,1710,2171,1761,1059,218,676,191]

/-- Packed moduli and residues for the obstruction rows. -/
def params : Nat := 0x93c9531331550b118f06d08502008506a08504308508408500f05d0570d90480d90280d90590d90940d90020d90030d90970d90370d901f0d90d30d908d0d90d00d90580d90b50d90050d90be0d90880d907f0d901d01f07908500d08505405d01b05d0100d90300d907c0d909b0d90530d90140d906b0d900d01f03604503605d05105d05a05d02105d00101f00b01f01803900905d05d0d900c03900303902703901503900c02101502101202101e02101b02100001700001300301501201500c01500000b002003000007

end SunOptimalFirstEven
