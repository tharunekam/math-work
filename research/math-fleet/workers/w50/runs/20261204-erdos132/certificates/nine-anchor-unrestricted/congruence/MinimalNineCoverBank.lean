prelude
import MinimalNineCover00
import MinimalNineCover01
import MinimalNineCover02
import MinimalNineCover03
import MinimalNineCover04
import MinimalNineCover05
import MinimalNineCover06
import MinimalNineCover07
import MinimalNineCover08
import MinimalNineCover09
import MinimalNineCover10
import MinimalNineCover11
import MinimalNineCover12
import MinimalNineCover13
import MinimalNineCover14
import MinimalNineCover15
import MinimalNineCover16
import MinimalNineCover17
import MinimalNineCover18

namespace Erdos132.MinimalNineCover
set_option maxRecDepth 80000
set_option maxHeartbeats 5000000

def bank := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18
def chosen : List (Nat × Nat) := [(21,0x780000000000a00000000000000024001ffff0000000007fffffffffff),(108,0x60800000000f86000000380001cc03800002480000001201e0000000000000001407fffffffffff),(142,0xfc00000007840078a1400000000001000300000007f00000001ca52000000000000007fffffffffff),(196,0x61820980480006001ff838260184038000024800000c120600000007f000000010008b62d16dbff),(292,0x7040071f3e00000000011c80a05912685b7f1014001a038000046410c20019ec52000098),(331,0x80000000000000000000000000000000000000),(340,0x1e780600020078ad4060380a4005038680024807f000121c04a52000000000000001148522924ff),(365,0x3a801e0382380b9b3c004680000af400ec00001031400d0000006f20000009b79ebf800882f1c44c),(477,0x100c00420000000020000078000191422401140f0000303aae0000800000078bffbfbffffe08041058),(518,0x110124ca8e200911400002d0b00416770244c1fff2040e001f7fba00f19024c80928020683d9052),(553,0x10019f0585000000004f851b0343380206ad80007ff5fe000000400f0f7fd7eeaf98a4721480da)]

theorem bank_valid : (bank.all fun r=>acceptable r.2)=true := by
  simp only [bank,List.all_append,rows00_good,rows01_good,rows02_good,rows03_good,rows04_good,rows05_good,rows06_good,rows07_good,rows08_good,rows09_good,rows10_good,rows11_good,rows12_good,rows13_good,rows14_good,rows15_good,rows16_good,rows17_good,rows18_good,Bool.true_and]

theorem bank_size : bank.length=470 := by decide +kernel
theorem selected_result : chosen.length=11 ∧ (chosen.all fun r => bank.contains r)=true ∧
    ((List.range 325).all fun o => (chosen.any fun r=>r.2.testBit o)==(!(o==213 || o==214)))=true := by decide +kernel

end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.bank_valid
#print axioms Erdos132.MinimalNineCover.bank_size
#print axioms Erdos132.MinimalNineCover.selected_result
