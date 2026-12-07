import NineQuartetTenCover
import NineQuartetPage54

namespace Erdos132.NineQuartetCensus.Ten54
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000

def cover386 : Covers := ⟨[521728,519680,522752,523264],[0x421084200000000421080000000000000000000000200000000010842000000,0x8000000000000000000000000000000042000000000000800000000000000000000000000000000,0x40000000000000000000000000000802100000004200040000001080010000000000,0x4000042000021,0,0x100420000000c600080000000000000000000042100000000000000,0x20000210c0000c6000042000000000000800,0x842000000000000000000000000000000000000000000000000000000000000,0,0,0,0]⟩

theorem row386_covered : Page54.row386.tenChecked cover386=true := by decide +kernel
#print axioms row386_covered

def cover387 : Covers := ⟨[],[0]⟩

theorem row387_covered : Page54.row387.tenChecked cover387=true := by decide +kernel
#print axioms row387_covered

def cover388 : Covers := ⟨[],[0]⟩

theorem row388_covered : Page54.row388.tenChecked cover388=true := by decide +kernel
#print axioms row388_covered

def cover389 : Covers := ⟨[],[0]⟩

theorem row389_covered : Page54.row389.tenChecked cover389=true := by decide +kernel
#print axioms row389_covered

def cover390 : Covers := ⟨[519680,521728,0xfb006,522752],[0xc6318c6318c410842108421080000000000000000000000000421084210842000000,0,0,0x6318c6318c6208421084210840000000000000000000000,0,0]⟩

theorem row390_covered : Page54.row390.tenChecked cover390=true := by decide +kernel
#print axioms row390_covered

end Erdos132.NineQuartetCensus.Ten54
