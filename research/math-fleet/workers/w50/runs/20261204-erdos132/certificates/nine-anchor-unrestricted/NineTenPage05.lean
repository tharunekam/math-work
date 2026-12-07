import NineQuartetTenCover
import NineQuartetPage05

namespace Erdos132.NineQuartetCensus.Ten05
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000

def cover50 : Covers := ⟨[],[0]⟩

theorem row50_covered : Page05.row50.tenChecked cover50=true := by decide +kernel
#print axioms row50_covered

def cover53 : Covers := ⟨[519680,522752,521728,0x17a601,523264],[0,0,0,0x210840008400080200002100020080000001000000000000000000000000000000,0x84210802108400084000802000000000000000,0x842100420004210000108020084000842000021000210000008000000108000000000000000000,66,0x4200840100420010600000100000]⟩

theorem row53_covered : Page05.row53.tenChecked cover53=true := by decide +kernel
#print axioms row53_covered

def cover54 : Covers := ⟨[],[0]⟩

theorem row54_covered : Page05.row54.tenChecked cover54=true := by decide +kernel
#print axioms row54_covered

def cover55 : Covers := ⟨[],[0]⟩

theorem row55_covered : Page05.row55.tenChecked cover55=true := by decide +kernel
#print axioms row55_covered

def cover56 : Covers := ⟨[519680,522752,521728,0x17d401,0x17ca01,0x17cc01,523264],[0x42130c20000000084208000000021082000000,0x10800100000000001000000000,0,0,0,0,0,0x421310200000000842080000000000000000000000000000000000000000000000000000000000,0x21084000000000001084210806298a000001084c408000,0x10842000000000210840000021084210000,0,0]⟩

theorem row56_covered : Page05.row56.tenChecked cover56=true := by decide +kernel
#print axioms row56_covered

end Erdos132.NineQuartetCensus.Ten05
