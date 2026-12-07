import NineQuartetTenCover
import NineQuartetPage45

namespace Erdos132.NineQuartetCensus.Ten45
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000

def cover322 : Covers := ⟨[519680,521728,523264,522752,911744],[0x1104318c631084410c6318c4318c631042108000000000000318c631042108c6318c410842108420,2]⟩

theorem row322_covered : Page45.row322.tenChecked cover322=true := by decide +kernel
#print axioms row322_covered

def cover323 : Covers := ⟨[519680,522752,521728,523264,0xfa809,0xfb009],[0x8404180600084200840100021004000c000084200840100021004000c0000000000000000000000,0x842100421014601800000000000000000000042108420084210802108600042108401,0,0]⟩

theorem row323_covered : Page45.row323.tenChecked cover323=true := by decide +kernel
#print axioms row323_covered

def cover325 : Covers := ⟨[782852,779780,780804,784388,783364],[0x842000000000000631800000000108400002000000]⟩

theorem row325_covered : Page45.row325.tenChecked cover325=true := by decide +kernel
#print axioms row325_covered

def cover326 : Covers := ⟨[],[0,0]⟩

theorem row326_covered : Page45.row326.tenChecked cover326=true := by decide +kernel
#print axioms row326_covered

def cover327 : Covers := ⟨[521728,519680,523264,522752,910384,911408],[0x18c600006310000000000000000000000000000000000000000000000c6200000000031880108420,0x2008a200000000631800018c400000018c631104318800000000000000000000631000000000,0,0]⟩

theorem row327_covered : Page45.row327.tenChecked cover327=true := by decide +kernel
#print axioms row327_covered

end Erdos132.NineQuartetCensus.Ten45
