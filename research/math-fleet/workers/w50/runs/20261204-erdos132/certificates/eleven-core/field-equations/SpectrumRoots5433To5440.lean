import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5433
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1368264b448,[0x3213210,0x4214210,0x4213210,0x5214210,0x4314210,0x5314210],[
    ⟨[(4,1),(10,-8),(25,8)],-8,[(0,0),(0,0)],[(0,[(2,2),(3,6),(5,-27),(7,1)]),(1,[(2,16),(5,-16),(7,8)]),(2,[(3,-8),(5,36),(7,4)]),(3,[(5,-16),(7,8)]),(4,[(5,8)]),(5,[(5,8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1368264b448,[0x3213210,0x5214210,0x4314210,0x4214210,0x4213210,0x5314210],[
    ⟨[(2,4),(3,-8)],-1,[(0,0),(0,0)],[(1,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,8),(5,-8),(7,-8)],-2,[(0,0),(0,0)],[(3,[(1,1)]),(4,[(1,4)]),(5,[(1,-4)]),(6,[(1,4)]),(7,[(1,-4)]),(8,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-8),(25,8)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5433
#print axioms Erdos132.ElevenSpectrum.Root5433.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5433.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5434
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9248a64b448,[0x3213210],[
    ⟨[(2,-1),(3,3)],-2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9248a64b448,[0x3213210,0x4213210,0x4214210,0x4314210,0x4323210,0x5423210],[
    ⟨[(2,3),(3,-9)],-1,[(0,0),(0,0)],[(0,[(4,3)])]⟩,
    ⟨[(2,1),(5,-9)],2,[(0,0),(0,0)],[(1,[(4,-2)]),(2,[(1,-3)]),(3,[(1,18)]),(4,[(1,-9)]),(5,[(1,18)])]⟩,
    ⟨[(2,4),(7,-9)],4,[(0,0),(0,0)],[(2,[(4,-16),(14,36)]),(3,[(1,30)]),(4,[(1,-81)]),(5,[(1,-27)]),(6,[(1,27)]),(7,[(1,-18)]),(8,[(1,-27)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5434
#print axioms Erdos132.ElevenSpectrum.Root5434.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5434.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5435
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd82db28b448,[0x5213210,0x3213210,0x5313210,0x4323210,0x5323210,0x5433210,0x5215210,0x5315210,0x5435210,0x4213210,0x5413210,0x5315310],[
    ⟨[(2,1),(3,5)],-2,[(0,0),(1,0)],[(0,[(1,-2)]),(1,[(1,2)]),(2,[(1,-5)]),(3,[(1,-2)]),(4,[(1,4)]),(5,[(1,2)]),(6,[(1,-3)]),(7,[(1,-4)]),(8,[(1,-2)]),(9,[(1,3)]),(10,[(1,3)]),(11,[(1,-3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd82db28b448,[0x4213210,0x5213210,0x5313210,0x5413210,0x3213210,0x4323210,0x5323210,0x5433210,0x5215210,0x5315210,0x5435210,0x5315310],[
    ⟨[(2,-1),(3,-5)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-5)],2,[(0,0),(0,0)],[(1,[(4,8),(10,-10)]),(2,[(1,-15)]),(3,[(1,60)]),(4,[(1,-25)]),(5,[(1,-15)]),(6,[(1,-35)]),(7,[(1,-40)]),(8,[(1,80)]),(9,[(1,40)]),(10,[(1,-10)]),(11,[(1,20)]),(12,[(1,-40)]),(13,[(1,15)])]⟩,
    ⟨[(2,1),(7,-5)],-2,[(0,0),(0,0)],[(2,[(4,-2)]),(3,[(1,-15)]),(4,[(1,10)]),(5,[(1,15)]),(6,[(1,-15)]),(7,[(1,-20)]),(8,[(1,-10)]),(9,[(1,20)]),(10,[(1,10)]),(11,[(1,5)]),(12,[(1,10)]),(13,[(1,-10)]),(14,[(1,20)])]⟩]⟩
def seed0 : Poly := [(2,1),(3,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5435
#print axioms Erdos132.ElevenSpectrum.Root5435.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5435.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5436
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd82db493448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210],[
    ⟨[(4,1),(10,-5),(25,5)],-16,[(0,0)],[(0,[(1,-17)]),(1,[(1,-10)]),(2,[(1,23)]),(3,[(1,44)]),(4,[(1,-23)]),(5,[(1,94)]),(6,[(1,15)]),(7,[(1,-35)]),(8,[(1,49)]),(9,[(1,-93)]),(10,[(1,14)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd82db493448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210],[
    ⟨[(2,15),(3,-5),(5,-20)],-4,[(0,0),(0,0)],[(1,[(1,15)]),(2,[(1,10)]),(3,[(1,5)]),(4,[(1,-40)]),(5,[(1,-5)]),(6,[(1,-30)]),(7,[(1,-25)]),(8,[(1,-5)]),(9,[(1,-5)]),(10,[(1,65)]),(11,[(1,-30)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,5),(5,-5),(7,-5)],4,[(0,0),(0,0)],[(3,[(1,-5)]),(5,[(1,-5)]),(6,[(1,10)]),(7,[(1,5)]),(8,[(1,10)]),(9,[(1,5)]),(10,[(1,5)]),(11,[(1,5)]),(12,[(1,-25)]),(13,[(1,10)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-5),(25,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5436
#print axioms Erdos132.ElevenSpectrum.Root5436.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5436.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5437
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9244a2d3448,[0x3213210,0x5213210,0x5323210,0x4213210,0x4313210,0x4323210,0x5423210,0x5433210,0x5413210,0x5214210,0x4324210,0x4314310,0x4324310,0x4324320],[
    ⟨[(4,1),(10,-8),(25,13)],4,[(1,0)],[(0,[(1,-1)]),(1,[(1,7)]),(2,[(1,-3)]),(3,[(1,-1)]),(4,[(1,4)]),(5,[(1,-2)]),(6,[(1,14)]),(7,[(1,1)]),(8,[(1,-7)]),(9,[(1,-14)]),(10,[(1,7)]),(11,[(1,5)]),(12,[(1,-20)]),(13,[(1,13)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9244a2d3448,[0x4213210,0x5213210,0x4313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4324210,0x4314310,0x3213210,0x4324310,0x4324320],[
    ⟨[(2,13),(3,-13),(5,-26)],2,[(0,0),(0,0)],[(0,[(2,26)]),(1,[(1,-182)]),(2,[(1,559)]),(3,[(1,-195)]),(4,[(1,-559)]),(5,[(1,195)]),(6,[(1,-338)]),(7,[(1,1066)]),(8,[(1,338)]),(9,[(1,91)]),(10,[(1,-910)]),(11,[(1,143)]),(12,[(1,13)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,26),(7,-13)],-4,[(0,0),(0,0)],[(2,[(7,52)]),(3,[(1,-299)]),(4,[(1,611)]),(5,[(1,234)]),(6,[(1,-611)]),(7,[(1,-52)]),(8,[(1,-377)]),(9,[(1,1118)]),(10,[(1,195)]),(11,[(1,182)]),(12,[(1,-806)]),(13,[(1,39)]),(14,[(1,325)]),(15,[(1,-91)]),(16,[(1,-156)]),(17,[(1,-169)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-8),(25,13)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5437
#print axioms Erdos132.ElevenSpectrum.Root5437.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5437.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5438
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x924ca2d3448,[0x3213210,0x5313210,0x4213210,0x4313210,0x4323210,0x5213210,0x5323210,0x5423210,0x5214210,0x5215210,0x5413210,0x4214210,0x4314310,0x4324320],[
    ⟨[(2,-4),(3,7)],12,[(1,0),(3,0)],[(0,[(1,26)]),(1,[(1,51)]),(2,[(1,-25)]),(3,[(1,-9)]),(4,[(1,-75)]),(5,[(1,15)]),(6,[(1,75)]),(7,[(1,-183)]),(8,[(1,100)]),(9,[(1,-8)]),(10,[(1,60)]),(11,[(1,-3)]),(12,[(1,-39)]),(13,[(1,21)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x924ca2d3448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x4323210,0x5323210,0x5423210,0x5214210,0x5215210,0x5413210,0x4314310,0x4214210,0x5415210,0x5415310],[
    ⟨[(2,4),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],-24,[(0,0),(0,0)],[(1,[(4,6),(6,84),(10,-42)]),(2,[(1,-98)]),(3,[(1,49)]),(4,[(1,-147)]),(5,[(1,147)]),(6,[(1,-147)]),(7,[(1,343)]),(8,[(1,-343)]),(9,[(1,1029)]),(10,[(1,-490)]),(11,[(1,98)]),(12,[(1,-294)]),(13,[(1,147)])]⟩,
    ⟨[(2,3),(7,-7)],24,[(0,0),(0,0)],[(2,[(4,-18),(10,42)]),(3,[(1,-84)]),(4,[(1,105)]),(5,[(1,-147)]),(6,[(1,35)]),(7,[(1,-119)]),(8,[(1,147)]),(9,[(1,-147)]),(10,[(1,441)]),(11,[(1,-126)]),(12,[(1,-28)]),(13,[(1,-98)]),(14,[(1,49)]),(15,[(1,42)]),(16,[(1,28)]),(17,[(1,-28)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5438
#print axioms Erdos132.ElevenSpectrum.Root5438.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5438.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5439
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb40909b448,[0x5213210,0x4213210,0x4313210,0x3213210,0x4323210,0x5323210,0x5313210,0x5423210,0x5413210,0x5433210,0x4214210,0x4314210,0x5314210,0x5315310],[
    ⟨[(2,-4),(3,7)],-138,[(1,0),(2,0)],[(0,[(1,-173)]),(1,[(1,290)]),(2,[(1,-90)]),(3,[(1,-441)]),(4,[(1,-149)]),(5,[(1,51)]),(6,[(1,-101)]),(7,[(1,308)]),(8,[(1,328)]),(9,[(1,-27)]),(10,[(1,64)]),(11,[(1,56)]),(12,[(1,-310)]),(13,[(1,207)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb40909b448,[0x4213210,0x3213210,0x5313210,0x5413210,0x4313210,0x5213210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414310,0x5315310,0x5414210],[
    ⟨[(2,4),(3,-7)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,3),(5,-7)],-138,[(0,0),(0,0)],[(1,[(4,-138)]),(2,[(1,427)]),(3,[(1,315)]),(4,[(1,-56)]),(5,[(1,-714)]),(6,[(1,-399)]),(7,[(1,-343)]),(8,[(1,504)]),(9,[(1,-273)]),(10,[(1,539)]),(11,[(1,-329)]),(12,[(1,273)]),(13,[(1,-322)]),(14,[(1,-224)]),(15,[(1,826)]),(16,[(1,-322)]),(17,[(1,-483)])]⟩,
    ⟨[(2,1),(7,-7)],276,[(0,0),(0,0)],[(2,[(4,414),(6,-966)]),(3,[(1,-5859)]),(4,[(1,3192)]),(5,[(1,2191)]),(6,[(1,-3500)]),(7,[(1,1463)]),(8,[(1,5390)]),(9,[(1,-3619)]),(10,[(1,2772)]),(11,[(1,-5733)]),(12,[(1,2226)]),(13,[(1,287)]),(14,[(1,-1610)]),(15,[(1,-2828)]),(16,[(1,3626)]),(17,[(1,322)]),(18,[(1,-966)]),(19,[(1,322)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5439
#print axioms Erdos132.ElevenSpectrum.Root5439.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5439.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5440
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9269a050088,[0x4213210,0x4214210,0x4314210,0x5414210,0x5214210,0x4324210,0x5415410],[
    ⟨[(4,4),(6,-8),(9,1)],-4,[(0,0)],[(0,[(1,-3)]),(1,[(1,7)]),(2,[(1,4)]),(3,[(1,4)]),(4,[(1,6)]),(5,[(1,3)]),(6,[(1,-4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9269a050088,[0x4213210,0x4214210,0x5214210,0x4324210,0x5415410,0x4314210],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,1),(5,-2)],-4,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,-1)]),(4,[(1,-2)]),(5,[(1,-1)]),(6,[(1,2)])]⟩,
    ⟨[(2,-2),(3,4),(7,-2)],-6,[(0,0),(0,0)],[(3,[(1,3)]),(4,[(1,-5)]),(5,[(1,-6)]),(6,[(1,-3)]),(7,[(1,6)]),(8,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,4),(6,-8),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5440
#print axioms Erdos132.ElevenSpectrum.Root5440.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5440.coordinates0_checked
