import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5375
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb082010040,[0x3213210,0x4213210,0x5313210,0x4313210,0x5214210,0x4314210,0x5413210,0x5424210],[
    ⟨[(4,1),(6,-4),(9,1)],2,[(0,0)],[(0,[(1,-1)]),(1,[(1,-1)]),(2,[(1,-1)]),(3,[(1,1)]),(4,[(1,1)]),(5,[(1,-1)]),(6,[(1,-1)]),(7,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb082010040,[0x4213210,0x4214210,0x5413210,0x5214210,0x5414210,0x5424210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(3,-1),(5,-1)],-2,[(0,0),(0,0)],[(2,[(1,2)]),(3,[(1,-1)]),(4,[(1,2)]),(5,[(1,-2)]),(6,[(1,-2)]),(7,[(1,-2)])]⟩,
    ⟨[(2,2),(7,-1)],-2,[(0,0),(0,0)],[(6,[(1,-1)]),(8,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5375
#print axioms Erdos132.ElevenSpectrum.Root5375.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5375.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5376
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x990c2010040,[0x3213210,0x4213210,0x5413210,0x4323210,0x4214210,0x5313210,0x5433210,0x4314210,0x4324210],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,2)]),(1,[(1,1)]),(2,[(1,-1)]),(3,[(1,-1)]),(4,[(1,-1)]),(5,[(1,2)]),(6,[(1,1)]),(7,[(1,1)]),(8,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x990c2010040,[0x4213210,0x5413210,0x4313210,0x4323210,0x4214210,0x5433210,0x4314210,0x5414210,0x4324210,0x5314210,0x5324210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(3,-1),(5,-1)],2,[(0,0),(0,0)],[(2,[(1,7)]),(3,[(1,-3)]),(4,[(1,-4)]),(5,[(1,3)]),(6,[(1,-3)]),(7,[(1,1)]),(8,[(1,3)]),(9,[(1,2)]),(10,[(1,-1)]),(11,[(1,2)]),(12,[(1,2)])]⟩,
    ⟨[(2,2),(7,-1)],-2,[(0,0),(0,0)],[(3,[(1,-7)]),(4,[(1,4)]),(5,[(1,5)]),(6,[(1,-3)]),(7,[(1,4)]),(8,[(1,-2)]),(9,[(1,-3)]),(10,[(1,-2)]),(11,[(1,2)]),(12,[(1,-1)]),(13,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5376
#print axioms Erdos132.ElevenSpectrum.Root5376.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5376.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5377
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x490c3010040,[0x4314310],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x490c3010040,[0x4314210,0x4314310,0x5414310,0x4324310,0x5434310],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(3,-1),(5,-1)],-2,[(0,0),(0,0)],[(2,[(1,-4)]),(3,[(1,6)]),(4,[(1,15)]),(5,[(1,-2)]),(6,[(1,-7)])]⟩,
    ⟨[(2,2),(7,-1)],2,[(0,0),(0,0)],[(4,[(1,-1)]),(5,[(1,-4)]),(7,[(1,2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5377
#print axioms Erdos132.ElevenSpectrum.Root5377.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5377.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5378
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4965100a040,[0x4214210],[
    ⟨[(4,1),(6,-4),(9,1)],2,[(0,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4965100a040,[0x4214210,0x4314210,0x4213210,0x5213210,0x5313210,0x5423210,0x5414210],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,2),(5,-1)],6,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,2)])]⟩,
    ⟨[(2,-1),(3,4),(7,-1)],-2,[(0,0),(0,0)],[(3,[(1,-1)]),(5,[(1,2)]),(6,[(1,-1)]),(7,[(1,-1)]),(8,[(1,-2)]),(9,[(1,2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5378
#print axioms Erdos132.ElevenSpectrum.Root5378.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5378.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5379
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xcb64840a040,[0x4213210,0x5213210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210],[
    ⟨[(4,1),(6,-3),(9,1)],-2,[(2,0)],[(0,[(1,-1)]),(1,[(1,-1)]),(2,[(1,1)]),(3,[(1,1)]),(4,[(1,1)]),(5,[(1,-1)]),(6,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xcb64840a040,[0x4213210,0x5213210,0x5413210,0x5214210,0x4314210,0x5314210,0x4324210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,1),(3,1),(5,-1)],-2,[(0,0),(2,0)],[(2,[(1,-1)]),(3,[(1,-1)]),(4,[(1,1)]),(5,[(1,1)]),(6,[(1,-1)]),(7,[(1,-1)])]⟩,
    ⟨[(2,-1),(3,3),(7,-1)],-2,[(0,0),(2,0)],[(3,[(1,-1)]),(9,[(1,1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-3),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5379
#print axioms Erdos132.ElevenSpectrum.Root5379.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5379.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5380
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9329829a040,[0x5213210,0x4313210,0x5313210,0x4213210,0x5323210,0x5423210,0x5433210,0x5413210,0x3213210,0x4323210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210,0x4314310,0x5314310],[
    ⟨[(4,3),(6,-5),(9,1)],-12,[(1,0)],[(0,[(1,114)]),(1,[(1,-4)]),(2,[(1,-44)]),(3,[(1,72)]),(4,[(1,-57)]),(5,[(1,84)]),(6,[(1,-99)]),(7,[(1,-40)]),(8,[(1,28)]),(9,[(1,72)]),(10,[(1,-109)]),(11,[(1,30)]),(12,[(1,-11)]),(13,[(1,112)]),(14,[(1,-58)]),(15,[(1,3)]),(16,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9329829a040,[0x5213210,0x4313210,0x5313210,0x3213210,0x4213210,0x4323210,0x5323210,0x5423210,0x5433210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,1),(3,-1),(5,-1)],-12,[(0,0),(0,0)],[(2,[(1,28)]),(3,[(1,2)]),(4,[(1,-22)]),(5,[(1,11)]),(6,[(1,24)]),(7,[(1,24)]),(8,[(1,-17)]),(9,[(1,18)]),(10,[(1,-27)]),(11,[(1,-24)]),(12,[(1,-28)]),(13,[(1,6)]),(14,[(1,-5)]),(15,[(1,44)])]⟩,
    ⟨[(2,-2),(3,3),(7,-1)],3,[(0,0),(0,0)],[(2,[(2,-3)]),(3,[(1,6)]),(4,[(1,1)]),(6,[(1,2)]),(7,[(1,4)]),(8,[(1,4)]),(9,[(1,-3)]),(10,[(1,4)]),(11,[(1,-6)]),(12,[(1,-1)]),(13,[(1,-7)]),(14,[(1,3)]),(15,[(1,-2)]),(16,[(1,5)]),(17,[(1,-6)])]⟩]⟩
def seed0 : Poly := [(4,3),(6,-5),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5380
#print axioms Erdos132.ElevenSpectrum.Root5380.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5380.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5381
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda241050240,[0x3213210,0x5313210,0x5413210,0x4313210,0x4323210,0x5323210,0x5215210,0x5315210,0x5433210,0x5435210],[
    ⟨[(4,-1),(6,-3),(9,1)],-6,[(2,0)],[(0,[(1,-12)]),(1,[(1,6)]),(2,[(1,16)]),(3,[(1,2)]),(4,[(1,-8)]),(5,[(1,19)]),(6,[(1,15)]),(7,[(1,3)]),(8,[(1,6)]),(9,[(1,-3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda241050240,[0x3213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5215210,0x5315210,0x5433210,0x5435210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,-1),(3,1),(5,-1)],6,[(0,0),(0,0)],[(2,[(1,16)]),(3,[(1,-4)]),(4,[(1,-8)]),(5,[(1,-19)]),(6,[(1,13)]),(7,[(1,-23)]),(8,[(1,-17)]),(9,[(1,-4)]),(10,[(1,-8)]),(11,[(1,4)])]⟩,
    ⟨[(2,1),(3,2),(7,-1)],-18,[(0,0),(0,0)],[(2,[(2,18),(7,-6)]),(3,[(1,-15)]),(4,[(1,4)]),(5,[(1,6)]),(6,[(1,17)]),(7,[(1,-13)]),(8,[(1,20)]),(9,[(1,15)]),(10,[(1,3)]),(11,[(1,6)])]⟩]⟩
def seed0 : Poly := [(4,-1),(6,-3),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5381
#print axioms Erdos132.ElevenSpectrum.Root5381.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5381.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5382
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd8251450240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5215210,0x5315210,0x5415210,0x5433210,0x5435210,0x4314310,0x5314310,0x5315310],[
    ⟨[(4,2),(14,-6),(49,1)],24,[(0,0)],[(0,[(1,-51)]),(1,[(1,65)]),(2,[(1,-49)]),(3,[(1,-55)]),(4,[(1,27)]),(5,[(1,-1)]),(6,[(1,65)]),(7,[(1,24)]),(8,[(1,-61)]),(9,[(1,12)]),(10,[(1,50)]),(11,[(1,-25)]),(12,[(1,-12)]),(13,[(1,72)]),(14,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd8251450240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5215210,0x5315210,0x5415210,0x5433210,0x5435210,0x4314310],[
    ⟨[(2,2),(3,-1)],-8,[(0,0),(0,0)],[(1,[(1,-21)]),(2,[(1,15)]),(3,[(1,1)]),(4,[(1,-9)]),(5,[(1,-3)]),(6,[(1,1)]),(7,[(1,15)]),(8,[(1,4)]),(9,[(1,-7)]),(10,[(1,8)]),(11,[(1,-2)]),(12,[(1,1)]),(13,[(1,4)])]⟩,
    ⟨[(2,4),(5,-1)],24,[(0,0),(0,0)],[(2,[(1,93)]),(3,[(1,-67)]),(4,[(1,-13)]),(5,[(1,29)]),(6,[(1,15)]),(7,[(1,11)]),(8,[(1,-67)]),(10,[(1,47)]),(11,[(1,-60)]),(12,[(1,2)]),(13,[(1,-1)]),(14,[(1,-24)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(4,2),(14,-6),(49,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5382
#print axioms Erdos132.ElevenSpectrum.Root5382.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5382.coordinates0_checked
