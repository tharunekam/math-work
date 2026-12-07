import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5391
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4a48209a240,[0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5433210,0x5215210,0x4314310,0x4324310,0x5434310],[
    ⟨[(4,1),(6,-6),(9,2)],-2,[(0,0)],[(0,[(1,6)]),(1,[(1,-5)]),(2,[(1,-4)]),(3,[(1,-7)]),(4,[(1,3)]),(5,[(1,-3)]),(6,[(1,-2)]),(7,[(1,-3)]),(8,[(1,1)]),(9,[(1,1)]),(10,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4a48209a240,[0x4313210,0x5413210,0x4323210,0x5323210,0x5213210,0x5313210,0x5215210,0x5434310,0x3213210,0x4213210,0x5314310,0x4314310,0x4324310],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,4),(5,-2)],-1,[(0,0),(0,0)],[(2,[(1,-2)]),(3,[(1,-4)]),(4,[(1,2)]),(5,[(1,-2)]),(6,[(1,4)]),(7,[(1,-2)]),(8,[(1,-2)]),(9,[(1,-2)])]⟩,
    ⟨[(2,2),(3,2),(7,-2)],-2,[(0,0),(0,0)],[(3,[(1,2)]),(5,[(1,-2)]),(6,[(1,6)]),(7,[(1,4)]),(8,[(1,2)]),(9,[(1,-3)]),(10,[(1,-4)]),(11,[(1,2)]),(12,[(1,-2)]),(13,[(1,-4)]),(14,[(1,2)]),(15,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-6),(9,2)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5391
#print axioms Erdos132.ElevenSpectrum.Root5391.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5391.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5392
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9048a29a240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5215210,0x5315210,0x4314310,0x5413210,0x5433210,0x5315310],[
    ⟨[(8,-1),(28,9),(98,-6),(343,1)],4,[(0,0)],[(0,[(2,4),(3,-9),(5,6),(7,-4)]),(1,[(2,-8),(3,-8),(7,4)]),(2,[(3,30),(5,8)]),(3,[(2,4)]),(4,[(2,-12),(3,-8)]),(5,[(3,-6),(5,-2)]),(6,[(2,14),(3,4)]),(7,[(2,1),(3,6)]),(8,[(3,12)]),(9,[(3,12)]),(10,[(2,-8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9048a29a240,[0x5213210,0x5413210,0x5315210,0x5433210,0x5415210,0x4314310,0x4313210,0x5313210,0x5315310,0x4213210,0x3213210,0x5415310],[
    ⟨[(4,1),(6,-3),(14,7),(49,-2)],-8,[(0,0)],[(1,[(1,-28)]),(2,[(1,-28)]),(3,[(1,-8)]),(4,[(1,10)]),(5,[(1,12)]),(6,[(1,1)]),(7,[(1,-8)]),(8,[(1,32)]),(9,[(1,4)]),(10,[(1,16)]),(11,[(1,-2)]),(12,[(1,-4)])]⟩,
    ⟨[(4,1),(10,-3),(14,-2),(49,1)],-8,[(0,0)],[(2,[(1,20)]),(3,[(1,-4)]),(4,[(1,4)]),(5,[(1,10)]),(7,[(1,1)]),(8,[(1,-8)]),(9,[(1,8)]),(10,[(1,4)]),(11,[(1,-8)]),(12,[(1,-2)]),(13,[(1,-4)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(8,-1),(28,9),(98,-6),(343,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5392
#print axioms Erdos132.ElevenSpectrum.Root5392.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5392.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5393
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda4d24da240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5215210,0x5315210],[
    ⟨[(16,1),(56,-12),(196,19),(686,-8),(2401,1)],-20,[(2,0)],[(0,[(4,15),(6,12),(10,37),(14,-103),(21,5),(35,-5),(49,19)]),(1,[(4,-31),(6,18),(10,34),(14,30),(21,-16),(35,-8)]),(2,[(4,6),(6,-18),(9,22),(10,-61),(14,25),(15,-18),(21,-16),(25,8),(35,10)]),(3,[(4,3)]),(4,[(4,-31),(6,11),(10,-3),(14,5)]),(5,[(4,-25),(6,5)]),(6,[(4,20)]),(7,[(4,-20)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda4d24da240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5215210,0x5315210,0x4323210,0x5433210],[
    ⟨[(12,-1),(28,6),(98,-5),(343,1)],-20,[(2,0)],[(1,[(2,-8),(3,-3),(5,1),(7,20)]),(2,[(2,10),(3,-1),(7,-15)]),(3,[(2,18),(3,-8),(5,21),(7,-13)]),(4,[(2,1),(7,7)]),(5,[(2,3),(3,-3),(5,-1),(7,5)]),(6,[(2,25),(3,-5)]),(7,[(2,-20)]),(8,[(2,20)])]⟩,
    ⟨[(20,-1),(28,3),(98,-4),(343,1)],2,[],[(2,[(1,1)]),(3,[(1,-1)]),(4,[(1,-1)]),(5,[(1,-2)]),(6,[(1,1)]),(7,[(1,-1)]),(8,[(1,-1)]),(9,[(1,-2)]),(10,[(1,1)]),(11,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(16,1),(56,-12),(196,19),(686,-8),(2401,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5393
#print axioms Erdos132.ElevenSpectrum.Root5393.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5393.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5394
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x904d2400440,[0x5215210],[
    ⟨[(4,1),(10,-4),(25,1)],2,[(0,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x904d2400440,[0x3213210,0x4313210,0x4213210,0x5413210,0x4323210,0x4314210,0x5215210,0x5213210,0x5214210],[
    ⟨[(2,2),(3,-1)],-2,[(0,0),(0,0)],[(1,[(1,-2)]),(2,[(1,-2)]),(3,[(1,4)]),(4,[(1,2)]),(5,[(1,2)]),(6,[(1,2)]),(7,[(1,-1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,2),(7,-1)],-4,[(0,0),(0,0)],[(3,[(1,-1)]),(4,[(1,-1)]),(5,[(1,1)]),(6,[(1,1)]),(7,[(1,1)]),(8,[(1,2)]),(9,[(1,-2)]),(10,[(1,-1)]),(11,[(1,4)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5394
#print axioms Erdos132.ElevenSpectrum.Root5394.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5394.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5395
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb6d22c0440,[0x3213210,0x4213210,0x4313210,0x5213210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5214210,0x4314210,0x5314210,0x5215210],[
    ⟨[(2,-4),(3,7)],-4,[(0,0),(2,0)],[(0,[(1,-8)]),(1,[(1,-12)]),(2,[(1,7)]),(3,[(1,5)]),(4,[(1,-7)]),(5,[(1,-7)]),(6,[(1,3)]),(7,[(1,-8)]),(8,[(1,7)]),(9,[(1,6)]),(10,[(1,10)]),(11,[(1,-8)]),(12,[(1,4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb6d22c0440,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5423210,0x5214210,0x5215210],[
    ⟨[(2,4),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-7)],-6,[(0,0),(0,0)],[(1,[(4,-6)]),(2,[(1,7)]),(3,[(1,14)])]⟩,
    ⟨[(2,1),(7,-7)],-12,[(0,0),(0,0)],[(2,[(4,24)]),(3,[(1,-42)]),(5,[(1,-7)]),(6,[(1,-21)]),(7,[(1,21)]),(8,[(1,21)]),(9,[(1,21)]),(10,[(1,-21)]),(11,[(1,-14)]),(12,[(1,42)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5395
#print axioms Erdos132.ElevenSpectrum.Root5395.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5395.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5396
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd0400408440,[0x3213210,0x4214210,0x4314210,0x4213210,0x4324210],[
    ⟨[(4,1),(10,-4),(25,1)],-48,[(1,0)],[(0,[(1,-1)]),(1,[(1,16)]),(2,[(1,8)]),(3,[(1,4)]),(4,[(1,-24)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd0400408440,[0x3213210,0x4213210,0x4214210,0x4314210,0x5214210,0x5314210],[
    ⟨[(2,2),(3,-1)],6,[(0,0),(1,0)],[(1,[(1,1)]),(2,[(1,-4)]),(3,[(1,2)]),(4,[(1,-2)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,2),(7,-1)],-12,[(0,0),(1,0)],[(3,[(1,1)]),(4,[(1,-4)]),(5,[(1,-1)]),(6,[(1,-5)]),(7,[(1,-3)]),(8,[(1,-3)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5396
#print axioms Erdos132.ElevenSpectrum.Root5396.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5396.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5397
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9a4d2209440,[0x5213210,0x4213210,0x3213210,0x5413210,0x4214210,0x5214210],[
    ⟨[(4,2),(6,-4),(9,1)],16,[(1,0),(3,0)],[(0,[(2,-8),(3,14),(7,-1)]),(1,[(2,-2),(3,-2),(5,2),(7,1)]),(2,[(3,-4),(7,-2)]),(3,[(2,8),(3,-10),(7,1)]),(4,[(2,9),(3,-8),(5,-1),(7,1)]),(5,[(2,2),(5,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9a4d2209440,[0x5413210,0x4214210,0x5214210,0x3213210,0x4314210,0x5314210,0x5213210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,-1),(3,2),(5,-1)],8,[(0,0),(1,0)],[(1,[(3,-8)]),(2,[(1,-1)]),(3,[(1,-1)]),(4,[(1,-1)]),(5,[(1,-1)]),(6,[(1,1)]),(7,[(1,1)])]⟩,
    ⟨[(2,-2),(3,4),(7,-1)],2,[(0,0),(3,0)],[(2,[(7,-2)]),(3,[(1,-1)]),(5,[(1,1)]),(6,[(1,-1)]),(7,[(1,1)]),(8,[(1,1)]),(9,[(1,2)])]⟩]⟩
def seed0 : Poly := [(4,2),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5397
#print axioms Erdos132.ElevenSpectrum.Root5397.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5397.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5398
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x19641409440,[0x3213210,0x4213210,0x4214210,0x5213210,0x5214210,0x4314210,0x5414210,0x4324210,0x5324210,0x5424210,0x5415210,0x5415410],[
    ⟨[(4,2),(10,-6),(25,1)],16,[(0,0)],[(0,[(1,-19)]),(1,[(1,-124)]),(2,[(1,64)]),(3,[(1,8)]),(4,[(1,-16)]),(5,[(1,-56)]),(6,[(1,8)]),(7,[(1,8)]),(8,[(1,-16)]),(9,[(1,16)]),(10,[(1,-8)]),(11,[(1,-8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x19641409440,[0x3213210,0x4213210,0x4214210,0x5213210,0x5214210,0x4314210,0x5414210,0x4324210,0x5324210,0x5424210,0x5415210,0x5415410],[
    ⟨[(2,2),(3,-1)],32,[(0,0),(0,0)],[(1,[(1,39)]),(2,[(1,204)]),(3,[(1,-96)]),(4,[(1,-8)]),(5,[(1,16)]),(6,[(1,104)]),(7,[(1,-8)]),(8,[(1,-8)]),(9,[(1,16)]),(10,[(1,-16)]),(11,[(1,8)]),(12,[(1,-16)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,6),(5,-1),(7,-1)],6,[(0,0),(0,0)],[(3,[(1,25)]),(4,[(1,120)]),(5,[(1,-61)]),(6,[(1,-2)]),(7,[(1,12)]),(8,[(1,62)]),(9,[(1,-8)]),(10,[(1,-2)]),(11,[(1,4)]),(12,[(1,-4)]),(13,[(1,6)]),(14,[(1,-9)])]⟩]⟩
def seed0 : Poly := [(4,2),(10,-6),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5398
#print axioms Erdos132.ElevenSpectrum.Root5398.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5398.coordinates0_checked
