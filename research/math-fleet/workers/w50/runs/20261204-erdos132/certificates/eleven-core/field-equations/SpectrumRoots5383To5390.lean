import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5383
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9129b082240,[0x4313210,0x5413210,0x4323210,0x5423210,0x5313210,0x4214210,0x5433210,0x4314210,0x5314210,0x5414210],[
    ⟨[(2,-3),(3,7)],12,[(0,0),(1,0)],[(0,[(1,5)]),(1,[(1,18)]),(2,[(1,18)]),(3,[(1,-23)]),(4,[(1,23)]),(5,[(1,14)]),(6,[(1,2)]),(7,[(1,-2)]),(8,[(1,-16)]),(9,[(1,-4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9129b082240,[0x4313210,0x5313210,0x4213210,0x5423210,0x4214210,0x5214210,0x3213210,0x5213210],[
    ⟨[(2,3),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],-12,[(0,0),(0,0)],[(1,[(4,-24)]),(2,[(1,21)]),(3,[(1,21)]),(4,[(1,14)]),(5,[(1,-21)]),(6,[(1,42)]),(7,[(1,28)])]⟩,
    ⟨[(2,4),(7,-7)],-6,[(0,0),(0,0)],[(2,[(4,-6)]),(9,[(1,7)]),(10,[(1,14)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5383
#print axioms Erdos132.ElevenSpectrum.Root5383.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5383.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5384
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd869b682240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5433210,0x5315210,0x5435210,0x5315310,0x5325310],[
    ⟨[(2,-7),(3,3)],-3,[(0,0),(2,0)],[(0,[(1,8)]),(1,[(1,-4)]),(2,[(1,2)]),(3,[(1,5)]),(4,[(1,6)]),(5,[(1,9)]),(6,[(1,-4)]),(7,[(1,10)]),(8,[(1,-1)]),(9,[(1,-4)]),(10,[(1,-1)]),(11,[(1,-3)]),(12,[(1,3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd869b682240,[0x3213210,0x4213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5215210,0x5315210],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-3)],2,[(0,0),(0,0)],[(1,[(4,-2)]),(2,[(1,-6)]),(3,[(1,4)]),(4,[(1,-4)]),(5,[(1,-6)]),(6,[(1,-4)]),(7,[(1,4)]),(8,[(1,-6)]),(9,[(1,1)]),(10,[(1,2)])]⟩,
    ⟨[(2,1),(7,-3)],-2,[(0,0),(0,0)],[(2,[(4,-1)]),(3,[(1,-4)]),(4,[(1,3)]),(5,[(1,-2)]),(6,[(1,-3)]),(7,[(1,-2)]),(8,[(1,2)]),(9,[(1,-3)]),(10,[(1,2)]),(11,[(1,1)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5384
#print axioms Erdos132.ElevenSpectrum.Root5384.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5384.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5385
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd96d10c2240,[0x3213210,0x4213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5423210,0x4214210,0x5433210,0x4314210,0x5314210,0x5414210],[
    ⟨[(2,-3),(3,7)],6,[(0,0),(1,0)],[(0,[(1,-18)]),(1,[(1,24)]),(2,[(1,-21)]),(3,[(1,16)]),(4,[(1,3)]),(5,[(1,18)]),(6,[(1,-16)]),(7,[(1,11)]),(8,[(1,5)]),(9,[(1,-5)]),(10,[(1,2)]),(11,[(1,-10)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd96d10c2240,[0x3213210,0x5213210,0x4213210,0x4313210,0x5313210,0x4323210,0x5423210,0x4214210,0x5214210],[
    ⟨[(2,3),(3,-7)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-7)],6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-7)]),(3,[(1,-14)])]⟩,
    ⟨[(2,1),(7,-7)],12,[(0,0),(0,0)],[(2,[(4,24)]),(3,[(1,7)]),(4,[(1,-28)]),(5,[(1,-7)]),(6,[(1,21)]),(7,[(1,-21)]),(8,[(1,-21)]),(9,[(1,21)]),(10,[(1,-42)]),(11,[(1,28)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5385
#print axioms Erdos132.ElevenSpectrum.Root5385.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5385.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5386
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda6d34c2240,[0x3213210,0x4213210,0x4313210,0x5313210,0x5413210,0x5323210,0x5213210,0x5415210,0x5435210,0x5314310],[
    ⟨[(4,1),(10,-8),(25,4)],-6,[(0,0)],[(0,[(1,2)]),(1,[(1,4)]),(2,[(1,-6)]),(3,[(1,9)]),(4,[(1,30)]),(5,[(1,27)]),(6,[(1,-3)]),(7,[(1,-3)]),(8,[(1,-6)]),(9,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda6d34c2240,[0x3213210,0x4213210,0x4313210,0x5213210,0x5413210,0x4323210,0x5323210,0x5215210],[
    ⟨[(2,4),(3,-4),(5,4)],1,[(0,0),(0,0)],[(1,[(1,8)]),(2,[(1,-4)]),(3,[(1,4)]),(4,[(1,-4)]),(5,[(1,4)]),(6,[(1,-4)]),(7,[(1,-4)]),(8,[(1,-2)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(7,-4)],3,[(0,0),(0,0)],[(3,[(1,2)]),(4,[(1,-2)]),(10,[(1,-3)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-8),(25,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5386
#print axioms Erdos132.ElevenSpectrum.Root5386.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5386.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5387
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb6d34c2240,[0x4213210,0x5213210,0x4313210,0x5413210,0x3213210,0x4323210,0x5323210,0x5415210],[
    ⟨[(2,-7),(3,4)],-1,[(0,0),(1,4)],[(0,[(1,2)]),(1,[(1,1)]),(2,[(1,-3)]),(3,[(1,-1)]),(4,[(1,-3)]),(5,[(1,3)]),(6,[(1,5)]),(7,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb6d34c2240,[0x4313210,0x5413210,0x3213210,0x4323210,0x5323210,0x4213210,0x5213210,0x5313210,0x5415210,0x5435210,0x5314310],[
    ⟨[(2,7),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,3),(5,-4)],-3,[(0,0),(0,0)],[(1,[(4,-1),(6,4)]),(2,[(1,-6)]),(3,[(1,14)]),(4,[(1,-4)]),(5,[(1,2)]),(6,[(1,28)]),(7,[(1,6)]),(8,[(1,6)]),(9,[(1,2)]),(10,[(1,-10)]),(11,[(1,-4)]),(12,[(1,-8)])]⟩,
    ⟨[(2,1),(7,-4)],-3,[(0,0),(0,0)],[(2,[(4,1),(6,-4)]),(3,[(1,12)]),(4,[(1,-8)]),(5,[(1,12)]),(6,[(1,-8)]),(7,[(1,-34)]),(8,[(1,-8)]),(9,[(1,-6)]),(10,[(1,-2)]),(11,[(1,10)]),(12,[(1,4)]),(13,[(1,8)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5387
#print axioms Erdos132.ElevenSpectrum.Root5387.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5387.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5388
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda64240a240,[0x3213210,0x4213210,0x5213210,0x5413210,0x5214210,0x4214210,0x4314210,0x5314210],[
    ⟨[(4,2),(10,-6),(25,1)],-8,[(1,0)],[(0,[(1,3)]),(1,[(1,-8)]),(2,[(1,-4)]),(3,[(1,4)]),(4,[(1,4)]),(5,[(1,4)]),(6,[(1,4)]),(7,[(1,-4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda64240a240,[0x3213210,0x4213210,0x5413210,0x4214210,0x5314210,0x4314210,0x5213210,0x5414210,0x5414310,0x5214210,0x5434210,0x5424210],[
    ⟨[(2,2),(3,-1)],8,[(0,0),(0,0)],[(0,[(2,8)]),(1,[(1,19)]),(2,[(1,-24)]),(3,[(1,12)]),(4,[(1,-8)]),(5,[(1,12)]),(6,[(1,12)]),(7,[(1,12)]),(8,[(1,-24)]),(9,[(1,24)]),(10,[(1,-12)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,2),(7,-1)],16,[(0,0),(0,0)],[(3,[(1,7)]),(4,[(1,-8)]),(5,[(1,8)]),(6,[(1,-8)]),(7,[(1,8)]),(8,[(1,8)]),(9,[(1,20)]),(10,[(1,-8)]),(11,[(1,16)]),(13,[(1,-8)]),(14,[(1,8)])]⟩]⟩
def seed0 : Poly := [(4,2),(10,-6),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5388
#print axioms Erdos132.ElevenSpectrum.Root5388.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5388.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5389
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x924c20ca240,[0x3213210,0x4213210,0x5213210,0x5215210],[
    ⟨[(16,1),(24,-16),(36,20),(54,-8),(81,1)],2,[(1,0)],[(0,[(4,-2),(6,1)]),(1,[(4,-2)]),(2,[(6,8),(9,-2)]),(3,[(4,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x924c20ca240,[0x3213210,0x4213210,0x5213210,0x5413210,0x5315210,0x5415210,0x5215210,0x4314310,0x5415310,0x4323210],[
    ⟨[],1,[],[]⟩,
    ⟨[(12,4),(18,-4),(20,-1),(27,1)],-1,[],[(2,[(1,-4)]),(3,[(1,4)]),(4,[(1,17)]),(5,[(1,16)]),(6,[(1,-1)]),(7,[(1,-1)]),(8,[(1,1)]),(9,[(1,-2)]),(10,[(1,1)])]⟩,
    ⟨[(8,1),(12,-2),(18,1),(28,-1)],1,[],[(3,[(1,2)]),(4,[(1,2)]),(5,[(1,-16)]),(8,[(1,-1)]),(9,[(1,1)]),(12,[(1,2)])]⟩]⟩
def seed0 : Poly := [(16,1),(24,-16),(36,20),(54,-8),(81,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5389
#print axioms Erdos132.ElevenSpectrum.Root5389.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5389.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5390
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9328109a240,[0x5313210,0x5413210,0x3213210,0x4323210,0x5323210,0x5433210,0x5215210,0x5213210,0x4313210,0x5315210,0x5435210,0x5315310,0x5325310],[
    ⟨[(2,-2),(3,5)],8,[(1,0),(3,0)],[(0,[(1,6)]),(1,[(1,-13)]),(2,[(1,10)]),(3,[(1,1)]),(4,[(1,-11)]),(5,[(1,5)]),(6,[(1,-13)]),(7,[(1,7)]),(8,[(1,-13)]),(9,[(1,14)]),(10,[(1,-3)]),(11,[(1,6)]),(12,[(1,-6)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9328109a240,[0x3213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5433210,0x5215210,0x5315210,0x5435210,0x5315310,0x5325310],[
    ⟨[(2,2),(3,-5)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-5)],64,[(0,0),(0,0)],[(1,[(4,-32),(6,320),(9,-200),(10,160)]),(2,[(1,175)]),(3,[(1,-25)]),(4,[(1,-175)]),(5,[(1,200)]),(6,[(1,-175)]),(7,[(1,-25)]),(8,[(1,75)]),(9,[(1,25)]),(10,[(1,-175)]),(11,[(1,150)]),(12,[(1,-500)]),(13,[(1,-300)]),(14,[(1,50)])]⟩,
    ⟨[(2,4),(7,-5)],-64,[(0,0),(0,0)],[(2,[(4,128),(6,320),(9,-200),(14,-160)]),(3,[(1,375)]),(4,[(1,275)]),(5,[(1,-475)]),(6,[(1,200)]),(7,[(1,-475)]),(8,[(1,75)]),(9,[(1,175)]),(10,[(1,125)]),(11,[(1,-475)]),(12,[(1,550)]),(13,[(1,-600)]),(14,[(1,-300)]),(15,[(1,50)])]⟩]⟩
def seed0 : Poly := [(2,-2),(3,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5390
#print axioms Erdos132.ElevenSpectrum.Root5390.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5390.coordinates0_checked
