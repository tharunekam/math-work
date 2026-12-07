import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5408
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda4c9292208,[0x3213210,0x4213210,0x4313210,0x5213210,0x5313210,0x5413210,0x4323210,0x5323210,0x5214210,0x5314210,0x5414210,0x5423210,0x5424210],[
    ⟨[(2,-2),(3,1)],-1,[(1,0),(0,4)],[(0,[(1,-5)]),(1,[(1,6)]),(2,[(1,-7)]),(3,[(1,10)]),(4,[(1,-2)]),(5,[(1,-3)]),(6,[(1,7)]),(7,[(1,3)]),(8,[(1,-12)]),(9,[(1,7)]),(10,[(1,-2)]),(11,[(1,10)]),(12,[(1,-5)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda4c9292208,[0x3213210,0x4213210,0x4313210,0x5213210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5214210,0x5314210,0x5414210,0x5424210],[
    ⟨[(2,2),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-14,[(0,0),(0,0)],[(1,[(4,28),(10,-14),(14,14)]),(2,[(1,57)]),(3,[(1,-82)]),(4,[(1,100)]),(5,[(1,-118)]),(6,[(1,14)]),(7,[(1,36)]),(8,[(1,-72)]),(9,[(1,-50)]),(10,[(1,-132)]),(11,[(1,158)]),(12,[(1,-92)]),(13,[(1,30)]),(14,[(1,66)])]⟩,
    ⟨[(2,8),(7,-1)],-14,[(0,0),(0,0)],[(2,[(4,56),(6,-14),(10,-14),(14,28)]),(3,[(1,167)]),(4,[(1,-238)]),(5,[(1,288)]),(6,[(1,-346)]),(7,[(1,46)]),(8,[(1,108)]),(9,[(1,-214)]),(10,[(1,-144)]),(11,[(1,-380)]),(12,[(1,458)]),(13,[(1,-268)]),(14,[(1,82)]),(15,[(1,190)])]⟩]⟩
def seed0 : Poly := [(2,-2),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5408
#print axioms Erdos132.ElevenSpectrum.Root5408.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5408.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5409
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x43612241408,[0x3213210,0x5413210,0x4323210,0x5214210,0x5314210,0x5414210,0x5213210,0x4213210,0x5415210,0x5425210,0x5434210,0x5415410,0x5425410],[
    ⟨[(2,1),(3,5)],-2,[(2,0),(2,4)],[(0,[(1,4)]),(1,[(1,-1)]),(2,[(1,-3)]),(3,[(1,-3)]),(4,[(1,1)]),(5,[(1,7)]),(6,[(1,-1)]),(7,[(1,-1)]),(8,[(1,-1)]),(9,[(1,2)]),(10,[(1,-2)]),(11,[(1,1)]),(12,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x43612241408,[0x3213210,0x5413210,0x4213210,0x5213210,0x5214210,0x5314210,0x5414210,0x5434210,0x5415210,0x5425210,0x5415410,0x4323210,0x5425410],[
    ⟨[(2,-1),(3,-5)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,3),(5,-5)],3612,[(0,0),(0,0)],[(1,[(4,336),(6,420),(10,-2310),(14,1050)]),(2,[(1,-1950)]),(3,[(1,-600)]),(4,[(1,575)]),(5,[(1,-1525)]),(6,[(1,-1100)]),(7,[(1,600)]),(8,[(1,725)]),(9,[(1,1250)]),(10,[(1,-1775)]),(11,[(1,-1250)]),(12,[(1,2625)]),(13,[(1,-2350)]),(14,[(1,-1250)])]⟩,
    ⟨[(2,-4),(7,-5)],-3612,[(0,0),(0,0)],[(2,[(4,12348),(6,-7140),(10,3150),(14,210)]),(3,[(1,-7700)]),(4,[(1,-13450)]),(5,[(1,3125)]),(6,[(1,8725)]),(7,[(1,-9250)]),(8,[(1,13450)]),(9,[(1,4875)]),(10,[(1,4550)]),(11,[(1,8675)]),(12,[(1,-4550)]),(13,[(1,525)]),(14,[(1,-900)]),(15,[(1,-250)])]⟩]⟩
def seed0 : Poly := [(2,1),(3,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5409
#print axioms Erdos132.ElevenSpectrum.Root5409.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5409.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5410
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x8b680212408,[0x3213210,0x5213210,0x4213210,0x4313210,0x5413210,0x4323210,0x5423210,0x4214210,0x4314210,0x5314210,0x5324210],[
    ⟨[(2,-3),(3,7)],4,[(0,0),(1,0)],[(0,[(1,4)]),(1,[(1,-6)]),(2,[(1,-1)]),(3,[(1,-4)]),(4,[(1,-4)]),(5,[(1,-2)]),(6,[(1,-2)]),(7,[(1,1)]),(8,[(1,1)]),(9,[(1,4)]),(10,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x8b680212408,[0x5213210,0x4313210,0x5413210,0x4323210,0x5423210,0x3213210,0x4213210,0x4214210,0x5214210,0x4314210,0x5314210,0x4324210,0x5324210,0x5313210],[
    ⟨[(2,3),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],-6,[(0,0),(0,0)],[(1,[(4,-12)]),(2,[(1,-14)]),(3,[(1,-56)]),(4,[(1,-42)]),(5,[(1,49)]),(6,[(1,28)]),(7,[(1,7)]),(8,[(1,21)]),(9,[(1,-7)]),(10,[(1,-14)]),(11,[(1,-7)]),(12,[(1,42)]),(13,[(1,7)]),(14,[(1,-28)])]⟩,
    ⟨[(2,4),(7,-7)],-6,[(0,0),(0,0)],[(2,[(4,-6)]),(3,[(1,-14)]),(4,[(1,-56)]),(5,[(1,-42)]),(6,[(1,49)]),(7,[(1,28)]),(9,[(1,21)]),(10,[(1,-7)]),(11,[(1,-14)]),(12,[(1,-7)]),(13,[(1,42)]),(14,[(1,7)]),(15,[(1,-28)]),(16,[(1,14)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5410
#print axioms Erdos132.ElevenSpectrum.Root5410.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5410.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5411
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9b2d1092408,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210],[
    ⟨[(8,-1),(12,9),(18,-6),(27,1)],-12,[(2,0),(2,0)],[(0,[(4,-2),(6,4),(9,-1),(10,-9),(14,-6),(15,9),(21,-2),(25,2),(35,-2),(49,1)]),(1,[(6,-2),(10,-6),(14,2),(15,-4),(25,8),(35,-2)]),(2,[(4,2),(10,-6),(14,-2),(15,2),(25,-4),(35,2)]),(3,[(4,-2),(6,4),(10,2),(21,-2)]),(4,[(4,-4),(6,4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9b2d1092408,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5214210,0x4214210],[
    ⟨[],1,[],[]⟩,
    ⟨[(6,4),(9,-1),(10,-1)],18,[(0,0),(0,0)],[(1,[(2,6),(3,12),(5,-6)]),(2,[(2,-15),(3,10),(5,-1),(7,-7)]),(3,[(2,12),(3,-12),(5,9)]),(4,[(2,-12),(3,12),(5,-9)]),(5,[(2,-7),(3,7),(5,7)]),(6,[(2,5),(3,-5),(5,-5)]),(7,[(2,18)]),(8,[(2,-18)]),(9,[(2,18)])]⟩,
    ⟨[(4,-1),(6,11),(9,-3),(14,-1)],-36,[(0,0),(0,0)],[(2,[(2,-24),(3,-60),(7,12)]),(3,[(2,43),(3,-41),(7,34)]),(4,[(2,-66),(3,48),(5,-29)]),(5,[(2,114),(3,-60),(5,25)]),(6,[(2,63),(3,-9),(5,-47)]),(7,[(2,-45),(3,9),(5,43)]),(8,[(2,-54)]),(9,[(2,54)]),(10,[(2,-54)])]⟩]⟩
def seed0 : Poly := [(8,-1),(12,9),(18,-6),(27,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5411
#print axioms Erdos132.ElevenSpectrum.Root5411.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5411.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5412
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x936922c3408,[0x4213210,0x4313210,0x5313210,0x5413210,0x3213210,0x4323210,0x5323210,0x5433210,0x4214210,0x5213210,0x5214210],[
    ⟨[(2,-4),(3,5)],1,[(1,0),(1,0)],[(0,[(1,-12)]),(1,[(1,-10)]),(2,[(1,-16)]),(3,[(1,-14)]),(4,[(1,-10)]),(5,[(1,10)]),(6,[(1,10)]),(7,[(1,-16)]),(8,[(1,3)]),(9,[(1,-10)]),(10,[(1,5)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x936922c3408,[0x3213210,0x4213210,0x5413210,0x4323210,0x4313210,0x5313210,0x5213210,0x5323210,0x5433210,0x4214210,0x5214210,0x5314210],[
    ⟨[(2,4),(3,-5)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-5)],-8,[(0,0),(0,0)],[(1,[(4,2),(6,-10),(10,-10)]),(2,[(1,-75)]),(3,[(1,-75)]),(4,[(1,-100)]),(5,[(1,75)]),(6,[(1,-75)]),(7,[(1,-125)]),(8,[(1,-75)]),(9,[(1,75)]),(10,[(1,-125)]),(11,[(1,25)]),(12,[(1,50)])]⟩,
    ⟨[(2,2),(7,-5)],32,[(0,0),(0,0)],[(2,[(4,-16),(6,-20),(14,40)]),(3,[(1,100)]),(4,[(1,100)]),(5,[(1,75)]),(6,[(1,-125)]),(7,[(1,125)]),(8,[(1,100)]),(9,[(1,75)]),(10,[(1,-100)]),(11,[(1,100)]),(12,[(1,-50)]),(13,[(1,-25)]),(14,[(1,25)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5412
#print axioms Erdos132.ElevenSpectrum.Root5412.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5412.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5413
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd80db08b408,[0x4213210,0x5313210,0x5413210,0x5213210,0x4323210,0x5323210,0x3213210,0x5315210,0x5435210,0x5315310],[
    ⟨[(2,-5),(3,2)],-8,[(0,0),(2,0)],[(0,[(1,-17)]),(1,[(1,-13)]),(2,[(1,-37)]),(3,[(1,44)]),(4,[(1,-22)]),(5,[(1,44)]),(6,[(1,-27)]),(7,[(1,22)]),(8,[(1,-22)]),(9,[(1,12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd80db08b408,[0x3213210,0x5213210,0x5313210,0x5413210,0x4213210,0x4323210,0x5323210,0x5215210,0x5315210,0x5435210,0x5315310],[
    ⟨[(2,5),(3,-2)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-2)],-4,[(0,0),(0,0)],[(1,[(4,4)]),(2,[(1,-6)]),(3,[(1,10)]),(4,[(1,-3)]),(5,[(1,-9)]),(6,[(1,-3)]),(7,[(1,-6)]),(8,[(1,12)]),(9,[(1,-1)]),(10,[(1,4)]),(11,[(1,-6)]),(12,[(1,3)])]⟩,
    ⟨[(2,1),(7,-2)],4,[(0,0),(0,0)],[(3,[(1,2)]),(4,[(1,-2)]),(5,[(1,1)]),(6,[(1,3)]),(7,[(1,1)]),(8,[(1,2)]),(9,[(1,-4)]),(10,[(1,-1)]),(12,[(1,2)]),(13,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-5),(3,2)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5413
#print axioms Erdos132.ElevenSpectrum.Root5413.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5413.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5414
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1345241b408,[0x3213210,0x4213210,0x5213210,0x5313210,0x5413210,0x4323210,0x4214210,0x5214210,0x4314210,0x5314210,0x4324210],[
    ⟨[(2,-7),(3,3)],3,[(0,0),(3,0)],[(0,[(1,-16)]),(1,[(1,2)]),(2,[(1,14)]),(3,[(1,-3)]),(4,[(1,-14)]),(5,[(1,11)]),(6,[(1,12)]),(7,[(1,-9)]),(8,[(1,-14)]),(9,[(1,17)]),(10,[(1,3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1345241b408,[0x4313210,0x3213210,0x5313210,0x5413210,0x4323210,0x5213210,0x4314210,0x5314210,0x4213210],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-3)],4,[(0,0),(0,0)],[(1,[(4,2)]),(2,[(1,-1)]),(3,[(1,3)]),(4,[(1,7)]),(5,[(1,9)]),(6,[(1,-3)]),(7,[(1,-6)]),(8,[(1,6)]),(9,[(1,-12)]),(10,[(1,-3)])]⟩,
    ⟨[(2,4),(7,-3)],-2,[(0,0),(0,0)],[(2,[(4,2)]),(3,[(1,-4)]),(4,[(1,2)]),(5,[(1,5)]),(6,[(1,5)]),(7,[(1,-1)]),(8,[(1,-4)]),(9,[(1,5)]),(10,[(1,-8)]),(11,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5414
#print axioms Erdos132.ElevenSpectrum.Root5414.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5414.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5415
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb282041048,[0x4213210,0x3213210,0x5213210,0x4313210,0x5313210,0x4323210,0x5423210,0x5433210,0x4214210,0x5214210,0x5413210,0x4314210],[
    ⟨[(4,4),(10,-1),(25,1)],-2,[(0,0)],[(0,[(1,2)]),(1,[(1,7)]),(2,[(1,-14)]),(3,[(1,-5)]),(4,[(1,12)]),(5,[(1,-7)]),(6,[(1,-10)]),(7,[(1,14)]),(8,[(1,-5)]),(9,[(1,8)]),(10,[(1,2)]),(11,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb282041048,[0x3213210,0x5213210,0x4313210,0x5313210,0x4213210,0x4323210,0x5433210,0x5423210,0x4214210,0x5214210,0x5413210,0x4314210],[
    ⟨[(2,-1),(3,-1)],-18,[(0,0),(0,0)],[(1,[(1,-19)]),(2,[(1,38)]),(3,[(1,12)]),(4,[(1,-32)]),(5,[(1,-2)]),(6,[(1,20)]),(7,[(1,-40)]),(8,[(1,28)]),(9,[(1,16)]),(10,[(1,-24)]),(11,[(1,-4)]),(12,[(1,-4)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,-1),(5,1),(7,-1)],90,[(0,0),(0,0)],[(3,[(1,16)]),(4,[(1,-32)]),(5,[(1,-39)]),(6,[(1,44)]),(7,[(1,-4)]),(8,[(1,-23)]),(9,[(1,100)]),(10,[(1,-70)]),(11,[(1,-40)]),(12,[(1,60)]),(13,[(1,10)]),(14,[(1,10)])]⟩]⟩
def seed0 : Poly := [(4,4),(10,-1),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5415
#print axioms Erdos132.ElevenSpectrum.Root5415.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5415.coordinates0_checked
