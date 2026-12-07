import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5367
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x53688049200,[0x3213210,0x4213210,0x5213210,0x4323210,0x4214210],[
    ⟨[(4,28),(10,-11),(25,1)],-4,[(1,0),(1,0)],[(0,[(2,-18),(3,-13),(5,7),(7,-1)]),(1,[(2,2),(3,-2)]),(2,[(2,4),(5,-2)]),(3,[(5,2)]),(4,[(3,6)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x53688049200,[0x3213210,0x5213210,0x4323210,0x4214210,0x4213210,0x5214210],[
    ⟨[(2,3),(3,-1)],-72,[(0,0),(0,0)],[(0,[(4,30),(6,-12),(9,-2),(10,6)]),(1,[(1,-6)]),(2,[(1,-2)]),(3,[(1,2)]),(4,[(1,3)])]⟩,
    ⟨[(2,7),(5,-1)],-1,[(0,0),(0,0)],[(1,[(4,1)])]⟩,
    ⟨[(2,4),(7,-1)],24,[(0,0),(0,0)],[(2,[(4,-14),(9,2),(10,-2),(14,4)]),(3,[(1,2)]),(4,[(1,2)]),(5,[(1,2)]),(6,[(1,-1)]),(7,[(1,2)]),(8,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-7),(5,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

def coordinates1 : System := ⟨4,0x53688049200,[0x3213210,0x5213210,0x4323210,0x4214210,0x4213210,0x5214210],[
    ⟨[(2,3),(3,-1)],18,[(0,0),(0,0)],[(0,[(4,-12),(6,6),(9,4),(10,-6)]),(1,[(1,6)]),(2,[(1,1)]),(3,[(1,-1)]),(4,[(1,-3)])]⟩,
    ⟨[(2,4),(5,-1)],-1,[(0,0),(0,0)],[(1,[(4,1)])]⟩,
    ⟨[(2,7),(7,-1)],-6,[(0,0),(0,0)],[(2,[(4,10),(9,-4),(10,4),(14,-2)]),(3,[(1,-4)]),(4,[(1,-1)]),(5,[(1,-1)]),(6,[(1,2)]),(7,[(1,-1)]),(8,[(1,-1)])]⟩]⟩
def seed1 : Poly := [(2,-4),(5,1)]
theorem coordinates1_checked : coordinates1.checkedFrom 6 [seed1] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5367
#print axioms Erdos132.ElevenSpectrum.Root5367.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5367.coordinates0_checked
#print axioms Erdos132.ElevenSpectrum.Root5367.coordinates1_checked

namespace Erdos132.ElevenSpectrum.Root5368
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x992d0049200,[0x5413210,0x4214210],[
    ⟨[(8,1),(12,-2),(18,-2),(27,1)],-2,[],[(0,[(1,1)]),(1,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x992d0049200,[0x3213210,0x4213210,0x5213210],[
    ⟨[(2,-1),(3,-1)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,-5),(5,-1)],2,[(0,0),(2,0)],[(1,[(10,-10),(15,2)]),(2,[(1,1)])]⟩,
    ⟨[(2,4),(7,-1)],2,[(0,0),(2,0)],[(2,[(10,4),(15,-2)]),(4,[(1,1)]),(5,[(1,1)])]⟩]⟩
def seed0 : Poly := [(2,1),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

def coordinates1 : System := ⟨4,0x992d0049200,[0x3213210,0x4213210,0x5213210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,1),(3,1),(5,-1)],-2,[(0,0),(2,0)],[(1,[(5,-2)]),(2,[(1,-1)])]⟩,
    ⟨[(2,1),(3,2),(7,-1)],-2,[(0,0),(2,0)],[(2,[(5,2)]),(4,[(1,-1)]),(5,[(1,-1)])]⟩]⟩
def seed1 : Poly := [(4,1),(6,-3),(9,1)]
theorem coordinates1_checked : coordinates1.checkedFrom 6 [seed1] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5368
#print axioms Erdos132.ElevenSpectrum.Root5368.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5368.coordinates0_checked
#print axioms Erdos132.ElevenSpectrum.Root5368.coordinates1_checked

namespace Erdos132.ElevenSpectrum.Root5369
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x5b08a049200,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(1,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x5b08a049200,[0x3213210,0x4213210,0x4313210,0x5313210,0x5413210,0x4214210,0x5433210,0x5214210,0x4314210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-18,[(0,0),(0,0)],[(1,[(4,24),(6,6),(10,-6)]),(2,[(1,-5)]),(3,[(1,2)]),(4,[(1,-1)]),(5,[(1,-3)]),(6,[(1,2)]),(7,[(1,1)]),(8,[(1,-1)]),(9,[(1,2)]),(10,[(1,2)])]⟩,
    ⟨[(2,7),(7,-1)],-18,[(0,0),(0,0)],[(2,[(4,42),(6,12),(14,-6)]),(3,[(1,2)]),(4,[(1,-5)]),(5,[(1,4)]),(6,[(1,3)]),(7,[(1,-2)]),(8,[(1,-1)]),(9,[(1,1)]),(10,[(1,-2)]),(11,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5369
#print axioms Erdos132.ElevenSpectrum.Root5369.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5369.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5370
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x92041000040,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x92041000040,[0x4213210,0x3213210],[
    ⟨[(2,3),(3,-1)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-1)],6,[(0,0),(0,0)],[(1,[(4,-6)]),(2,[(1,2)]),(3,[(1,1)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5370
#print axioms Erdos132.ElevenSpectrum.Root5370.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5370.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5371
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x5a242000040,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x5a242000040,[0x4213210,0x3213210,0x5213210,0x4313210,0x4323210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-2)]),(3,[(1,-1)])]⟩,
    ⟨[(2,7),(7,-1)],-6,[(0,0),(0,0)],[(2,[(4,12)]),(4,[(1,-3)]),(5,[(1,-2)]),(6,[(1,-1)]),(7,[(1,1)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5371
#print axioms Erdos132.ElevenSpectrum.Root5371.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5371.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5372
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1b282200040,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1b282200040,[0x4313210,0x5313210,0x4214210,0x5214210,0x4213210,0x4314210,0x5314210,0x3213210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-12,[(0,0),(0,0)],[(1,[(4,12)]),(2,[(1,6)]),(3,[(1,3)]),(4,[(1,1)]),(5,[(1,2)]),(6,[(1,-6)]),(7,[(1,-3)]),(8,[(1,-6)])]⟩,
    ⟨[(2,7),(7,-1)],-6,[(0,0),(0,0)],[(2,[(4,12)]),(3,[(1,2)]),(4,[(1,1)]),(7,[(1,-4)]),(8,[(1,-1)]),(9,[(1,-2)]),(10,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5372
#print axioms Erdos132.ElevenSpectrum.Root5372.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5372.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5373
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x92082008040,[0x5415410],[
    ⟨[(4,1),(10,-4),(25,1)],2,[(0,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x92082008040,[0x3213210,0x5413210,0x4213210,0x4214210,0x5414210,0x5214210,0x5415410],[
    ⟨[(2,2),(3,-1)],32,[(0,0),(0,0)],[(1,[(1,1)]),(2,[(1,-8)]),(3,[(1,-4)]),(4,[(1,-8)]),(5,[(1,16)]),(6,[(1,16)]),(7,[(1,16)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5373
#print axioms Erdos132.ElevenSpectrum.Root5373.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5373.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5374
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x530c2008040,[0x5213210,0x3213210,0x4214210,0x4314210,0x5215210,0x5315210],[
    ⟨[(4,1),(10,-4),(25,1)],-48,[(1,0)],[(0,[(1,-12)]),(1,[(1,3)]),(2,[(1,-8)]),(3,[(1,8)]),(4,[(1,24)]),(5,[(1,24)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x530c2008040,[0x4214210,0x4314210,0x5414210,0x5215210,0x5414310,0x3213210,0x5413210,0x4213210,0x5213210,0x5214210,0x5424210,0x5434210],[
    ⟨[(2,2),(3,-1)],6,[(0,0),(0,0)],[(0,[(2,-6)]),(1,[(1,2)]),(2,[(1,-2)]),(3,[(1,2)]),(4,[(1,-3)]),(5,[(1,-2)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(5,-1),(7,-1)],24,[(0,0),(0,0)],[(2,[(2,-24)]),(3,[(1,24)]),(4,[(1,-24)]),(5,[(1,12)]),(6,[(1,-12)]),(7,[(1,-8)]),(8,[(1,-3)]),(9,[(1,8)]),(10,[(1,4)]),(11,[(1,-4)]),(12,[(1,-12)]),(13,[(1,4)]),(14,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5374
#print axioms Erdos132.ElevenSpectrum.Root5374.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5374.coordinates0_checked
