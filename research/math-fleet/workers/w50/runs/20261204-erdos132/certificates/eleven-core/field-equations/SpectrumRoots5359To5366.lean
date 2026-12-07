import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5359
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x49082008000,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x49082008000,[0x3213210,0x4313210],[
    ⟨[(2,3),(3,-1)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-1)]),(3,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5359
#print axioms Erdos132.ElevenSpectrum.Root5359.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5359.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5360
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd1280048000,[0x3213210],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd1280048000,[0x4213210,0x5213210,0x3213210,0x4323210,0x5214210,0x5314210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(5,-1)],2,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,1)])]⟩,
    ⟨[(2,3),(7,-1)],2,[(0,0),(0,0)],[(5,[(1,1)]),(6,[(1,-1)]),(7,[(1,1)]),(8,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5360
#print axioms Erdos132.ElevenSpectrum.Root5360.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5360.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5361
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd8440441000,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd8440441000,[0x3213210,0x4323210,0x5213210,0x4213210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-1)]),(3,[(1,-2)])]⟩,
    ⟨[(2,7),(7,-1)],-6,[(0,0),(0,0)],[(2,[(4,12)]),(3,[(1,-2)]),(4,[(1,-1)]),(5,[(1,-2)]),(6,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5361
#print axioms Erdos132.ElevenSpectrum.Root5361.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5361.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5362
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd8452451000,[0x3213210,0x4213210,0x4313210],[
    ⟨[(8,-3),(12,9),(18,-6),(27,1)],-4,[(1,0)],[(0,[(2,-4),(3,2),(5,1)]),(1,[(3,-1)]),(2,[(2,-6),(3,4),(5,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd8452451000,[0x3213210,0x4313210,0x4213210,0x5413210,0x4323210,0x5323210,0x4314310,0x5213210,0x5313210,0x5433210,0x5315210,0x5314310],[
    ⟨[],1,[],[]⟩,
    ⟨[(4,-2),(6,5),(9,-1),(10,-1)],6,[(0,0)],[(1,[(1,6)]),(2,[(1,7)]),(3,[(1,8)]),(4,[(1,-4)]),(5,[(1,-2)]),(6,[(1,-2)]),(7,[(1,-2)]),(8,[(1,-3)])]⟩,
    ⟨[(4,1),(6,-2),(9,1),(14,-1)],6,[(0,0)],[(3,[(1,5)]),(4,[(1,4)]),(5,[(1,-7)]),(6,[(1,-5)]),(7,[(1,-5)]),(8,[(1,-3)]),(9,[(1,-3)]),(10,[(1,1)]),(11,[(1,1)]),(12,[(1,3)]),(13,[(1,2)]),(14,[(1,3)])]⟩]⟩
def seed0 : Poly := [(8,-3),(12,9),(18,-6),(27,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5362
#print axioms Erdos132.ElevenSpectrum.Root5362.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5362.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5363
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xc2409000200,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xc2409000200,[0x4213210,0x3213210,0x5213210,0x5214210],[
    ⟨[(2,3),(3,-1)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-1)],6,[(0,0),(0,0)],[(1,[(4,-6)]),(2,[(1,2)]),(3,[(1,1)])]⟩,
    ⟨[(2,7),(7,-1)],6,[(0,0),(0,0)],[(2,[(4,-12)]),(3,[(1,1)]),(4,[(1,2)]),(5,[(1,1)]),(6,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5363
#print axioms Erdos132.ElevenSpectrum.Root5363.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5363.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5364
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x92049041200,[0x3213210],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x92049041200,[0x3213210,0x4213210],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,2),(5,-1)],-6,[(0,0),(0,0)],[(2,[(1,-1)]),(3,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5364
#print axioms Erdos132.ElevenSpectrum.Root5364.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5364.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5365
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb651681200,[0x3213210],[
    ⟨[(4,1),(10,-4),(25,1)],-2,[(0,0)],[(0,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb651681200,[0x4213210,0x4313210,0x5313210,0x5413210,0x5433210,0x4214210],[
    ⟨[(2,1),(3,-2)],-6,[(0,0),(0,0)],[(1,[(1,2)]),(2,[(1,2)]),(3,[(1,2)]),(4,[(1,-2)]),(5,[(1,-1)]),(6,[(1,2)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,1),(7,-2)],6,[(0,0),(0,0)],[(3,[(1,4)]),(4,[(1,1)]),(5,[(1,1)]),(6,[(1,2)]),(7,[(1,1)]),(8,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5365
#print axioms Erdos132.ElevenSpectrum.Root5365.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5365.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5366
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb441409200,[0x3213210,0x5313210,0x5413210,0x5433210,0x4314210,0x4313210,0x5434210,0x4314310,0x5314310,0x5414310],[
    ⟨[(4,12),(10,-9),(25,1)],-2,[(0,0)],[(0,[(1,-2)]),(1,[(1,11)]),(2,[(1,-3)]),(3,[(1,7)]),(4,[(1,-3)]),(5,[(1,10)]),(6,[(1,-12)]),(7,[(1,8)]),(8,[(1,4)]),(9,[(1,12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb441409200,[0x3213210,0x5313210,0x5413210,0x5433210,0x4314210,0x4313210,0x5434210,0x4314310,0x5314310,0x5414310],[
    ⟨[(2,3),(3,-1)],2,[(0,0),(0,0)],[(1,[(1,1)]),(2,[(1,-2)]),(3,[(1,1)]),(4,[(1,-2)]),(5,[(1,1)]),(6,[(1,-3)]),(7,[(1,3)]),(8,[(1,-2)]),(9,[(1,-1)]),(10,[(1,-3)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,-1),(5,1),(7,-1)],-2,[(0,0),(0,0)],[(4,[(1,-1)]),(8,[(1,-1)]),(9,[(1,1)]),(11,[(1,-1)]),(12,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,12),(10,-9),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5366
#print axioms Erdos132.ElevenSpectrum.Root5366.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5366.coordinates0_checked
