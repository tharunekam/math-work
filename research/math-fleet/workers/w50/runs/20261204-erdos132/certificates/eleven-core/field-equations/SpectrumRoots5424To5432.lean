import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5424
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xc2419292448,[0x4213210,0x5213210,0x5423210,0x5413210,0x4214210,0x5214210,0x4324210,0x3213210,0x4324320,0x4323210,0x5434320],[
    ⟨[(2,-2),(3,3)],-4,[(3,0),(1,4)],[(0,[(1,5)]),(1,[(1,10)]),(2,[(1,8)]),(3,[(1,-4)]),(4,[(1,-6)]),(5,[(1,6)]),(6,[(1,-15)]),(7,[(1,-1)]),(8,[(1,-5)]),(9,[(1,10)]),(10,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xc2419292448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x5423210,0x4214210,0x5214210,0x4324210,0x4324320,0x5434320],[
    ⟨[(2,2),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,-1),(5,-3)],-16,[(0,0),(0,0)],[(1,[(4,-8),(6,96),(9,36),(10,-24),(15,-144),(21,108)]),(2,[(1,-27)]),(3,[(1,18)]),(4,[(1,-54)]),(5,[(1,72)]),(6,[(1,54)]),(7,[(1,36)]),(8,[(1,81)]),(9,[(1,-54)]),(10,[(1,18)]),(11,[(1,-27)]),(12,[(1,-54)])]⟩,
    ⟨[(2,-4),(7,-3)],16,[(0,0),(0,0)],[(2,[(4,32),(6,-384),(9,-36),(14,24),(15,432),(21,-396)]),(3,[(1,99)]),(4,[(1,-36)]),(5,[(1,162)]),(6,[(1,-180)]),(7,[(1,-198)]),(8,[(1,-180)]),(9,[(1,-243)]),(10,[(1,216)]),(11,[(1,-54)]),(12,[(1,99)]),(13,[(1,198)])]⟩]⟩
def seed0 : Poly := [(2,-2),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5424
#print axioms Erdos132.ElevenSpectrum.Root5424.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5424.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5425
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xda4d9292448,[0x3213210,0x4213210,0x4323210,0x5413210,0x5423210,0x4214210,0x5213210,0x5214210,0x4324210,0x4324320,0x5434320],[
    ⟨[(4,1),(6,-10),(9,18)],2,[(2,0)],[(0,[(1,-1)]),(1,[(1,2)]),(2,[(1,-12)]),(3,[(1,4)]),(4,[(1,4)]),(5,[(1,3)]),(6,[(1,-5)]),(7,[(1,-3)]),(8,[(1,8)]),(9,[(1,12)]),(10,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xda4d9292448,[0x5413210,0x4214210,0x5213210,0x5214210,0x3213210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,18),(3,-36),(5,-18)],1,[(0,0),(2,0)],[(2,[(1,-9)]),(3,[(1,-9)]),(4,[(1,-9)]),(5,[(1,9)])]⟩,
    ⟨[(2,9),(3,-18),(7,-18)],2,[(0,0),(2,0)],[(3,[(1,-18)]),(4,[(1,-27)]),(5,[(1,-9)]),(6,[(1,27)]),(7,[(1,9)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-10),(9,18)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5425
#print axioms Erdos132.ElevenSpectrum.Root5425.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5425.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5426
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x180c3692448,[0x5213210,0x5413210,0x4323210,0x4213210,0x3213210,0x4214210,0x5423210,0x5214210,0x5414210,0x4314210,0x5324210,0x5424210,0x4324320,0x5324320],[
    ⟨[(4,8),(6,-12),(9,1)],-7,[(0,0)],[(0,[(1,-11)]),(1,[(1,-44)]),(2,[(1,-22)]),(3,[(1,-29)]),(4,[(1,69)]),(5,[(1,-52)]),(6,[(1,-36)]),(7,[(1,79)]),(8,[(1,36)]),(9,[(1,-27)]),(10,[(1,90)]),(11,[(1,-36)]),(12,[(1,7)]),(13,[(1,7)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x180c3692448,[0x3213210,0x5213210,0x5413210,0x4323210,0x4213210,0x4214210,0x5423210,0x5214210,0x5414210,0x4324210,0x4314210,0x5324210,0x5424210,0x4324320,0x5324320],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,1),(5,-2)],56,[(0,0),(0,0)],[(2,[(1,103)]),(3,[(1,-8)]),(4,[(1,-95)]),(5,[(1,-16)]),(6,[(1,-44)]),(7,[(1,-118)]),(8,[(1,-44)]),(9,[(1,158)]),(10,[(1,72)]),(11,[(1,-28)]),(12,[(1,-40)]),(13,[(1,152)]),(14,[(1,-72)]),(15,[(1,14)]),(16,[(1,14)])]⟩,
    ⟨[(2,4),(7,-2)],-1,[(0,0),(0,0)],[(3,[(1,3)]),(4,[(1,2)]),(5,[(1,-4)]),(6,[(1,2)]),(7,[(1,1)]),(8,[(1,-6)]),(9,[(1,1)]),(10,[(1,8)]),(11,[(1,2)]),(12,[(1,-3)]),(13,[(1,-2)]),(14,[(1,2)]),(15,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(4,8),(6,-12),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5426
#print axioms Erdos132.ElevenSpectrum.Root5426.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5426.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5427
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4360b692448,[0x3213210,0x4213210,0x5213210,0x4323210,0x5214210,0x4314210,0x5423210,0x4324210,0x5324210,0x4324320],[
    ⟨[(2,-3),(3,4)],6,[(0,0),(1,0)],[(0,[(1,1)]),(1,[(1,-2)]),(2,[(1,1)]),(3,[(1,-4)]),(4,[(1,-6)]),(5,[(1,6)]),(6,[(1,-4)]),(7,[(1,1)]),(8,[(1,4)]),(9,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4360b692448,[0x3213210,0x4213210,0x5213210,0x4323210,0x5423210,0x5214210,0x4314210,0x4324210,0x5324210,0x4324320,0x5413210,0x4214210,0x5414210,0x5434210],[
    ⟨[(2,3),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,1),(5,-4)],-9,[(0,0),(0,0)],[(1,[(4,3),(10,-12)]),(2,[(1,14)]),(3,[(1,-4)]),(4,[(1,-10)]),(5,[(1,-8)]),(6,[(1,-8)]),(7,[(1,12)]),(8,[(1,-12)]),(9,[(1,14)]),(10,[(1,8)]),(11,[(1,4)])]⟩,
    ⟨[(2,7),(7,-4)],-9,[(0,0),(0,0)],[(2,[(4,9)]),(3,[(1,-34)]),(4,[(1,40)]),(5,[(1,68)]),(6,[(1,32)]),(7,[(1,32)]),(8,[(1,-44)]),(9,[(1,12)]),(10,[(1,-36)]),(11,[(1,-52)]),(12,[(1,-40)]),(13,[(1,6)]),(14,[(1,32)]),(15,[(1,12)]),(16,[(1,-12)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5427
#print axioms Erdos132.ElevenSpectrum.Root5427.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5427.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5429
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x192c34d2448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x4324210,0x5324210],[
    ⟨[(2,-7),(3,3)],12,[(0,0),(3,0)],[(0,[(1,-426)]),(1,[(1,521)]),(2,[(1,574)]),(3,[(1,-85)]),(4,[(1,-148)]),(5,[(1,215)]),(6,[(1,191)]),(7,[(1,253)]),(8,[(1,-310)]),(9,[(1,316)]),(10,[(1,-46)]),(11,[(1,-406)]),(12,[(1,458)]),(13,[(1,-16)]),(14,[(1,16)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x192c34d2448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5433210,0x5214210,0x4314210,0x4214210,0x4324210,0x5324210],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-3)],16,[(0,0),(0,0)],[(1,[(4,-4),(10,12)]),(2,[(1,32)]),(3,[(1,-31)]),(4,[(1,-42)]),(5,[(1,5)]),(6,[(1,10)]),(7,[(1,-17)]),(8,[(1,-17)]),(9,[(1,-17)]),(10,[(1,16)]),(11,[(1,-22)]),(12,[(1,30)]),(13,[(1,-36)])]⟩,
    ⟨[(2,4),(7,-3)],2,[(0,0),(0,0)],[(2,[(4,-2)]),(3,[(1,-59)]),(4,[(1,74)]),(5,[(1,80)]),(6,[(1,-13)]),(7,[(1,-21)]),(8,[(1,30)]),(9,[(1,27)]),(10,[(1,37)]),(11,[(1,-45)]),(12,[(1,45)]),(13,[(1,-56)]),(14,[(1,64)]),(15,[(1,-8)]),(16,[(1,-2)]),(17,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5429
#print axioms Erdos132.ElevenSpectrum.Root5429.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5429.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5430
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xc22126d2448,[0x3213210,0x4213210,0x5213210,0x5313210,0x4323210,0x5323210,0x5423210,0x5433210,0x4313210,0x5413210,0x5214210,0x4314210,0x5314210,0x5315210],[
    ⟨[(4,1),(6,-8),(9,4)],-12,[(0,0)],[(0,[(1,23)]),(1,[(1,-23)]),(2,[(1,-3)]),(3,[(1,14)]),(4,[(1,1)]),(5,[(1,10)]),(6,[(1,1)]),(7,[(1,10)]),(8,[(1,14)]),(9,[(1,-14)]),(10,[(1,-3)]),(11,[(1,8)]),(12,[(1,-22)]),(13,[(1,-18)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xc22126d2448,[0x4213210,0x5213210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x5314210,0x5324210,0x3213210,0x5315210,0x5313210,0x5413210,0x4313210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(5,-4)],6,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,1)]),(4,[(1,5)]),(5,[(1,-4)]),(6,[(1,5)]),(7,[(1,-4)]),(8,[(1,-4)]),(9,[(1,1)]),(10,[(1,2)]),(11,[(1,-2)]),(12,[(1,4)]),(13,[(1,-1)]),(14,[(1,2)])]⟩,
    ⟨[(2,8),(3,-4),(7,-4)],-3,[(0,0),(0,0)],[(3,[(1,16)]),(4,[(1,-2)]),(5,[(1,2)]),(6,[(1,2)]),(7,[(1,2)]),(8,[(1,2)]),(9,[(1,2)]),(10,[(1,-2)]),(11,[(1,8)]),(12,[(1,10)]),(13,[(1,-8)]),(14,[(1,-10)]),(15,[(1,-4)]),(16,[(1,6)]),(17,[(1,-6)]),(18,[(1,-18)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-8),(9,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5430
#print axioms Erdos132.ElevenSpectrum.Root5430.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5430.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5431
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xb6424da448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4214210,0x5214210],[
    ⟨[(4,5),(6,-24),(9,16)],2,[(0,0),(0,0)],[(0,[(3,13),(5,-4),(7,-5)]),(1,[(2,-10),(3,16),(5,6)]),(2,[(3,16),(5,-10)]),(3,[(3,-4),(5,4)]),(4,[(2,-4),(3,-16),(7,8)]),(5,[(3,8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xb6424da448,[0x4213210,0x5213210,0x3213210,0x5413210,0x4214210,0x5214210],[
    ⟨[(2,5),(3,-4)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,2),(5,-4)],1,[(0,0),(0,0)],[(2,[(1,-1)]),(3,[(1,-1)])]⟩,
    ⟨[(2,1),(7,-4)],1,[(0,0),(0,0)],[(2,[(4,1)]),(5,[(1,-2)]),(6,[(1,1)]),(7,[(1,2)]),(8,[(1,-2)])]⟩]⟩
def seed0 : Poly := [(2,-5),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

def coordinates1 : System := ⟨4,0xb6424da448,[0x4213210,0x5213210,0x3213210,0x5413210,0x4214210,0x5214210],[
    ⟨[(2,1),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,2),(5,-4)],1,[(0,0),(0,0)],[(2,[(1,-1)]),(3,[(1,-1)])]⟩,
    ⟨[(2,5),(7,-4)],1,[(0,0),(0,0)],[(2,[(4,1)]),(5,[(1,-2)]),(6,[(1,1)]),(7,[(1,2)]),(8,[(1,-2)])]⟩]⟩
def seed1 : Poly := [(2,-1),(3,4)]
theorem coordinates1_checked : coordinates1.checkedFrom 6 [seed1] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5431
#print axioms Erdos132.ElevenSpectrum.Root5431.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5431.coordinates0_checked
#print axioms Erdos132.ElevenSpectrum.Root5431.coordinates1_checked

namespace Erdos132.ElevenSpectrum.Root5432
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd36924da448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4214210,0x5214210,0x4314210],[
    ⟨[(4,1),(6,-5),(9,5)],-2,[(0,0),(2,0)],[(0,[(2,4),(3,-4)]),(1,[(2,1),(3,-2),(7,-1)]),(2,[(2,1),(7,-1)]),(3,[(2,1),(3,4),(7,-1)]),(4,[(2,-3),(3,3)]),(5,[(3,2)]),(6,[(2,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd36924da448,[0x4213210,0x5213210,0x3213210,0x5214210,0x4314210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,5),(3,-5),(5,-5)],-2,[(0,0),(2,0)],[(2,[(1,5)]),(3,[(1,5)])]⟩,
    ⟨[(2,15),(3,-20),(7,-5)],-2,[(0,0),(2,0)],[(3,[(1,25)]),(4,[(1,15)]),(5,[(1,-5)]),(6,[(1,-10)]),(7,[(1,10)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-5),(9,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5432
#print axioms Erdos132.ElevenSpectrum.Root5432.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5432.coordinates0_checked
