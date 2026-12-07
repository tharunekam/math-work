import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5416
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb0cb212048,[0x3213210,0x4313210,0x5313210,0x4323210,0x5323210,0x5433210,0x4213210,0x5213210,0x5423210,0x4214210,0x5214210,0x4314210,0x5413210,0x5215210,0x4314310],[
    ⟨[(2,-3),(3,1)],24,[(0,0),(1,0)],[(0,[(1,137)]),(1,[(1,-26)]),(2,[(1,28)]),(3,[(1,-28)]),(4,[(1,-34)]),(5,[(1,-28)]),(6,[(1,-80)]),(7,[(1,-40)]),(8,[(1,-56)]),(9,[(1,-128)]),(10,[(1,88)]),(11,[(1,108)]),(12,[(1,-32)]),(13,[(1,-12)]),(14,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb0cb212048,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x5415210,0x4314310,0x5415310,0x5215210,0x5424210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],72,[(0,0),(0,0)],[(1,[(4,-72)]),(2,[(1,-272)]),(3,[(1,128)]),(4,[(1,136)]),(5,[(1,98)]),(6,[(1,-49)]),(7,[(1,80)]),(8,[(1,10)]),(9,[(1,79)]),(10,[(1,104)]),(11,[(1,94)]),(12,[(1,260)]),(13,[(1,-160)]),(14,[(1,-216)]),(15,[(1,-24)]),(16,[(1,36)]),(17,[(1,24)]),(18,[(1,12)])]⟩,
    ⟨[(2,7),(7,-1)],72,[(0,0),(0,0)],[(2,[(4,-144)]),(3,[(1,-401)]),(4,[(1,200)]),(5,[(1,160)]),(6,[(1,104)]),(7,[(1,-85)]),(8,[(1,104)]),(9,[(1,46)]),(10,[(1,145)]),(11,[(1,152)]),(12,[(1,106)]),(13,[(1,392)]),(14,[(1,-256)]),(15,[(1,-336)]),(17,[(1,36)]),(18,[(1,24)]),(19,[(1,24)]),(20,[(1,-24)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5416
#print axioms Erdos132.ElevenSpectrum.Root5416.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5416.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5417
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x904d04c8448,[0x4213210,0x5213210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210,0x5215210],[
    ⟨[(2,-7),(3,3)],-2,[(0,0),(0,0)],[(0,[(1,1)]),(1,[(1,50)]),(2,[(1,-14)]),(3,[(1,-1)]),(4,[(1,-25)]),(5,[(1,-17)]),(6,[(1,14)]),(7,[(1,5)]),(8,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x904d04c8448,[0x4213210,0x5213210,0x5413210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210,0x5215210],[
    ⟨[(2,7),(3,-3)],-2,[(0,0),(0,0)],[(1,[(1,-1)]),(2,[(1,-50)]),(3,[(1,14)]),(4,[(1,1)]),(5,[(1,25)]),(6,[(1,17)]),(7,[(1,-14)]),(8,[(1,-5)]),(9,[(1,-2)])]⟩,
    ⟨[(2,1),(5,-3)],2,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,-13)]),(4,[(1,7)]),(5,[(1,-1)]),(6,[(1,8)]),(7,[(1,4)]),(8,[(1,-4)]),(9,[(1,-4)]),(10,[(1,-1)])]⟩,
    ⟨[(2,4),(7,-3)],-1,[(0,0),(0,0)],[(3,[(1,-2)]),(4,[(1,-1)]),(5,[(1,-5)]),(6,[(1,2)]),(7,[(1,-1)]),(8,[(1,1)]),(9,[(1,2)]),(10,[(1,2)]),(11,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5417
#print axioms Erdos132.ElevenSpectrum.Root5417.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5417.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5418
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xcb610290448,[0x3213210,0x4213210,0x4313210,0x5213210,0x5313210,0x5413210,0x4214210,0x5214210,0x5215210],[
    ⟨[(2,-1),(3,3)],48,[(0,0),(2,0)],[(0,[(1,6)]),(1,[(1,10)]),(2,[(1,-18)]),(3,[(1,-18)]),(4,[(1,18)]),(5,[(1,-16)]),(6,[(1,1)]),(7,[(1,12)]),(8,[(1,16)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xcb610290448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x4214210,0x5214210,0x5215210,0x5415210,0x5413210,0x5415310],[
    ⟨[(2,1),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-3)],32,[(0,0),(0,0)],[(1,[(4,64)]),(2,[(1,18)]),(3,[(1,-42)]),(4,[(1,18)]),(5,[(1,18)]),(6,[(1,-66)]),(7,[(1,-15)]),(8,[(1,-36)]),(9,[(1,-16)]),(10,[(1,-32)]),(11,[(1,48)])]⟩,
    ⟨[(2,7),(7,-3)],-16,[(0,0),(0,0)],[(2,[(4,-32)]),(3,[(1,-10)]),(4,[(1,34)]),(5,[(1,-26)]),(6,[(1,-10)]),(7,[(1,58)]),(8,[(1,11)]),(9,[(1,20)]),(11,[(1,32)]),(12,[(1,-32)]),(13,[(1,-16)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5418
#print axioms Erdos132.ElevenSpectrum.Root5418.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5418.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5419
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd86c84d0448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x5414210,0x5415210,0x5314310,0x5415410],[
    ⟨[(2,-4),(3,3)],3,[(0,0),(0,0)],[(0,[(1,1)]),(1,[(1,-4)]),(2,[(1,5)]),(3,[(1,-1)]),(4,[(1,2)]),(5,[(1,-5)]),(6,[(1,-1)]),(7,[(1,1)]),(8,[(1,-2)]),(9,[(1,3)]),(10,[(1,-2)]),(11,[(1,6)]),(12,[(1,3)]),(13,[(1,-1)]),(14,[(1,-3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd86c84d0448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x5414210,0x5415210,0x5314310,0x5415410,0x4314210],[
    ⟨[(2,4),(3,-3)],3,[(0,0),(0,0)],[(1,[(1,-1)]),(2,[(1,4)]),(3,[(1,-5)]),(4,[(1,1)]),(5,[(1,-2)]),(6,[(1,5)]),(7,[(1,1)]),(8,[(1,-1)]),(9,[(1,2)]),(10,[(1,-3)]),(11,[(1,2)]),(12,[(1,-6)]),(13,[(1,-3)]),(14,[(1,1)]),(15,[(1,3)])]⟩,
    ⟨[(2,7),(5,-3)],12,[(0,0),(0,0)],[(2,[(1,-124)]),(3,[(1,-44)]),(4,[(1,46)]),(5,[(1,-2)]),(6,[(1,-122)]),(7,[(1,-28)]),(8,[(1,124)]),(9,[(1,-124)]),(10,[(1,122)]),(11,[(1,168)]),(12,[(1,-292)]),(13,[(1,-33)]),(14,[(1,-21)]),(15,[(1,-2)]),(16,[(1,12)]),(17,[(1,-144)])]⟩,
    ⟨[(2,1),(7,-3)],-6,[(0,0),(0,0)],[(3,[(1,-16)]),(4,[(1,-8)]),(5,[(1,10)]),(6,[(1,-2)]),(7,[(1,-14)]),(8,[(1,-10)]),(9,[(1,16)]),(10,[(1,-16)]),(11,[(1,14)]),(12,[(1,24)]),(13,[(1,-40)]),(14,[(1,3)]),(15,[(1,-3)]),(16,[(1,-2)]),(17,[(1,3)]),(18,[(1,-18)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5419
#print axioms Erdos132.ElevenSpectrum.Root5419.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5419.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5420
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x51290002448,[0x3213210,0x5213210,0x4213210,0x5413210],[
    ⟨[(4,5),(6,-5),(9,1)],2,[(1,0),(1,0)],[(0,[(2,1),(3,-1)]),(1,[(2,2),(3,-1)]),(2,[(3,1)]),(3,[(2,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x51290002448,[0x3213210,0x4213210,0x5213210,0x5413210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,5),(3,-1),(5,-1)],-10,[(0,0),(0,0)],[(1,[(2,-10),(3,-8),(5,2)]),(2,[(1,-4)]),(3,[(1,5)]),(4,[(1,-3)]),(5,[(1,1)])]⟩]⟩
def seed0 : Poly := [(4,5),(6,-5),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5420
#print axioms Erdos132.ElevenSpectrum.Root5420.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5420.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5421
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x3601452448,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x4214210],[
    ⟨[(4,1),(6,-4),(9,2)],64,[(0,0),(3,0)],[(0,[(2,-16),(3,-28),(5,-36),(7,37)]),(1,[(2,-4),(3,68),(5,-4)]),(2,[(2,12),(3,-4),(5,4),(7,-2)]),(3,[(2,76),(3,-96),(7,-2)]),(4,[(2,-20)]),(5,[(7,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x3601452448,[0x3213210,0x5313210,0x4323210,0x5323210,0x4313210,0x5213210,0x4213210,0x5413210,0x4214210,0x5214210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(3,-2),(5,-2)],4,[(0,0),(1,0)],[(1,[(2,-8)]),(2,[(1,-1)]),(3,[(1,1)]),(4,[(1,-1)]),(5,[(1,-1)]),(6,[(1,1)])]⟩,
    ⟨[(2,4),(7,-2)],-1,[(0,0),(3,0)],[(3,[(1,1)]),(4,[(1,1)]),(7,[(1,-2)]),(8,[(1,-2)]),(9,[(1,1)]),(10,[(1,-1)]),(11,[(1,-2)]),(12,[(1,2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,2)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5421
#print axioms Erdos132.ElevenSpectrum.Root5421.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5421.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5422
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1a4c1292448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x4214210,0x4324320,0x5324320],[
    ⟨[(16,2),(24,-18),(36,67),(54,-126),(81,81)],8,[(0,0)],[(0,[(4,-8),(6,4),(9,61),(10,-14),(14,-6),(15,148),(21,-112),(25,62),(35,-92),(49,50)]),(1,[(4,16),(6,128),(9,-116),(10,72),(14,-88),(15,-152),(21,96),(25,-24),(35,22)]),(2,[(9,-98),(15,-176),(21,96),(35,22)]),(3,[(9,33),(21,-12),(35,6)]),(4,[(9,-144)]),(5,[(4,32),(6,-84),(10,-10),(15,12),(21,-12),(25,-6),(35,6)]),(6,[(9,54)]),(7,[(9,54)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1a4c1292448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4214210,0x4323210,0x5214210,0x4324320,0x5324320],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,18),(3,-18),(5,-9)],28,[(0,0),(0,0),(0,0)],[(1,[(4,-180),(6,648)]),(2,[(2,-216),(3,9),(5,-90)]),(3,[(3,432),(5,-18),(7,18)]),(4,[(5,-234),(7,18)]),(5,[(3,243),(5,108),(7,-108)]),(6,[(2,-18),(3,486),(5,108),(7,-108)]),(7,[(3,1296)]),(8,[(3,-486)]),(9,[(3,-486)]),(10,[(3,-486)])]⟩,
    ⟨[(2,27),(3,-18),(7,-9)],28,[(0,0),(0,0),(0,0)],[(2,[(4,-540),(6,1944)]),(3,[(2,-522),(3,27),(5,-144),(7,-126)]),(4,[(2,252),(3,1296),(5,-54),(7,54)]),(5,[(5,-702),(7,54)]),(6,[(3,729),(5,324),(7,-324)]),(7,[(2,-54),(3,1458),(5,324),(7,-324)]),(8,[(3,3888)]),(9,[(3,-1458)]),(10,[(3,-1458)]),(11,[(3,-1458)])]⟩]⟩
def seed0 : Poly := [(4,2),(6,-10),(9,9)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

def coordinates1 : System := ⟨4,0x1a4c1292448,[0x3213210,0x4213210,0x5213210,0x5413210,0x4214210,0x4323210,0x5214210,0x4324320,0x5324320],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,9),(3,-18),(5,-9)],-28,[(0,0),(0,0),(0,0)],[(1,[(4,612),(6,-648)]),(2,[(2,216),(3,-9),(5,90)]),(3,[(3,-432),(5,18),(7,-18)]),(4,[(5,234),(7,-18)]),(5,[(3,-243),(5,-108),(7,108)]),(6,[(2,18),(3,-486),(5,-108),(7,108)]),(7,[(3,-1296)]),(8,[(3,486)]),(9,[(3,486)]),(10,[(3,486)])]⟩,
    ⟨[(3,-18),(7,-9)],-28,[(0,0),(0,0),(0,0)],[(2,[(4,1836),(6,-1944)]),(3,[(2,522),(3,-27),(5,144),(7,126)]),(4,[(2,-252),(3,-1296),(5,54),(7,-54)]),(5,[(5,702),(7,-54)]),(6,[(3,-729),(5,-324),(7,324)]),(7,[(2,54),(3,-1458),(5,-324),(7,324)]),(8,[(3,-3888)]),(9,[(3,1458)]),(10,[(3,1458)]),(11,[(3,1458)])]⟩]⟩
def seed1 : Poly := [(4,1),(6,-4),(9,9)]
theorem coordinates1_checked : coordinates1.checkedFrom 6 [seed1] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5422
#print axioms Erdos132.ElevenSpectrum.Root5422.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5422.coordinates0_checked
#print axioms Erdos132.ElevenSpectrum.Root5422.coordinates1_checked

namespace Erdos132.ElevenSpectrum.Root5423
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x83611292448,[0x4213210,0x4214210,0x5214210,0x4324210,0x5213210,0x5413210,0x4323210,0x5423210,0x4324320,0x3213210,0x5324320],[
    ⟨[(2,-1),(3,3)],-4,[(2,0),(1,4)],[(0,[(1,2)]),(1,[(1,-1)]),(2,[(1,1)]),(3,[(1,-3)]),(4,[(1,4)]),(5,[(1,-1)]),(6,[(1,4)]),(7,[(1,2)]),(8,[(1,1)]),(9,[(1,-4)]),(10,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x83611292448,[0x3213210,0x4213210,0x4323210,0x4214210,0x5214210,0x4324210,0x4324320,0x5324320,0x5423210,0x5413210,0x5213210],[
    ⟨[(2,1),(3,-3)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-3)],16,[(0,0),(0,0)],[(1,[(4,-64),(6,132),(9,-36),(10,-168),(14,108),(15,144),(21,-108)]),(2,[(1,-36)]),(3,[(1,18)]),(4,[(1,36)]),(5,[(1,-9)]),(6,[(1,-18)]),(7,[(1,18)]),(8,[(1,27)]),(9,[(1,54)]),(10,[(1,54)]),(11,[(1,-27)])]⟩,
    ⟨[(2,7),(7,-3)],16,[(0,0),(0,0)],[(2,[(4,-328),(6,420),(9,-36),(10,-432),(14,372),(15,432),(21,-396)]),(3,[(1,-216)]),(4,[(1,108)]),(5,[(1,180)]),(6,[(1,9)]),(7,[(1,-36)]),(8,[(1,54)]),(9,[(1,99)]),(10,[(1,198)]),(11,[(1,198)]),(12,[(1,-99)]),(13,[(1,36)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5423
#print axioms Erdos132.ElevenSpectrum.Root5423.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5423.coordinates0_checked
