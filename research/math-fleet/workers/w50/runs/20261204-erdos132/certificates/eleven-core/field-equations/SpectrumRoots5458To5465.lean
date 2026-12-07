import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5458
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x5369b050688,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x5423210,0x4214210,0x5214210,0x4314210],[
    ⟨[(8,-1),(28,9),(98,-6),(343,1)],72,[(1,0)],[(0,[(2,-292),(3,-449),(7,22)]),(1,[(2,-219),(3,308),(5,592),(7,-214)]),(2,[(2,-211),(3,1410),(5,652)]),(3,[(2,481),(3,-1019),(5,-613)]),(4,[(3,142)]),(5,[(3,568)]),(6,[(2,26),(3,124),(5,214),(7,-228)]),(7,[(3,64),(5,16),(7,8)]),(8,[(2,258),(5,-258)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x5369b050688,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x5423210,0x4214210,0x5414210,0x4324210,0x5324210,0x5434210,0x4314210,0x5214210,0x5314210],[
    ⟨[(4,1),(6,-1),(14,-2),(49,1)],-2,[(1,0)],[(1,[(1,-3)]),(2,[(1,1)]),(3,[(1,3)]),(4,[(1,1)]),(5,[(1,3)]),(6,[(1,2)]),(7,[(1,1)]),(8,[(1,-2)]),(9,[(1,-1)]),(10,[(1,2)]),(11,[(1,2)])]⟩,
    ⟨[(4,1),(10,-1),(14,-5),(49,2)],6,[(1,0)],[(2,[(1,11)]),(3,[(1,-3)]),(4,[(1,-17)]),(6,[(1,-11)]),(7,[(1,-14)]),(8,[(1,-5)]),(9,[(1,6)]),(10,[(1,3)]),(11,[(1,-6)]),(12,[(1,-6)]),(13,[(1,-1)]),(14,[(1,-1)]),(15,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(8,-1),(28,9),(98,-6),(343,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5458
#print axioms Erdos132.ElevenSpectrum.Root5458.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5458.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5459
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x18600650688,[0x3213210,0x4213210,0x4214210,0x5214210,0x4314210,0x5414210,0x5415410],[
    ⟨[(16,52),(24,-144),(36,97),(54,-18),(81,1)],96,[(0,0)],[(0,[(4,-128),(6,-55),(9,5),(14,170),(21,-12),(35,-34),(49,-54)]),(1,[(4,648),(6,84),(9,-20),(14,508),(21,288)]),(2,[(4,-1408),(6,2116),(9,-172),(10,-684),(14,-360),(15,-16),(21,-120),(25,68),(35,72)]),(3,[(4,2580),(6,-2268),(9,144),(10,180),(14,-360),(15,-72),(21,-120),(35,72)]),(4,[(4,-208),(6,1280)]),(5,[(4,-1248),(6,1536)]),(6,[(4,1248),(6,-1536)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x18600650688,[0x3213210,0x4213210,0x4214210,0x5214210,0x4314210,0x5414210,0x5415410],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,-2),(3,2),(5,-2)],-1128,[(0,0),(0,0),(0,0)],[(1,[(4,672),(6,-192)]),(2,[(2,-9),(3,34),(7,-12)]),(3,[(2,36),(3,-136),(7,-288)]),(4,[(2,1200),(3,-592),(5,240),(7,192)]),(5,[(2,-2088),(3,864),(5,-144),(7,192)]),(6,[(2,552),(3,-464)]),(7,[(2,1056),(3,-576)]),(8,[(2,-1056),(3,576)])]⟩,
    ⟨[(2,-1),(3,1),(7,-2)],2256,[(0,0),(0,0),(0,0)],[(2,[(4,-336),(6,96)]),(3,[(2,-19),(3,-17),(7,6)]),(4,[(2,76),(3,68),(7,144)]),(5,[(2,-224),(3,296),(5,-120),(7,-96)]),(6,[(2,480),(3,-432),(5,72),(7,-96)]),(7,[(2,-88),(3,232)]),(8,[(2,-528),(3,288)]),(9,[(2,-600),(3,-288)])]⟩]⟩
def seed0 : Poly := [(4,13),(6,-10),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

def coordinates1 : System := ⟨4,0x18600650688,[0x3213210,0x4213210,0x4214210,0x5214210,0x4314210,0x5414210,0x5415410],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(3,2),(5,-2)],1128,[(0,0),(0,0),(0,0)],[(1,[(4,-1056),(6,192)]),(2,[(2,9),(3,-34),(7,12)]),(3,[(2,-36),(3,136),(7,288)]),(4,[(2,-1200),(3,592),(5,-240),(7,-192)]),(5,[(2,2088),(3,-864),(5,144),(7,-192)]),(6,[(2,-552),(3,464)]),(7,[(2,-1056),(3,576)]),(8,[(2,1056),(3,-576)])]⟩,
    ⟨[(3,1),(7,-2)],2256,[(0,0),(0,0),(0,0)],[(2,[(4,-528),(6,96)]),(3,[(2,-19),(3,-17),(7,6)]),(4,[(2,76),(3,68),(7,144)]),(5,[(2,-224),(3,296),(5,-120),(7,-96)]),(6,[(2,480),(3,-432),(5,72),(7,-96)]),(7,[(2,-88),(3,232)]),(8,[(2,-528),(3,288)]),(9,[(2,-600),(3,-288)])]⟩]⟩
def seed1 : Poly := [(4,4),(6,-8),(9,1)]
theorem coordinates1_checked : coordinates1.checkedFrom 6 [seed1] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5459
#print axioms Erdos132.ElevenSpectrum.Root5459.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5459.coordinates0_checked
#print axioms Erdos132.ElevenSpectrum.Root5459.coordinates1_checked

namespace Erdos132.ElevenSpectrum.Root5460
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x492182d8688,[0x3213210,0x4213210,0x4313210,0x5313210,0x5213210,0x5323210,0x5413210,0x5423210,0x4214210,0x5214210,0x5215210],[
    ⟨[(2,-1),(3,3)],-24,[(0,0),(3,0)],[(0,[(1,-6)]),(1,[(1,-10)]),(2,[(1,18)]),(3,[(1,-6)]),(4,[(1,22)]),(5,[(1,24)]),(6,[(1,5)]),(7,[(1,-5)]),(8,[(1,-1)]),(9,[(1,-12)]),(10,[(1,-8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x492182d8688,[0x3213210,0x5213210,0x4313210,0x5313210,0x5423210,0x4214210,0x5214210,0x5415210,0x5415310,0x5215210],[
    ⟨[(2,1),(3,-3)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,7),(5,-3)],-3,[(0,0),(0,0)],[(1,[(4,-6)]),(2,[(1,4)]),(3,[(1,-2)]),(4,[(1,4)]),(5,[(1,4)]),(6,[(1,-2)]),(7,[(1,-1)]),(8,[(1,-8)]),(9,[(1,3)]),(10,[(1,3)])]⟩,
    ⟨[(2,4),(7,-3)],2,[(0,0),(0,0)],[(2,[(4,4)]),(10,[(1,-2)]),(12,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5460
#print axioms Erdos132.ElevenSpectrum.Root5460.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5460.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5461
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x934984d8688,[0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5323210,0x5423210,0x5433210,0x4214210,0x4314210,0x3213210,0x5215210,0x4314310,0x5314310],[
    ⟨[(4,1),(14,-8),(49,4)],8,[(0,0)],[(0,[(1,4)]),(1,[(1,2)]),(2,[(1,-28)]),(3,[(1,24)]),(4,[(1,-18)]),(5,[(1,4)]),(6,[(1,-10)]),(7,[(1,16)]),(8,[(1,7)]),(9,[(1,6)]),(10,[(1,-8)]),(11,[(1,-4)]),(12,[(1,-4)]),(13,[(1,-8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x934984d8688,[0x4213210,0x5213210,0x5313210,0x5413210,0x5323210,0x5423210,0x5433210,0x4314210,0x5215210,0x4214210,0x5314310,0x4313210,0x3213210,0x4314310],[
    ⟨[(2,4),(3,-4),(7,4)],-1,[(0,0),(0,0)],[(1,[(1,-2)]),(2,[(1,-10)]),(3,[(1,2)]),(4,[(1,8)]),(5,[(1,2)]),(6,[(1,-8)]),(7,[(1,4)]),(8,[(1,-4)]),(9,[(1,2)]),(10,[(1,3)]),(11,[(1,-8)])]⟩,
    ⟨[(2,2),(5,-4)],4,[(0,0),(0,0)],[(2,[(1,-12)]),(3,[(1,18)]),(4,[(1,-8)]),(5,[(1,-2)]),(6,[(1,-12)]),(7,[(1,22)]),(9,[(1,-10)]),(10,[(1,-4)]),(11,[(1,-1)]),(12,[(1,-24)]),(13,[(1,4)]),(14,[(1,8)]),(15,[(1,4)])]⟩,
    ⟨[],1,[],[]⟩]⟩
def seed0 : Poly := [(4,1),(14,-8),(49,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5461
#print axioms Erdos132.ElevenSpectrum.Root5461.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5461.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5462
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x92282211688,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x5423210,0x4214210,0x4314210,0x5314210,0x4313210,0x4324210,0x5314310],[
    ⟨[(4,4),(6,-8),(9,1)],6,[(1,0)],[(0,[(1,-6)]),(1,[(1,-16)]),(2,[(1,6)]),(3,[(1,-28)]),(4,[(1,10)]),(5,[(1,22)]),(6,[(1,3)]),(7,[(1,-4)]),(8,[(1,-8)]),(9,[(1,-12)]),(10,[(1,2)]),(11,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x92282211688,[0x3213210,0x4213210,0x5213210,0x4313210,0x5413210,0x4323210,0x5423210,0x4214210,0x4314210,0x5314210,0x4324210,0x5314310],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,1),(5,-2)],20,[(0,0),(0,0)],[(1,[(5,-10)]),(2,[(1,-11)]),(3,[(1,-41)]),(4,[(1,-6)]),(5,[(1,30)]),(6,[(1,24)]),(7,[(1,1)]),(8,[(1,6)]),(9,[(1,20)]),(10,[(1,-36)]),(11,[(1,-32)]),(12,[(1,4)]),(13,[(1,30)])]⟩,
    ⟨[(2,-2),(3,4),(7,-2)],6,[(0,0),(0,0)],[(2,[(2,-6)]),(3,[(1,-1)]),(4,[(1,-11)]),(5,[(1,-2)]),(6,[(1,10)]),(7,[(1,-2)]),(8,[(1,-3)]),(9,[(1,2)]),(10,[(1,3)]),(11,[(1,-4)]),(12,[(1,-2)]),(13,[(1,2)]),(14,[(1,6)])]⟩]⟩
def seed0 : Poly := [(4,4),(6,-8),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5462
#print axioms Erdos132.ElevenSpectrum.Root5462.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5462.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5463
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4b653452688,[0x5413210,0x4323210,0x5423210,0x4214210,0x5214210,0x4314210,0x5314210,0x4324210,0x4324320],[
    ⟨[(2,-1),(3,4)],2,[(1,0),(0,4)],[(0,[(1,1)]),(1,[(1,2)]),(2,[(1,2)]),(3,[(1,1)]),(4,[(1,-1)]),(5,[(1,1)]),(6,[(1,-1)]),(7,[(1,-2)]),(8,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4b653452688,[0x3213210,0x4213210,0x5413210,0x5423210,0x4214210,0x5214210,0x4314210,0x5314210,0x4324210,0x5324210,0x5213210,0x4323210],[
    ⟨[(2,2),(3,-8)],-1,[(0,0),(0,0)],[(0,[(4,2)])]⟩,
    ⟨[(2,4),(5,-8)],-7,[(0,0),(0,0)],[(1,[(4,28),(6,-112),(10,168)]),(2,[(1,-256)]),(3,[(1,64)]),(4,[(1,320)]),(5,[(1,-320)]),(6,[(1,80)]),(7,[(1,80)]),(8,[(1,208)]),(9,[(1,-432)]),(10,[(1,-128)]),(11,[(1,512)])]⟩,
    ⟨[(2,1),(7,-8)],7,[(0,0),(0,0)],[(2,[(4,-7),(6,84),(10,-112),(14,-56)]),(3,[(1,128)]),(4,[(1,-16)]),(5,[(1,-240)]),(6,[(1,240)]),(7,[(1,-56)]),(8,[(1,-56)]),(9,[(1,-64)]),(10,[(1,296)]),(11,[(1,72)]),(12,[(1,-288)]),(13,[(1,104)]),(14,[(1,40)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5463
#print axioms Erdos132.ElevenSpectrum.Root5463.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5463.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5464
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x8a282652688,[0x3213210,0x4214210,0x5214210,0x4213210,0x4314210,0x5414210,0x4324210,0x5213210,0x5324210,0x5215210,0x5424210,0x5415210,0x5415410],[
    ⟨[(4,1),(6,-5),(9,3)],64,[(0,0)],[(0,[(1,9)]),(1,[(1,-88)]),(2,[(1,256)]),(3,[(1,-104)]),(4,[(1,-56)]),(5,[(1,-240)]),(6,[(1,16)]),(7,[(1,-52)]),(8,[(1,-32)]),(9,[(1,32)]),(10,[(1,32)]),(11,[(1,208)]),(12,[(1,-96)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x8a282652688,[0x3213210,0x4214210,0x5213210,0x4213210,0x4314210,0x4324210,0x5324210,0x5414210,0x5214210,0x5424210,0x5415210,0x5415410],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,-3),(3,3),(5,-3)],-64,[(0,0),(0,0)],[(2,[(1,63)]),(3,[(1,120)]),(4,[(1,-204)]),(5,[(1,-504)]),(6,[(1,-264)]),(7,[(1,48)]),(8,[(1,-96)]),(9,[(1,-144)]),(10,[(1,192)]),(11,[(1,96)]),(12,[(1,48)])]⟩,
    ⟨[(2,-12),(3,9),(7,-3)],16,[(0,0),(0,0)],[(3,[(1,-51)]),(4,[(1,-96)]),(5,[(1,204)]),(6,[(1,408)]),(7,[(1,216)]),(10,[(1,144)]),(11,[(1,-192)]),(13,[(1,-96)]),(14,[(1,24)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-5),(9,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5464
#print axioms Erdos132.ElevenSpectrum.Root5464.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5464.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5465
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9a682652688,[0x3213210,0x4213210,0x4314210,0x5214210,0x5314210,0x4324210,0x5324210,0x5424210,0x5415410],[
    ⟨[(2,-5),(3,4)],8,[(0,0),(3,0)],[(0,[(1,1)]),(1,[(1,-2)]),(2,[(1,14)]),(3,[(1,14)]),(4,[(1,-12)]),(5,[(1,2)]),(6,[(1,-4)]),(7,[(1,4)]),(8,[(1,-10)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9a682652688,[0x3213210,0x4213210,0x4214210,0x4314210,0x5214210,0x5314210,0x5414210,0x4324210,0x5324210,0x5424210,0x5415410],[
    ⟨[(2,5),(3,-4)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-4)],-9,[(0,0),(0,0)],[(1,[(4,5),(6,4),(10,-4)]),(2,[(1,2)]),(3,[(1,-4)]),(4,[(1,12)]),(5,[(1,-28)]),(6,[(1,-36)]),(7,[(1,48)]),(8,[(1,-8)]),(9,[(1,4)]),(10,[(1,-8)]),(11,[(1,8)]),(12,[(1,8)])]⟩,
    ⟨[(2,2),(7,-4)],9,[(0,0),(0,0)],[(2,[(4,-10),(6,-8),(10,8)]),(3,[(1,5)]),(4,[(1,-10)]),(5,[(1,-24)]),(6,[(1,29)]),(7,[(1,45)]),(8,[(1,-51)]),(9,[(1,-2)]),(10,[(1,10)]),(11,[(1,-20)]),(12,[(1,20)]),(13,[(1,-7)])]⟩]⟩
def seed0 : Poly := [(2,-5),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5465
#print axioms Erdos132.ElevenSpectrum.Root5465.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5465.coordinates0_checked
