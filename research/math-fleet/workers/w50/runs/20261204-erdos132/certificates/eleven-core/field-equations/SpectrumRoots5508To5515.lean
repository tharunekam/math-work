import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5508
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4924514d32514d00ca040,[0x3213210,0x4213210,0x6213210,0x7213210,0x5313210,0x5213210,0x6313210,0x7313210,0x5413210,0x6413210],[
    ⟨[(2,-3),(3,7)],6,[(0,0),(1,0)],[(0,[(1,-6)]),(1,[(1,15)]),(2,[(1,7)]),(3,[(1,25)]),(4,[(1,-2)]),(5,[(1,10)]),(6,[(1,8)]),(7,[(1,3)]),(8,[(1,-10)]),(9,[(1,-5)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4924514d32514d00ca040,[0x3213210,0x4213210,0x5213210,0x6213210,0x7213210],[
    ⟨[(2,3),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],-6,[(0,0),(0,0)],[(1,[(4,-12)]),(2,[(1,7)]),(3,[(1,14)]),(4,[(1,14)]),(5,[(1,14)]),(6,[(1,14)])]⟩,
    ⟨[(2,4),(7,-7)],-3,[(0,0),(0,0)],[(2,[(4,-3)]),(5,[(1,7)]),(6,[(1,7)]),(7,[(1,7)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5508
#print axioms Erdos132.ElevenSpectrum.Root5508.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5508.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5509
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1060069065a6194d2240,[0x3213210,0x5213210,0x6213210,0x5313210,0x6313210,0x7213210,0x7313210,0x4213210,0x5413210,0x7413210,0x6513210,0x7613210],[
    ⟨[(2,-7),(3,1)],-9,[(2,0),(3,0)],[(0,[(1,37)]),(1,[(1,-12)]),(2,[(1,-21)]),(3,[(1,44)]),(4,[(1,12)]),(5,[(1,19)]),(6,[(1,-19)]),(7,[(1,-43)]),(8,[(1,-32)]),(9,[(1,-11)]),(10,[(1,31)]),(11,[(1,31)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1060069065a6194d2240,[0x3213210,0x5213210,0x4213210,0x6213210,0x7213210,0x5313210,0x6313210,0x7313210,0x5413210,0x7413210,0x6513210,0x7613210,0x4313210],[
    ⟨[(2,7),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-1)],648,[(0,0),(0,0)],[(1,[(4,-324),(10,108)]),(2,[(1,-61)]),(3,[(1,-24)]),(4,[(1,148)]),(5,[(1,84)]),(6,[(1,-52)]),(7,[(1,-146)]),(8,[(1,-84)]),(9,[(1,88)]),(10,[(1,170)]),(11,[(1,86)]),(12,[(1,-28)]),(13,[(1,-172)]),(14,[(1,54)])]⟩,
    ⟨[(2,4),(7,-1)],-648,[(0,0),(0,0)],[(2,[(4,324),(10,108)]),(3,[(1,581)]),(4,[(1,-384)]),(5,[(1,-620)]),(6,[(1,-60)]),(7,[(1,-4)]),(8,[(1,562)]),(9,[(1,60)]),(10,[(1,40)]),(11,[(1,-394)]),(12,[(1,-334)]),(13,[(1,380)]),(14,[(1,236)]),(15,[(1,-54)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5509
#print axioms Erdos132.ElevenSpectrum.Root5509.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5509.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5510
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x5a203610600610280440,[0x5415410],[
    ⟨[(4,1),(10,-4),(25,1)],-2,[(0,0)],[(0,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x5a203610600610280440,[0x3213210,0x5213210,0x6413210,0x4213210,0x7413210,0x4214210,0x5214210,0x7214210,0x6414210,0x6214210,0x5414210,0x5415410],[
    ⟨[(2,2),(3,-1)],-32,[(0,0),(0,0)],[(1,[(1,1)]),(2,[(1,10)]),(3,[(1,-20)]),(4,[(1,-6)]),(5,[(1,52)]),(6,[(1,48)]),(7,[(1,-40)]),(8,[(1,-104)]),(9,[(1,16)]),(10,[(1,8)]),(11,[(1,16)]),(12,[(1,-16)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(5,-1),(7,-1)],-48,[(0,0),(0,0)],[(3,[(1,3)]),(4,[(1,28)]),(5,[(1,-56)]),(6,[(1,8)]),(7,[(1,160)]),(8,[(1,104)]),(9,[(1,-112)]),(10,[(1,-320)]),(11,[(1,32)]),(12,[(1,48)]),(13,[(1,48)]),(14,[(1,-24)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-4),(25,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5510
#print axioms Erdos132.ElevenSpectrum.Root5510.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5510.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5511
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x40900b299459201291248,[0x4213210,0x5413210,0x6413210,0x4214210,0x5214210],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,-2)]),(1,[(1,-1)]),(2,[(1,-2)]),(3,[(1,2)]),(4,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x40900b299459201291248,[0x4213210,0x5213210,0x6213210,0x5413210,0x6413210,0x4323210,0x6423210,0x7423210,0x5214210,0x5314210],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,2),(5,-1)],2,[(0,0),(0,0)],[(2,[(1,5)]),(3,[(1,-1)]),(4,[(1,-2)]),(5,[(1,4)]),(6,[(1,8)])]⟩,
    ⟨[(2,-1),(3,4),(7,-1)],-2,[(0,0),(0,0)],[(4,[(1,-2)]),(5,[(1,-4)]),(7,[(1,2)]),(8,[(1,1)]),(9,[(1,-1)]),(10,[(1,1)]),(11,[(1,1)]),(12,[(1,1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5511
#print axioms Erdos132.ElevenSpectrum.Root5511.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5511.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5512
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x4d268a451281291291248,[0x3213210,0x4214210,0x5423210,0x4213210,0x5214210],[
    ⟨[(4,1),(10,-8),(25,4)],8,[(0,0)],[(0,[(1,-23)]),(1,[(1,-32)]),(2,[(1,-40)]),(3,[(1,84)]),(4,[(1,112)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x4d268a451281291291248,[0x3213210,0x4213210,0x6214210,0x4214210,0x5423210,0x5214210,0x6314210],[
    ⟨[(2,2),(3,-4)],-2,[(0,0),(0,0)],[(1,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(5,8),(7,-4)],-4,[(0,0),(0,0)],[(3,[(1,-7)]),(4,[(1,36)]),(5,[(1,-8)]),(6,[(1,-16)]),(7,[(1,-16)]),(8,[(1,48)]),(9,[(1,8)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-8),(25,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5512
#print axioms Erdos132.ElevenSpectrum.Root5512.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5512.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5513
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x2894da2d36500000da448,[0x3213210,0x4213210,0x5213210,0x6213210,0x7213210,0x5413210,0x6413210,0x7613210],[
    ⟨[(8,-7),(12,14),(18,-7),(27,1)],2,[(1,0),(1,0)],[(0,[(4,-1),(6,1),(9,-1),(10,-2),(15,1),(21,1)]),(1,[(6,7),(9,-2),(10,-2)]),(2,[(4,2),(6,1)]),(3,[(4,-4),(6,8),(9,-2),(10,-2)]),(4,[(4,-2),(6,2)]),(5,[(4,-1),(6,-1)]),(6,[(4,4)]),(7,[(4,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x2894da2d36500000da448,[0x4213210,0x3213210,0x5213210,0x6213210,0x7213210,0x5413210,0x6413210,0x7613210],[
    ⟨[],1,[],[]⟩,
    ⟨[(6,4),(9,-1),(10,-1)],2,[(1,0)],[(2,[(1,1)]),(3,[(1,1)]),(4,[(1,-1)]),(5,[(1,1)]),(6,[(1,-1)])]⟩,
    ⟨[(4,7),(6,-5),(9,1),(14,-1)],-14,[(0,0),(0,0)],[(2,[(2,14),(3,18),(7,-2)]),(3,[(2,-28),(3,9)]),(4,[(2,-26),(3,11)]),(5,[(2,18),(3,-9)]),(6,[(2,-10),(3,5)]),(7,[(2,28),(3,-11)]),(8,[(2,2),(3,3)]),(9,[(2,-10)]),(10,[(2,-2)])]⟩]⟩
def seed0 : Poly := [(8,-7),(12,14),(18,-7),(27,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5513
#print axioms Erdos132.ElevenSpectrum.Root5513.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5513.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5514
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x522d10ca61b64a4da448,[0x3213210,0x4213210,0x5213210,0x6213210,0x7213210,0x5413210,0x6413210],[
    ⟨[(4,1),(6,-8),(9,8)],-16,[(0,0),(0,0)],[(0,[(2,23),(3,-9),(5,-31),(7,16)]),(1,[(2,4),(3,-14),(5,-2),(7,16)]),(2,[(2,-54),(3,20),(5,44)]),(3,[(2,22),(3,-16),(5,-16),(7,16)]),(4,[(3,-32)]),(5,[(2,11),(3,-3),(5,-21)]),(6,[(2,-2),(3,16),(5,-16)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x522d10ca61b64a4da448,[0x3213210,0x4213210,0x6213210,0x7213210,0x5413210,0x6413210,0x7413210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,8),(3,-8),(5,-8)],-1,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,2)]),(4,[(1,1)]),(5,[(1,1)]),(6,[(1,-1)]),(7,[(1,-1)]),(8,[(1,-1)])]⟩,
    ⟨[(2,4),(7,-8)],1,[(0,0),(0,0)],[(5,[(1,-2)]),(6,[(1,-2)]),(8,[(1,2)]),(9,[(1,2)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-8),(9,8)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5514
#print axioms Erdos132.ElevenSpectrum.Root5514.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5514.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5515
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x49345160a69a281058088,[0x3213210,0x4213210,0x5213210,0x4313210,0x5413210,0x6413210,0x7413210,0x4214210,0x5214210,0x7314310],[
    ⟨[(2,-3),(3,7)],6,[(0,0),(1,0)],[(0,[(1,5)]),(1,[(1,-10)]),(2,[(1,-5)]),(3,[(1,16)]),(4,[(1,-14)]),(5,[(1,10)]),(6,[(1,8)]),(7,[(1,16)]),(8,[(1,-19)]),(9,[(1,-10)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x49345160a69a281058088,[0x4313210,0x5413210,0x4214210,0x5214210,0x7414310,0x4314210],[
    ⟨[(2,3),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],6,[(0,0),(0,0)],[(1,[(4,12)]),(2,[(1,-7)]),(3,[(1,7)]),(4,[(1,-21)]),(5,[(1,7)]),(6,[(1,14)])]⟩,
    ⟨[(2,4),(7,-7)],-6,[(0,0),(0,0)],[(2,[(4,-6)]),(3,[(1,7)]),(4,[(1,-7)]),(5,[(1,14)]),(6,[(1,-7)]),(7,[(1,-14)]),(8,[(1,-14)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5515
#print axioms Erdos132.ElevenSpectrum.Root5515.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5515.coordinates0_checked
