import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5476
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x124945a48305a200,[0x4213210,0x3213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6513210,0x4323210,0x5323210,0x6323210,0x5423210,0x6423210],[
    ⟨[(2,-1),(3,7)],-30,[(0,0),(2,0)],[(0,[(1,-59)]),(1,[(1,80)]),(2,[(1,-48)]),(3,[(1,-49)]),(4,[(1,74)]),(5,[(1,77)]),(6,[(1,49)]),(7,[(1,-29)]),(8,[(1,-11)]),(9,[(1,-48)]),(10,[(1,-48)]),(11,[(1,-48)]),(12,[(1,9)]),(13,[(1,9)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x124945a48305a200,[0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x5323210,0x6323210,0x6513210,0x5423210,0x6213210,0x6313210,0x6423210,0x4323210,0x3213210],[
    ⟨[(2,1),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-7)],-60,[(0,0),(0,0)],[(1,[(4,-30)]),(2,[(1,21)]),(3,[(1,42)]),(4,[(1,-56)]),(5,[(1,-63)]),(6,[(1,21)]),(7,[(1,42)]),(8,[(1,42)]),(9,[(1,-21)]),(10,[(1,-21)]),(11,[(1,21)]),(12,[(1,-91)]),(13,[(1,-21)]),(14,[(1,42)])]⟩,
    ⟨[(2,4),(7,-7)],-60,[(0,0),(0,0)],[(2,[(4,30)]),(3,[(1,21)]),(4,[(1,42)]),(5,[(1,-56)]),(6,[(1,77)]),(7,[(1,21)]),(8,[(1,42)]),(9,[(1,42)]),(10,[(1,-21)]),(11,[(1,-21)]),(12,[(1,21)]),(13,[(1,-91)]),(14,[(1,-21)]),(15,[(1,42)]),(16,[(1,-70)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5476
#print axioms Erdos132.ElevenSpectrum.Root5476.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5476.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5477
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x14d80c0602081040,[0x5213210,0x4313210,0x4214210],[
    ⟨[(4,1),(6,-4),(9,1)],-2,[(0,0)],[(0,[(1,2)]),(1,[(1,2)]),(2,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x14d80c0602081040,[0x3213210,0x5213210,0x6213210,0x4313210,0x5313210,0x5413210,0x6513210,0x4214210,0x6413210,0x6314210,0x4213210,0x6313210,0x5423210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,4),(3,-1),(5,-1)],-2,[(0,0),(0,0)],[(2,[(1,-2)]),(3,[(1,3)]),(4,[(1,2)]),(5,[(1,-5)]),(6,[(1,2)]),(7,[(1,-5)]),(8,[(1,2)]),(9,[(1,-1)]),(10,[(1,-2)]),(11,[(1,-2)])]⟩,
    ⟨[(2,2),(7,-1)],-2,[(0,0),(0,0)],[(4,[(1,-1)]),(5,[(1,1)]),(6,[(1,-2)]),(8,[(1,-1)]),(9,[(1,-1)]),(10,[(1,-1)]),(12,[(1,-1)]),(13,[(1,1)]),(14,[(1,1)]),(15,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5477
#print axioms Erdos132.ElevenSpectrum.Root5477.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5477.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5478
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x260349a6d3412240,[0x3213210,0x4213210,0x5213210,0x6213210,0x5313210,0x4313210,0x6313210,0x5413210,0x4323210,0x5433210,0x6433210,0x4314310,0x5314310],[
    ⟨[(2,-7),(3,4)],-27,[(0,0),(3,0)],[(0,[(1,-23)]),(1,[(1,-97)]),(2,[(1,-98)]),(3,[(1,77)]),(4,[(1,-153)]),(5,[(1,-135)]),(6,[(1,15)]),(7,[(1,-66)]),(8,[(1,-18)]),(9,[(1,18)]),(10,[(1,-18)]),(11,[(1,18)]),(12,[(1,-36)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x260349a6d3412240,[0x3213210,0x4213210,0x5313210,0x5213210,0x6213210,0x4313210,0x6313210,0x5413210,0x4323210,0x5433210,0x6433210,0x5314310,0x4314310],[
    ⟨[(2,7),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,1),(5,-4)],81,[(0,0),(0,0)],[(1,[(4,-27),(6,108)]),(2,[(1,-368)]),(3,[(1,-40)]),(4,[(1,-612)]),(5,[(1,52)]),(6,[(1,152)]),(7,[(1,-540)]),(8,[(1,-84)]),(9,[(1,-408)]),(10,[(1,-72)]),(11,[(1,72)]),(12,[(1,-72)]),(13,[(1,-144)]),(14,[(1,72)])]⟩,
    ⟨[(2,3),(7,-4)],81,[(0,0),(0,0)],[(2,[(4,27),(6,-108)]),(3,[(1,260)]),(4,[(1,148)]),(5,[(1,612)]),(6,[(1,56)]),(7,[(1,-260)]),(8,[(1,540)]),(9,[(1,84)]),(10,[(1,408)]),(11,[(1,72)]),(12,[(1,-72)]),(13,[(1,72)]),(14,[(1,144)]),(15,[(1,-72)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5478
#print axioms Erdos132.ElevenSpectrum.Root5478.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5478.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5479
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x10906584ca052240,[0x3213210,0x4213210,0x5213210,0x6213210,0x6313210,0x5413210,0x6513210,0x6514310],[
    ⟨[(4,2),(6,-4),(9,1)],-8,[(1,0),(3,0)],[(0,[(2,1),(3,2),(5,1),(7,-1)]),(1,[(2,-2),(3,-1)]),(2,[(3,-1)]),(3,[(2,-2),(3,4)]),(4,[(2,6),(3,-4)]),(5,[(3,1)]),(6,[(2,-2)]),(7,[(2,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x10906584ca052240,[0x3213210,0x5213210,0x6213210,0x6313210,0x4213210,0x5413210,0x6413210,0x6323210,0x6513210,0x6514310],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,-1),(3,2),(5,-1)],-8,[(0,0),(1,0)],[(1,[(3,8)]),(2,[(1,1)]),(3,[(1,1)]),(4,[(1,1)]),(5,[(1,-1)]),(6,[(1,1)])]⟩,
    ⟨[(3,2),(7,-1)],-4,[(0,0),(3,0)],[(3,[(1,-1)]),(5,[(1,-1)]),(6,[(1,-1)]),(7,[(1,1)]),(8,[(1,-1)]),(9,[(1,1)]),(10,[(1,-1)]),(11,[(1,-1)]),(12,[(1,-1)])]⟩]⟩
def seed0 : Poly := [(4,2),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5479
#print axioms Erdos132.ElevenSpectrum.Root5479.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5479.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5480
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x249228b48a65a240,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x4323210,0x5323210,0x6216210,0x5215210],[
    ⟨[(2,-3),(3,7)],-40,[(0,0),(1,0)],[(0,[(1,80)]),(1,[(1,-73)]),(2,[(1,-33)]),(3,[(1,-14)]),(4,[(1,68)]),(5,[(1,23)]),(6,[(1,19)]),(7,[(1,-28)]),(8,[(1,-49)]),(9,[(1,45)]),(10,[(1,-85)]),(11,[(1,-85)]),(12,[(1,20)]),(13,[(1,-40)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x249228b48a65a240,[0x4213210,0x3213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x4323210,0x5323210,0x6216210,0x5215210,0x6316210],[
    ⟨[(2,3),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-7)],480,[(0,0),(0,0)],[(1,[(4,-160),(10,1120)]),(2,[(1,21)]),(3,[(1,3360)]),(4,[(1,1701)]),(5,[(1,-2842)]),(6,[(1,1484)]),(7,[(1,3269)]),(8,[(1,-623)]),(9,[(1,2156)]),(10,[(1,-2107)]),(11,[(1,8015)]),(12,[(1,-1855)]),(13,[(1,-1855)]),(14,[(1,-1120)]),(15,[(1,-1680)])]⟩,
    ⟨[(2,4),(7,-7)],96,[(0,0),(0,0)],[(2,[(4,-128),(10,224)]),(3,[(1,-77)]),(4,[(1,560)]),(5,[(1,259)]),(6,[(1,-1078)]),(7,[(1,308)]),(8,[(1,707)]),(9,[(1,-105)]),(10,[(1,-28)]),(11,[(1,-189)]),(12,[(1,1673)]),(13,[(1,-105)]),(14,[(1,-329)]),(15,[(1,-112)]),(17,[(1,-224)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5480
#print axioms Erdos132.ElevenSpectrum.Root5480.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5480.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5481
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x30c34c16c329a240,[0x3213210,0x4213210,0x5213210,0x6213210,0x5313210,0x5413210,0x6513210,0x5323210],[
    ⟨[(2,-5),(3,2)],24,[(0,0),(2,0)],[(0,[(1,-65)]),(1,[(1,44)]),(2,[(1,52)]),(3,[(1,27)]),(4,[(1,-83)]),(5,[(1,8)]),(6,[(1,-51)]),(7,[(1,-18)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x30c34c16c329a240,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x5323210,0x6316310,0x6213210],[
    ⟨[(2,5),(3,-2)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-2)],-16,[(0,0),(0,0)],[(1,[(4,16)]),(2,[(1,25)]),(3,[(1,-17)]),(4,[(1,-20)]),(5,[(1,-4)]),(6,[(1,32)]),(7,[(1,4)]),(8,[(1,-3)]),(9,[(1,-4)]),(10,[(1,20)]),(11,[(1,9)]),(12,[(1,-4)]),(13,[(1,-8)])]⟩,
    ⟨[(2,1),(7,-2)],48,[(0,0),(0,0)],[(3,[(1,-23)]),(4,[(1,23)]),(5,[(1,28)]),(6,[(1,12)]),(7,[(1,-56)]),(8,[(1,-12)]),(9,[(1,5)]),(10,[(1,12)]),(11,[(1,-36)]),(12,[(1,-15)]),(13,[(1,-12)])]⟩]⟩
def seed0 : Poly := [(2,-5),(3,2)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5481
#print axioms Erdos132.ElevenSpectrum.Root5481.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5481.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5482
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x22c8040218080440,[0x3213210,0x4313210,0x5213210,0x6413210,0x6213210,0x5313210,0x5413210,0x6323210,0x6523210,0x6515210,0x6513210,0x5323210,0x5215210,0x5315310],[
    ⟨[(4,1),(6,-4),(9,1)],6,[(0,0)],[(0,[(1,5)]),(1,[(1,-4)]),(2,[(1,-12)]),(3,[(1,4)]),(4,[(1,-12)]),(5,[(1,6)]),(6,[(1,-6)]),(7,[(1,-6)]),(8,[(1,-6)]),(9,[(1,6)]),(10,[(1,-6)]),(11,[(1,-6)]),(12,[(1,6)]),(13,[(1,-3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x22c8040218080440,[0x3213210,0x4313210,0x5213210,0x5313210,0x5413210,0x6213210,0x6413210,0x6523210,0x6515210,0x6513210,0x5323210,0x5215210,0x5315310,0x6323210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(5,-1)],6,[(0,0),(0,0)],[(2,[(1,-5)]),(3,[(1,4)]),(4,[(1,12)]),(5,[(1,-6)]),(6,[(1,6)]),(7,[(1,12)]),(8,[(1,8)]),(9,[(1,6)]),(10,[(1,-6)]),(11,[(1,6)]),(12,[(1,6)]),(13,[(1,-6)]),(14,[(1,3)])]⟩,
    ⟨[(2,4),(3,-1),(7,-1)],-6,[(0,0),(0,0)],[(3,[(1,4)]),(4,[(1,-2)]),(5,[(1,-12)]),(6,[(1,6)]),(7,[(1,-6)]),(8,[(1,-12)]),(9,[(1,-16)]),(10,[(1,18)]),(11,[(1,6)]),(12,[(1,-6)]),(14,[(1,6)]),(15,[(1,-3)]),(16,[(1,-6)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5482
#print axioms Erdos132.ElevenSpectrum.Root5482.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5482.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5483
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x101021148a04a440,[0x3213210,0x4213210,0x5213210,0x6213210,0x5413210,0x6513210],[
    ⟨[(8,-1),(12,6),(18,-5),(27,1)],-14,[],[(0,[(1,-6)]),(1,[(1,-6)]),(2,[(1,12)]),(3,[(1,4)]),(4,[(1,4)]),(5,[(1,3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x101021148a04a440,[0x3213210,0x4213210,0x5213210,0x6213210],[
    ⟨[],1,[],[]⟩,
    ⟨[(4,1),(6,-2),(9,1),(10,-1)],14,[(0,0)],[(2,[(1,-4)]),(3,[(1,-4)]),(4,[(1,3)]),(5,[(1,3)])]⟩]⟩
def seed0 : Poly := [(8,-1),(12,6),(18,-5),(27,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5483
#print axioms Erdos132.ElevenSpectrum.Root5483.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5483.coordinates0_checked
