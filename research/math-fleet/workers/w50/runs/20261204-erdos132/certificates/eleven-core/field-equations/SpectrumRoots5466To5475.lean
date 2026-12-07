import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5466
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9365b64b688,[0x4213210,0x5213210,0x5413210,0x4214210],[
    ⟨[(4,1),(6,-5),(9,5)],-16,[(0,0),(1,0)],[(0,[(2,19),(3,-58),(5,4)]),(1,[(2,-3),(3,-36),(5,4),(7,22)]),(2,[(2,3),(5,-4)]),(3,[(3,8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9365b64b688,[0x5213210,0x4213210,0x5413210,0x4214210,0x5214210,0x4314210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,15),(3,-20),(5,-5)],-2,[(0,0),(0,0)],[(1,[(2,-30)]),(2,[(1,35)]),(3,[(1,70)]),(4,[(1,-45)]),(5,[(1,-25)]),(6,[(1,20)]),(7,[(1,25)])]⟩,
    ⟨[(2,5),(3,-5),(7,-5)],-2,[(0,0),(0,0)],[(2,[(2,-10)]),(3,[(1,5)]),(4,[(1,20)]),(5,[(1,-15)]),(6,[(1,-5)]),(7,[(1,10)]),(8,[(1,5)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-5),(9,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5466
#print axioms Erdos132.ElevenSpectrum.Root5466.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5466.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5467
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x592db653688,[0x3213210,0x4213210,0x5213210,0x5214210,0x4314210,0x5314210,0x5414210,0x5415410],[
    ⟨[(2,1),(3,5)],-2,[(0,0),(1,0)],[(0,[(1,-4)]),(1,[(1,8)]),(2,[(1,8)]),(3,[(1,-4)]),(4,[(1,-4)]),(5,[(1,12)]),(6,[(1,-8)]),(7,[(1,-3)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x592db653688,[0x4213210,0x5213210,0x4214210,0x5214210,0x4314210,0x5314210,0x5413210,0x3213210,0x5414210,0x5415410],[
    ⟨[(2,-1),(3,-5)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-5)],4,[(0,0),(0,0)],[(1,[(4,16),(10,-20)]),(2,[(1,70)]),(3,[(1,70)]),(4,[(1,25)]),(5,[(1,-60)]),(6,[(1,-10)]),(7,[(1,80)]),(8,[(1,25)]),(9,[(1,-35)]),(10,[(1,-70)]),(11,[(1,-20)])]⟩,
    ⟨[(2,1),(7,-5)],4,[(0,0),(0,0)],[(2,[(4,4)]),(3,[(1,50)]),(4,[(1,130)]),(5,[(1,15)]),(6,[(1,-60)]),(7,[(1,-30)]),(8,[(1,120)]),(9,[(1,-65)]),(10,[(1,-45)]),(11,[(1,-30)]),(12,[(1,-10)])]⟩]⟩
def seed0 : Poly := [(2,1),(3,5)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5467
#print axioms Erdos132.ElevenSpectrum.Root5467.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5467.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5468
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x992db653688,[0x4213210,0x5213210,0x5413210,0x5423210,0x4214210,0x5214210,0x4314210,0x3213210,0x4323210,0x4324210,0x5324210],[
    ⟨[(2,-1),(3,10)],2,[(0,0),(2,0)],[(0,[(1,-8)]),(1,[(1,-5)]),(2,[(1,1)]),(3,[(1,-5)]),(4,[(1,5)]),(5,[(1,-2)]),(6,[(1,-3)]),(7,[(1,5)]),(8,[(1,-5)]),(9,[(1,-1)]),(10,[(1,4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x992db653688,[0x4213210,0x5213210,0x5413210,0x5423210,0x4214210,0x5214210,0x5314210,0x5414210,0x3213210,0x4323210,0x4324210,0x5324210,0x4314210],[
    ⟨[(2,1),(3,-10)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,6),(5,-10)],9,[(0,0),(0,0)],[(1,[(4,-54),(6,60)]),(2,[(1,-10)]),(3,[(1,375)]),(4,[(1,-505)]),(5,[(1,525)]),(6,[(1,525)]),(7,[(1,-540)]),(8,[(1,250)]),(9,[(1,200)]),(10,[(1,-525)]),(11,[(1,525)]),(12,[(1,105)]),(13,[(1,-420)]),(14,[(1,-135)])]⟩,
    ⟨[(2,4),(7,-10)],-9,[(0,0),(0,0)],[(2,[(4,36),(6,-30)]),(3,[(1,95)]),(5,[(1,215)]),(6,[(1,-75)]),(7,[(1,-195)]),(8,[(1,195)]),(9,[(1,-65)]),(10,[(1,-130)]),(11,[(1,75)]),(12,[(1,-75)]),(13,[(1,-15)]),(14,[(1,60)]),(15,[(1,120)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,10)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5468
#print axioms Erdos132.ElevenSpectrum.Root5468.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5468.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5471
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x2201490002440000,[0x4213210,0x5313210,0x6313210,0x4314310],[
    ⟨[(2,-4),(3,1)],-1,[(0,0),(2,0)],[(0,[(1,-3)]),(1,[(1,3)]),(2,[(1,-5)]),(3,[(1,1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x2201490002440000,[0x3213210,0x4213210,0x4313210,0x6213210,0x5313210,0x6313210,0x4314310],[
    ⟨[(2,4),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-1)]),(3,[(1,-8)]),(4,[(1,2)]),(5,[(1,2)]),(6,[(1,8)]),(7,[(1,-14)]),(8,[(1,3)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5471
#print axioms Erdos132.ElevenSpectrum.Root5471.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5471.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5472
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x3288218480041000,[0x4214210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x3288218480041000,[0x3213210,0x4313210,0x6313210,0x4214210,0x5313210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,2)]),(3,[(1,6)]),(4,[(1,-4)]),(5,[(1,-3)])]⟩,
    ⟨[(2,7),(7,-1)],-6,[(0,0),(0,0)],[(2,[(4,12)]),(3,[(1,1)]),(4,[(1,4)]),(5,[(1,-2)]),(6,[(1,-3)]),(7,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5472
#print axioms Erdos132.ElevenSpectrum.Root5472.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5472.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5473
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x164b209040289000,[0x4314310],[
    ⟨[(4,1),(6,-4),(9,1)],2,[(0,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x164b209040289000,[0x3213210,0x6213210,0x4313210,0x6313210,0x6413210,0x4314310,0x5413210,0x6513210,0x5314310],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(5,-1)],2,[(0,0),(0,0)],[(2,[(1,1)]),(3,[(1,-2)]),(4,[(1,2)]),(5,[(1,2)]),(6,[(1,4)]),(7,[(1,1)])]⟩,
    ⟨[(3,2),(7,-1)],4,[(0,0),(0,0)],[(3,[(1,-2)]),(4,[(1,4)]),(5,[(1,-3)]),(6,[(1,-1)]),(7,[(1,-2)]),(8,[(1,2)]),(9,[(1,-1)]),(10,[(1,-1)]),(11,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5473
#print axioms Erdos132.ElevenSpectrum.Root5473.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5473.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5474
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1682448080200200,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1682448080200200,[0x4213210,0x3213210,0x6213210,0x6214210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-2)]),(3,[(1,-1)])]⟩,
    ⟨[(2,7),(7,-1)],6,[(0,0),(0,0)],[(2,[(4,-12)]),(3,[(1,1)]),(4,[(1,2)]),(5,[(1,1)]),(6,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5474
#print axioms Erdos132.ElevenSpectrum.Root5474.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5474.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5475
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x124948b25a41a200,[0x4313210,0x3213210,0x4213210,0x5313210,0x6313210,0x6413210,0x5213210,0x5413210,0x6513210,0x4323210,0x5323210,0x5433210],[
    ⟨[(2,-1),(3,7)],30,[(0,0),(2,0)],[(0,[(1,-126)]),(1,[(1,-105)]),(2,[(1,94)]),(3,[(1,-126)]),(4,[(1,-114)]),(5,[(1,64)]),(6,[(1,116)]),(7,[(1,-40)]),(8,[(1,104)]),(9,[(1,12)]),(10,[(1,12)]),(11,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x124948b25a41a200,[0x6213210,0x4313210,0x5213210,0x4213210,0x6313210,0x6413210,0x6513210,0x5323210,0x4323210,0x5313210,0x5433210],[
    ⟨[(2,1),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-7)],-60,[(0,0),(0,0)],[(1,[(4,-30)]),(2,[(1,70)]),(3,[(1,-63)]),(4,[(1,63)]),(5,[(1,77)]),(6,[(1,-42)]),(7,[(1,42)]),(8,[(1,42)]),(9,[(1,21)]),(10,[(1,21)]),(11,[(1,-63)]),(12,[(1,-21)])]⟩,
    ⟨[(2,4),(7,-7)],60,[(0,0),(0,0)],[(2,[(4,-30)]),(3,[(1,-70)]),(4,[(1,-63)]),(5,[(1,-77)]),(6,[(1,-63)]),(7,[(1,-42)]),(8,[(1,42)]),(9,[(1,42)]),(10,[(1,21)]),(11,[(1,21)]),(12,[(1,-63)]),(13,[(1,-21)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5475
#print axioms Erdos132.ElevenSpectrum.Root5475.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5475.coordinates0_checked
