import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5484
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x26434c325868a440,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x5413210,0x4314310],[
    ⟨[(8,-1),(20,9),(50,-6),(125,1)],18,[(3,0)],[(0,[(2,40),(3,4),(5,-38),(7,1)]),(1,[(2,-42),(3,6),(5,36),(7,-6)]),(2,[(2,-51),(3,-3),(7,11)]),(3,[(2,-2),(3,4),(5,-2)]),(4,[(2,-15),(5,3),(7,-1)]),(5,[(2,-32),(3,2),(5,6),(7,-2)]),(6,[(2,17),(3,1),(7,-1)]),(7,[(2,11),(3,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x26434c325868a440,[0x3213210,0x5213210,0x6213210,0x4313210,0x5413210,0x4213210,0x5313210,0x6413210,0x6513210,0x4323210,0x5323210,0x5423210,0x4314310,0x6313210,0x5314310],[
    ⟨[(4,1),(6,-1),(10,-5),(25,2)],54,[(0,0)],[(0,[(1,-54)]),(1,[(1,-39)]),(2,[(1,20)]),(3,[(1,-51)]),(4,[(1,-12)]),(5,[(1,-10)]),(6,[(1,102)]),(7,[(1,-26)]),(8,[(1,33)]),(9,[(1,12)]),(10,[(1,-33)]),(11,[(1,12)]),(12,[(1,-84)]),(13,[(1,12)]),(14,[(1,-10)]),(15,[(1,10)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(4,1),(10,-2),(14,-1),(25,1)],9,[(0,0)],[(3,[(1,-7)]),(4,[(1,4)]),(5,[(1,4)]),(8,[(1,4)]),(9,[(1,4)]),(10,[(1,-4)]),(12,[(1,4)]),(13,[(1,7)]),(14,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(8,-1),(20,9),(50,-6),(125,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5484
#print axioms Erdos132.ElevenSpectrum.Root5484.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5484.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5485
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x124b04b25961a440,[0x3213210,0x4313210,0x5313210,0x6313210,0x5213210,0x5413210,0x5433210,0x4213210,0x6433210,0x4314310,0x5315310],[
    ⟨[(2,-1),(3,4)],72,[(0,0),(3,0)],[(0,[(1,65)]),(1,[(1,44)]),(2,[(1,-20)]),(3,[(1,44)]),(4,[(1,18)]),(5,[(1,48)]),(6,[(1,-60)]),(7,[(1,6)]),(8,[(1,-12)]),(9,[(1,-48)]),(10,[(1,48)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x124b04b25961a440,[0x3213210,0x4213210,0x5213210,0x6214210],[
    ⟨[(2,1),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,7),(5,-4)],3,[(0,0),(0,0)],[(1,[(4,3)]),(2,[(1,3)]),(3,[(1,-2)]),(4,[(1,-6)]),(5,[(1,-4)])]⟩,
    ⟨[(2,3),(7,-4)],3,[(0,0),(0,0)],[(2,[(4,3)]),(3,[(1,-3)]),(4,[(1,-2)]),(5,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5485
#print axioms Erdos132.ElevenSpectrum.Root5485.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5485.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5486
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x10d84936c940b440,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6513210,0x5433210,0x6433210,0x6533210,0x4314310],[
    ⟨[(8,-1),(12,9),(18,-18),(27,9)],18,[(0,0)],[(0,[(2,9),(3,-29),(5,3)]),(1,[(2,-6),(3,-48)]),(2,[(3,-1),(5,6)]),(3,[(2,6),(3,-18)]),(4,[(3,36)]),(5,[(3,99)]),(6,[(3,-138)]),(7,[(3,-21)]),(8,[(3,27)]),(9,[(3,45)]),(10,[(3,-90)]),(11,[(3,-27)]),(12,[(3,27)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x10d84936c940b440,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6513210,0x5433210,0x6433210,0x6533210,0x4314310],[
    ⟨[],1,[],[]⟩,
    ⟨[(4,54),(6,-135),(9,81),(10,-27)],2,[(0,0)],[(2,[(1,-26)]),(3,[(1,-48)]),(4,[(1,5)]),(5,[(1,-18)]),(6,[(1,36)]),(7,[(1,99)]),(8,[(1,-138)]),(9,[(1,-21)]),(10,[(1,27)]),(11,[(1,45)]),(12,[(1,-90)]),(13,[(1,-27)]),(14,[(1,27)])]⟩,
    ⟨[(6,108),(9,-81),(14,-27)],-2,[(0,0)],[(3,[(1,-17)]),(4,[(1,-48)]),(5,[(1,23)]),(6,[(1,-18)]),(7,[(1,36)]),(8,[(1,99)]),(9,[(1,-138)]),(10,[(1,-21)]),(11,[(1,27)]),(12,[(1,45)]),(13,[(1,-90)]),(14,[(1,-27)]),(15,[(1,27)])]⟩]⟩
def seed0 : Poly := [(8,-1),(12,9),(18,-18),(27,9)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5486
#print axioms Erdos132.ElevenSpectrum.Root5486.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5486.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5487
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x1459253050093408,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x5413210,0x6413210,0x4323210,0x5323210,0x6313210,0x6323210,0x6513210,0x6423210],[
    ⟨[(2,-1),(3,7)],6,[(0,0),(2,0)],[(0,[(1,144)]),(1,[(1,-33)]),(2,[(1,-127)]),(3,[(1,-92)]),(4,[(1,39)]),(5,[(1,198)]),(6,[(1,-86)]),(7,[(1,-4)]),(8,[(1,-39)]),(9,[(1,-78)]),(10,[(1,-33)]),(11,[(1,33)]),(12,[(1,39)]),(13,[(1,-39)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x1459253050093408,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6513210,0x4323210,0x5323210,0x6323210,0x6423210],[
    ⟨[(2,1),(3,-7)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-7)],-12,[(0,0),(0,0)],[(1,[(4,-6)]),(2,[(1,84)]),(3,[(1,-21)]),(4,[(1,-63)]),(5,[(1,-42)]),(6,[(1,21)]),(7,[(1,98)]),(8,[(1,-35)]),(9,[(1,-42)]),(10,[(1,21)]),(11,[(1,-21)]),(12,[(1,-42)]),(13,[(1,21)]),(14,[(1,-21)])]⟩,
    ⟨[(2,4),(7,-7)],-12,[(0,0),(0,0)],[(2,[(4,6)]),(3,[(1,70)]),(4,[(1,-21)]),(5,[(1,-63)]),(6,[(1,-42)]),(7,[(1,49)]),(8,[(1,98)]),(9,[(1,-35)]),(10,[(1,-42)]),(11,[(1,21)]),(12,[(1,-21)]),(13,[(1,-42)]),(14,[(1,21)]),(15,[(1,-21)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,7)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5487
#print axioms Erdos132.ElevenSpectrum.Root5487.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5487.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5488
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x12090414c9490048,[0x5415410],[
    ⟨[(4,1),(6,-4),(9,1)],2,[(0,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x12090414c9490048,[0x5213210,0x4213210,0x5413210,0x4323210,0x4214210,0x5415410,0x6213210,0x6413210,0x6323210,0x6423210,0x6523210,0x3213210,0x6414210,0x5414210],[
    ⟨[],1,[],[]⟩,
    ⟨[(3,2),(5,-1)],-18,[(0,0),(0,0)],[(2,[(1,10)]),(3,[(1,-2)]),(4,[(1,3)]),(5,[(1,-2)]),(6,[(1,3)]),(7,[(1,-9)])]⟩,
    ⟨[(2,-1),(3,4),(7,-1)],-24,[(0,0),(0,0)],[(3,[(1,-44)]),(4,[(1,-24)]),(5,[(1,-2)]),(6,[(1,-14)]),(7,[(1,2)]),(8,[(1,-12)]),(9,[(1,13)]),(10,[(1,24)]),(11,[(1,13)]),(12,[(1,-27)]),(13,[(1,-15)]),(14,[(1,13)]),(15,[(1,-8)]),(16,[(1,12)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-4),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5488
#print axioms Erdos132.ElevenSpectrum.Root5488.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5488.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5489
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x36c36c22d02d1048,[0x5213210,0x3213210,0x6213210,0x4213210,0x4313210,0x5313210,0x6313210,0x6513210,0x5413210,0x6214210,0x6314210,0x6314310],[
    ⟨[(2,-7),(3,3)],3,[(0,0),(0,0)],[(0,[(1,-3)]),(1,[(1,2)]),(2,[(1,33)]),(3,[(1,16)]),(4,[(1,5)]),(5,[(1,25)]),(6,[(1,22)]),(7,[(1,-10)]),(8,[(1,-10)]),(9,[(1,-10)]),(10,[(1,13)]),(11,[(1,-4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x36c36c22d02d1048,[0x5213210,0x3213210,0x6213210,0x4213210,0x4313210,0x5313210,0x6313210,0x6513210,0x5413210,0x6214210,0x6314210,0x6314310,0x4323210],[
    ⟨[(2,7),(3,-3)],3,[(0,0),(0,0)],[(1,[(1,3)]),(2,[(1,-2)]),(3,[(1,-33)]),(4,[(1,-16)]),(5,[(1,-5)]),(6,[(1,-25)]),(7,[(1,-22)]),(8,[(1,10)]),(9,[(1,10)]),(10,[(1,10)]),(11,[(1,-13)]),(12,[(1,4)])]⟩,
    ⟨[(2,4),(5,-3)],-3,[(0,0),(0,0)],[(2,[(1,21)]),(3,[(1,2)]),(4,[(1,-3)]),(5,[(1,-20)]),(6,[(1,5)]),(7,[(1,4)]),(8,[(1,7)]),(9,[(1,2)]),(10,[(1,2)]),(11,[(1,2)]),(12,[(1,1)]),(13,[(1,-1)]),(14,[(1,6)])]⟩,
    ⟨[(2,1),(7,-3)],6,[(0,0),(0,0)],[(3,[(1,6)]),(4,[(1,17)]),(5,[(1,6)]),(6,[(1,-8)]),(7,[(1,20)]),(8,[(1,10)]),(9,[(1,34)]),(10,[(1,-4)]),(11,[(1,-4)]),(12,[(1,-4)]),(13,[(1,-2)]),(14,[(1,2)]),(15,[(1,-18)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5489
#print axioms Erdos132.ElevenSpectrum.Root5489.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5489.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5490
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x2492013482658448,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x5323210,0x4214210,0x5214210,0x5215210],[
    ⟨[(2,-7),(3,3)],-10,[(0,0),(0,0)],[(0,[(1,180)]),(1,[(1,-167)]),(2,[(1,-439)]),(3,[(1,-104)]),(4,[(1,176)]),(5,[(1,42)]),(6,[(1,142)]),(7,[(1,59)]),(8,[(1,-34)]),(9,[(1,-76)]),(10,[(1,100)]),(11,[(1,45)]),(12,[(1,70)]),(13,[(1,10)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x2492013482658448,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x5323210,0x4214210,0x5214210,0x5215210],[
    ⟨[(2,7),(3,-3)],-10,[(0,0),(0,0)],[(1,[(1,-180)]),(2,[(1,167)]),(3,[(1,439)]),(4,[(1,104)]),(5,[(1,-176)]),(6,[(1,-42)]),(7,[(1,-142)]),(8,[(1,-59)]),(9,[(1,34)]),(10,[(1,76)]),(11,[(1,-100)]),(12,[(1,-45)]),(13,[(1,-70)]),(14,[(1,-10)])]⟩,
    ⟨[(2,1),(5,-3)],10,[(0,0),(0,0)],[(2,[(1,-60)]),(3,[(1,49)]),(4,[(1,143)]),(5,[(1,28)]),(6,[(1,-52)]),(7,[(1,-24)]),(8,[(1,-44)]),(9,[(1,-13)]),(10,[(1,8)]),(11,[(1,32)]),(12,[(1,-20)]),(13,[(1,-15)]),(14,[(1,-20)]),(15,[(1,-5)])]⟩,
    ⟨[(2,4),(7,-3)],-5,[(0,0),(0,0)],[(3,[(1,-30)]),(4,[(1,16)]),(5,[(1,62)]),(6,[(1,22)]),(7,[(1,-28)]),(8,[(1,-6)]),(9,[(1,-26)]),(10,[(1,-22)]),(11,[(1,2)]),(12,[(1,8)]),(13,[(1,-20)]),(15,[(1,-5)]),(16,[(1,-5)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5490
#print axioms Erdos132.ElevenSpectrum.Root5490.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5490.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5491
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x2092699083698448,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x6513210,0x4323210,0x5323210,0x6423210,0x4214210,0x5314310],[
    ⟨[(2,-7),(3,3)],6,[(0,0),(3,0)],[(0,[(1,-2)]),(1,[(1,-7)]),(2,[(1,10)]),(3,[(1,-13)]),(4,[(1,13)]),(5,[(1,14)]),(6,[(1,3)]),(7,[(1,-15)]),(8,[(1,3)]),(9,[(1,7)]),(10,[(1,10)]),(11,[(1,10)]),(12,[(1,-6)]),(13,[(1,3)]),(14,[(1,-8)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x2092699083698448,[0x4213210,0x5213210,0x6213210,0x4313210,0x6313210,0x3213210,0x5413210,0x6513210,0x6413210,0x4323210,0x5323210,0x5313210,0x5314310],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-3)],-4,[(0,0),(0,0)],[(1,[(4,-2)]),(2,[(1,-1)]),(3,[(1,1)]),(4,[(1,-5)]),(5,[(1,1)]),(6,[(1,-5)]),(7,[(1,3)]),(8,[(1,-10)]),(9,[(1,7)]),(10,[(1,7)]),(11,[(1,-5)]),(12,[(1,3)]),(13,[(1,5)]),(14,[(1,-4)])]⟩,
    ⟨[(2,4),(7,-3)],-2,[(0,0),(0,0)],[(2,[(4,2)]),(3,[(1,6)]),(4,[(1,-7)]),(5,[(1,16)]),(6,[(1,-6)]),(7,[(1,14)]),(8,[(1,-4)]),(9,[(1,21)]),(10,[(1,-18)]),(11,[(1,-16)]),(12,[(1,15)]),(13,[(1,-7)]),(14,[(1,-5)]),(15,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5491
#print axioms Erdos132.ElevenSpectrum.Root5491.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5491.coordinates0_checked
