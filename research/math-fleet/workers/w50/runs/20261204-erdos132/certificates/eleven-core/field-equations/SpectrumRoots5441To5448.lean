import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5441
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb6c1051088,[0x3213210,0x5213210,0x5214210,0x4314210,0x5414210,0x5415210],[
    ⟨[(2,-7),(3,3)],-8,[(0,0),(1,4)],[(0,[(1,-1)]),(1,[(1,4)]),(2,[(1,-8)]),(3,[(1,-8)]),(4,[(1,-20)]),(5,[(1,-4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb6c1051088,[0x3213210,0x5213210,0x4214210,0x4314210,0x4324210,0x5424210,0x5415210,0x5414210,0x5415410],[
    ⟨[(2,7),(3,-3)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,4),(5,-3)],-48,[(0,0),(0,0)],[(2,[(1,-9)]),(3,[(1,36)]),(4,[(1,-16)]),(5,[(1,40)]),(6,[(1,72)]),(7,[(1,144)]),(8,[(1,72)]),(9,[(1,-24)]),(10,[(1,-48)])]⟩,
    ⟨[(2,1),(7,-3)],6,[(0,0),(0,0)],[(5,[(1,-1)]),(6,[(1,-2)]),(10,[(1,-6)]),(11,[(1,-3)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5441
#print axioms Erdos132.ElevenSpectrum.Root5441.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5441.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5442
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xdb6d1051088,[0x4213210,0x5213210,0x4214210,0x5214210,0x3213210,0x4314210,0x5414210,0x4324210,0x5324210,0x5424210,0x5215210,0x5415210,0x5425210],[
    ⟨[(4,3),(6,-12),(9,4)],8,[(0,0)],[(0,[(1,-29)]),(1,[(1,-5)]),(2,[(1,-22)]),(3,[(1,88)]),(4,[(1,17)]),(5,[(1,2)]),(6,[(1,-8)]),(7,[(1,-16)]),(8,[(1,36)]),(9,[(1,4)]),(10,[(1,-28)]),(11,[(1,-28)]),(12,[(1,-36)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xdb6d1051088,[0x4213210,0x5213210,0x4214210,0x5214210,0x3213210,0x4314210,0x5414210,0x4324210,0x5324210,0x5424210,0x5215210,0x5415210,0x5425210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,6),(5,-4)],4,[(0,0),(0,0)],[(2,[(1,23)]),(3,[(1,-9)]),(4,[(1,2)]),(5,[(1,-40)]),(6,[(1,-7)]),(7,[(1,2)]),(8,[(1,16)]),(9,[(1,8)]),(10,[(1,-20)]),(11,[(1,-4)]),(12,[(1,20)]),(13,[(1,20)]),(14,[(1,20)])]⟩,
    ⟨[(2,2),(7,-4)],-4,[(0,0),(0,0)],[(3,[(1,-5)]),(4,[(1,3)]),(5,[(1,2)]),(6,[(1,8)]),(7,[(1,1)]),(8,[(1,2)]),(11,[(1,4)]),(12,[(1,4)]),(13,[(1,-4)]),(14,[(1,-4)]),(15,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,3),(6,-12),(9,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5442
#print axioms Erdos132.ElevenSpectrum.Root5442.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5442.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5443
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9a4c30d1088,[0x4313210,0x5313210,0x4213210,0x4323210,0x5413210,0x5423210,0x3213210,0x5213210,0x4214210,0x5214210,0x4314210,0x5314210,0x5215210],[
    ⟨[(2,-7),(3,4)],324,[(0,0),(3,0)],[(0,[(1,-994)]),(1,[(1,-774)]),(2,[(1,1191)]),(3,[(1,267)]),(4,[(1,-994)]),(5,[(1,-216)]),(6,[(1,-548)]),(7,[(1,1202)]),(8,[(1,-928)]),(9,[(1,-712)]),(10,[(1,352)]),(11,[(1,1480)]),(12,[(1,216)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9a4c30d1088,[0x3213210,0x4213210,0x5213210,0x5313210,0x4313210,0x5413210,0x4323210,0x5423210,0x4214210,0x5214210,0x4314210,0x5314210,0x5215210],[
    ⟨[(2,7),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,1),(5,-4)],-243,[(0,0),(0,0)],[(1,[(4,81),(6,-324)]),(2,[(1,70)]),(3,[(1,-357)]),(4,[(1,-82)]),(5,[(1,414)]),(6,[(1,98)]),(7,[(1,98)]),(8,[(1,195)]),(9,[(1,-216)]),(10,[(1,-196)]),(11,[(1,668)]),(12,[(1,-272)]),(13,[(1,388)]),(14,[(1,216)])]⟩,
    ⟨[(2,3),(7,-4)],-243,[(0,0),(0,0)],[(2,[(4,-81),(6,324)]),(3,[(1,92)]),(4,[(1,33)]),(5,[(1,-242)]),(6,[(1,-90)]),(7,[(1,226)]),(8,[(1,226)]),(9,[(1,-195)]),(10,[(1,216)]),(11,[(1,520)]),(12,[(1,-344)]),(13,[(1,272)]),(14,[(1,-712)]),(15,[(1,-216)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5443
#print axioms Erdos132.ElevenSpectrum.Root5443.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5443.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5444
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd8282459088,[0x3213210,0x4213210,0x5213210,0x5313210,0x5413210,0x5423210,0x4214210,0x5214210,0x4314210,0x5215210,0x4314310],[
    ⟨[(8,-1),(20,9),(50,-6),(125,1)],1728,[(1,0)],[(0,[(2,3176),(3,177),(5,-6213),(7,2749)]),(1,[(2,1710),(3,2086),(5,-1218)]),(2,[(2,-9916),(3,4332),(5,3166)]),(3,[(2,4654),(3,-1630),(5,-1560),(7,-2332)]),(4,[(2,984),(3,3128),(5,-1560)]),(5,[(3,-1760)]),(6,[(2,-2496),(3,-984),(5,3072),(7,-1008)]),(7,[(2,5568),(3,-2000)]),(8,[(3,-1944)]),(9,[(2,976),(3,-112)]),(10,[(2,1296)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd8282459088,[0x3213210,0x4213210,0x5213210,0x5313210,0x5323210,0x5423210,0x5214210,0x5314210,0x4214210,0x4324210,0x4314310,0x4314210],[
    ⟨[(4,1),(6,-1),(10,-2),(25,1)],-72,[(0,0)],[(1,[(1,17)]),(2,[(1,-8)]),(3,[(1,-8)]),(4,[(1,27)]),(5,[(1,9)]),(6,[(1,-8)]),(7,[(1,8)]),(8,[(1,-28)]),(9,[(1,-12)]),(10,[(1,-6)]),(11,[(1,18)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(4,1),(10,-5),(14,-1),(25,2)],-72,[(0,0)],[(2,[(1,72)]),(3,[(1,-29)]),(4,[(1,10)]),(5,[(1,40)]),(6,[(1,-68)]),(7,[(1,-4)]),(8,[(1,4)]),(9,[(1,-40)]),(10,[(1,68)]),(11,[(1,24)]),(12,[(1,6)]),(13,[(1,-18)]),(14,[(1,24)])]⟩]⟩
def seed0 : Poly := [(8,-1),(20,9),(50,-6),(125,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5444
#print axioms Erdos132.ElevenSpectrum.Root5444.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5444.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5445
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨3,0x48050452088,[0x3213210,0x4213210,0x5213210,0x5413210,0x5423210,0x4323210,0x5214210],[
    ⟨[(8,-1),(12,5),(18,-6),(27,1)],-14,[],[(0,[(1,4)]),(1,[(1,12)]),(2,[(1,-18)]),(3,[(1,7)]),(4,[(1,-6)]),(5,[(1,2)]),(6,[(1,2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨3,0x48050452088,[0x3213210,0x4213210,0x5213210,0x5413210,0x4323210,0x5423210,0x5214210],[
    ⟨[],1,[],[]⟩,
    ⟨[(4,3),(6,-5),(9,1),(10,-1)],14,[(0,0)],[(2,[(1,6)]),(3,[(1,31)]),(4,[(1,-63)]),(5,[(1,14)]),(6,[(1,-44)]),(7,[(1,-90)]),(8,[(1,24)])]⟩]⟩
def seed0 : Poly := [(8,-1),(12,5),(18,-6),(27,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5445
#print axioms Erdos132.ElevenSpectrum.Root5445.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5445.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5446
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xd969340b088,[0x4213210,0x3213210,0x5213210,0x4313210,0x5313210],[
    ⟨[(8,-1),(20,6),(50,-5),(125,1)],-1,[],[(0,[(1,-1)]),(1,[(1,-1)]),(2,[(1,3)]),(3,[(1,1)]),(4,[(1,-2)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xd969340b088,[0x4213210,0x3213210,0x5213210,0x5313210,0x4323210,0x5215210,0x5325210,0x5315210,0x5435210,0x5315310],[
    ⟨[(4,7),(6,-7),(10,-14),(25,7)],-1,[(0,0)],[(1,[(1,7)]),(2,[(1,7)]),(3,[(1,-28)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(4,2),(10,-1),(14,-7),(25,1)],4,[(0,0)],[(3,[(1,-8)]),(4,[(1,-1)]),(5,[(1,10)]),(6,[(1,8)]),(7,[(1,-2)]),(8,[(1,14)]),(9,[(1,8)]),(10,[(1,-24)]),(11,[(1,8)]),(12,[(1,-8)])]⟩]⟩
def seed0 : Poly := [(8,-1),(20,6),(50,-5),(125,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5446
#print axioms Erdos132.ElevenSpectrum.Root5446.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5446.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5447
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x8365b613088,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x4323210,0x5323210,0x5413210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210],[
    ⟨[(4,-1),(6,3),(9,1)],-4,[(2,0)],[(0,[(1,-46)]),(1,[(1,-10)]),(2,[(1,50)]),(3,[(1,-48)]),(4,[(1,-31)]),(5,[(1,13)]),(6,[(1,2)]),(7,[(1,-83)]),(8,[(1,3)]),(9,[(1,39)]),(10,[(1,22)]),(11,[(1,-24)]),(12,[(1,26)]),(13,[(1,26)]),(14,[(1,52)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x8365b613088,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x4323210,0x5323210,0x5423210,0x5433210,0x4214210,0x5214210,0x4314210,0x5314210,0x5414210,0x5414310],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(3,1),(5,-1)],12,[(0,0),(0,0)],[(1,[(2,12)]),(2,[(1,196)]),(3,[(1,84)]),(4,[(1,-188)]),(5,[(1,278)]),(6,[(1,235)]),(7,[(1,513)]),(8,[(1,31)]),(9,[(1,60)]),(10,[(1,71)]),(11,[(1,-219)]),(12,[(1,-126)]),(13,[(1,124)]),(14,[(1,-258)]),(15,[(1,-134)]),(16,[(1,-376)]),(17,[(1,8)])]⟩,
    ⟨[(2,3),(3,1),(7,-1)],-24,[(0,0),(0,0)],[(2,[(2,-24)]),(3,[(1,-686)]),(4,[(1,-282)]),(5,[(1,674)]),(6,[(1,-948)]),(7,[(1,-789)]),(8,[(1,-1745)]),(9,[(1,-85)]),(10,[(1,-190)]),(11,[(1,-235)]),(12,[(1,753)]),(13,[(1,432)]),(14,[(1,-432)]),(15,[(1,858)]),(16,[(1,458)]),(17,[(1,1284)]),(18,[(1,-20)])]⟩]⟩
def seed0 : Poly := [(4,-1),(6,3),(9,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5447
#print axioms Erdos132.ElevenSpectrum.Root5447.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5447.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5448
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x9249a0db088,[0x3213210,0x5213210,0x5313210,0x4213210,0x4313210,0x4323210,0x5214210,0x5413210,0x4214210,0x4314210,0x5314210,0x4314310],[
    ⟨[(2,-7),(3,4)],-12,[(0,0),(3,0)],[(0,[(1,-9)]),(1,[(1,-10)]),(2,[(1,8)]),(3,[(1,14)]),(4,[(1,-8)]),(5,[(1,14)]),(6,[(1,18)]),(7,[(1,-6)]),(8,[(1,-9)]),(9,[(1,-12)]),(10,[(1,-18)]),(11,[(1,21)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 6 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x9249a0db088,[0x4314210,0x4314310,0x5414310,0x5414210],[
    ⟨[(2,7),(3,-4)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,1),(5,-4)],3,[(0,0),(0,0)],[(1,[(4,3)]),(2,[(1,-8)]),(3,[(1,4)]),(4,[(1,4)]),(5,[(1,4)])]⟩,
    ⟨[(2,3),(7,-4)],-3,[(0,0),(0,0)],[(2,[(4,3)]),(3,[(1,-8)]),(4,[(1,6)]),(6,[(1,4)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 6 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5448
#print axioms Erdos132.ElevenSpectrum.Root5448.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5448.coordinates0_checked
