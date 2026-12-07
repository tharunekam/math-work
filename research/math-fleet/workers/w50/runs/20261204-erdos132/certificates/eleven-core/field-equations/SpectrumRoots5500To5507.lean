import SpectrumDimensions

namespace Erdos132.ElevenSpectrum.Root5500
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x24d2082213283488,[0x3213210,0x4213210,0x5213210,0x6213210,0x6413210,0x4323210,0x5413210,0x5423210,0x6423210,0x4214210,0x6214210,0x5214210,0x4314210,0x6414210,0x5324210],[
    ⟨[(4,1),(6,-8),(9,4)],-54,[(0,0)],[(0,[(1,22)]),(1,[(1,-22)]),(2,[(1,-48)]),(3,[(1,-10)]),(4,[(1,126)]),(5,[(1,-20)]),(6,[(1,33)]),(7,[(1,-56)]),(8,[(1,-56)]),(9,[(1,25)]),(10,[(1,84)]),(11,[(1,48)]),(12,[(1,-10)]),(13,[(1,48)]),(14,[(1,36)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x24d2082213283488,[0x3213210,0x4213210,0x5213210,0x6213210,0x6413210,0x5413210,0x5423210,0x6423210,0x4214210,0x4323210,0x4314210,0x6214210],[
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(5,-4)],3,[(0,0),(0,0)],[(2,[(1,2)]),(3,[(1,4)]),(4,[(1,-6)]),(5,[(1,-2)]),(6,[(1,6)]),(7,[(1,3)]),(8,[(1,-4)]),(9,[(1,-4)]),(10,[(1,-1)]),(11,[(1,-4)]),(12,[(1,-2)])]⟩,
    ⟨[(2,8),(3,-4),(7,-4)],-1,[(0,0),(0,0)],[(3,[(1,-2)]),(4,[(1,-10)]),(5,[(1,-2)]),(6,[(1,16)]),(7,[(1,-20)]),(9,[(1,2)]),(10,[(1,20)]),(11,[(1,2)]),(12,[(1,2)]),(13,[(1,-2)]),(14,[(1,-4)])]⟩]⟩
def seed0 : Poly := [(4,1),(6,-8),(9,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5500
#print axioms Erdos132.ElevenSpectrum.Root5500.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5500.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5501
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0xb4530d329b488,[0x3213210,0x4213210,0x4214210,0x6213210,0x5214210,0x6214210,0x6314210,0x5424210,0x6413210,0x6414210,0x6424210,0x6514210,0x6216210],[
    ⟨[(2,-7),(3,3)],-192,[(0,0),(2,0)],[(0,[(1,193)]),(1,[(1,260)]),(2,[(1,-520)]),(3,[(1,1032)]),(4,[(1,-296)]),(5,[(1,-168)]),(6,[(1,760)]),(7,[(1,-224)]),(8,[(1,96)]),(9,[(1,-512)]),(10,[(1,448)]),(11,[(1,-64)]),(12,[(1,128)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0xb4530d329b488,[0x3213210,0x6213210,0x4213210,0x4214210,0x6214210,0x6314210,0x6414210,0x5424210,0x6424210,0x6216210,0x5214210,0x6316210,0x6413210,0x4314210,0x6514210,0x6516410],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-3)],-32,[(0,0),(0,0)],[(1,[(4,32)]),(2,[(1,29)]),(3,[(1,152)]),(4,[(1,36)]),(5,[(1,-72)]),(6,[(1,-24)]),(7,[(1,136)]),(8,[(1,-64)]),(9,[(1,-32)]),(10,[(1,64)]),(11,[(1,16)]),(12,[(1,-40)]),(13,[(1,-16)])]⟩,
    ⟨[(2,1),(7,-3)],-384,[(0,0),(0,0)],[(2,[(4,-192)]),(3,[(1,-263)]),(4,[(1,-1640)]),(5,[(1,-588)]),(6,[(1,696)]),(7,[(1,536)]),(8,[(1,-1288)]),(9,[(1,128)]),(10,[(1,160)]),(11,[(1,-320)]),(13,[(1,248)]),(14,[(1,96)]),(15,[(1,416)]),(16,[(1,-288)]),(17,[(1,192)]),(18,[(1,192)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5501
#print axioms Erdos132.ElevenSpectrum.Root5501.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5501.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5502
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x248165b641688688,[0x3213210,0x4213210,0x6213210,0x4313210,0x5313210,0x6313210,0x5413210,0x6413210,0x5213210,0x6513210,0x4214210,0x5214210,0x6314310],[
    ⟨[(2,-1),(3,4)],12,[(0,0),(2,0)],[(0,[(1,-28)]),(1,[(1,30)]),(2,[(1,1)]),(3,[(1,-46)]),(4,[(1,-1)]),(5,[(1,5)]),(6,[(1,-43)]),(7,[(1,-7)]),(8,[(1,33)]),(9,[(1,-5)]),(10,[(1,12)]),(11,[(1,-10)]),(12,[(1,4)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x248165b641688688,[0x3213210,0x4213210,0x5213210,0x4313210,0x5313210,0x5413210,0x6413210,0x6513210,0x6213210,0x6313210,0x4214210,0x4314210,0x5214210,0x6414210,0x6314310],[
    ⟨[(2,1),(3,-4)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,3),(5,-4)],-3,[(0,0),(0,0)],[(1,[(4,-3)]),(2,[(1,-8)]),(3,[(1,12)]),(4,[(1,9)]),(5,[(1,-14)]),(6,[(1,3)]),(7,[(1,-15)]),(8,[(1,-3)]),(9,[(1,3)]),(10,[(1,-3)]),(11,[(1,-3)]),(12,[(1,2)]),(13,[(1,4)])]⟩,
    ⟨[(2,7),(7,-4)],-3,[(0,0),(0,0)],[(2,[(4,-3)]),(3,[(1,-4)]),(4,[(1,12)]),(5,[(1,7)]),(6,[(1,-6)]),(7,[(1,7)]),(8,[(1,-3)]),(9,[(1,-3)]),(10,[(1,15)]),(11,[(1,1)]),(12,[(1,-3)]),(13,[(1,-6)]),(14,[(1,8)]),(15,[(1,2)]),(16,[(1,-4)]),(17,[(1,4)])]⟩]⟩
def seed0 : Poly := [(2,-1),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5502
#print axioms Erdos132.ElevenSpectrum.Root5502.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5502.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5503
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x36db0c80114c1688,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x5413210,0x6513210,0x4323210,0x6323210,0x5214210,0x6313210,0x6316310],[
    ⟨[(2,-4),(3,3)],-54,[(0,0),(0,0)],[(0,[(1,-188)]),(1,[(1,122)]),(2,[(1,-7)]),(3,[(1,108)]),(4,[(1,-54)]),(5,[(1,265)]),(6,[(1,-21)]),(7,[(1,-21)]),(8,[(1,152)]),(9,[(1,219)]),(10,[(1,-9)]),(11,[(1,-216)]),(12,[(1,54)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x36db0c80114c1688,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x5313210,0x5413210,0x6513210,0x4323210,0x6323210,0x5214210,0x6313210,0x6316310],[
    ⟨[(2,4),(3,-3)],-54,[(0,0),(0,0)],[(1,[(1,188)]),(2,[(1,-122)]),(3,[(1,7)]),(4,[(1,-108)]),(5,[(1,54)]),(6,[(1,-265)]),(7,[(1,21)]),(8,[(1,21)]),(9,[(1,-152)]),(10,[(1,-219)]),(11,[(1,9)]),(12,[(1,216)]),(13,[(1,-54)])]⟩,
    ⟨[(2,7),(5,-3)],-54,[(0,0),(0,0)],[(2,[(1,212)]),(3,[(1,-164)]),(4,[(1,163)]),(5,[(1,-270)]),(6,[(1,108)]),(7,[(1,-439)]),(8,[(1,57)]),(9,[(1,3)]),(10,[(1,-176)]),(11,[(1,-309)]),(12,[(1,-45)]),(13,[(1,378)]),(14,[(1,-54)])]⟩,
    ⟨[(2,1),(7,-3)],54,[(0,0),(0,0)],[(3,[(1,73)]),(4,[(1,-58)]),(5,[(1,29)]),(6,[(1,-54)]),(7,[(1,54)]),(8,[(1,-176)]),(9,[(1,33)]),(10,[(1,6)]),(11,[(1,-82)]),(12,[(1,-132)]),(13,[(1,-9)]),(14,[(1,108)]),(15,[(1,-27)])]⟩]⟩
def seed0 : Poly := [(2,-4),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5503
#print axioms Erdos132.ElevenSpectrum.Root5503.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5503.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5504
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x24886884116c1688,[0x3213210,0x6213210,0x5213210,0x5313210,0x4213210,0x4313210,0x5413210,0x6413210,0x4323210,0x6323210,0x5423210,0x6423210,0x6523210],[
    ⟨[(2,-3),(3,4)],-24,[(0,0),(1,0)],[(0,[(1,-7)]),(1,[(1,7)]),(2,[(1,8)]),(3,[(1,-24)]),(4,[(1,-16)]),(5,[(1,16)]),(6,[(1,11)]),(7,[(1,16)]),(8,[(1,9)]),(9,[(1,-12)]),(10,[(1,9)]),(11,[(1,9)]),(12,[(1,-12)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x24886884116c1688,[0x3213210,0x4213210,0x5213210,0x6213210,0x4313210,0x6313210,0x5413210,0x6413210,0x6513210,0x4323210,0x6323210,0x5423210,0x6423210,0x6523210,0x6533210,0x5313210],[
    ⟨[(2,3),(3,-4)],1,[(0,0),(0,0)],[(0,[(4,-1)])]⟩,
    ⟨[(2,1),(5,-4)],-18,[(0,0),(0,0)],[(1,[(4,-18)]),(2,[(1,-32)]),(3,[(1,64)]),(4,[(1,37)]),(5,[(1,35)]),(6,[(1,-64)]),(7,[(1,24)]),(8,[(1,-59)]),(9,[(1,-64)]),(10,[(1,-36)]),(11,[(1,96)]),(12,[(1,-72)]),(13,[(1,96)]),(14,[(1,69)]),(15,[(1,52)]),(16,[(1,20)])]⟩,
    ⟨[(2,7),(7,-4)],6,[(0,0),(0,0)],[(2,[(4,-6)]),(3,[(1,-25)]),(4,[(1,40)]),(5,[(1,19)]),(6,[(1,28)]),(7,[(1,-40)]),(9,[(1,-26)]),(10,[(1,-44)]),(12,[(1,69)]),(13,[(1,-56)]),(14,[(1,69)]),(15,[(1,60)]),(16,[(1,40)]),(18,[(1,16)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5504
#print axioms Erdos132.ElevenSpectrum.Root5504.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5504.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5505
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x361a6da01a282688,[0x4213210,0x6413210,0x4214210,0x6213210,0x5214210,0x6214210,0x4314210,0x5414210,0x6414210,0x3213210,0x6514210,0x6216210,0x5415410],[
    ⟨[(2,-7),(3,3)],288,[(0,0),(2,0)],[(0,[(1,-772)]),(1,[(1,-1160)]),(2,[(1,728)]),(3,[(1,-152)]),(4,[(1,-732)]),(5,[(1,-192)]),(6,[(1,148)]),(7,[(1,-408)]),(8,[(1,912)]),(9,[(1,231)]),(10,[(1,-1104)]),(11,[(1,-192)]),(12,[(1,-504)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x361a6da01a282688,[0x4213210,0x6213210,0x6413210,0x4214210,0x5214210,0x4314210,0x5414210,0x3213210,0x6414210,0x6514210,0x6216210,0x5415410,0x6316210,0x6516410],[
    ⟨[(2,7),(3,-3)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-3)],-4,[(0,0),(0,0)],[(1,[(4,4)]),(2,[(1,10)]),(3,[(1,2)]),(4,[(1,14)]),(5,[(1,-8)]),(6,[(1,9)]),(7,[(1,-1)]),(8,[(1,6)]),(9,[(1,-3)]),(10,[(1,-12)]),(11,[(1,12)]),(12,[(1,2)]),(13,[(1,6)]),(14,[(1,-2)])]⟩,
    ⟨[(2,1),(7,-3)],-24,[(0,0),(0,0)],[(2,[(4,-12)]),(3,[(1,-14)]),(4,[(1,-10)]),(5,[(1,-22)]),(6,[(1,16)]),(7,[(1,-21)]),(8,[(1,5)]),(9,[(1,-6)]),(10,[(1,6)]),(11,[(1,24)]),(12,[(1,-24)]),(14,[(1,-12)]),(15,[(1,6)]),(16,[(1,12)])]⟩]⟩
def seed0 : Poly := [(2,-7),(3,3)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5505
#print axioms Erdos132.ElevenSpectrum.Root5505.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5505.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5506
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x369a6da01a282688,[0x3213210,0x4213210,0x6213210,0x4214210,0x6214210,0x4314210,0x5414210,0x6413210,0x6414210,0x6514210,0x6544210,0x5314210,0x5214210,0x5415410,0x6415410],[
    ⟨[(4,1),(10,-8),(25,4)],48,[(0,0)],[(0,[(1,15)]),(1,[(1,-101)]),(2,[(1,41)]),(3,[(1,22)]),(4,[(1,-48)]),(5,[(1,-16)]),(6,[(1,-252)]),(7,[(1,-172)]),(8,[(1,264)]),(9,[(1,-216)]),(10,[(1,144)]),(11,[(1,-18)]),(12,[(1,-12)]),(13,[(1,-24)]),(14,[(1,-48)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 7 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x369a6da01a282688,[0x4213210,0x6213210,0x5214210,0x6214210,0x3213210,0x6413210,0x4314210,0x5414210,0x6414210,0x6514210,0x5314210,0x6415410,0x4214210,0x6544210,0x5415410],[
    ⟨[(2,4),(3,-4),(5,4)],4,[(0,0),(0,0)],[(1,[(1,-10)]),(2,[(1,14)]),(3,[(1,12)]),(4,[(1,-16)]),(5,[(1,-1)]),(6,[(1,-24)]),(7,[(1,-4)]),(8,[(1,-8)]),(9,[(1,16)]),(10,[(1,-16)]),(11,[(1,-8)]),(12,[(1,32)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(7,-4)],-8,[(0,0),(0,0)],[(3,[(1,-1)]),(4,[(1,-11)]),(5,[(1,4)]),(6,[(1,16)]),(7,[(1,3)]),(8,[(1,4)]),(9,[(1,16)]),(10,[(1,20)]),(11,[(1,8)]),(12,[(1,-24)]),(13,[(1,-10)]),(14,[(1,48)]),(15,[(1,-2)]),(16,[(1,-16)]),(17,[(1,-8)])]⟩]⟩
def seed0 : Poly := [(4,1),(10,-8),(25,4)]
theorem coordinates0_checked : coordinates0.checkedFrom 7 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5506
#print axioms Erdos132.ElevenSpectrum.Root5506.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5506.coordinates0_checked

namespace Erdos132.ElevenSpectrum.Root5507
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
set_option maxRecDepth 150000
set_option maxHeartbeats 30000000

def spectrum : System := ⟨4,0x6c2210282208288040000,[0x3213210],[
    ⟨[(2,-3),(3,1)],2,[(0,0),(1,0)],[(0,[(1,-1)])]⟩]⟩
theorem spectrum_checked : spectrum.checkedAt 8 = true := by decide +kernel

def coordinates0 : System := ⟨4,0x6c2210282208288040000,[0x4213210,0x3213210,0x5213210,0x7215210],[
    ⟨[(2,3),(3,-1)],-1,[(0,0),(0,0)],[(0,[(4,1)])]⟩,
    ⟨[(2,4),(5,-1)],-6,[(0,0),(0,0)],[(1,[(4,6)]),(2,[(1,-2)]),(3,[(1,-1)])]⟩,
    ⟨[(2,7),(7,-1)],6,[(0,0),(0,0)],[(2,[(4,-12)]),(4,[(1,3)]),(5,[(1,-2)]),(6,[(1,2)])]⟩]⟩
def seed0 : Poly := [(2,-3),(3,1)]
theorem coordinates0_checked : coordinates0.checkedFrom 8 [seed0] = true := by decide +kernel

end Erdos132.ElevenSpectrum.Root5507
#print axioms Erdos132.ElevenSpectrum.Root5507.spectrum_checked
#print axioms Erdos132.ElevenSpectrum.Root5507.coordinates0_checked
