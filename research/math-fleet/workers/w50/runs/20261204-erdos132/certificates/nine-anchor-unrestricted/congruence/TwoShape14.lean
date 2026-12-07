import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape14
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row489_q322_map : MapRow := ⟨0,8,9,10,0xa4253876cb901⟩

theorem row489_q322 : checked row489 labels489 (group14.getD 7 ⟨0,0,0,[],[]⟩) row489_q322_map=true := by decide +kernel
#print axioms row489_q322

def row489_q323_map : MapRow := ⟨1,8,9,10,0xa1256893c07b4⟩

theorem row489_q323 : checked row489 labels489 (group13.getD 11 ⟨0,0,0,[],[]⟩) row489_q323_map=true := by decide +kernel
#print axioms row489_q323

def row489_q325_map : MapRow := ⟨3,8,9,10,0x4b3c8790526a1⟩

theorem row489_q325 : checked row489 labels489 (group21.getD 0 ⟨0,0,0,[],[]⟩) row489_q325_map=true := by decide +kernel
#print axioms row489_q325

def row489_q330_map : MapRow := ⟨0,1,2,11,0x2b658947c03a1⟩

theorem row489_q330 : checked row489 labels489 (group04.getD 2 ⟨0,0,0,[],[]⟩) row489_q330_map=true := by decide +kernel
#print axioms row489_q330

def row489_q331_map : MapRow := ⟨0,1,3,11,0x2b658947c03a1⟩

theorem row489_q331 : checked row489 labels489 (group04.getD 1 ⟨0,0,0,[],[]⟩) row489_q331_map=true := by decide +kernel
#print axioms row489_q331

def row489_q332_map : MapRow := ⟨0,2,3,11,0x3a0b79285641c⟩

theorem row489_q332 : checked row489 labels489 (group11.getD 2 ⟨0,0,0,[],[]⟩) row489_q332_map=true := by decide +kernel
#print axioms row489_q332

def row489_q333_map : MapRow := ⟨1,2,3,11,0x4a0b78196532c⟩

theorem row489_q333 : checked row489 labels489 (group11.getD 3 ⟨0,0,0,[],[]⟩) row489_q333_map=true := by decide +kernel
#print axioms row489_q333

def row489_q350_map : MapRow := ⟨0,1,6,11,0x2a658947c03b1⟩

theorem row489_q350 : checked row489 labels489 (group05.getD 6 ⟨0,0,0,[],[]⟩) row489_q350_map=true := by decide +kernel
#print axioms row489_q350

def row489_q353_map : MapRow := ⟨0,3,6,11,0x41567809a2c3b⟩

theorem row489_q353 : checked row489 labels489 (group04.getD 4 ⟨0,0,0,[],[]⟩) row489_q353_map=true := by decide +kernel
#print axioms row489_q353

def row489_q354_map : MapRow := ⟨1,3,6,11,0xc05b89672a431⟩

theorem row489_q354 : checked row489 labels489 (group17.getD 9 ⟨0,0,0,[],[]⟩) row489_q354_map=true := by decide +kernel
#print axioms row489_q354

def row489_q365_map : MapRow := ⟨0,1,7,11,0x2b658947c03a1⟩

theorem row489_q365 : checked row489 labels489 (group04.getD 4 ⟨0,0,0,[],[]⟩) row489_q365_map=true := by decide +kernel
#print axioms row489_q365

def row489_q366_map : MapRow := ⟨0,2,7,11,0x4c0a78196532b⟩

theorem row489_q366 : checked row489 labels489 (group10.getD 8 ⟨0,0,0,[],[]⟩) row489_q366_map=true := by decide +kernel
#print axioms row489_q366

end Erdos132.QuartetShapeCertificate.TwoShape14
