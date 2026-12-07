import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape11
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row489_q36_map : MapRow := ⟨0,1,3,7,0x287c94b635a10⟩

theorem row489_q36 : checked row489 labels489 (group12.getD 0 ⟨0,0,0,[],[]⟩) row489_q36_map=true := by decide +kernel
#print axioms row489_q36

def row489_q37_map : MapRow := ⟨0,2,3,7,0xa412983756cb0⟩

theorem row489_q37 : checked row489 labels489 (group16.getD 2 ⟨0,0,0,[],[]⟩) row489_q37_map=true := by decide +kernel
#print axioms row489_q37

def row489_q38_map : MapRow := ⟨1,2,3,7,0x28c794b635a10⟩

theorem row489_q38 : checked row489 labels489 (group12.getD 1 ⟨0,0,0,[],[]⟩) row489_q38_map=true := by decide +kernel
#print axioms row489_q38

def row489_q55_map : MapRow := ⟨0,1,6,7,0x27689a53c4b1⟩

theorem row489_q55 : checked row489 labels489 (group06.getD 7 ⟨0,0,0,[],[]⟩) row489_q55_map=true := by decide +kernel
#print axioms row489_q55

def row489_q58_map : MapRow := ⟨0,3,6,7,0x216758c9ba340⟩

theorem row489_q58 : checked row489 labels489 (group06.getD 9 ⟨0,0,0,[],[]⟩) row489_q58_map=true := by decide +kernel
#print axioms row489_q58

def row489_q59_map : MapRow := ⟨1,3,6,7,0x107695a84bc32⟩

theorem row489_q59 : checked row489 labels489 (group06.getD 11 ⟨0,0,0,[],[]⟩) row489_q59_map=true := by decide +kernel
#print axioms row489_q59

def row489_q71_map : MapRow := ⟨0,1,3,8,0x2b634987ca501⟩

theorem row489_q71 : checked row489 labels489 (group12.getD 0 ⟨0,0,0,[],[]⟩) row489_q71_map=true := by decide +kernel
#print axioms row489_q71

def row489_q90_map : MapRow := ⟨0,1,6,8,0x2a634987cb501⟩

theorem row489_q90 : checked row489 labels489 (group12.getD 4 ⟨0,0,0,[],[]⟩) row489_q90_map=true := by decide +kernel
#print axioms row489_q90

def row489_q93_map : MapRow := ⟨0,3,6,8,0x82b750c69a413⟩

theorem row489_q93 : checked row489 labels489 (group14.getD 11 ⟨0,0,0,[],[]⟩) row489_q93_map=true := by decide +kernel
#print axioms row489_q93

def row489_q94_map : MapRow := ⟨1,3,6,8,0xc05b89672a431⟩

theorem row489_q94 : checked row489 labels489 (group17.getD 10 ⟨0,0,0,[],[]⟩) row489_q94_map=true := by decide +kernel
#print axioms row489_q94

def row489_q127_map : MapRow := ⟨0,1,3,9,0x2c4769381b50a⟩

theorem row489_q127 : checked row489 labels489 (group04.getD 11 ⟨0,0,0,[],[]⟩) row489_q127_map=true := by decide +kernel
#print axioms row489_q127

def row489_q146_map : MapRow := ⟨0,1,6,9,0x2c4769381b50a⟩

theorem row489_q146 : checked row489 labels489 (group05.getD 1 ⟨0,0,0,[],[]⟩) row489_q146_map=true := by decide +kernel
#print axioms row489_q146

end Erdos132.QuartetShapeCertificate.TwoShape11
