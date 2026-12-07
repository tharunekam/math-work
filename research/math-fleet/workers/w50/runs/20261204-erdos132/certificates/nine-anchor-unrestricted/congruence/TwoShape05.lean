import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape05
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q96_map : MapRow := ⟨0,4,6,8,0x6148c097532ab⟩

theorem row289_q96 : checked row289 labels289 (group17.getD 1 ⟨0,0,0,[],[]⟩) row289_q96_map=true := by decide +kernel
#print axioms row289_q96

def row289_q97_map : MapRow := ⟨1,4,6,8,0x482196c0573ba⟩

theorem row289_q97 : checked row289 labels289 (group09.getD 2 ⟨0,0,0,[],[]⟩) row289_q97_map=true := by decide +kernel
#print axioms row289_q97

def row289_q98_map : MapRow := ⟨2,4,6,8,0xc4219583760ba⟩

theorem row289_q98 : checked row289 labels289 (group15.getD 9 ⟨0,0,0,[],[]⟩) row289_q98_map=true := by decide +kernel
#print axioms row289_q98

def row289_q100_map : MapRow := ⟨0,5,6,8,0xac097846b2513⟩

theorem row289_q100 : checked row289 labels289 (group16.getD 4 ⟨0,0,0,[],[]⟩) row289_q100_map=true := by decide +kernel
#print axioms row289_q100

def row289_q101_map : MapRow := ⟨1,5,6,8,0x3b491786c52a⟩

theorem row289_q101 : checked row289 labels289 (group20.getD 9 ⟨0,0,0,[],[]⟩) row289_q101_map=true := by decide +kernel
#print axioms row289_q101

def row289_q102_map : MapRow := ⟨2,5,6,8,0x24b085976c13a⟩

theorem row289_q102 : checked row289 labels289 (group24.getD 3 ⟨0,0,0,[],[]⟩) row289_q102_map=true := by decide +kernel
#print axioms row289_q102

def row289_q105_map : MapRow := ⟨0,1,7,8,0x374058a96cb21⟩

theorem row289_q105 : checked row289 labels289 (group00.getD 0 ⟨0,0,0,[],[]⟩) row289_q105_map=true := by decide +kernel
#print axioms row289_q105

def row289_q106_map : MapRow := ⟨0,2,7,8,0x73a0854b1c926⟩

theorem row289_q106 : checked row289 labels289 (group00.getD 1 ⟨0,0,0,[],[]⟩) row289_q106_map=true := by decide +kernel
#print axioms row289_q106

def row289_q107_map : MapRow := ⟨1,2,7,8,0x40ac968753b21⟩

theorem row289_q107 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q107_map=true := by decide +kernel
#print axioms row289_q107

def row289_q108_map : MapRow := ⟨0,3,7,8,0x16a0b948725c3⟩

theorem row289_q108 : checked row289 labels289 (group00.getD 1 ⟨0,0,0,[],[]⟩) row289_q108_map=true := by decide +kernel
#print axioms row289_q108

def row289_q109_map : MapRow := ⟨1,3,7,8,0x51ac7b8942630⟩

theorem row289_q109 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q109_map=true := by decide +kernel
#print axioms row289_q109

def row289_q110_map : MapRow := ⟨2,3,7,8,0x51ba7c8942630⟩

theorem row289_q110 : checked row289 labels289 (group12.getD 9 ⟨0,0,0,[],[]⟩) row289_q110_map=true := by decide +kernel
#print axioms row289_q110

end Erdos132.QuartetShapeCertificate.TwoShape05
