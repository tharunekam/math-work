import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape07
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q125_map : MapRow := ⟨5,6,7,8,0x52ba6c9831740⟩

theorem row289_q125 : checked row289 labels289 (group12.getD 8 ⟨0,0,0,[],[]⟩) row289_q125_map=true := by decide +kernel
#print axioms row289_q125

def row289_q127_map : MapRow := ⟨0,1,3,9,0xa695837c24b1⟩

theorem row289_q127 : checked row289 labels289 (group12.getD 1 ⟨0,0,0,[],[]⟩) row289_q127_map=true := by decide +kernel
#print axioms row289_q127

def row289_q130_map : MapRow := ⟨0,1,4,9,0xb0396487c152a⟩

theorem row289_q130 : checked row289 labels289 (group04.getD 9 ⟨0,0,0,[],[]⟩) row289_q130_map=true := by decide +kernel
#print axioms row289_q130

def row289_q133_map : MapRow := ⟨0,3,4,9,0x21a73c896b450⟩

theorem row289_q133 : checked row289 labels289 (group11.getD 7 ⟨0,0,0,[],[]⟩) row289_q133_map=true := by decide +kernel
#print axioms row289_q133

def row289_q134_map : MapRow := ⟨1,3,4,9,0xa3c57891604b2⟩

theorem row289_q134 : checked row289 labels289 (group20.getD 10 ⟨0,0,0,[],[]⟩) row289_q134_map=true := by decide +kernel
#print axioms row289_q134

def row289_q136_map : MapRow := ⟨0,1,5,9,0xa0894635b172c⟩

theorem row289_q136 : checked row289 labels289 (group05.getD 8 ⟨0,0,0,[],[]⟩) row289_q136_map=true := by decide +kernel
#print axioms row289_q136

def row289_q139_map : MapRow := ⟨0,3,5,9,0xab89756423c1⟩

theorem row289_q139 : checked row289 labels289 (group14.getD 5 ⟨0,0,0,[],[]⟩) row289_q139_map=true := by decide +kernel
#print axioms row289_q139

def row289_q140_map : MapRow := ⟨1,3,5,9,0xc3a98754201b6⟩

theorem row289_q140 : checked row289 labels289 (group20.getD 10 ⟨0,0,0,[],[]⟩) row289_q140_map=true := by decide +kernel
#print axioms row289_q140

def row289_q146_map : MapRow := ⟨0,1,6,9,0xa695837c24b1⟩

theorem row289_q146 : checked row289 labels289 (group12.getD 3 ⟨0,0,0,[],[]⟩) row289_q146_map=true := by decide +kernel
#print axioms row289_q146

def row289_q152_map : MapRow := ⟨0,4,6,9,0x1a274c985b360⟩

theorem row289_q152 : checked row289 labels289 (group11.getD 6 ⟨0,0,0,[],[]⟩) row289_q152_map=true := by decide +kernel
#print axioms row289_q152

def row289_q153_map : MapRow := ⟨1,4,6,9,0xb6219580743ac⟩

theorem row289_q153 : checked row289 labels289 (group16.getD 9 ⟨0,0,0,[],[]⟩) row289_q153_map=true := by decide +kernel
#print axioms row289_q153

def row289_q156_map : MapRow := ⟨0,5,6,9,0xba89756423c1⟩

theorem row289_q156 : checked row289 labels289 (group14.getD 8 ⟨0,0,0,[],[]⟩) row289_q156_map=true := by decide +kernel
#print axioms row289_q156

end Erdos132.QuartetShapeCertificate.TwoShape07
