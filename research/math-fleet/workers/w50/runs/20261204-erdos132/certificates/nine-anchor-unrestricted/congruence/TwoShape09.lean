import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape09
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q180_map : MapRow := ⟨4,6,7,9,0xc1ab987643520⟩

theorem row289_q180 : checked row289 labels289 (group21.getD 10 ⟨0,0,0,[],[]⟩) row289_q180_map=true := by decide +kernel
#print axioms row289_q180

def row289_q181_map : MapRow := ⟨5,6,7,9,0xc1ab987643520⟩

theorem row289_q181 : checked row289 labels289 (group21.getD 11 ⟨0,0,0,[],[]⟩) row289_q181_map=true := by decide +kernel
#print axioms row289_q181

def row289_q182_map : MapRow := ⟨0,1,8,9,0xa7509bc423816⟩

theorem row289_q182 : checked row289 labels289 (group00.getD 7 ⟨0,0,0,[],[]⟩) row289_q182_map=true := by decide +kernel
#print axioms row289_q182

def row289_q185_map : MapRow := ⟨0,3,8,9,0xba89756423c1⟩

theorem row289_q185 : checked row289 labels289 (group13.getD 10 ⟨0,0,0,[],[]⟩) row289_q185_map=true := by decide +kernel
#print axioms row289_q185

def row289_q186_map : MapRow := ⟨1,3,8,9,0x64201359ca87b⟩

theorem row289_q186 : checked row289 labels289 (group16.getD 11 ⟨0,0,0,[],[]⟩) row289_q186_map=true := by decide +kernel
#print axioms row289_q186

def row289_q188_map : MapRow := ⟨0,4,8,9,0x1a274c985b360⟩

theorem row289_q188 : checked row289 labels289 (group11.getD 4 ⟨0,0,0,[],[]⟩) row289_q188_map=true := by decide +kernel
#print axioms row289_q188

def row289_q189_map : MapRow := ⟨1,4,8,9,0x761204c93b58a⟩

theorem row289_q189 : checked row289 labels289 (group08.getD 9 ⟨0,0,0,[],[]⟩) row289_q189_map=true := by decide +kernel
#print axioms row289_q189

def row289_q191_map : MapRow := ⟨3,4,8,9,0x47213089ba56c⟩

theorem row289_q191 : checked row289 labels289 (group15.getD 6 ⟨0,0,0,[],[]⟩) row289_q191_map=true := by decide +kernel
#print axioms row289_q191

def row289_q192_map : MapRow := ⟨0,5,8,9,0xba89756423c1⟩

theorem row289_q192 : checked row289 labels289 (group14.getD 4 ⟨0,0,0,[],[]⟩) row289_q192_map=true := by decide +kernel
#print axioms row289_q192

def row289_q193_map : MapRow := ⟨1,5,8,9,0x36b48579021ca⟩

theorem row289_q193 : checked row289 labels289 (group21.getD 2 ⟨0,0,0,[],[]⟩) row289_q193_map=true := by decide +kernel
#print axioms row289_q193

def row289_q195_map : MapRow := ⟨3,5,8,9,0x46a07198235cb⟩

theorem row289_q195 : checked row289 labels289 (group24.getD 2 ⟨0,0,0,[],[]⟩) row289_q195_map=true := by decide +kernel
#print axioms row289_q195

def row289_q197_map : MapRow := ⟨0,6,8,9,0xba89756423c1⟩

theorem row289_q197 : checked row289 labels289 (group14.getD 1 ⟨0,0,0,[],[]⟩) row289_q197_map=true := by decide +kernel
#print axioms row289_q197

end Erdos132.QuartetShapeCertificate.TwoShape09
