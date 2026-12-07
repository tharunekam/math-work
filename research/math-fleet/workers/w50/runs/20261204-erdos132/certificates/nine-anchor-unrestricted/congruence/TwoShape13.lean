import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape13
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row489_q245_map : MapRow := ⟨0,1,7,10,0x16420c7985b3a⟩

theorem row489_q245 : checked row489 labels489 (group01.getD 0 ⟨0,0,0,[],[]⟩) row489_q245_map=true := by decide +kernel
#print axioms row489_q245

def row489_q246_map : MapRow := ⟨0,2,7,10,0xa1b597c846320⟩

theorem row489_q246 : checked row489 labels489 (group18.getD 2 ⟨0,0,0,[],[]⟩) row489_q246_map=true := by decide +kernel
#print axioms row489_q246

def row489_q247_map : MapRow := ⟨1,2,7,10,0x73240815c9a6b⟩

theorem row489_q247 : checked row489 labels489 (group03.getD 3 ⟨0,0,0,[],[]⟩) row489_q247_map=true := by decide +kernel
#print axioms row489_q247

def row489_q248_map : MapRow := ⟨0,3,7,10,0x6142093c58b7a⟩

theorem row489_q248 : checked row489 labels489 (group02.getD 5 ⟨0,0,0,[],[]⟩) row489_q248_map=true := by decide +kernel
#print axioms row489_q248

def row489_q249_map : MapRow := ⟨1,3,7,10,0x2a4798c65301b⟩

theorem row489_q249 : checked row489 labels489 (group04.getD 10 ⟨0,0,0,[],[]⟩) row489_q249_map=true := by decide +kernel
#print axioms row489_q249

def row489_q250_map : MapRow := ⟨2,3,7,10,0x374205689cb1a⟩

theorem row489_q250 : checked row489 labels489 (group02.getD 0 ⟨0,0,0,[],[]⟩) row489_q250_map=true := by decide +kernel
#print axioms row489_q250

def row489_q266_map : MapRow := ⟨0,1,8,10,0xb1543987ca602⟩

theorem row489_q266 : checked row489 labels489 (group12.getD 5 ⟨0,0,0,[],[]⟩) row489_q266_map=true := by decide +kernel
#print axioms row489_q266

def row489_q269_map : MapRow := ⟨0,3,8,10,0x2b719c06583a4⟩

theorem row489_q269 : checked row489 labels489 (group08.getD 7 ⟨0,0,0,[],[]⟩) row489_q269_map=true := by decide +kernel
#print axioms row489_q269

def row489_q270_map : MapRow := ⟨1,3,8,10,0x2b4798c65301a⟩

theorem row489_q270 : checked row489 labels489 (group04.getD 5 ⟨0,0,0,[],[]⟩) row489_q270_map=true := by decide +kernel
#print axioms row489_q270

def row489_q294_map : MapRow := ⟨0,1,9,10,0xa15679382c40b⟩

theorem row489_q294 : checked row489 labels489 (group06.getD 1 ⟨0,0,0,[],[]⟩) row489_q294_map=true := by decide +kernel
#print axioms row489_q294

def row489_q297_map : MapRow := ⟨0,3,9,10,0x4b17c956038a2⟩

theorem row489_q297 : checked row489 labels489 (group09.getD 3 ⟨0,0,0,[],[]⟩) row489_q297_map=true := by decide +kernel
#print axioms row489_q297

def row489_q298_map : MapRow := ⟨1,3,9,10,0x2b4798c65301a⟩

theorem row489_q298 : checked row489 labels489 (group04.getD 3 ⟨0,0,0,[],[]⟩) row489_q298_map=true := by decide +kernel
#print axioms row489_q298

end Erdos132.QuartetShapeCertificate.TwoShape13
