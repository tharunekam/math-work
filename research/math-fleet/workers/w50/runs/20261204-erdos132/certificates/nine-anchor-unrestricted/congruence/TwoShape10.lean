import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape10
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q198_map : MapRow := ⟨1,6,8,9,0xc03491786b52a⟩

theorem row289_q198 : checked row289 labels289 (group20.getD 7 ⟨0,0,0,[],[]⟩) row289_q198_map=true := by decide +kernel
#print axioms row289_q198

def row289_q201_map : MapRow := ⟨4,6,8,9,0x352481976b0ca⟩

theorem row289_q201 : checked row289 labels289 (group22.getD 10 ⟨0,0,0,[],[]⟩) row289_q201_map=true := by decide +kernel
#print axioms row289_q201

def row289_q202_map : MapRow := ⟨5,6,8,9,0xa5cb869723140⟩

theorem row289_q202 : checked row289 labels289 (group25.getD 9 ⟨0,0,0,[],[]⟩) row289_q202_map=true := by decide +kernel
#print axioms row289_q202

def row289_q203_map : MapRow := ⟨0,7,8,9,0xa730854b1c926⟩

theorem row289_q203 : checked row289 labels289 (group00.getD 4 ⟨0,0,0,[],[]⟩) row289_q203_map=true := by decide +kernel
#print axioms row289_q203

def row289_q204_map : MapRow := ⟨1,7,8,9,0xa30b879654c12⟩

theorem row289_q204 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q204_map=true := by decide +kernel
#print axioms row289_q204

def row289_q206_map : MapRow := ⟨3,7,8,9,0xb40a968753c21⟩

theorem row289_q206 : checked row289 labels289 (group12.getD 10 ⟨0,0,0,[],[]⟩) row289_q206_map=true := by decide +kernel
#print axioms row289_q206

def row289_q207_map : MapRow := ⟨4,7,8,9,0xb30a879654c12⟩

theorem row289_q207 : checked row289 labels289 (group12.getD 11 ⟨0,0,0,[],[]⟩) row289_q207_map=true := by decide +kernel
#print axioms row289_q207

def row289_q208_map : MapRow := ⟨5,7,8,9,0xb30a879654c12⟩

theorem row289_q208 : checked row289 labels289 (group12.getD 8 ⟨0,0,0,[],[]⟩) row289_q208_map=true := by decide +kernel
#print axioms row289_q208

def row289_q209_map : MapRow := ⟨6,7,8,9,0xa51b7c8942630⟩

theorem row289_q209 : checked row289 labels289 (group13.getD 1 ⟨0,0,0,[],[]⟩) row289_q209_map=true := by decide +kernel
#print axioms row289_q209

def row489_q0_map : MapRow := ⟨0,1,2,3,0x328196c475ba0⟩

theorem row489_q0 : checked row489 labels489 (group04.getD 11 ⟨0,0,0,[],[]⟩) row489_q0_map=true := by decide +kernel
#print axioms row489_q0

def row489_q16_map : MapRow := ⟨0,1,3,6,0xc8759632b4a1⟩

theorem row489_q16 : checked row489 labels489 (group12.getD 5 ⟨0,0,0,[],[]⟩) row489_q16_map=true := by decide +kernel
#print axioms row489_q16

def row489_q35_map : MapRow := ⟨0,1,2,7,0x71530c6984a2b⟩

theorem row489_q35 : checked row489 labels489 (group02.getD 1 ⟨0,0,0,[],[]⟩) row489_q35_map=true := by decide +kernel
#print axioms row489_q35

end Erdos132.QuartetShapeCertificate.TwoShape10
