import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape06
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q111_map : MapRow := ⟨0,4,7,8,0xc7a0b95863412⟩

theorem row289_q111 : checked row289 labels289 (group00.getD 2 ⟨0,0,0,[],[]⟩) row289_q111_map=true := by decide +kernel
#print axioms row289_q111

def row289_q112_map : MapRow := ⟨1,4,7,8,0x34a7cb6910852⟩

theorem row289_q112 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q112_map=true := by decide +kernel
#print axioms row289_q112

def row289_q113_map : MapRow := ⟨2,4,7,8,0x30ab879654c12⟩

theorem row289_q113 : checked row289 labels289 (group13.getD 0 ⟨0,0,0,[],[]⟩) row289_q113_map=true := by decide +kernel
#print axioms row289_q113

def row289_q114_map : MapRow := ⟨3,4,7,8,0x52ab6c9831740⟩

theorem row289_q114 : checked row289 labels289 (group13.getD 0 ⟨0,0,0,[],[]⟩) row289_q114_map=true := by decide +kernel
#print axioms row289_q114

def row289_q115_map : MapRow := ⟨0,5,7,8,0xc7a0b95863412⟩

theorem row289_q115 : checked row289 labels289 (group00.getD 5 ⟨0,0,0,[],[]⟩) row289_q115_map=true := by decide +kernel
#print axioms row289_q115

def row289_q116_map : MapRow := ⟨1,5,7,8,0x43a6bc7820951⟩

theorem row289_q116 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q116_map=true := by decide +kernel
#print axioms row289_q116

def row289_q117_map : MapRow := ⟨2,5,7,8,0xb3175924a80c6⟩

theorem row289_q117 : checked row289 labels289 (group09.getD 10 ⟨0,0,0,[],[]⟩) row289_q117_map=true := by decide +kernel
#print axioms row289_q117

def row289_q118_map : MapRow := ⟨3,5,7,8,0xa6174025bc983⟩

theorem row289_q118 : checked row289 labels289 (group09.getD 10 ⟨0,0,0,[],[]⟩) row289_q118_map=true := by decide +kernel
#print axioms row289_q118

def row289_q120_map : MapRow := ⟨0,6,7,8,0x16a0b948725c3⟩

theorem row289_q120 : checked row289 labels289 (group00.getD 4 ⟨0,0,0,[],[]⟩) row289_q120_map=true := by decide +kernel
#print axioms row289_q120

def row289_q121_map : MapRow := ⟨1,6,7,8,0x52ab6c9831740⟩

theorem row289_q121 : checked row289 labels289 (group12.getD 7 ⟨0,0,0,[],[]⟩) row289_q121_map=true := by decide +kernel
#print axioms row289_q121

def row289_q122_map : MapRow := ⟨2,6,7,8,0x51ba7c8942630⟩

theorem row289_q122 : checked row289 labels289 (group12.getD 10 ⟨0,0,0,[],[]⟩) row289_q122_map=true := by decide +kernel
#print axioms row289_q122

def row289_q124_map : MapRow := ⟨4,6,7,8,0x52ba6c9831740⟩

theorem row289_q124 : checked row289 labels289 (group12.getD 11 ⟨0,0,0,[],[]⟩) row289_q124_map=true := by decide +kernel
#print axioms row289_q124

end Erdos132.QuartetShapeCertificate.TwoShape06
