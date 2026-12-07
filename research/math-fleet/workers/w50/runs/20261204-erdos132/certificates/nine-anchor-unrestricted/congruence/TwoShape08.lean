import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape08
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q157_map : MapRow := ⟨1,5,6,9,0xbc398754201a6⟩

theorem row289_q157 : checked row289 labels289 (group20.getD 8 ⟨0,0,0,[],[]⟩) row289_q157_map=true := by decide +kernel
#print axioms row289_q157

def row289_q161_map : MapRow := ⟨0,1,7,9,0xa3904c8517b62⟩

theorem row289_q161 : checked row289 labels289 (group00.getD 3 ⟨0,0,0,[],[]⟩) row289_q161_map=true := by decide +kernel
#print axioms row289_q161

def row289_q164_map : MapRow := ⟨0,3,7,9,0xa7b0c95863412⟩

theorem row289_q164 : checked row289 labels289 (group03.getD 4 ⟨0,0,0,[],[]⟩) row289_q164_map=true := by decide +kernel
#print axioms row289_q164

def row289_q165_map : MapRow := ⟨1,3,7,9,0x24653108ba97c⟩

theorem row289_q165 : checked row289 labels289 (group16.getD 11 ⟨0,0,0,[],[]⟩) row289_q165_map=true := by decide +kernel
#print axioms row289_q165

def row289_q167_map : MapRow := ⟨0,4,7,9,0xa7b0c95863412⟩

theorem row289_q167 : checked row289 labels289 (group02.getD 11 ⟨0,0,0,[],[]⟩) row289_q167_map=true := by decide +kernel
#print axioms row289_q167

def row289_q168_map : MapRow := ⟨1,4,7,9,0x30b84519ca762⟩

theorem row289_q168 : checked row289 labels289 (group21.getD 4 ⟨0,0,0,[],[]⟩) row289_q168_map=true := by decide +kernel
#print axioms row289_q168

def row289_q170_map : MapRow := ⟨3,4,7,9,0xb1ac987643520⟩

theorem row289_q170 : checked row289 labels289 (group21.getD 9 ⟨0,0,0,[],[]⟩) row289_q170_map=true := by decide +kernel
#print axioms row289_q170

def row289_q171_map : MapRow := ⟨0,5,7,9,0xa7b0c95863412⟩

theorem row289_q171 : checked row289 labels289 (group03.getD 2 ⟨0,0,0,[],[]⟩) row289_q171_map=true := by decide +kernel
#print axioms row289_q171

def row289_q172_map : MapRow := ⟨1,5,7,9,0xbc398754201a6⟩

theorem row289_q172 : checked row289 labels289 (group20.getD 9 ⟨0,0,0,[],[]⟩) row289_q172_map=true := by decide +kernel
#print axioms row289_q172

def row289_q174_map : MapRow := ⟨3,5,7,9,0xa6174025bc983⟩

theorem row289_q174 : checked row289 labels289 (group09.getD 7 ⟨0,0,0,[],[]⟩) row289_q174_map=true := by decide +kernel
#print axioms row289_q174

def row289_q176_map : MapRow := ⟨0,6,7,9,0xa7b0c95863412⟩

theorem row289_q176 : checked row289 labels289 (group03.getD 8 ⟨0,0,0,[],[]⟩) row289_q176_map=true := by decide +kernel
#print axioms row289_q176

def row289_q177_map : MapRow := ⟨1,6,7,9,0xb2389714c65a0⟩

theorem row289_q177 : checked row289 labels289 (group21.getD 2 ⟨0,0,0,[],[]⟩) row289_q177_map=true := by decide +kernel
#print axioms row289_q177

end Erdos132.QuartetShapeCertificate.TwoShape08
