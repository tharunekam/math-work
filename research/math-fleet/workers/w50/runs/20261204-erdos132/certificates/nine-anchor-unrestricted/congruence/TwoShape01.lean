import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape01
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q21_map : MapRow := ⟨1,2,4,6,0x1b75c904362a8⟩

theorem row289_q21 : checked row289 labels289 (group08.getD 10 ⟨0,0,0,[],[]⟩) row289_q21_map=true := by decide +kernel
#print axioms row289_q21

def row289_q25_map : MapRow := ⟨0,1,5,6,0xa0895734b261c⟩

theorem row289_q25 : checked row289 labels289 (group06.getD 0 ⟨0,0,0,[],[]⟩) row289_q25_map=true := by decide +kernel
#print axioms row289_q25

def row289_q26_map : MapRow := ⟨0,2,5,6,0x3c4789a61b502⟩

theorem row289_q26 : checked row289 labels289 (group11.getD 2 ⟨0,0,0,[],[]⟩) row289_q26_map=true := by decide +kernel
#print axioms row289_q26

def row289_q27_map : MapRow := ⟨1,2,5,6,0x7b109c52864a3⟩

theorem row289_q27 : checked row289 labels289 (group08.getD 10 ⟨0,0,0,[],[]⟩) row289_q27_map=true := by decide +kernel
#print axioms row289_q27

def row289_q35_map : MapRow := ⟨0,1,2,7,0x3a904c8517b62⟩

theorem row289_q35 : checked row289 labels289 (group00.getD 6 ⟨0,0,0,[],[]⟩) row289_q35_map=true := by decide +kernel
#print axioms row289_q35

def row289_q36_map : MapRow := ⟨0,1,3,7,0x7ac0b95863412⟩

theorem row289_q36 : checked row289 labels289 (group00.getD 7 ⟨0,0,0,[],[]⟩) row289_q36_map=true := by decide +kernel
#print axioms row289_q36

def row289_q37_map : MapRow := ⟨0,2,3,7,0x7ba0c95863412⟩

theorem row289_q37 : checked row289 labels289 (group01.getD 9 ⟨0,0,0,[],[]⟩) row289_q37_map=true := by decide +kernel
#print axioms row289_q37

def row289_q38_map : MapRow := ⟨1,2,3,7,0xc371945ab826⟩

theorem row289_q38 : checked row289 labels289 (group20.getD 7 ⟨0,0,0,[],[]⟩) row289_q38_map=true := by decide +kernel
#print axioms row289_q38

def row289_q39_map : MapRow := ⟨0,1,4,7,0x7ac0b95863412⟩

theorem row289_q39 : checked row289 labels289 (group00.getD 3 ⟨0,0,0,[],[]⟩) row289_q39_map=true := by decide +kernel
#print axioms row289_q39

def row289_q40_map : MapRow := ⟨0,2,4,7,0x7ba0c95863412⟩

theorem row289_q40 : checked row289 labels289 (group01.getD 4 ⟨0,0,0,[],[]⟩) row289_q40_map=true := by decide +kernel
#print axioms row289_q40

def row289_q41_map : MapRow := ⟨1,2,4,7,0xb371945ac826⟩

theorem row289_q41 : checked row289 labels289 (group20.getD 9 ⟨0,0,0,[],[]⟩) row289_q41_map=true := by decide +kernel
#print axioms row289_q41

def row289_q42_map : MapRow := ⟨0,3,4,7,0x7ba0c95863412⟩

theorem row289_q42 : checked row289 labels289 (group00.getD 10 ⟨0,0,0,[],[]⟩) row289_q42_map=true := by decide +kernel
#print axioms row289_q42

end Erdos132.QuartetShapeCertificate.TwoShape01
