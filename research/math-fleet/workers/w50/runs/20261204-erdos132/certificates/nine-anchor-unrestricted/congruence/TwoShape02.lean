import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape02
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q43_map : MapRow := ⟨1,3,4,7,0x6b375841a29c0⟩

theorem row289_q43 : checked row289 labels289 (group21.getD 2 ⟨0,0,0,[],[]⟩) row289_q43_map=true := by decide +kernel
#print axioms row289_q43

def row289_q44_map : MapRow := ⟨2,3,4,7,0x1abc987643520⟩

theorem row289_q44 : checked row289 labels289 (group21.getD 8 ⟨0,0,0,[],[]⟩) row289_q44_map=true := by decide +kernel
#print axioms row289_q44

def row289_q45_map : MapRow := ⟨0,1,5,7,0x7ac0b95863412⟩

theorem row289_q45 : checked row289 labels289 (group00.getD 6 ⟨0,0,0,[],[]⟩) row289_q45_map=true := by decide +kernel
#print axioms row289_q45

def row289_q46_map : MapRow := ⟨0,2,5,7,0x7ba0c95863412⟩

theorem row289_q46 : checked row289 labels289 (group01.getD 7 ⟨0,0,0,[],[]⟩) row289_q46_map=true := by decide +kernel
#print axioms row289_q46

def row289_q47_map : MapRow := ⟨1,2,5,7,0x78290c31b46a5⟩

theorem row289_q47 : checked row289 labels289 (group09.getD 2 ⟨0,0,0,[],[]⟩) row289_q47_map=true := by decide +kernel
#print axioms row289_q47

def row289_q48_map : MapRow := ⟨0,3,5,7,0x7ba0c95863412⟩

theorem row289_q48 : checked row289 labels289 (group01.getD 1 ⟨0,0,0,[],[]⟩) row289_q48_map=true := by decide +kernel
#print axioms row289_q48

def row289_q49_map : MapRow := ⟨1,3,5,7,0x617c4025ab983⟩

theorem row289_q49 : checked row289 labels289 (group08.getD 9 ⟨0,0,0,[],[]⟩) row289_q49_map=true := by decide +kernel
#print axioms row289_q49

def row289_q50_map : MapRow := ⟨2,3,5,7,0x617b4025ac983⟩

theorem row289_q50 : checked row289 labels289 (group09.getD 0 ⟨0,0,0,[],[]⟩) row289_q50_map=true := by decide +kernel
#print axioms row289_q50

def row289_q55_map : MapRow := ⟨0,1,6,7,0x3a904c8517b62⟩

theorem row289_q55 : checked row289 labels289 (group00.getD 7 ⟨0,0,0,[],[]⟩) row289_q55_map=true := by decide +kernel
#print axioms row289_q55

def row289_q56_map : MapRow := ⟨0,2,6,7,0x7ab0c95863412⟩

theorem row289_q56 : checked row289 labels289 (group02.getD 6 ⟨0,0,0,[],[]⟩) row289_q56_map=true := by decide +kernel
#print axioms row289_q56

def row289_q57_map : MapRow := ⟨1,2,6,7,0xb7109c52864a3⟩

theorem row289_q57 : checked row289 labels289 (group08.getD 9 ⟨0,0,0,[],[]⟩) row289_q57_map=true := by decide +kernel
#print axioms row289_q57

def row289_q61_map : MapRow := ⟨0,4,6,7,0x7ab0c95863412⟩

theorem row289_q61 : checked row289 labels289 (group02.getD 1 ⟨0,0,0,[],[]⟩) row289_q61_map=true := by decide +kernel
#print axioms row289_q61

end Erdos132.QuartetShapeCertificate.TwoShape02
