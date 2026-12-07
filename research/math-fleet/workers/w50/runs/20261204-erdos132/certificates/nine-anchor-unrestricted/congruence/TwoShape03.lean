import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape03
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q62_map : MapRow := ⟨1,4,6,7,0xa6219580743bc⟩

theorem row289_q62 : checked row289 labels289 (group16.getD 11 ⟨0,0,0,[],[]⟩) row289_q62_map=true := by decide +kernel
#print axioms row289_q62

def row289_q63_map : MapRow := ⟨2,4,6,7,0xc4219583760ba⟩

theorem row289_q63 : checked row289 labels289 (group15.getD 8 ⟨0,0,0,[],[]⟩) row289_q63_map=true := by decide +kernel
#print axioms row289_q63

def row289_q65_map : MapRow := ⟨0,5,6,7,0x7ab0c95863412⟩

theorem row289_q65 : checked row289 labels289 (group02.getD 4 ⟨0,0,0,[],[]⟩) row289_q65_map=true := by decide +kernel
#print axioms row289_q65

def row289_q66_map : MapRow := ⟨1,5,6,7,0xbc398754201a6⟩

theorem row289_q66 : checked row289 labels289 (group20.getD 7 ⟨0,0,0,[],[]⟩) row289_q66_map=true := by decide +kernel
#print axioms row289_q66

def row289_q67_map : MapRow := ⟨2,5,6,7,0x4b286913a70c5⟩

theorem row289_q67 : checked row289 labels289 (group09.getD 5 ⟨0,0,0,[],[]⟩) row289_q67_map=true := by decide +kernel
#print axioms row289_q67

def row289_q70_map : MapRow := ⟨0,1,2,8,0x3a80c49b27561⟩

theorem row289_q70 : checked row289 labels289 (group00.getD 7 ⟨0,0,0,[],[]⟩) row289_q70_map=true := by decide +kernel
#print axioms row289_q70

def row289_q71_map : MapRow := ⟨0,1,3,8,0x3a80c49b27561⟩

theorem row289_q71 : checked row289 labels289 (group00.getD 3 ⟨0,0,0,[],[]⟩) row289_q71_map=true := by decide +kernel
#print axioms row289_q71

def row289_q72_map : MapRow := ⟨0,2,3,8,0x3ba964871c520⟩

theorem row289_q72 : checked row289 labels289 (group19.getD 1 ⟨0,0,0,[],[]⟩) row289_q72_map=true := by decide +kernel
#print axioms row289_q72

def row289_q73_map : MapRow := ⟨1,2,3,8,0x2b317985064ac⟩

theorem row289_q73 : checked row289 labels289 (group21.getD 2 ⟨0,0,0,[],[]⟩) row289_q73_map=true := by decide +kernel
#print axioms row289_q73

def row289_q74_map : MapRow := ⟨0,1,4,8,0x7a509bc423816⟩

theorem row289_q74 : checked row289 labels289 (group00.getD 6 ⟨0,0,0,[],[]⟩) row289_q74_map=true := by decide +kernel
#print axioms row289_q74

def row289_q75_map : MapRow := ⟨0,2,4,8,0x3ba964871c520⟩

theorem row289_q75 : checked row289 labels289 (group19.getD 2 ⟨0,0,0,[],[]⟩) row289_q75_map=true := by decide +kernel
#print axioms row289_q75

def row289_q76_map : MapRow := ⟨1,2,4,8,0xb3c57891604a2⟩

theorem row289_q76 : checked row289 labels289 (group20.getD 7 ⟨0,0,0,[],[]⟩) row289_q76_map=true := by decide +kernel
#print axioms row289_q76

end Erdos132.QuartetShapeCertificate.TwoShape03
