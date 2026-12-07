import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape04
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q77_map : MapRow := ⟨0,3,4,8,0x3ab964871c520⟩

theorem row289_q77 : checked row289 labels289 (group19.getD 0 ⟨0,0,0,[],[]⟩) row289_q77_map=true := by decide +kernel
#print axioms row289_q77

def row289_q78_map : MapRow := ⟨1,3,4,8,0xc3b57891604a2⟩

theorem row289_q78 : checked row289 labels289 (group20.getD 9 ⟨0,0,0,[],[]⟩) row289_q78_map=true := by decide +kernel
#print axioms row289_q78

def row289_q79_map : MapRow := ⟨2,3,4,8,0x5abc869723140⟩

theorem row289_q79 : checked row289 labels289 (group25.getD 8 ⟨0,0,0,[],[]⟩) row289_q79_map=true := by decide +kernel
#print axioms row289_q79

def row289_q80_map : MapRow := ⟨0,1,5,8,0x7a509bc423816⟩

theorem row289_q80 : checked row289 labels289 (group00.getD 3 ⟨0,0,0,[],[]⟩) row289_q80_map=true := by decide +kernel
#print axioms row289_q80

def row289_q81_map : MapRow := ⟨0,2,5,8,0xa0c97846b2513⟩

theorem row289_q81 : checked row289 labels289 (group16.getD 2 ⟨0,0,0,[],[]⟩) row289_q81_map=true := by decide +kernel
#print axioms row289_q81

def row289_q82_map : MapRow := ⟨1,2,5,8,0xa2685913c40b7⟩

theorem row289_q82 : checked row289 labels289 (group16.getD 11 ⟨0,0,0,[],[]⟩) row289_q82_map=true := by decide +kernel
#print axioms row289_q82

def row289_q83_map : MapRow := ⟨0,3,5,8,0xa0c97846b2513⟩

theorem row289_q83 : checked row289 labels289 (group16.getD 3 ⟨0,0,0,[],[]⟩) row289_q83_map=true := by decide +kernel
#print axioms row289_q83

def row289_q84_map : MapRow := ⟨1,3,5,8,0xa3b98754201c6⟩

theorem row289_q84 : checked row289 labels289 (group21.getD 4 ⟨0,0,0,[],[]⟩) row289_q84_map=true := by decide +kernel
#print axioms row289_q84

def row289_q85_map : MapRow := ⟨2,3,5,8,0x40a38695271bc⟩

theorem row289_q85 : checked row289 labels289 (group25.getD 3 ⟨0,0,0,[],[]⟩) row289_q85_map=true := by decide +kernel
#print axioms row289_q85

def row289_q90_map : MapRow := ⟨0,1,6,8,0x3a80c49b27561⟩

theorem row289_q90 : checked row289 labels289 (group00.getD 6 ⟨0,0,0,[],[]⟩) row289_q90_map=true := by decide +kernel
#print axioms row289_q90

def row289_q91_map : MapRow := ⟨0,2,6,8,0xc34789a61b502⟩

theorem row289_q91 : checked row289 labels289 (group11.getD 1 ⟨0,0,0,[],[]⟩) row289_q91_map=true := by decide +kernel
#print axioms row289_q91

def row289_q92_map : MapRow := ⟨1,2,6,8,0xb175c904362a8⟩

theorem row289_q92 : checked row289 labels289 (group08.getD 9 ⟨0,0,0,[],[]⟩) row289_q92_map=true := by decide +kernel
#print axioms row289_q92

end Erdos132.QuartetShapeCertificate.TwoShape04
