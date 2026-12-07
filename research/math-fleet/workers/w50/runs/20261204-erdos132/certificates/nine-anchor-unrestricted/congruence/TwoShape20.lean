import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape20
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row489_q637_map : MapRow := ⟨1,7,10,12,0x1cb8974563a02⟩

theorem row489_q637 : checked row489 labels489 (group19.getD 6 ⟨0,0,0,[],[]⟩) row489_q637_map=true := by decide +kernel
#print axioms row489_q637

def row489_q638_map : MapRow := ⟨2,7,10,12,0x3c2594a678b10⟩

theorem row489_q638 : checked row489 labels489 (group18.getD 6 ⟨0,0,0,[],[]⟩) row489_q638_map=true := by decide +kernel
#print axioms row489_q638

def row489_q639_map : MapRow := ⟨3,7,10,12,0x24b198765c0a3⟩

theorem row489_q639 : checked row489 labels489 (group24.getD 9 ⟨0,0,0,[],[]⟩) row489_q639_map=true := by decide +kernel
#print axioms row489_q639

def row489_q643_map : MapRow := ⟨0,8,10,12,0xa25794863c1b⟩

theorem row489_q643 : checked row489 labels489 (group13.getD 9 ⟨0,0,0,[],[]⟩) row489_q643_map=true := by decide +kernel
#print axioms row489_q643

def row489_q644_map : MapRow := ⟨1,8,10,12,0x1b29856c73a04⟩

theorem row489_q644 : checked row489 labels489 (group06.getD 10 ⟨0,0,0,[],[]⟩) row489_q644_map=true := by decide +kernel
#print axioms row489_q644

def row489_q646_map : MapRow := ⟨3,8,10,12,0xa43c8790526b1⟩

theorem row489_q646 : checked row489 labels489 (group21.getD 5 ⟨0,0,0,[],[]⟩) row489_q646_map=true := by decide +kernel
#print axioms row489_q646

end Erdos132.QuartetShapeCertificate.TwoShape20
