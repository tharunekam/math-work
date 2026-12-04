import VegaC11Context
import CompactAffineLeaf
namespace W22Vega13.C11.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → Policy t0.length := ![PolicyRadix.policy f 45 0x101010001010001052a0421031e031c041a0317031404130111270f040e020d551901290203010100007cb902,PolicyRadix.policy f 41 0x10000010001000001290205270121011b011a0115021201110a10010f020d1915030103c702]
def pts : List (ProductTerm t0.length) := [(1960,4,40),(0x501ac,7,10),(70777,7,12),(89738,7,14),(3326,7,38),(4088,8,34),(70777,10,11),(10968,10,14),(78770,10,16),(3326,10,38),(28975,11,20),(41130,11,29),(68900,11,36),(41130,12,24),(28975,12,27),(1167,13,44),(7876,14,14),(67146,14,35),(28202,14,36),(94,14,38),(2859,14,42),(764,14,44),(43466,15,34),(28971,15,36),(679,15,38),(9,15,40),(1797,15,44),(52727,16,35),(5518,16,36),(540,16,38),(18068,16,41),(7045,16,42),(180,16,43),(482,16,44),(586,17,44),(29115,19,41),(6129,20,24),(10544,20,25),(9959,20,27),(519,20,30),(52,20,38),(585,20,44),(11230,21,34),(51287,21,36),(76,21,40),(924,21,44),(88,22,40),(10518,23,34),(90355,24,35),(15857,24,36),(51920,25,35),(658,25,40),(45896,26,36),(201,26,40),(838,26,44),(9013,27,29),(6741,27,32),(58158,27,34),(21480,27,36),(813,27,38),(165,27,40),(1373,27,44),(838,28,44),(920,29,30),(42075,30,36),(898,30,44),(37366,31,34),(859,32,40),(616,34,38),(3642,34,39),(246,34,40),(10199,35,36),(87,35,40),(74249,35,41),(186,35,44),(1614,36,38),(1,38,40),(24,38,43),(2912,40,42),(13,40,43)]
def sqs : List (SquareTerm 13) := [(51597,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(54036,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(51597,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(26576,![0,0,0,0,0,0,1,-1,0,0,0,0,0]),(64365,![0,0,0,0,0,0,1,0,0,0,-1,0,0]),(31845,![0,0,0,0,0,1,0,-1,0,0,0,0,0]),(48092,![0,0,0,0,0,1,0,0,0,0,-1,0,0]),(31504,![0,0,1,-1,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 4
def width : ℕ := 40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
#print axioms conclusion
end W22Vega13.C11.N0
