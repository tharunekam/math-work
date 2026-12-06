import FrontSignatureBase

namespace Green17FrontSignatures
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def entries35 : List Entry := [
  ⟨[8,25,38,48,59,61,77,82,99,100,111,128],19313,1788,7672,26158⟩]

theorem data35 : entries35.all (fun x=>decide (Valid x))=true := by decide +kernel
end Green17FrontSignatures
