import EnvelopeBounds

namespace W866.RulerEnvelope

open W866.SidonCrops

def exceptions : Finset ℕ := {115, 116, 141, 201, 213}
def gainAt (m : ℕ) : ℕ := if m ∈ exceptions then 4 else 5

end W866.RulerEnvelope
