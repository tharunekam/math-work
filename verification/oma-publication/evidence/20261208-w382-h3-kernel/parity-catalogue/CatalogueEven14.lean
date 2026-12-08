module
prelude
public import H3ParityWords
import all H3ParityWords
import all H3ProfileSound
import all H3StructuralLeft
public section
@[expose] section
namespace OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue.Even14
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option exponentiation.threshold 16777216
set_option pp.width 1000

def blockGroup0 : List Nat := [
    words 0 12 0 0x37c0184020003d036a012c801a0b0292b080002a201a664000c6b000c59a40000c30043010000586000e2f2a0000d94016cc34000150a003ee4b200001b81254402dcd1c400000].flatten

def decoded : List Nat := [blockGroup0].flatten

theorem decoded_count : decoded.length = 12 := by decide +kernel

theorem complete : validMasks 23 14 = SparseEnumeration.sparseListed decoded := by decide +kernel

theorem covers {s : Nat → Bool} (free : Free s 23) (size : count s 0 23 = 14) :
    mask s 0 23 ∈ decoded := by
  apply SparseEnumeration.mem_of_sparse
  rw [←complete]
  exact valid_member free size

end OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue.Even14
end
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue.Even14.decoded_count
#print axioms OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue.Even14.complete
#print axioms OMA.Erdos142P23.FourTermInterval.PortableLeft.ParityCatalogue.Even14.covers
