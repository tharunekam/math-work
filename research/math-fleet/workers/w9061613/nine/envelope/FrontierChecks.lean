import FrontierDictionary
import FrontierPaths

namespace PentominoOrdinaryFrontier

def certifiedBucket (b : Nat) : Bool :=
  (bucket b).all (validEntry 15 8209 bucket) && (bucket b).all (validSeams 15 8209 bucket)

def block (b : Nat) : Bool :=
  (List.range 16).all (fun j => certifiedBucket (16*b+j))

theorem dictionary_certificates
    (checked : ∀ b<514, block b=true) :
    (∀ i<8209, (bucket i).all (validEntry 15 8209 bucket)=true) ∧
    (∀ i<8209, (bucket i).all (validSeams 15 8209 bucket)=true) := by
  have each : ∀ i<8209, certifiedBucket i=true := by
    intro i hi
    have hb : i/16<514 := by omega
    have hj : i%16∈List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have good := List.all_eq_true.mp (checked (i/16) hb) (i%16) hj
    have same : 16*(i/16)+i%16=i := by omega
    simpa only [same] using good
  constructor
  · intro i hi
    exact (Bool.and_eq_true_iff.mp (each i hi)).1
  · intro i hi
    exact (Bool.and_eq_true_iff.mp (each i hi)).2

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem origin_all : (List.range 4).all
    (fun p => (labels bucket 8209 0).testBit (phase p 0))=true := by decide +kernel

theorem origin {p : Nat} (hp : p<4) :
    (labels bucket 8209 0).testBit (phase p 0)=true :=
  List.all_eq_true.mp origin_all p (List.mem_range.mpr hp)

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.dictionary_certificates
#print axioms PentominoOrdinaryFrontier.origin
