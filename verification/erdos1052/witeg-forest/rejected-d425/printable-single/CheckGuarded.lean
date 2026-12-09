import WitegPrintableLayout
import WitegDyadicSingle
namespace WitegPrintableSingle
open WitegForest WitegPrintableRows WitegRejectedCover

def test (mode : Mode) (w : Nat) (stream : String) : Bool :=
  match unpack stream with
  | none => false
  | some (cut,code) => WitegDyadicSingle.run WitegSingleExceptions.filter w 53 mode (2^cut) code

theorem single (mode : Mode) (w : Nat) (stream : String) (h : test mode w stream = true) :
    (searchMode w 53 mode).unresolved = 0 := by
  unfold test at h
  split at h
  · contradiction
  · exact WitegDyadicSingle.guarded_sound _ _ _ _ _ h

#print axioms single
end WitegPrintableSingle
