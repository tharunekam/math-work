import lemmas.E1052Session9a73.Frontier
import PackedPathB3e8

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
open E1052Session9a73 H3ResidualF2f3

def cell : Nat := 0x7ff7ff7ff6beafffbffefed6ebd7a00fd7468fd4dfaec758ddeb0006ba8eeaf407f680df6ba03d7d5d7b5f47adf7dbef57fdac060ffad46dd5ed07a09b136ef5d5bea30103b5bab83a37d7dad6dd0075a0e8f7defb7efb7df77fffd5a36fbebaffadda0038e83f5d77abbf7feaedbd5daf401dadd07efd47efd5d400775b6eededfdf7ddfebfa80fabbdf7aeaf58000000e80003a0eb6bffedd5da3fed1b67bf63dfbf7bfef4f7efdeffbaffbfead7fbfd5d4076b741fbf51fbf575000007571efa3dfb7ffdfff7c75fdff77fdbffefc75fdff77fdbffefdff7bfd7ffd501f577bef5d5ffff5bfffeb63f5df7dfbfdfef5ffff51d7bb5e9d75befbdb7ef5ffff576eedebfbdfdb40001fbea0ea0eb68edbaf836d1dbaf8375bbbfa8e83bb6f50001df5007eb75d40075b41d06dbfabb76c75dbb76c0075b4636f576ed8ebb76ed831db6bfaeaebaef1bdf77d4000768fb5c0603d077abd737b5d63ed7bb7dfdeffffbfeffbfbfffefbfefeff7fffdff7fffdf57fdff6bd576babbfbebfec77b5ff5680e3bfd5ddfeaf6f41ffab53c7eaeef7aba0dd6eeaeeebd5b5dda00c75daf7fd5adf5fdfd1eef57f5fd6ffabfeaffefefffbfafbb77fb740001ebd6d1f57404eb47ebd6d1f575efbfd6fadf7a37f6bf5776bfb5001d76fbefabafab7ebfeffbfed5b63b4075b46d3ddef47d7d5bb5d776bdebbdaf7f7bdff6000c6bd8f6edb537b5b4007bd41d7f50103d1f5d1efbfbd7fdbb7dead004fdfb5efab41f1bf7abfffeaebffefefffb1bdef577affefeb7a3fd1803b1babfebf6edbeb5f51c76b7f7fb7f6dd7af6fefa3feadeb7f7dff6ffbd5a03e83eb5f7df6faeac1f7ea37ab7df6f7d5baf56fbaffaad000380307abaeb7b1f6aeeddeadd6fad07afb58ed63b5dbeb7ddf407a3adb5b5df7aeaeafbfffdbd5f6d39
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (WitegForest.makeConfig 10321 53 .sixHoles) root path code

def pathData : List Nat := [
  1, 0x1d13001, 0x1002101011, 0x121201011, 0x11101231201011, 0x10011102011,
  0x1021102011, 0x19031102011, 0x1030101302011, 0x1040101302011, 0x112302011, 0x101022302011,
  0x163001021, 0x130163101021, 0x12161201021, 0x10322201021, 0x11010160132201021, 0x110030160132201021,
  0x104201021, 0x1100b114201021, 0x13224201021, 0x19002034201021, 0x110134201021, 0x1234201021,
  0x10031010234201021, 0x104131010234201021, 0x130045201021, 0x1111050110301021, 0x111401021, 0x12033401021,
  0x111163401021, 0x131501021, 0x111122501021, 0x10111122501021, 0x1020212122501021, 0x11010601021,
  0x1120601021, 0x12220601021, 0x103320601021, 0x12011021601021, 0x102202021, 0x11232202021,
  0x1200b332202021, 0x1130033202021, 0x11014053202021, 0x15053202021, 0x100505053202021, 0x1150063202021,
  0x17001051063202021, 0x1021302021, 0x1700102302021, 0x121502021, 0x1310101171502021, 0x1a400201171502021,
  0x1700201171502021, 0x12c00201171502021, 0x117d00201171502021, 0x133f00201171502021, 0x1250301171502021, 0x110f0301171502021,
  0x1b2301171502021, 0x11021171502021, 0x121021171502021, 0x111152021171502021, 0x1372021171502021, 0x10254021171502021,
  0x111074021171502021, 0x1036021171502021, 0x112171502021, 0x12024171502021, 0x11044024171502021, 0x120036024171502021,
  0x1320602021, 0x14004130602021, 0x109014130602021, 0x10e014130602021, 0x13015130602021, 0x1f015130602021,
  0x1f011230602021, 0x103010330602021, 0x1700041330602021, 0x14310041330602021, 0x132510041330602021, 0x185610041330602021,
  0x143810041330602021, 0x165910041330602021, 0x112b10041330602021, 0x1210102330602021, 0x1502330602021, 0x1000101103330602021,
  0x11301101103330602021, 0x173501101103330602021, 0x113701101103330602021, 0x1000113330602021, 0x141113330602021, 0x121602021,
  0x14121602021, 0x103104121602021, 0x11225104121602021, 0x130020221602021, 0x10141602021, 0x1190011141602021,
  0x110212141602021, 0x11302602021, 0x1a00102402602021, 0x1510102402602021, 0x100104402602021, 0x1011101120502602021,
  0x10150502602021, 0x1021011060502602021, 0x1021130411060502602021, 0x161012060502602021, 0x13310160502602021, 0x170502602021,
  0x10412021, 0x1101121, 0x1031222121, 0x10304121, 0x1b20111304121, 0x1710121304121,
  0
]
def path (i : Nat) : Option E1052Session9a73.Path :=
  E1052SessionB3e8.PackedPath.decode (pathData.getD i 0)
def steps (i : Nat) : Nat := min (32 * i) 3837
def fuel (i : Nat) : Nat := steps (i + 1) - steps i
def check (i : Nat) : Bool :=
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut
    (fuel i) root (path i) (codeAt (steps i))
    (path (i + 1)) (codeAt (steps (i + 1)))
def Claims (first : Nat) : Nat → Prop
  | 0 => True
  | count + 1 => check first = true ∧ Claims (first + 1) count

theorem claims_preserve_frontier (first count : Nat) (h : Claims first count) :
    R (path first) (codeAt (steps first)) =
      R (path (first + count)) (codeAt (steps (first + count))) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    have step := checkCachedFrontierSegment_preserves_residual
      WitegSingleExceptions.filter 10321 53 .sixHoles cut (fuel first) root
      (path first) (codeAt (steps first))
      (path (first + 1)) (codeAt (steps (first + 1))) h.1
    exact step.trans (by
      simpa only [R, Nat.add_assoc, Nat.add_comm 1 count] using ih (first + 1) h.2)

#print axioms claims_preserve_frontier
end E1052SessionB3e8.Row841Compact
