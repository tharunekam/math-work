import lemmas.E1052Session9a73.Frontier
import PackedPathB3e8

/- Exact original row841 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row841

open E1052SessionB3e8.PackedPath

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

def path000 : Option E1052Session9a73.Path := decode 1
def path001 : Option E1052Session9a73.Path := decode 0x1d13001
def path002 : Option E1052Session9a73.Path := decode 0x1002101011
def path003 : Option E1052Session9a73.Path := decode 0x121201011
def path004 : Option E1052Session9a73.Path := decode 0x11101231201011
def path005 : Option E1052Session9a73.Path := decode 0x10011102011
def path006 : Option E1052Session9a73.Path := decode 0x1021102011
def path007 : Option E1052Session9a73.Path := decode 0x19031102011
def path008 : Option E1052Session9a73.Path := decode 0x1030101302011
def path009 : Option E1052Session9a73.Path := decode 0x1040101302011
def path010 : Option E1052Session9a73.Path := decode 0x112302011
def path011 : Option E1052Session9a73.Path := decode 0x101022302011
def path012 : Option E1052Session9a73.Path := decode 0x163001021
def path013 : Option E1052Session9a73.Path := decode 0x130163101021
def path014 : Option E1052Session9a73.Path := decode 0x12161201021
def path015 : Option E1052Session9a73.Path := decode 0x10322201021
def path016 : Option E1052Session9a73.Path := decode 0x11010160132201021
def path017 : Option E1052Session9a73.Path := decode 0x110030160132201021
def path018 : Option E1052Session9a73.Path := decode 0x104201021
def path019 : Option E1052Session9a73.Path := decode 0x1100b114201021
def path020 : Option E1052Session9a73.Path := decode 0x13224201021
def path021 : Option E1052Session9a73.Path := decode 0x19002034201021
def path022 : Option E1052Session9a73.Path := decode 0x110134201021
def path023 : Option E1052Session9a73.Path := decode 0x1234201021
def path024 : Option E1052Session9a73.Path := decode 0x10031010234201021
def path025 : Option E1052Session9a73.Path := decode 0x104131010234201021
def path026 : Option E1052Session9a73.Path := decode 0x130045201021
def path027 : Option E1052Session9a73.Path := decode 0x1111050110301021
def path028 : Option E1052Session9a73.Path := decode 0x111401021
def path029 : Option E1052Session9a73.Path := decode 0x12033401021
def path030 : Option E1052Session9a73.Path := decode 0x111163401021
def path031 : Option E1052Session9a73.Path := decode 0x131501021
def path032 : Option E1052Session9a73.Path := decode 0x111122501021
def path033 : Option E1052Session9a73.Path := decode 0x10111122501021
def path034 : Option E1052Session9a73.Path := decode 0x1020212122501021
def path035 : Option E1052Session9a73.Path := decode 0x11010601021
def path036 : Option E1052Session9a73.Path := decode 0x1120601021
def path037 : Option E1052Session9a73.Path := decode 0x12220601021
def path038 : Option E1052Session9a73.Path := decode 0x103320601021
def path039 : Option E1052Session9a73.Path := decode 0x12011021601021
def path040 : Option E1052Session9a73.Path := decode 0x102202021
def path041 : Option E1052Session9a73.Path := decode 0x11232202021
def path042 : Option E1052Session9a73.Path := decode 0x1200b332202021
def path043 : Option E1052Session9a73.Path := decode 0x1130033202021
def path044 : Option E1052Session9a73.Path := decode 0x11014053202021
def path045 : Option E1052Session9a73.Path := decode 0x15053202021
def path046 : Option E1052Session9a73.Path := decode 0x100505053202021
def path047 : Option E1052Session9a73.Path := decode 0x1150063202021
def path048 : Option E1052Session9a73.Path := decode 0x17001051063202021
def path049 : Option E1052Session9a73.Path := decode 0x1021302021
def path050 : Option E1052Session9a73.Path := decode 0x1700102302021
def path051 : Option E1052Session9a73.Path := decode 0x121502021
def path052 : Option E1052Session9a73.Path := decode 0x1310101171502021
def path053 : Option E1052Session9a73.Path := decode 0x1a400201171502021
def path054 : Option E1052Session9a73.Path := decode 0x1700201171502021
def path055 : Option E1052Session9a73.Path := decode 0x12c00201171502021
def path056 : Option E1052Session9a73.Path := decode 0x117d00201171502021
def path057 : Option E1052Session9a73.Path := decode 0x133f00201171502021
def path058 : Option E1052Session9a73.Path := decode 0x1250301171502021
def path059 : Option E1052Session9a73.Path := decode 0x110f0301171502021
def path060 : Option E1052Session9a73.Path := decode 0x1b2301171502021
def path061 : Option E1052Session9a73.Path := decode 0x11021171502021
def path062 : Option E1052Session9a73.Path := decode 0x121021171502021
def path063 : Option E1052Session9a73.Path := decode 0x111152021171502021
def path064 : Option E1052Session9a73.Path := decode 0x1372021171502021
def path065 : Option E1052Session9a73.Path := decode 0x10254021171502021
def path066 : Option E1052Session9a73.Path := decode 0x111074021171502021
def path067 : Option E1052Session9a73.Path := decode 0x1036021171502021
def path068 : Option E1052Session9a73.Path := decode 0x112171502021
def path069 : Option E1052Session9a73.Path := decode 0x12024171502021
def path070 : Option E1052Session9a73.Path := decode 0x11044024171502021
def path071 : Option E1052Session9a73.Path := decode 0x120036024171502021
def path072 : Option E1052Session9a73.Path := decode 0x1320602021
def path073 : Option E1052Session9a73.Path := decode 0x14004130602021
def path074 : Option E1052Session9a73.Path := decode 0x109014130602021
def path075 : Option E1052Session9a73.Path := decode 0x10e014130602021
def path076 : Option E1052Session9a73.Path := decode 0x13015130602021
def path077 : Option E1052Session9a73.Path := decode 0x1f015130602021
def path078 : Option E1052Session9a73.Path := decode 0x1f011230602021
def path079 : Option E1052Session9a73.Path := decode 0x103010330602021
def path080 : Option E1052Session9a73.Path := decode 0x1700041330602021
def path081 : Option E1052Session9a73.Path := decode 0x14310041330602021
def path082 : Option E1052Session9a73.Path := decode 0x132510041330602021
def path083 : Option E1052Session9a73.Path := decode 0x185610041330602021
def path084 : Option E1052Session9a73.Path := decode 0x143810041330602021
def path085 : Option E1052Session9a73.Path := decode 0x165910041330602021
def path086 : Option E1052Session9a73.Path := decode 0x112b10041330602021
def path087 : Option E1052Session9a73.Path := decode 0x1210102330602021
def path088 : Option E1052Session9a73.Path := decode 0x1502330602021
def path089 : Option E1052Session9a73.Path := decode 0x1000101103330602021
def path090 : Option E1052Session9a73.Path := decode 0x11301101103330602021
def path091 : Option E1052Session9a73.Path := decode 0x173501101103330602021
def path092 : Option E1052Session9a73.Path := decode 0x113701101103330602021
def path093 : Option E1052Session9a73.Path := decode 0x1000113330602021
def path094 : Option E1052Session9a73.Path := decode 0x141113330602021
def path095 : Option E1052Session9a73.Path := decode 0x121602021
def path096 : Option E1052Session9a73.Path := decode 0x14121602021
def path097 : Option E1052Session9a73.Path := decode 0x103104121602021
def path098 : Option E1052Session9a73.Path := decode 0x11225104121602021
def path099 : Option E1052Session9a73.Path := decode 0x130020221602021
def path100 : Option E1052Session9a73.Path := decode 0x10141602021
def path101 : Option E1052Session9a73.Path := decode 0x1190011141602021
def path102 : Option E1052Session9a73.Path := decode 0x110212141602021
def path103 : Option E1052Session9a73.Path := decode 0x11302602021
def path104 : Option E1052Session9a73.Path := decode 0x1a00102402602021
def path105 : Option E1052Session9a73.Path := decode 0x1510102402602021
def path106 : Option E1052Session9a73.Path := decode 0x100104402602021
def path107 : Option E1052Session9a73.Path := decode 0x1011101120502602021
def path108 : Option E1052Session9a73.Path := decode 0x10150502602021
def path109 : Option E1052Session9a73.Path := decode 0x1021011060502602021
def path110 : Option E1052Session9a73.Path := decode 0x1021130411060502602021
def path111 : Option E1052Session9a73.Path := decode 0x161012060502602021
def path112 : Option E1052Session9a73.Path := decode 0x13310160502602021
def path113 : Option E1052Session9a73.Path := decode 0x170502602021
def path114 : Option E1052Session9a73.Path := decode 0x10412021
def path115 : Option E1052Session9a73.Path := decode 0x1101121
def path116 : Option E1052Session9a73.Path := decode 0x1031222121
def path117 : Option E1052Session9a73.Path := decode 0x10304121
def path118 : Option E1052Session9a73.Path := decode 0x1b20111304121
def path119 : Option E1052Session9a73.Path := decode 0x1710121304121
def path120 : Option E1052Session9a73.Path := decode 0

end E1052Session9a73.Row841
