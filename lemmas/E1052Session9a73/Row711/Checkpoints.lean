import lemmas.E1052Session9a73.Frontier

/- Exact original row711 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row711

def cell : Nat := 0x7bddafb5803ed75838fab5bac7d6bd6831baeb5d5f57d5b401f55aebbb506b746b75afadd5d6bd6ebbb5bfd6b6dbbb5f5077beafb6d7680368ffbfed5d6d1f5efab407af5faff57dbaff56ebd6bb5ddadbfed0018eafbd5d6fad7adebedf6d01ff5eae80fd7fd47db5ff5aeb7577bebbeaf7aeedeef6ebfedf60fd6b75ddb5df77bead075768ef41bab7daf57afdf5bab5b30
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 8573 53 .ordinary).tailCap
      (WitegDyadicFast.fastTable 8573 53 cut))
    (WitegForest.makeConfig 8573 53 .ordinary) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,1),(1,1),(1,7),(1,0)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,1),(1,1),(1,7),(1,0),(1,1),(1,3)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,3),(1,2),(1,0)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,3),(1,3),(1,2),(1,0),(1,1),(1,3),(1,1),(1,1),(1,0),(1,1),(1,0),(1,3)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,2)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,0),(1,1),(1,0)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,0),(1,1),(1,3),(1,0),(1,1),(1,1),(1,1),(1,0),(1,1),(1,0),(1,1)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,1),(1,1),(1,0),(1,1)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,2),(1,0),(1,0)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,2),(1,0),(1,3),(1,0),(1,3),(1,1),(1,0),(1,3),(1,0),(1,1),(1,0),(1,0)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,2),(1,1)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,2),(1,0),(1,1),(1,1)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,0),(1,2),(1,1),(1,0)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,0),(1,3),(1,1)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,2)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,0),(1,2),(1,1),(1,1)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,0),(1,3),(1,1),(1,1),(1,1),(1,1),(1,0),(1,1),(1,0),(1,1)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,0),(1,3),(1,1),(1,2),(1,0),(1,3),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,0)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,0),(1,3),(1,1),(1,2),(1,1),(1,1),(1,0),(1,2),(1,0),(1,1)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,0),(1,3),(1,1),(1,2),(1,1),(1,2),(1,0),(1,0),(1,3),(1,1),(1,0),(1,1),(1,0),(1,0),(1,0),(1,3)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,2),(1,1),(1,0),(1,1)]
def path023 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,0),(1,1),(1,1)]
def path024 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,2),(1,2),(1,0)]
def path025 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,1),(1,3),(1,0)]
def path026 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row711
