import lemmas.E1052Session9a73.Frontier

/- Exact original row716 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row716

def cell : Nat := 0x3ded7dac0007d01d776f7adef50776c6baef7df504ddafaf7b5f7d7db5f575007f5e8f5ebabfeffbfed5d5d6376800e8306fad6d6ddbbd6dddaeb600ea3a35d77f8d777bdd6ff7fd5fdfd5ff7fd6ba8d80003b5da00df51bb5d06f477abeb1bd7d6fadbeb7faffbd5a0063dafabbd7bebdf5f7bed7d6bdadeedff68ef58ea3ddb5baf7af7bb7fdbec7beef7d5a3ed75fedbab5b30
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 20149 53 .ordinary).tailCap
      (WitegDyadicFast.fastTable 20149 53 cut))
    (WitegForest.makeConfig 20149 53 .ordinary) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,1),(1,0),(1,1),(1,0)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,0)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,2),(1,1),(1,1),(1,0),(1,3),(1,1)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,2)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,1),(1,3),(1,0),(1,2),(1,0),(1,2),(1,3),(1,0)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,1),(1,3),(1,0),(1,2),(1,0),(1,3),(1,3)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,3),(1,1),(1,0),(1,0),(1,3),(1,0)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,3),(1,1),(1,0),(1,1),(1,1),(1,1),(1,1),(1,0),(1,1)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,3),(1,1),(1,0),(1,1),(1,1),(1,5),(1,0),(1,0),(1,2)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,2),(1,3),(1,1),(1,0),(1,3),(1,1),(1,0),(1,1),(1,2),(1,2),(1,0),(1,0),(1,2)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,1)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1),(1,0),(1,0),(1,1)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1),(1,1),(1,0),(1,1),(1,7),(1,0)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1),(1,1),(1,0),(1,3),(1,7),(1,0)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1),(1,1),(1,1)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1),(1,1),(1,1),(1,0),(1,6),(1,1),(1,1),(1,0),(1,0)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,0),(1,1)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,1),(1,0),(1,0),(1,2),(1,1)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,0),(1,2)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,1),(1,0),(1,1)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,1),(1,0),(1,3),(1,0),(1,3),(1,0),(1,1)]
def path023 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,2),(1,0),(1,2),(1,3),(1,0)]
def path024 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,4),(1,0),(1,1)]
def path025 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,4),(1,2)]
def path026 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row716
