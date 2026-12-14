import lemmas.E1052Session9a73.Frontier

/- Exact original row692 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row692

def cell : Nat := 0x1da3740010ed6dbaebad6d7d5f5001f6badba026eadd77ab6b6b6b6d756d8377add7beb475b46ebdfbf7af577603ddac07d68dbb5dd76bdd76bdf7df6f51db44c7d4777df6bedfd5add6eafff56d7abaa4d7d5aebf6bd5d5bea3ada3aed6bafbfd7bebdf57bd7adf6fbefaf5edde3eaf5aed1babbbdef7bd777fab40768faf6fb6fb7ab5b3b
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 17041 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 17041 53 cut))
    (WitegForest.makeConfig 17041 53 .sixHoles) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,2),(1,1),(1,0)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,0),(1,7)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,5),(1,2),(1,1)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,0)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,1),(1,2),(1,3)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,0),(1,1),(1,0)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,0),(1,2),(1,0)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,1),(1,1),(1,1)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,1),(1,1),(1,1),(1,1),(1,0),(1,0),(1,8),(1,0),(1,1),(1,0),(1,0),(1,2)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,1),(1,1),(1,2),(1,1),(1,0),(1,0),(1,3),(1,0),(1,1),(1,1),(1,0),(1,0),(1,4)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,1),(1,1),(1,2),(1,1),(1,0),(1,0),(1,8),(1,0),(1,1),(1,0),(1,0),(1,6)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,1),(1,1),(1,2),(1,1),(1,0),(1,0),(1,8),(1,1),(1,0),(1,0),(1,2)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,0),(1,1),(1,2),(1,1)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,1)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,1),(1,2),(1,1)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,0),(1,0),(1,3),(1,0),(1,3)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,3)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,1),(1,0),(1,2),(1,0),(1,1),(1,0)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,0),(1,0),(1,1)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,1),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,0),(1,1)]
def path023 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row692
