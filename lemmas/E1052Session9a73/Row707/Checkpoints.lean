import lemmas.E1052Session9a73.Frontier

/- Exact original row707 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row707

def cell : Nat := 0x1eb7bbbebbaebea00ebad1e8fa375f51fd477d68faea306bdbf7bf7bf7bf553bdbfbdeaed7ab7fd56dd07efad075b44dfbfea3febda837efad7b6003407576b7aed1d1d6bed1bb7575dac7ebadfeffaeadd5bfeaed077afab4004efabed46dec01e37d47d7ffabd01bae8ebeaebd75ebd63ed75b5f5d76bbaf5bd5fdfedbbdf7aeef7edf7bdefbfd5a3d1badfb6fab5b39
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 14489 53 .ordinary).tailCap
      (WitegDyadicFast.fastTable 14489 53 cut))
    (WitegForest.makeConfig 14489 53 .ordinary) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,1),(1,1)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,3),(1,2)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,0),(1,2)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,7)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,7),(1,1),(1,1),(1,0),(1,6),(1,0),(1,2),(1,0),(1,0)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,7),(1,2),(1,1),(1,0),(1,3),(1,0),(1,1)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,7),(1,2),(1,1),(1,0),(1,6),(1,1),(1,1),(1,2),(1,1),(1,0)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,7),(1,2),(1,2),(1,1),(1,0),(1,0),(1,11),(1,0),(1,3)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,2),(1,0)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,1),(1,3),(1,0),(1,1),(1,0),(1,0),(1,1)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,0),(1,1),(1,1),(1,7),(1,1)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,4),(1,1),(1,1),(1,1),(1,0),(1,1),(1,1),(1,0)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,4),(1,1),(1,2),(1,1),(1,1),(1,1)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,0)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,3),(1,1),(1,3),(1,1)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,3),(1,1),(1,3),(1,2),(1,0),(1,1),(1,7)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,0),(1,1)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,1),(1,0)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,0),(1,0),(1,0),(1,1)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,0),(1,0),(1,6),(1,3)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,1),(1,3),(1,3),(1,0),(1,1),(1,0)]
def path023 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,1),(1,5),(1,2),(1,0),(1,1),(1,1),(1,1)]
def path024 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,1),(1,5),(1,3),(1,0),(1,0),(1,0)]
def path025 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,1),(1,1),(1,2),(1,1),(1,5),(1,3),(1,0),(1,2),(1,2),(1,3),(1,0)]
def path026 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row707
