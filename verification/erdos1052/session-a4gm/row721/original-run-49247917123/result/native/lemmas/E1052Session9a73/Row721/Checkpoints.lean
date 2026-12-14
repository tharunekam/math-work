import lemmas.E1052Session9a73.Frontier

/- Exact original row721 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row721

def cell : Nat := 0x1faffae800f7dd1ea3a30600edb47a89831dfebf7efdafac06036beabb5d5b46dd41b6bb757da8fb57475fdfded777abeb46306fd757ac01defabadbed68df5f5bebed4075eafbeefab76d755ebfed5b63b4075b46d3ebd5c10dd58fabab5f5bebd7edbd007d5df5d5da8eaeadbeddf575d6fabd7d1ebb5ef5dd7d1dd7aefbefbdfdbddfec1b37bef7fdbfef5683dad683befadbebab5b3d
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 16529 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 16529 53 cut))
    (WitegForest.makeConfig 16529 53 .sixHoles) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,1),(1,2),(1,3)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,0),(1,3),(1,1)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,3),(1,3),(1,0)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,2),(1,3),(1,1),(1,4)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,3),(1,0),(1,1)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,6),(1,0),(1,1),(1,1)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,6),(1,2),(1,0),(1,3),(1,1),(1,1),(1,0),(1,2),(1,0)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,6),(1,2),(1,0),(1,3),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,3),(1,1),(1,1),(1,0),(1,1),(1,0),(1,0),(1,0)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,3),(1,6),(1,2),(1,0),(1,3),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,3),(1,1),(1,2),(1,0),(1,1),(1,1)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,0),(1,3),(1,3),(1,1),(1,1),(1,0)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,0),(1,3),(1,3),(1,1),(1,2),(1,0),(1,2)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,5),(1,1),(1,2),(1,0),(1,1),(1,1),(1,0),(1,0)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,2),(1,1),(1,1),(1,1),(1,1),(1,0)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,2),(1,1),(1,1),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,0),(1,2),(1,1),(1,0),(1,1),(1,2),(1,1)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,2),(1,1),(1,1),(1,1),(1,1),(1,0),(1,3),(1,0),(1,1),(1,0),(1,3),(1,0),(1,1),(1,0),(1,0)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,2),(1,1),(1,2)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,1),(1,0),(1,2)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,1),(1,2),(1,0),(1,3),(1,5)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,1),(1,3),(1,2),(1,3),(1,0),(1,1),(1,0),(1,0),(1,0)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,1),(1,3),(1,3),(1,0),(1,3),(1,0),(1,1),(1,1),(1,0)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,2),(1,0)]
def path023 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,2),(1,3),(1,0),(1,2)]
def path024 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,2),(1,3),(1,1),(1,5),(1,2),(1,0),(1,1),(1,1),(1,1)]
def path025 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,0),(1,2),(1,3),(1,2),(1,5),(1,2),(1,0),(1,2),(1,1)]
def path026 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,1),(1,1),(1,0),(1,8),(1,0),(1,4)]
def path027 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row721
