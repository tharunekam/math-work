import lemmas.E1052Session9a73.Frontier

/- Exact original row726 constants. Session sess-20261214-0600-9a73.
Paths are candidate data; each original segment is proved separately. -/

namespace E1052Session9a73.Row726

def cell : Nat := 0x31bb6803eb7b41ddfabeafafbfaea271da3b5ddb6b4d68dadbab6f6ad001f5ae83bbebd4757d5efbea376dd7df560eafb6af5d75efb7fdff756dbb47df56d1b7b007d7d5bbaed075dd5e9ead6d6fa8efad76f7f5001fb5a37dfd5077abb1c1dbf7ed7dff5775ddf7f5fd6fffbdbdebbbc7add5ed013dbda3ead13afdef56bb77ef7d47afbfafeddfead01803a27b756db6deadddb6fb6fb7ab5b2d
def cut : Nat := 2 ^ (cell % 128)
def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)
def codeAt (n : Nat) : Nat := initialCode / 9 ^ n
def root : H3ResidualF2f3.Item :=
  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)

def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=
  E1052Session9a73.frontierResidual WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (WitegForest.makeConfig 16693 53 .ordinary).tailCap
      (WitegDyadicFast.fastTable 16693 53 cut))
    (WitegForest.makeConfig 16693 53 .ordinary) root path code

def path000 : Option E1052Session9a73.Path := some []
def path001 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,2),(1,1),(1,0)]
def path002 : Option E1052Session9a73.Path := some [(1,1),(1,1),(1,0),(1,1),(1,0),(1,1),(1,2),(1,1),(1,3),(1,1),(1,0),(1,1),(1,1),(1,1),(1,1),(1,0),(1,0),(1,0)]
def path003 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,0),(1,2)]
def path004 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,0),(1,7),(1,3),(1,1),(1,4),(1,0),(1,0)]
def path005 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,5),(1,3),(1,0),(1,1)]
def path006 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,5),(1,3),(1,0),(1,1),(1,0),(1,0),(1,14),(1,0),(1,1),(1,0),(1,0),(1,3)]
def path007 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,1),(1,6),(1,0),(1,1),(1,3),(1,0),(1,1)]
def path008 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,4),(1,1),(1,2)]
def path009 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,2),(1,1)]
def path010 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,0),(1,3),(1,0),(1,1),(1,2)]
def path011 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,0),(1,3),(1,1),(1,1),(1,1),(1,1)]
def path012 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,5),(1,3),(1,1),(1,0),(1,0)]
def path013 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,0),(1,1),(1,3),(1,1),(1,1)]
def path014 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,0),(1,1),(1,5),(1,1),(1,1),(1,0),(1,1),(1,1),(1,0),(1,1),(1,0)]
def path015 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,2),(1,6),(1,1),(1,1),(1,0)]
def path016 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,1),(1,3),(1,0)]
def path017 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1)]
def path018 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,1),(1,0),(1,1),(1,2)]
def path019 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,0),(1,0),(1,1)]
def path020 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,2),(1,0)]
def path021 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,2),(1,1),(1,2),(1,0),(1,3),(1,2),(1,0),(1,0),(1,1)]
def path022 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,2),(1,1),(1,1),(1,3)]
def path023 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,0),(1,1),(1,0),(1,0),(1,3),(1,1),(1,1),(1,0),(1,1),(1,1),(1,2)]
def path024 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,0),(1,1),(1,0),(1,0),(1,5),(1,1),(1,1),(1,0),(1,0)]
def path025 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,0),(1,1),(1,1),(1,0),(1,0),(1,3),(1,0),(1,1)]
def path026 : Option E1052Session9a73.Path := some [(1,1),(1,2),(1,0),(1,1),(1,0),(1,3),(1,4),(1,1),(1,0),(1,2)]
def path027 : Option E1052Session9a73.Path := none

end E1052Session9a73.Row726
