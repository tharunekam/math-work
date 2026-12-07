import E19TablesBase

namespace E19Data

def words05_000 : Array Nat := #[0x3ff52aa94411a2e, 0x74fa7a98757b4b5, 0x7574fbefd3c0e0f, 0x3f770bc58c5ff43, 0xa4d73ba5139f981, 0xfc447d1b73a016, 0x24e10312980ddcd, 0x234833b3eadd4b8, 0x4990c51331af8f0, 0x89bdd7ee884991c, 0x499a05d99eac399, 0x1902773386f3d4e, 0x37c035660924378, 0x158c33ba66d093, 0x162dbc7fc5a467b, 0x937e31cc2e230af, 0x31fd2e438336a9e, 0x753ab333b9cbed8, 0x293dc185d4135d1, 0x2940ae966ad119, 0x64aa4fd6afc956, 0x3afff62535b5ca8, 0x2599e876774638, 0x79b87d56221703, 0x6f24c56ad918f59, 0x1f8c96787cb6c66, 0x1fa7d500ea10b0a, 0x1bc6da0ed356f99, 0x23339c488501cf0, 0x1571655077dbb6, 0x28a6bd88ea5f14, 0xcddc2fb2288a54]
def words05_001 : Array Nat := #[0x4feb291e76af6b7, 0x14a7822895a5f20, 0x4d0a73fcee8cac5, 0x230ae84e4e9be21, 0x1450d1a9fe6f65a, 0x158c892701b0d6, 0xebcac9fdc1d06f, 0x6826d1337b27d1, 0x83511ac0ff6533, 0x2f0395e3891fb9, 0x281eb4bfb50df9, 0x29393a9ba89491]

def blocks05 : List (Array Nat) := [words05_000, words05_001]
def words05 : Array Nat := wordArray blocks05
def states05 : Array E19Enum.State := stateArray 5 words05
def witnesses05 : Array (Nat × List Nat) := witnessArray 5 words05

end E19Data
