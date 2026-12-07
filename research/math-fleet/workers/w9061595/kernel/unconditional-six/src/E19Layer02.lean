import E19TablesBase

namespace E19Data

def words02_000 : Array Nat := #[0x20d163, 0x6b9802]

def blocks02 : List (Array Nat) := [words02_000]
def words02 : Array Nat := wordArray blocks02
def states02 : Array E19Enum.State := stateArray 2 words02
def witnesses02 : Array (Nat × List Nat) := witnessArray 2 words02

end E19Data
