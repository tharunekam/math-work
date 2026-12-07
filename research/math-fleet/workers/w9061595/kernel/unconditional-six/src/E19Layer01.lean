import E19TablesBase

namespace E19Data

def words01_000 : Array Nat := #[0x527]

def blocks01 : List (Array Nat) := [words01_000]
def words01 : Array Nat := wordArray blocks01
def states01 : Array E19Enum.State := stateArray 1 words01
def witnesses01 : Array (Nat × List Nat) := witnessArray 1 words01

end E19Data
