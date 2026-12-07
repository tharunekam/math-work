import E19TablesBase

namespace E19Data

def words00_000 : Array Nat := #[0x0]

def blocks00 : List (Array Nat) := [words00_000]
def words00 : Array Nat := wordArray blocks00
def states00 : Array E19Enum.State := stateArray 0 words00
def witnesses00 : Array (Nat × List Nat) := witnessArray 0 words00

end E19Data
