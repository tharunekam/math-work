import E19TablesBase

namespace E19Data

def words03_000 : Array Nat := #[0x341b601cfd, 0x41436d3c03, 0x212c008b6f, 0x2e0510c63, 0xb2790a30d]

def blocks03 : List (Array Nat) := [words03_000]
def words03 : Array Nat := wordArray blocks03
def states03 : Array E19Enum.State := stateArray 3 words03
def witnesses03 : Array (Nat × List Nat) := witnessArray 3 words03

end E19Data
