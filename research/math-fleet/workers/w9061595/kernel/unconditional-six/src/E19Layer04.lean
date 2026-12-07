import E19TablesBase

namespace E19Data

def words04_000 : Array Nat := #[0xebc91bcddf81, 0x12c70dfe40304, 0xe2b98aafe066, 0x70010745fa2d, 0x140ab22f6af5f, 0xd6de22414d2a, 0x8f8ae8beaf1f, 0x4f64948d6277, 0x3ea815512984, 0x300be1962784, 0x677c62cecb72, 0x321a3b009ad8, 0x6c22f8ee1aa8, 0x30a228fe992, 0xe5de691cea2]

def blocks04 : List (Array Nat) := [words04_000]
def words04 : Array Nat := wordArray blocks04
def states04 : Array E19Enum.State := stateArray 4 words04
def witnesses04 : Array (Nat × List Nat) := witnessArray 4 words04

end E19Data
