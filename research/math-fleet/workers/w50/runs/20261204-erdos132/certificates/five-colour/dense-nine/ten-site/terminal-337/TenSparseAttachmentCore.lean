import TenSparseCubicBank
import FiveColourEmbeddingCore

namespace Erdos132.TenSparseObstructions
open Erdos132.FiveColourEmbedding (Witness pins)

structure Row where
  large : Nat
  small : Nat
  witness : Witness

def attached (r : Row) : Bool :=
  bank.any (fun s => s.word == r.small) && pins 6 5 10 5 r.small r.large r.witness

end Erdos132.TenSparseObstructions
