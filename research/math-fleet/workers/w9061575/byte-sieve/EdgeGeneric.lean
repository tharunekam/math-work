import ByteData
import Check
namespace A257926Finite.ByteData
open Legendre
def edgeOK (q : ℕ) := decide (base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt bits q))
end A257926Finite.ByteData
