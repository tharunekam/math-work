import Representation
namespace E28Examples
def certifiedCell (n : Nat) : Bool := decide (hits lower n ≤ 8) && (decide (357 < n) || decide (0 < hits lower n))
def chunk (b : Nat) : Bool := (List.range 32).all (fun j => certifiedCell (32*b+j))
set_option maxRecDepth 10000
set_option maxHeartbeats 0
end E28Examples
