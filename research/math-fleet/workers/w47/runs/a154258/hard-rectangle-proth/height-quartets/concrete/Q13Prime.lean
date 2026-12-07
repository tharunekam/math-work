module
prelude
public import RectangleArithmetic
@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SunA154258.QuartetConcrete.Q13Prime
open SunA154258.HardRectangle

def p : Nat := 532304224510049532433112650259861472904480756993436007146883034435590766124332631575452786102369344976057584811245569
def z : Nat := 376727868353098173375732437678036378919635860283056151096162668813051252956497662800791457593151250564959965966272906
theorem repeated_squaring : squares p z 200 = p-1 := by decide +kernel
theorem size_bound : p < (2^201+1)^2 := by decide +kernel
theorem prime_shape : 2≤p ∧ p%2=1 := by decide +kernel
#print axioms repeated_squaring
end SunA154258.QuartetConcrete.Q13Prime
