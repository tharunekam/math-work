prelude
import Init.Data.List.Nat.Range
import Init.Data.List.OfFn
import Init.Data.List.Count
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos132.MinimalNineCover

def weighted : List (Nat × Nat) := [(48,2),(95,12),(96,19),(99,1),(100,5),(102,3),(121,28),(124,9),(125,4),(159,9),(160,4),(161,4),(162,18),(166,1),(175,4),(176,2),(177,1),(179,5),(182,10),(184,15),(185,9),(201,3),(205,3),(218,2),(220,2),(223,2),(236,12),(239,14),(246,4),(248,15),(258,9),(264,1),(272,13),(273,2),(286,1),(298,6),(302,1),(303,31),(306,1),(315,3),(317,9),(318,18),(321,2),(322,7),(323,8)]
def orbit (i : Fin 45) := (weighted.getD i.val (0,0)).1
def weight (i : Fin 45) := (weighted.getD i.val (0,0)).2
def mass : Nat := (List.ofFn weight).sum

def credit (w : Nat) := (List.ofFn fun i : Fin 45 =>
  if w.testBit (orbit i) then weight i else 0).sum

def acceptable (w : Nat) := decide (credit w≤37) &&
  (!(w.testBit 151) || decide (credit w=0))

theorem dual_mass : mass=334 := by decide +kernel

end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.dual_mass
