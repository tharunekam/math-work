import Init

namespace Erdos132.NineCut

/-- Four sites on the larger side of the diameter line are 2..5. The three on
the smaller side are 6..8. The high bit selects the second endpoint's neighbour. -/
def adjacent (q i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  if a = 0 then b == 1 || b == 2
  else if a = 1 then b == (if q.testBit 12 then 3 else 2)
  else if a < 6 && 6 ≤ b then q.testBit (3*(a-2)+(b-6))
  else false

def vertex (w i : Nat) : Fin 9 :=
  ⟨((w >>> (4*i)) &&& 15) % 9, Nat.mod_lt _ (by decide)⟩

def kind (w : Nat) : Nat := w >>> 36

def edgesOf (q w : Nat) (i j : Nat) : Bool :=
  adjacent q (vertex w i).val (vertex w j).val

def independent (q w : Nat) : Bool :=
  decide (∀ i j : Fin 5, i ≠ j → edgesOf q w i.val j.val = false)

def circuit (q w s k : Nat) : Bool :=
  decide (∀ j : Fin k, edgesOf q w (s+j.val) (s+(j.val+1)%k) = true)

def fits (q w : Nat) : Bool :=
  if kind w = 0 then edgesOf q w 0 1 && edgesOf q w 0 2 && edgesOf q w 0 3
  else if kind w = 1 then independent q w
  else if kind w = 2 then edgesOf q w 0 1 && circuit q w 2 3
  else if kind w = 3 then edgesOf q w 0 1 && circuit q w 2 5
  else if kind w = 4 then edgesOf q w 0 1 && circuit q w 2 7
  else if kind w = 5 then circuit q w 0 9 else false

def permutation (w : Nat) : Bool :=
  decide (∀ i j : Fin 9, vertex w i.val = vertex w j.val → i = j)

end Erdos132.NineCut
