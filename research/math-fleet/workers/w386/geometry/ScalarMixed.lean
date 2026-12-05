import ScalarResolution
namespace W386Scalar
def automatic (b acc incoming : Nat) : Nat :=
  let pos := (acc >>> b) &&& incoming &&& (2^b-1)
  if pos != 0 then merge b (pos.log2 % b) incoming acc else
    let neg := (incoming >>> b) &&& acc &&& (2^b-1)
    if neg != 0 then merge b (neg.log2 % b) acc incoming else acc

theorem automatic_sat {b x y : Nat} {v : Nat → Prop} (pos : 0<b)
    (hx : Sat b v x) (hy : Sat b v y) : Sat b v (automatic b x y) := by
  unfold automatic
  dsimp only
  split
  · exact merge_sat (Nat.mod_lt _ pos) hy hx
  · split
    · exact merge_sat (Nat.mod_lt _ pos) hx hy
    · exact hx

def takeDirect (stride b acc incoming signed flag : Nat) :=
  if flag % stride == 0 then combine b acc incoming signed else automatic b acc incoming

def deriveMixed (stride b : Nat) (fetch : Nat → Nat) (piv : Nat) : List Nat → Nat
  | [] => 1+(1 <<< b)
  | i::tail =>
    let rec walk (w flag : Nat) (l : List Nat) (z : Nat) :=
      match l with
      | [] => z
      | j::rest => walk (w >>> 12) (flag+1) rest (takeDirect stride b z (fetch j) (w &&& 4095) flag)
    walk piv 1 tail (fetch i)
end W386Scalar
#print axioms W386Scalar.automatic_sat

