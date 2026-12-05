import CachedResolution
namespace W386Cheap
open W386Resolution W386Resolution.Cached
def drop : Nat → Nat → Nat
  | 0, w => w
  | t+1, w => drop t (w &&& (w-1))
def takeAt (a parent : Clause) (index : Nat) : Clause :=
  let w := drop index (parent.pos ||| parent.neg)
  let mask := w ^^^ (w &&& (w-1))
  let k := mask.log2
  if parent.pos &&& mask != 0 then pivot parent a k else pivot a parent k
theorem take_sat {v : Nat → Prop} {a b : Clause} (ha : Sat v a) (hb : Sat v b) (t : Nat) :
    Sat v (takeAt a b t) := by
  unfold takeAt
  dsimp only
  split
  · exact sat_pivot hb ha _
  · exact sat_pivot ha hb _
def walk (fetch : Nat → Clause) : Nat → List Nat → Clause → Clause
  | _, [], a => a
  | bits, j::tail, a =>
    let small := bits &&& 3
    let idx := if small < 3 then small else 3 + ((bits >>> 2) &&& 31)
    let next := if small < 3 then bits >>> 2 else bits >>> 7
    walk fetch next tail (takeAt a (fetch j) idx)
def derive (fetch : Nat → Clause) (bits : Nat) : List Nat → Clause
  | [] => top
  | i :: rest => walk fetch bits rest (fetch i)
theorem derive_sat {v : Nat → Prop} (fetch : Nat → Clause) (hf : ∀ i, Sat v (fetch i))
    (bits : Nat) (hs : List Nat) : Sat v (derive fetch bits hs) := by
  cases hs with
  | nil => exact sat_top _
  | cons i tail =>
    have w (l : List Nat) (z : Nat) (a : Clause) (ha : Sat v a) : Sat v (walk fetch z l a) := by
      induction l generalizing z a with
      | nil => exact ha
      | cons j r ih => exact ih _ _ (take_sat ha (hf j) _)
    exact w _ _ _ (hf i)
def get (s : Input) (piv : Nat → Nat) (c : Cache) : Nat → Nat → Nat → Clause
  | 0 => cell s c (fun _ => top)
  | d+1 => cell s c (fun i => derive (get s piv c d i) (piv (i-s.count)) (s.hints (i-s.count)))
def checked (s : Input) (piv : Nat → Nat) (c : Cache) (d i : Nat) : Bool :=
  match c i with
  | none => true
  | some cl => decide (cl = derive (get s piv c d i) (piv (i-s.count)) (s.hints (i-s.count)))
end W386Cheap
#print axioms W386Cheap.derive_sat

