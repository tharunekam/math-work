import Std

namespace W51.SharpDensityWitness

private def initial : Nat → List Int
  | 1 => [-6,-4,-2,0,1,5,7]
  | 2 => [-15,-8,-1,6,8,10,11,12,14,18,19,21]
  | 3 => [-15,-10,-2,1,2,4,8,9,10,12,16]
  | 4 => [-21,-14,-7,0,2,4,6,8,10,12,14,16,18,20,22,24,26]
  | 5 => [-14,-9,-4,1,3,4,6,10,11,13,15,17,19]
  | 6 => [-17,-11,-1,1,2,4,5,6,8,11,12,14,16,18,20]
  | 7 => [-15,-14,-6,1,4,6,8,10,12,14,16,18,20,22]
  | 8 => [-19,-12,-10,2,4,5,7,9,14,16,17,18,20,22,25,26,28]
  | 9 => [-6,-4,-2,2,4,5,7,11,12,14,16,17,19,23,25]
  | _ => []

def symbol : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 11
  | 5 => 22
  | 6 => 40
  | 7 => 102
  | 8 => 236
  | 9 => 200
  | _ => 0

def width : Nat → Nat
  | 1 => 8
  | 2 => 22
  | 3 => 17
  | 4 => 28
  | 5 => 20
  | 6 => 22
  | 7 => 23
  | 8 => 30
  | 9 => 26
  | _ => 0

private def mask (p : Nat) (i : Int) : Bool := decide (i ∈ initial p)

def row (p : Nat) : Nat → Int → Bool
  | 0, i => mask p i
  | t+1, i => row p t (i-1) != (row p t i || row p t (i+1))

private def cut (r : Int → Bool) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => r i :: cut r (i+1) n

private def next : List Bool → List Bool
  | a :: b :: c :: xs => (a != (b || c)) :: next (b :: c :: xs)
  | _ => []

private theorem next_cut (p n t : Nat) (i : Int) :
    next (cut (row p t) i (n+2)) = cut (row p (t+1)) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change _ :: next (cut (row p t) (i+1) (n+2)) = _ :: _
    rw [ih]
    simp [row]

private def eval (xs : List Bool) : Nat → Bool
  | 0 => xs.headD false
  | n+1 => eval (next xs) n

private theorem eval_cut (p n t : Nat) (i : Int) :
    eval (cut (row p t) i (2*n+1)) n = row p (t+n) (i+n) := by
  induction n generalizing t i with
  | zero => simp [eval, cut]
  | succ n ih =>
    have sz : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [eval, sz, next_cut, ih]
    congr 1 <;> omega

private def entry (p t : Nat) : Bool := eval (cut (mask p) (-(t : Int)) (2*t+1)) t

private theorem entry_eq (p t : Nat) : entry p t = row p t 0 := by
  simpa [entry, row] using eval_cut p t 0 (-(t : Int))

private def attest (p : Nat) : Prop :=
  (∀ t : Fin (width p), entry p t = (symbol p).testBit (t.val%p)) ∧
  entry p (width p) ≠ (symbol p).testBit (width p % p) ∧
  ((List.range (width p)).map (fun j => mask p (-(j:Int)-1))).count true = 3

private instance (p : Nat) : Decidable (attest p) := by unfold attest; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem indices : ∀ q : Fin 9, attest (q.val+1) := by decide +kernel

/-- Each of the nine finite configurations attains one fewer observed bit than
the sharp obstruction at its period. Exactly three western cells are black. -/
theorem lower (q : Fin 9) :
    let p := q.val+1
    (∀ t < width p, row p t 0 = (symbol p).testBit (t%p)) ∧
    row p (width p) 0 ≠ (symbol p).testBit (width p%p) ∧
    ((List.range (width p)).map (fun j => row p 0 (-(j:Int)-1))).count true = 3 := by
  let p := q.val+1
  obtain ⟨before, last, pop⟩ := indices q
  refine ⟨?_, ?_, pop⟩
  · intro t ht
    rw [← entry_eq]
    exact before ⟨t, ht⟩
  · simpa only [entry_eq] using last

#print axioms lower

end W51.SharpDensityWitness
