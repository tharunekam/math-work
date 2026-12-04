import PackedValues
import TransferData

namespace OeisA271648.Transfer

abbrev State := Fin 370
abbrev Vec := State → ℤ

def packedRow (i : State) : Nat := (packedRows[i.val]?).getD 0
def degree (i : State) : Nat := packedRow i % 16

def arc (i : State) (j : Nat) : Nat × Nat :=
  let bits := packedRow i >>> (4+14*j)
  (bits % 512, (bits >>> 9) % 32)

def endpoint (n : Nat) : State := ⟨n % 370, Nat.mod_lt _ (by decide)⟩

/-- The weighted one-letter transition, acting on suffix-count columns. -/
def pull (v : Vec) (i : State) : ℤ :=
  ∑ j ∈ Finset.range (degree i), ((arc i j).2 : ℤ) * v (endpoint (arc i j).1)

/-- Apply the transfer once per remaining letter. -/
def walk : Nat → Vec → Vec
  | 0, v => v
  | k+1, v => walk k (pull v)

theorem pull_add (v u : Vec) : pull (v + u) = pull v + pull u := by
  funext i
  simp [pull, mul_add, Finset.sum_add_distrib]

theorem walk_append (k m : Nat) (v : Vec) : walk (k+m) v = walk k (walk m v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    change walk (k+m) (pull v) = walk k (walk m (pull v))
    exact ih (pull v)

theorem walk_add_vec (k : Nat) (v u : Vec) : walk k (v+u) = walk k v + walk k u := by
  induction k generalizing v u with
  | zero => rfl
  | succ k ih => simp only [walk, pull_add, ih]


def entry (table : Array (Array Nat)) (k : Nat) (i : State) : ℤ :=
  let block := (((table[k]?).getD #[])[i.val / 16]?).getD 0
  ((block >>> (20 * (i.val % 16))) % 1048576 : Nat)

def layer (k : Nat) : Vec := entry layerBits k
def basis (j : Fin 8) : Vec := entry jetBits j.val
def half (j : Fin 8) : Vec := entry halfBits j.val

def nextJet (j : Fin 8) : Fin 8 := ⟨min (j.val+1) 7, by omega⟩

private def sumNat (f : Nat → ℤ) : Nat → ℤ
  | 0 => 0
  | n+1 => sumNat f n + f n

private theorem sumNat_eq (f : Nat → ℤ) (n : Nat) :
    sumNat f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, Finset.sum_range_succ, ih]

def fastPull (v : Vec) (i : State) : ℤ :=
  sumNat (fun j => ((arc i j).2 : ℤ)*v (endpoint (arc i j).1)) (degree i)

theorem fastPull_eq (v : Vec) (i : State) : fastPull v i = pull v i :=
  sumNat_eq _ _

def RowOK (i : State) : Prop :=
  accepting i = layer 0 i ∧
  (∀ k : Fin 7, fastPull (layer k.val) i = layer (k.val+1) i) ∧
  layer 7 i = basis 0 i ∧
  (∀ j : Fin 8, fastPull (basis j) i = half j i) ∧
  (∀ j : Fin 8, fastPull (half j) i = basis j i + basis (nextJet j) i)

instance (i : State) : Decidable (RowOK i) := by unfold RowOK; infer_instance

def blockState (b : Nat) (o : Fin 4) : State := endpoint (4*b+o.val)

end OeisA271648.Transfer
