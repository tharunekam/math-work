import FiveSeedKeys

namespace Erdos132.FiveSixSeed
open Erdos132.ReflectedPattern (digit)

def tag (w : Nat) := w%4
def addr (w : Nat) := (w/4)%1024
def siteNat (w i : Nat) := ((w/4096) / 8^i) % 8 % 5
def hueNat (w i : Nat) := ((w/134217728) / 8^i) % 8 % 6
def rDigit (r i : Nat) := r / 6^i % 6

def edge (root : Key) (r i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if b=4 then rDigit r a else digit 4 root.2 a b % root.1

def permCheck (n : Nat) (f : Nat → Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide (i=j ∨ f i≠f j)

def shapes (w : Nat) : Array Key := if tag w=1 then positiveKeys else negativeKeys
def chosen (w : Nat) : Key := (shapes w).getD (addr w) (0,0)

def branchOK (root : Key) (r w : Nat) : Bool :=
  if tag w=0 then
    decide (addr w<5) && (List.range 5).all fun i => (List.range 5).all fun j =>
      decide (i<j → i≠addr w → j≠addr w → edge root r i j=w/4096)
  else
    let k := chosen w
    decide ((tag w=1 ∨ tag w=2) ∧ addr w < (shapes w).size ∧ 0<k.1 ∧ k.1≤6) &&
      permCheck 5 (siteNat w) && permCheck 6 (hueNat w) &&
      (List.range 5).all fun i => (List.range 5).all fun j =>
        decide (i<j → edge root r (siteNat w i) (siteNat w j) =
          hueNat w (digit 5 k.2 i j % k.1))

structure Page where
  root : Key
  witness : Array Nat

def Page.good (p : Page) : Bool :=
  decide (p.witness.size=1296) &&
    (List.range 1296).all (fun r=>branchOK p.root r (p.witness.getD r 0))
end Erdos132.FiveSixSeed
