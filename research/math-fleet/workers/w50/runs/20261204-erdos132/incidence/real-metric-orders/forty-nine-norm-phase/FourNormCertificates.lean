import Std

namespace Erdos132.F49FourCertificates

def squared (a b : Nat) : Nat :=
  let x := a % 7 - b % 7 + (b % 7 - a % 7)
  let y := a / 7 - b / 7 + (b / 7 - a / 7)
  x*x + y*y

def fits (palette : List Nat) (v w : Nat) : Bool :=
  palette.contains (squared v w % 7)

def cliques (palette : List Nat) : Nat → Nat → List Nat → List Nat → List (List Nat)
  | _, 0, chosen, _ => [chosen]
  | 0, _+1, _, _ => []
  | _+1, _+1, _, [] => []
  | fuel+1, missing+1, chosen, v::rest =>
    if rest.length < missing then [] else
      cliques palette fuel missing (chosen ++ [v]) (rest.filter (fits palette v)) ++
      cliques palette fuel (missing+1) chosen rest

def nine (palette : List Nat) : List (List Nat) :=
  let candidates := (List.range 49).filter (fun v => 1 < v && fits palette 0 v && fits palette 1 v)
  cliques palette 49 7 [0,1] candidates

structure Check where
  sites : List Nat
  core : List Nat
  weights : List Nat
  deriving Repr, DecidableEq

def bank : List Check := [
  ⟨[0,1,10,11,20,27,30,40,47],[0,1,10,11,20],[2,6,0,5,4,0,5,5,6,2]⟩,
  ⟨[0,1,10,17,27,30,37,46,47],[0,1,10,17,27,30,37],[5,6,6,2,1,6,5,5,0,5,0,0,0,0,0,2,1,5,0,0,0]⟩,
  ⟨[0,1,10,19,20,23,30,39,46],[0,1,10,19,20,23],[0,4,4,0,5,4,2,0,3,0,2,0,4,0,0]⟩,
  ⟨[0,1,11,12,16,23,34,38,45],[0,1,11,12,16],[2,4,5,0,6,0,5,5,2,6]⟩,
  ⟨[0,1,11,18,23,30,40,41,45],[0,1,11,18,23,30],[2,1,6,4,4,5,0,0,0,0,3,0,3,0,0]⟩,
  ⟨[0,1,11,18,27,34,37,38,47],[0,1,11,18,27,34],[2,6,1,4,4,5,0,0,0,0,0,3,3,0,0]⟩,
  ⟨[0,1,12,16,17,27,34,39,46],[0,1,12,16,17,27],[0,4,4,0,2,3,5,0,4,0,0,2,4,0,0]⟩,
  ⟨[0,1,12,19,23,34,41,45,46],[0,1,12,19,23,34,41],[5,6,6,1,2,6,5,5,0,5,0,0,0,0,0,1,2,5,0,0,0]⟩]

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range i).map fun j => (i,j)

def component (r : Check) (edge : Nat × Nat) (column : Nat) : Nat :=
  let a := r.core[edge.1]!
  let b := r.core[edge.2]!
  let h := squared a b % 7
  let dx := (2*((a%7+7)-b%7)) % 7
  let dy := (2*((a/7+7)-b/7)) % 7
  let n := r.core.length
  if column == 2*edge.1 then dx
  else if column == 2*edge.1+1 then dy
  else if column == 2*edge.2 then (7-dx)%7
  else if column == 2*edge.2+1 then (7-dy)%7
  else if column == 2*n+h then 6
  else if column == 2*n+7 then (squared a b - h)/7
  else 0

def total (r : Check) (column : Nat) : Nat :=
  ((r.weights.zip (pairs r.core.length)).map fun e => e.1 * component r e.2 column).sum % 7

def valid (r : Check) : Bool :=
  let columns := 2*r.core.length+7
  r.weights.length == (pairs r.core.length).length &&
    r.core.all r.sites.contains &&
    (List.range columns).all (fun j => total r j == 0) &&
    total r columns == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_residue_coverage :
    nine [1,4,5,6] = [] ∧ nine [1,3,5,6] = bank.map Check.sites ∧
    nine [1,3,4,6] = [] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dual_certificates : bank.all valid = true := by decide +kernel

end Erdos132.F49FourCertificates

#print axioms Erdos132.F49FourCertificates.normalized_residue_coverage
#print axioms Erdos132.F49FourCertificates.dual_certificates
