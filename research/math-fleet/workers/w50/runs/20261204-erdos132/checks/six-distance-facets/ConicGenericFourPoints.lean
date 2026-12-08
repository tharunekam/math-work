import ConicGenericLocationCore

namespace Erdos132.ConicGeneric
open Erdos132.RealRootCover (Coeffs sub mul agree)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicReduction (Reduction valid)

def survivor (e : Entry) : Bool :=
  match e.fate with
  | .onlyOld | .candidate _ => true
  | _ => false

def keyPair (p : Nat × Nat) (i j : Nat) : Bool :=
  decide ((p.1=i ∧ p.2=j) ∨ (p.1=j ∧ p.2=i))

def clashAt (pairs : List (Nat × Nat)) (i j : Nat) : Bool :=
  pairs.any (fun p=>keyPair p i j)

def atMostThree (n : Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∀ i j k l : Fin n,
    i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    (clashAt pairs i j || clashAt pairs i k || clashAt pairs i l ||
      clashAt pairs j k || clashAt pairs j l || clashAt pairs k l) = true

instance (n : Nat) (pairs : List (Nat × Nat)) : Decidable (atMostThree n pairs) := by
  unfold atMostThree
  refine @Nat.decidableForallFin n _ (fun i=>?_)
  refine @Nat.decidableForallFin n _ (fun j=>?_)
  refine @Nat.decidableForallFin n _ (fun k=>?_)
  refine @Nat.decidableForallFin n _ (fun l=>?_)
  infer_instance

def incompatible (C : Diagram) (a b : Entry) : Coeffs :=
  match a.fate,b.fate with
  | .candidate i,.candidate j =>
    sub (mul (measuredNumerator C a.chart i) (mul b.chart.det b.chart.det))
      (mul (measuredNumerator C b.chart j) (mul a.chart.det a.chart.det))
  | _,_ => []

def tied (p : Coeffs) (r : Reduction) : Bool := agree r.raw p && agree r.out [1]

structure Group where
  sites : List Entry
  dets : List Reduction
  pairs : List (Nat × Nat)
  differences : List Reduction

def checked (C : Diagram) (excluded : List Coeffs) (G : Group) : Prop :=
  let possible:=G.sites.filter survivor
  G.sites.length=G.dets.length ∧ G.pairs.length=G.differences.length ∧
  (List.range G.sites.length).all (fun i=>
    match G.sites[i]?,G.dets[i]? with
    | some e,some r=>tied e.chart.det r && valid excluded r
    | _,_=>false)=true ∧
  (List.range G.pairs.length).all (fun i=>
    match G.pairs[i]?,G.differences[i]? with
    | some p,some r=>
      match possible[p.1]?,possible[p.2]? with
      | some a,some b=>tied (incompatible C a b) r && valid excluded r
      | _,_=>false
    | _,_=>false)=true ∧ atMostThree possible.length G.pairs

instance (C : Diagram) (excluded : List Coeffs) (G : Group) : Decidable (checked C excluded G) := by
  unfold checked
  infer_instance

end Erdos132.ConicGeneric

