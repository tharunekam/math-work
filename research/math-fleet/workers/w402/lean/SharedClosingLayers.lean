import AutomaticLocalActions

namespace W402

/-- Search from the proposed neighbor toward the fixed pivot. In an undirected
graph the reversed result goes from the pivot to the neighbor, as the cycle
checker requires. All extensions of the current row use the same layers. -/
def reversedClosingPath (old : Array (List ℕ)) (layers : Array ℕ)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  (findClosingPath old layers pivot steps neighbor [neighbor]).map List.reverse

def sharedRanklessResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : Array ℕ) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    ((.ring pivot neighbor ((reversedClosingPath old layers pivot neighbor 6).getD []),.ordinary .none),bits/2)
  else if bits%8 = 3 then
    ((.ring pivot neighbor ((reversedClosingPath old layers pivot neighbor 14).getD []),.ordinary .none),bits/8)
  else neighborResidual idx pivot neighbor (fun u => old[u]?.getD []) bits

def sharedAutomaticResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : Array ℕ) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  let get := fun u => old[u]?.getD []
  let residual := fun _ : Unit =>
    if bits%2 = 0 then neighborResidual idx pivot neighbor get (5+8*(bits/2))
    else if bits%4 = 1 then neighborResidual idx pivot neighbor get (1+8*(bits/4))
    else neighborResidual idx pivot neighbor get (7+8*(bits/4))
  if (get neighbor).isEmpty || old.size < 8 then residual ()
  else
    match reversedClosingPath old layers pivot neighbor 6 with
    | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
    | none =>
      if old.size < 16 then residual ()
      else
        match reversedClosingPath old layers pivot neighbor 14 with
        | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
        | none => residual ()

def actionsWithResidual (old : Array (List ℕ)) (pivot : ℕ) (seen : List ℕ)
    (residual : ℕ → ℕ → (Outcome × LocalWitness) × ℕ) : ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::actionsWithResidual old pivot seen residual count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some action => action::actionsWithResidual old pivot seen residual count (j+1) bits
      | none =>
        let (action,rest) := residual j bits
        action::actionsWithResidual old pivot seen residual count (j+1) rest

def sharedClosingActions (automatic : Bool) (idx pivot : ℕ) (old : Array (List ℕ))
    (seen : List ℕ) (count bits : ℕ) : List (Outcome × LocalWitness) :=
  let layers := closingLayers old pivot (if old.size < 16 then 6 else 14)
  let residual := fun j => if automatic then sharedAutomaticResidual idx pivot j old layers
                                        else sharedRanklessResidual idx pivot j old layers
  actionsWithResidual old pivot seen residual count 0 bits

end W402
