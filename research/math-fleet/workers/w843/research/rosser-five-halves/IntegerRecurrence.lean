import Std

namespace Fleet687.Rosser.Integer

structure State where
  weights : Array Nat
  inverse : Nat
  loss : Nat
  transitions : Nat
  firstCuts : Nat
  valid : Bool
deriving DecidableEq, Repr

def ceilDiv (n d : Nat) : Nat := (n+d-1)/d

def initial (level unit : Nat) : State :=
  ⟨(Array.replicate (2*(level+1)) 0).set! 0 unit,unit,0,0,0,true⟩

/-- One complete band of the positive integer ceiling recurrence. The entry with
index 2*cost+parity holds precisely one of the two active-parity totals. -/
def band (level unit stop j : Nat) (old : State) : State := Id.run do
  let den := 125*j
  let charge := j+1
  let inv := ceilDiv (old.inverse*den) (den-139)
  let mut weights := old.weights
  let mut loss := old.loss
  let mut steps := old.transitions
  let mut cuts := old.firstCuts
  let mut valid := old.valid
  for index in [:old.weights.size] do
    let mut weight := old.weights[index]!
    if weight != 0 then
      let cost := index/2
      let parity := index%2
      let mut closed := false
      for selected in [1:level/charge+4] do
        steps := steps+1
        let total := cost+selected*charge
        let next := (parity+selected)%2
        weight := ceilDiv (weight*139) (den*selected)
        if next == stop && 5*level < 5*total+12*charge then
          loss := loss+ceilDiv (weight*inv) unit
          cuts := cuts+1
          closed := true
          break
        if level < total then
          valid := false
          break
        let key := 2*total+next
        weights := weights.set! key (weights[key]!+weight)
      valid := valid && closed
  return ⟨weights,inv,loss,steps,cuts,valid⟩

def run (level stop highest lowest : Nat) : State :=
  (List.range (highest+1-lowest)).foldl (fun st offset => band level (2^96) stop (highest-offset) st)
    (initial level (2^96))

def result (level stop highest lowest : Nat) : Nat × Bool :=
  let st := run level stop highest lowest
  (st.loss,st.valid)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem six_small_bands :
    result 12 0 6 3 = (125117878674151196343299160238,true) ∧
    result 12 1 6 3 = (196020648832602038825744886107,true) ∧
    result 15 0 6 3 = (125117878674151196343299160238,true) ∧
    result 15 1 6 3 = (96331368932808301254341271979,true) ∧
    result 18 0 6 3 = (106425636898489767312709839354,true) ∧
    result 18 1 6 3 = (57994687657407287864214452938,true) := by decide +kernel

end Fleet687.Rosser.Integer

#print axioms Fleet687.Rosser.Integer.six_small_bands
