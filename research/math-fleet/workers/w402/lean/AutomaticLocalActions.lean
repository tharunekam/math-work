import RanklessLocal

namespace W402

def automaticResidual (idx pivot j : ℕ) (old : Array (List ℕ)) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let get := fun u => old[u]?.getD []
  let residual := fun _ : Unit =>
    if bits%2 = 0 then neighborResidual idx pivot j get (5+8*(bits/2))
    else if bits%4 = 1 then neighborResidual idx pivot j get (1+8*(bits/4))
    else neighborResidual idx pivot j get (7+8*(bits/4))
  if (get j).isEmpty || old.size < 8 then residual ()
  else
    match findClosingPath old (closingLayers old j 6) j 6 pivot [pivot] with
    | some path => ((.ring pivot j path,.ordinary .none),bits)
    | none =>
      if old.size < 16 then residual ()
      else
        match findClosingPath old (closingLayers old j 14) j 14 pivot [pivot] with
        | some path => ((.ring pivot j path,.ordinary .none),bits)
        | none => residual ()

def automaticActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::automaticActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::automaticActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := automaticResidual idx pivot j old bits
        act::automaticActions idx pivot old seen count (j+1) rest

end W402
