module
prelude
public import OrdinarySeedCore
public section

namespace Erdos132.DenseProjection.MarkedSpoke
open OrdinarySeed AllSix

/-- Digits 3 and 4 prescribe an exceptional spoke. Digit 5 selects the next
ordinary ternary digit of the free input row. -/
@[expose] def maskDigit (mask j : Nat) : Nat := mask / 8^j % 8

@[expose] def freeBefore (mask j : Nat) : Nat :=
  ((List.range j).filter fun i => decide (maskDigit mask i=5)).length

@[expose] def spoke (mask row j : Nat) : Nat :=
  let v := maskDigit mask j
  if v=5 then row / 3^(freeBefore mask j) % 3 else v

@[expose] def edge (root mask row i j : Nat) : Nat :=
  if i=7 then spoke mask row j
  else if j=7 then spoke mask row i
  else extended 7 root 0 i j

@[expose] def face (root mask row chart : Nat) : List Nat :=
  edges6.map fun e => edge root mask row (atVertex chart e.1) (atVertex chart e.2)

structure Evidence where
  root : Nat
  mask : Nat
  layouts : List Nat
  positive : List Nat
  selectors : Array (Array Nat)

@[expose] def legal (s : Evidence) : Bool :=
  s.layouts.all fun c => decide (chartVertices c).Nodup &&
    (chartVertices c).all (fun v => decide (v<8))

@[expose] def check (s : Evidence) (row : Nat) : Bool :=
  let c := s.selectors[row/64]![row%64]!
  let w := face s.root s.mask row c
  decide (row∈s.positive) || (decide (c∈s.layouts) &&
    (decide (w.eraseDups.length≤4) && !recognizes (encoded w)))

/-- A rejected face must use at most four actual colours. The unrestricted
fifth colour can occur on every other edge of the eight sites. -/
theorem permitted (s : Evidence) (row : Nat) (typed : legal s=true)
    (pass : check s row=true)
    (physical : ∀ c, (chartVertices c).Nodup → (∀ v∈chartVertices c, v<8) →
      (face s.root s.mask row c).eraseDups.length≤4 →
      recognizes (encoded (face s.root s.mask row c))=true) : row∈s.positive := by
  by_cases allowed : row∈s.positive
  · exact allowed
  · let c := s.selectors[row/64]![row%64]!
    let w := face s.root s.mask row c
    change (decide (row∈s.positive) || (decide (c∈s.layouts) &&
      (decide (w.eraseDups.length≤4) && !recognizes (encoded w))))=true at pass
    have no : decide (row∈s.positive)=false := by simp [allowed]
    simp only [no,Bool.false_or] at pass
    obtain ⟨belong,more⟩ := Bool.and_eq_true.mp pass
    obtain ⟨four,absent⟩ := Bool.and_eq_true.mp more
    have ok := List.all_eq_true.mp typed c (of_decide_eq_true belong)
    obtain ⟨uniq,small⟩ := Bool.and_eq_true.mp ok
    have actual : recognizes (encoded w)=true := physical c (of_decide_eq_true uniq)
      (fun v hv => of_decide_eq_true (List.all_eq_true.mp small v hv)) (of_decide_eq_true four)
    simp [actual] at absent

end Erdos132.DenseProjection.MarkedSpoke
#print axioms Erdos132.DenseProjection.MarkedSpoke.permitted
