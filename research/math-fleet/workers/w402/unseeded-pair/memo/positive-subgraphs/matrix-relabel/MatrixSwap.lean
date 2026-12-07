import Init

/-! Simultaneously exchange two columns and two rows of a 22-by-22 packed adjacency matrix. -/
namespace W402.MatrixSwap

def toggles (bits mask distance : Nat) : Nat := (bits ^^^ (bits >>> distance)) &&& mask

def exchange (bits mask distance : Nat) : Nat :=
  (bits ^^^ toggles bits mask distance) ^^^ (toggles bits mask distance <<< distance)

def sourceIndex (mask distance index : Nat) : Nat :=
  if mask.testBit index then distance + index
  else if (mask <<< distance).testBit index then index - distance else index

private theorem toggles_bit (bits mask distance index : Nat) :
    (toggles bits mask distance).testBit index =
      ((bits.testBit index ^^ bits.testBit (distance + index)) && mask.testBit index) := by
  simp only [toggles, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]

private theorem shifted_toggles_bit (bits mask distance index : Nat) :
    (toggles bits mask distance <<< distance).testBit index =
      ((bits.testBit (index-distance) ^^ bits.testBit index) &&
        (mask <<< distance).testBit index) := by
  simp only [Nat.testBit_shiftLeft, toggles_bit]
  by_cases inside : distance ≤ index
  · simp only [decide_eq_true inside, Bool.true_and, show distance+(index-distance)=index by omega]
  · simp only [decide_eq_false inside, Bool.false_and, Bool.and_false]

private theorem route (x y z low high : Bool) (disjoint : (low && high) = false) :
    ((x ^^ ((x ^^ y) && low)) ^^ ((z ^^ x) && high)) =
      (if low then y else if high then z else x) := by
  cases x <;> cases y <;> cases z <;> cases low <;> cases high <;> first | rfl | contradiction

theorem exchange_bit (bits mask distance index : Nat) (separate : mask &&& (mask <<< distance) = 0) :
    (exchange bits mask distance).testBit index = bits.testBit (sourceIndex mask distance index) := by
  have disjoint := congrArg (fun v : Nat => v.testBit index) separate
  change (mask &&& (mask <<< distance)).testBit index = (0 : Nat).testBit index at disjoint
  rw [Nat.testBit_and, Nat.zero_testBit] at disjoint
  rw [exchange, Nat.testBit_xor, Nat.testBit_xor, toggles_bit, shifted_toggles_bit, route _ _ _ _ _ disjoint]
  unfold sourceIndex
  cases (mask.testBit index) <;> cases ((mask <<< distance).testBit index) <;> rfl

def columns (a : Nat) : Nat := 0x40000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001 <<< a

def rows (a : Nat) : Nat := 4194303 <<< (22*a)

def permute (lo hi i : Fin 22) : Fin 22 :=
  if i.val = lo.val then hi else if i.val = hi.val then lo else i

private theorem col_bits : ∀ a i j : Fin 22,
    (columns a.val).testBit (22*i.val+j.val) = decide (j.val=a.val) := by
  decide +kernel

private theorem row_bits : ∀ a i j : Fin 22,
    (rows a.val).testBit (22*i.val+j.val) = decide (i.val=a.val) := by
  decide +kernel

private theorem col_separate : ∀ a b : Fin 22, a.val < b.val → columns a.val &&& columns b.val = 0 := by
  decide +kernel

private theorem row_separate : ∀ a b : Fin 22, a.val < b.val → rows a.val &&& rows b.val = 0 := by
  decide +kernel

private theorem shift_col (a b : Fin 22) (lt : a.val < b.val) :
    columns a.val <<< (b.val-a.val) = columns b.val := by
  unfold columns
  rw [← Nat.shiftLeft_add, show a.val + (b.val-a.val) = b.val by omega]

private theorem shift_row (a b : Fin 22) (lt : a.val < b.val) :
    rows a.val <<< (22*(b.val-a.val)) = rows b.val := by
  unfold rows
  rw [← Nat.shiftLeft_add, show 22*a.val + 22*(b.val-a.val) = 22*b.val by omega]

private theorem col_source (a b i j : Fin 22) (lt : a.val < b.val) :
    sourceIndex (columns a.val) (b.val-a.val) (22*i.val+j.val) =
      22*i.val+(permute a b j).val := by
  simp only [sourceIndex, shift_col a b lt, col_bits, decide_eq_true_eq, permute]
  by_cases low : j.val=a.val
  · simp only [if_pos low]
    omega
  · simp only [if_neg low]
    by_cases high : j.val=b.val
    · simp only [if_pos high]
      omega
    · simp only [if_neg high]

private theorem row_source (a b i j : Fin 22) (lt : a.val < b.val) :
    sourceIndex (rows a.val) (22*(b.val-a.val)) (22*i.val+j.val) =
      22*(permute a b i).val+j.val := by
  simp only [sourceIndex, shift_row a b lt, row_bits, decide_eq_true_eq, permute]
  by_cases low : i.val=a.val
  · simp only [if_pos low]
    omega
  · simp only [if_neg low]
    by_cases high : i.val=b.val
    · simp only [if_pos high]
      omega
    · simp only [if_neg high]

def graph (bits : Nat) (a b : Fin 22) : Nat :=
  exchange (exchange bits (columns a.val) (b.val-a.val)) (rows a.val) (22*(b.val-a.val))

theorem graph_bit (bits : Nat) (a b i j : Fin 22) (lt : a.val < b.val) :
    (graph bits a b).testBit (22*i.val+j.val) =
      bits.testBit (22*(permute a b i).val+(permute a b j).val) := by
  have dr : rows a.val &&& (rows a.val <<< (22*(b.val-a.val))) = 0 := by
    rw [shift_row a b lt]
    exact row_separate a b lt
  have dc : columns a.val &&& (columns a.val <<< (b.val-a.val)) = 0 := by
    rw [shift_col a b lt]
    exact col_separate a b lt
  rw [graph, exchange_bit _ _ _ _ dr, row_source a b i j lt,
    exchange_bit _ _ _ _ dc, col_source a b (permute a b i) j lt]

structure Step where
  lo : Fin 22
  hi : Fin 22
  ordered : lo.val < hi.val

theorem permute_twice (a b i : Fin 22) (lt : a.val < b.val) :
    permute a b (permute a b i) = i := by
  by_cases low : i.val=a.val
  · have same : i=a := Fin.ext low
    subst i
    simp [permute, Nat.ne_of_gt lt]
  · by_cases high : i.val=b.val
    · have same : i=b := Fin.ext high
      subst i
      simp [permute, Nat.ne_of_gt lt]
    · simp [permute, low, high]

def image : List Step → Fin 22 → Fin 22
  | [], i => i
  | s::rest, i => image rest (permute s.lo s.hi i)

def relabel : List Step → Nat → Nat
  | [], bits => bits
  | s::rest, bits => relabel rest (graph bits s.lo s.hi)

theorem image_injective (word : List Step) (i j : Fin 22) (same : image word i = image word j) : i=j := by
  induction word generalizing i j with
  | nil => exact same
  | cons step tail ih =>
    have one := ih (permute step.lo step.hi i) (permute step.lo step.hi j) same
    have two := congrArg (permute step.lo step.hi) one
    simpa only [permute_twice _ _ _ step.ordered] using two

theorem relabel_bit (word : List Step) (bits : Nat) (i j : Fin 22) :
    (relabel word bits).testBit (22*(image word i).val+(image word j).val) =
      bits.testBit (22*i.val+j.val) := by
  induction word generalizing bits i j with
  | nil => rfl
  | cons step tail ih =>
    let ii := permute step.lo step.hi i
    let jj := permute step.lo step.hi j
    have first := ih (graph bits step.lo step.hi) ii jj
    have second := graph_bit bits step.lo step.hi ii jj step.ordered
    change (relabel tail (graph bits step.lo step.hi)).testBit
      (22*(image tail ii).val+(image tail jj).val) = bits.testBit (22*i.val+j.val)
    exact first.trans (by simpa only [ii, jj, permute_twice _ _ _ step.ordered] using second)

theorem subgraph_edges (word : List Step) (small large : Nat)
    (subset : relabel word small &&& large = relabel word small)
    (i j : Fin 22) (edge : small.testBit (22*i.val+j.val) = true) :
    large.testBit (22*(image word i).val+(image word j).val) = true := by
  let k := 22*(image word i).val+(image word j).val
  have present : (relabel word small).testBit k = true := (relabel_bit word small i j).trans edge
  have both := congrArg (fun bits : Nat => bits.testBit k) subset
  change (relabel word small &&& large).testBit k = (relabel word small).testBit k at both
  rw [Nat.testBit_and, present, Bool.true_and] at both
  exact both

end W402.MatrixSwap

#print axioms W402.MatrixSwap.exchange_bit
#print axioms W402.MatrixSwap.graph_bit
#print axioms W402.MatrixSwap.image_injective
#print axioms W402.MatrixSwap.relabel_bit
#print axioms W402.MatrixSwap.subgraph_edges
