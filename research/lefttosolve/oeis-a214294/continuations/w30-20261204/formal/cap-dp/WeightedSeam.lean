import WeightedPhysical

/-! Certified disjoint join of the two upper half-column frontiers. -/
namespace CapDP.WeightedSeam
open CapDP.GeometryTransfer CapDP.RowMachine CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedPhysical

def FitsPair (w e : PairDigit) : Prop :=
  ¬ (w.val.testBit 0=true ∧ e.val.testBit 1=true) ∧
  ¬ (w.val.testBit 1=true ∧ e.val.testBit 0=true)
instance (w e : PairDigit) : Decidable (FitsPair w e) := by
  unfold FitsPair
  infer_instance

def vacancy (measured a b : Bool) : Nat := (measured && !(a || b)).toNat

def seamCharge (measured : Bool) (w e : PairDigit) : Nat :=
  vacancy measured (w.val.testBit 0) (e.val.testBit 1) +
    vacancy measured (w.val.testBit 1) (e.val.testBit 0)

inductive SeamPath : List Bool → List PairDigit → List PairDigit → Nat → Prop
  | done : SeamPath [] [] [] 0
  | step {m : Bool} {ms : List Bool} {w e : PairDigit} {ws es : List PairDigit} {n : Nat}
      (clear : FitsPair w e) (tail : SeamPath ms ws es n) :
      SeamPath (m::ms) (w::ws) (e::es) (seamCharge m w e+n)

/-- A negative certificate that two accepted root languages contain no
collision-free pair whose two common columns incur precisely this charge. -/
def excluded (child : Children) : List Bool → Nat → Nat → Nat → Bool
  | [], a, b, rem => decide (a≠1 ∨ b≠1 ∨ rem≠0)
  | m::ms, a, b, rem =>
    if a=0 ∨ b=0 then true else
      (List.finRange 4).all fun w => (List.finRange 4).all fun e =>
        if FitsPair w e ∧ seamCharge m w e≤rem then
          excluded child ms (child a w) (child b e) (rem-seamCharge m w e)
        else true

theorem excludes_path (child : Children) (dead : ∀ i, child 0 i=0)
    {ms : List Bool} {ws es : List PairDigit} {n : Nat} (path : SeamPath ms ws es n)
    {a b : Nat} (check : excluded child ms a b n=true)
    (west : Reads child a ws) (east : Reads child b es) : False := by
  induction path generalizing a b with
  | done =>
    change decide (a≠1 ∨ b≠1 ∨ (0 : Nat)≠0)=true at check
    rcases of_decide_eq_true check with hw | he | hz
    · exact hw west
    · exact he east
    · exact hz rfl
  | @step m ms w e ws es n clear tail ih =>
    by_cases bad : a=0 ∨ b=0
    · rcases bad with rfl|rfl
      · exact dead_rejects child dead _ west
      · exact dead_rejects child dead _ east
    · simp only [excluded,if_neg bad] at check
      have westRow := List.all_eq_true.mp check w (List.mem_finRange w)
      have eastRow := List.all_eq_true.mp westRow e (List.mem_finRange e)
      have allowed : FitsPair w e ∧ seamCharge m w e ≤ seamCharge m w e+n := ⟨clear,by omega⟩
      have rem : seamCharge m w e+n-seamCharge m w e=n := by omega
      simp only [if_pos allowed,rem] at eastRow
      exact ih eastRow west east

theorem physical_pair (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (r : Nat) :
    FitsPair (carryDigit w r) (carryDigit e r) := by
  simp only [FitsPair,carryDigit,pair_low,pair_high,decide_eq_true_eq]
  exact ⟨fun p => Finset.disjoint_left.mp left p.1 p.2,fun p => Finset.disjoint_left.mp right p.1 p.2⟩

theorem one_vacancy (h r : Nat) (a b : Rows) :
    vacancy (decide (r<h)) (decide (r∈a)) (decide (r∈b)) =
      if r<h ∧ r∉a∪b then 1 else 0 := by
  by_cases measured : r<h <;> by_cases x : r∈a <;> by_cases y : r∈b <;>
    simp [vacancy,measured,x,y]

theorem actual_seam_charge (h r : Nat) (w e : Boundary) :
    seamCharge (decide (r<h)) (carryDigit w r) (carryDigit e r) =
      (if r<h ∧ r∉w.now∪e.next then 1 else 0) +
      (if r<h ∧ r∉w.next∪e.now then 1 else 0) := by
  simp only [seamCharge,carryDigit,pair_low,pair_high,one_vacancy]

theorem sample_path (h n c : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) :
    SeamPath (sample (fun r => decide (r<h)) n c)
      (sample (carryDigit w) n c) (sample (carryDigit e) n c)
      ((window h n c (w.now∪e.next)).card + (window h n c (w.next∪e.now)).card) := by
  induction n generalizing c with
  | zero =>
    have empty (s : Rows) : window h 0 c s=∅ := by
      ext r
      simp only [window,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      omega
    rw [empty,empty]
    exact SeamPath.done
  | succ n ih =>
    have total : (window h (n+1) c (w.now∪e.next)).card + (window h (n+1) c (w.next∪e.now)).card =
      seamCharge (decide (c<h)) (carryDigit w c) (carryDigit e c) +
      ((window h n (c+1) (w.now∪e.next)).card + (window h n (c+1) (w.next∪e.now)).card) := by
        rw [window_card,window_card,actual_seam_charge]
        omega
    rw [total]
    exact SeamPath.step (physical_pair _ _ left right c) (ih (c+1))

def seamLayout (h : Nat) := sample (fun r => decide (r<h)) (h+2) 0

def vacancies (h : Nat) (w e : Boundary) : Nat :=
  (Finset.range h \ (w.now∪e.next)).card + (Finset.range h \ (w.next∪e.now)).card

theorem actual_excludes (h : Nat) (w e : Boundary) (left : Disjoint w.now e.next)
    (right : Disjoint w.next e.now) (child : Children) (dead : ∀ i, child 0 i=0)
    (a b : Nat) (west : Reads child a (stateWord h w)) (east : Reads child b (stateWord h e))
    (certificate : excluded child (seamLayout h) a b (vacancies h w e)=true) : False := by
  have physical := sample_path h (h+2) 0 w e left right
  rw [window_full,window_full] at physical
  exact excludes_path child dead physical certificate west east

end CapDP.WeightedSeam
