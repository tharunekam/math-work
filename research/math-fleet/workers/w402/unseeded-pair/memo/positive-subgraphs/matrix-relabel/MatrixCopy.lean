import MatrixSwap

/-! A transposition certificate for labeled positive subgraph containment. -/
namespace W402.MatrixSwap

def marker (a : Nat) := 1 <<< a

private theorem marker_bit : ∀ a i : Fin 22,
    (marker a.val).testBit i.val = decide (i.val=a.val) := by decide +kernel

private theorem marker_separate : ∀ a b : Fin 22, a.val < b.val → marker a.val &&& marker b.val = 0 := by
  decide +kernel

private theorem shift_marker (a b : Fin 22) (lt : a.val < b.val) :
    marker a.val <<< (b.val-a.val) = marker b.val := by
  unfold marker
  rw [← Nat.shiftLeft_add, show a.val + (b.val-a.val) = b.val by omega]

private theorem marker_source (a b i : Fin 22) (lt : a.val < b.val) :
    sourceIndex (marker a.val) (b.val-a.val) i.val = (permute a b i).val := by
  simp only [sourceIndex, shift_marker a b lt, marker_bit, decide_eq_true_eq, permute]
  by_cases low : i.val=a.val
  · simp only [if_pos low]
    omega
  · simp only [if_neg low]
    by_cases high : i.val=b.val
    · simp only [if_pos high]
      omega
    · simp only [if_neg high]

def domain : List Step → Nat → Nat
  | [], bits => bits
  | s::rest, bits => domain rest (exchange bits (marker s.lo.val) (s.hi.val-s.lo.val))

theorem domain_bit (word : List Step) (bits : Nat) (i : Fin 22) :
    (domain word bits).testBit (image word i).val = bits.testBit i.val := by
  induction word generalizing bits i with
  | nil => rfl
  | cons step tail ih =>
    let ii := permute step.lo step.hi i
    have separate : marker step.lo.val &&& (marker step.lo.val <<< (step.hi.val-step.lo.val))=0 := by
      rw [shift_marker step.lo step.hi step.ordered]
      exact marker_separate _ _ step.ordered
    have first := ih (exchange bits (marker step.lo.val) (step.hi.val-step.lo.val)) ii
    have second := exchange_bit bits (marker step.lo.val) (step.hi.val-step.lo.val) ii.val separate
    have source : sourceIndex (marker step.lo.val) (step.hi.val-step.lo.val) ii.val = i.val := by
      rw [marker_source _ _ _ step.ordered]
      exact congrArg Fin.val (permute_twice _ _ _ step.ordered)
    exact first.trans (second.trans (congrArg bits.testBit source))

def spanMask (size : Nat) := (1 <<< size)-1

private theorem span_bit : ∀ size i : Fin 22,
    (spanMask size.val).testBit i.val = decide (i.val<size.val) := by decide +kernel

def squareMask : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0xc00003
  | 3 => 0x700001c00007
  | 4 => 0x3c0000f00003c0000f
  | 5 => 0x1f00007c0001f00007c0001f
  | 6 => 0xfc0003f0000fc0003f0000fc0003f
  | 7 => 0x7f0001fc0007f0001fc0007f0001fc0007f
  | 8 => 0x3fc000ff0003fc000ff0003fc000ff0003fc000ff
  | 9 => 0x1ff0007fc001ff0007fc001ff0007fc001ff0007fc001ff
  | 10 => 0xffc003ff000ffc003ff000ffc003ff000ffc003ff000ffc003ff
  | 11 => 0x7ff001ffc007ff001ffc007ff001ffc007ff001ffc007ff001ffc007ff
  | 12 => 0x3ffc00fff003ffc00fff003ffc00fff003ffc00fff003ffc00fff003ffc00fff
  | 13 => 0x1fff007ffc01fff007ffc01fff007ffc01fff007ffc01fff007ffc01fff007ffc01fff
  | 14 => 0xfffc03fff00fffc03fff00fffc03fff00fffc03fff00fffc03fff00fffc03fff00fffc03fff
  | 15 => 0x7fff01fffc07fff01fffc07fff01fffc07fff01fffc07fff01fffc07fff01fffc07fff01fffc07fff
  | 16 => 0x3fffc0ffff03fffc0ffff03fffc0ffff03fffc0ffff03fffc0ffff03fffc0ffff03fffc0ffff03fffc0ffff
  | 17 => 0x1ffff07fffc1ffff07fffc1ffff07fffc1ffff07fffc1ffff07fffc1ffff07fffc1ffff07fffc1ffff07fffc1ffff
  | 18 => 0xffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff0ffffc3ffff
  | 19 => 0x7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff1ffffc7ffff
  | 20 => 0x3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff3ffffcfffff
  | 21 => 0x1fffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff
  | _ => 0

private theorem square_bit : ∀ size i j : Fin 22,
    (squareMask size.val).testBit (22*i.val+j.val) = decide (i.val<size.val ∧ j.val<size.val) := by
  decide +kernel

theorem range_of_domain (word : List Step) (size target : Fin 22)
    (cover : domain word (spanMask size.val) >>> target.val = 0) (i : Fin 22) (inside : i.val < size.val) :
    (image word i).val < target.val := by
  have hit := (domain_bit word (spanMask size.val) i).trans ((span_bit size i).trans (decide_eq_true inside))
  by_contra outside
  have impossibleBit := congrArg (fun n : Nat => n.testBit ((image word i).val-target.val)) cover
  change (domain word (spanMask size.val) >>> target.val).testBit ((image word i).val-target.val) =
    (0 : Nat).testBit ((image word i).val-target.val) at impossibleBit
  rw [Nat.testBit_shiftRight, Nat.zero_testBit,
    show target.val+((image word i).val-target.val)=(image word i).val by omega, hit] at impossibleBit
  cases impossibleBit

theorem square_bounds (size i j : Fin 22) (bits : Nat) (bounded : bits &&& squareMask size.val = bits)
    (edge : bits.testBit (22*i.val+j.val) = true) : i.val < size.val ∧ j.val < size.val := by
  have eq := congrArg (fun n : Nat => n.testBit (22*i.val+j.val)) bounded
  change (bits &&& squareMask size.val).testBit (22*i.val+j.val) = bits.testBit (22*i.val+j.val) at eq
  rw [Nat.testBit_and, edge, Bool.true_and, square_bit size i j] at eq
  exact of_decide_eq_true eq

def marked (word : List Step) : Prop :=
  (((image word 0).val=0 ∧ (image word 1).val=1) ∨ ((image word 0).val=1 ∧ (image word 1).val=0))

def copyCheck (word : List Step) (small large : Nat) (bits target : Nat) : Bool :=
  let moved := relabel word bits
  decide (2 ≤ small ∧ small ≤ large ∧ large < 22 ∧ bits &&& squareMask small = bits ∧
    domain word (spanMask small) >>> large = 0 ∧ moved &&& target = moved) &&
    decide ((((image word 0).val=0 ∧ (image word 1).val=1) ∨ ((image word 0).val=1 ∧ (image word 1).val=0)))

theorem copy_sound (word : List Step) (small large bits target : Nat)
    (accepted : copyCheck word small large bits target = true) :
    2 ≤ small ∧ small ≤ large ∧
    (∀ i : Fin 22, i.val < small → (image word i).val < large) ∧
    (∀ i j : Fin 22, (image word i).val = (image word j).val → i.val=j.val) ∧
    (∀ i j : Fin 22, bits.testBit (22*i.val+j.val) = true →
      i.val<small ∧ j.val<small ∧ target.testBit (22*(image word i).val+(image word j).val) = true) ∧
    marked word := by
  obtain ⟨geometry, marks⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨two, sizes, bound, square, covered, subset⟩ := of_decide_eq_true geometry
  let s : Fin 22 := ⟨small, by omega⟩
  let t : Fin 22 := ⟨large, bound⟩
  refine ⟨two, sizes, ?_, ?_, ?_, of_decide_eq_true marks⟩
  · exact fun i hi => range_of_domain word s t covered i hi
  · intro i j same
    exact congrArg Fin.val (image_injective word i j (Fin.ext same))
  · intro i j edge
    obtain ⟨hi,hj⟩ := square_bounds s i j bits square edge
    exact ⟨hi,hj,subgraph_edges word bits target subset i j edge⟩

end W402.MatrixSwap

#print axioms W402.MatrixSwap.domain_bit
#print axioms W402.MatrixSwap.range_of_domain
#print axioms W402.MatrixSwap.square_bounds
#print axioms W402.MatrixSwap.copy_sound
