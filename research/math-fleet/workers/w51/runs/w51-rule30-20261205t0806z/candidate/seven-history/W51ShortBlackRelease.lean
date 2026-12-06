import W51BitParallel
import W51SevenHistory

/-! The first eastern black immediately after a stretch of black
observations. The nine-tick reset was proved in Rule30PrizeKit's
Rule30BlackRuns. The finite certificates below concern shorter
stretches and allow arbitrary exteriors. -/
namespace W51.ShortBlackRelease

open W51.SevenHistory W51.BitParallel

/-- Offset zero is the first cell strictly east of the driver. -/
def FirstEast (s : Nat → Int → Bool) (T : Nat) (c : Int) (j : Nat) : Prop :=
  (∀ i, i<j → s T (c+((i+1 : Nat) : Int))=false) ∧
    s T (c+((j+1 : Nat) : Int))=true

private def plane (w : Nat) : Nat → Nat → Nat
  | 0,j => inputPlane w j
  | t+1,0 => mask w ^^^ (plane w t 0 ||| plane w t 1)
  | t+1,j+1 => plane w t j ^^^ (plane w t (j+1) ||| plane w t (j+2))

private theorem observation (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (w r : Nat) (black : ∀ t, t<r → s (T+t) c=true) :
    ∀ (t j : Nat), t≤r → t+j<w →
    (plane w t j).testBit (pack (fun i => s T (c+((i+1 : Nat) : Int))) w 0)=
      s (T+t) (c+((j+1 : Nat) : Int)) := by
  let f (i : Nat) := s T (c+((i+1 : Nat) : Int))
  let x := pack f w 0
  have inside : x<2^w := packed_bound f w 0
  intro t
  induction t with
  | zero =>
    intro j _ early
    change (inputPlane w j).testBit x=s T (c+((j+1 : Nat) : Int))
    rw [variable_value w j x inside]
    simpa only [x,f,Nat.zero_add] using packed_value f w 0 j (by omega)
  | succ t ih =>
    intro j time early
    let v := c+((j+1 : Nat) : Int)
    have rule := ev (T+t) v
    cases j with
    | zero =>
      change (mask w ^^^ (plane w t 0 ||| plane w t 1)).testBit x=s ((T+t)+1) (c+1)
      change s ((T+t)+1) (c+1)=xor (s (T+t) (c+1-1)) (s (T+t) (c+1) || s (T+t) (c+1+1)) at rule
      rw [Nat.testBit_xor,Nat.testBit_or,mask_value w x inside,ih 0 (by omega) (by omega),
        ih 1 (by omega) (by omega),rule,show c+1-1=c by omega,black t (by omega)]
      rw [show c+((0+1 : Nat) : Int)=c+1 by omega,
        show c+((1+1 : Nat) : Int)=c+1+1 by omega]
    | succ j =>
      change (plane w t j ^^^ (plane w t (j+1) ||| plane w t (j+2))).testBit x=
        s ((T+t)+1) (c+((j+1+1 : Nat) : Int))
      rw [Nat.testBit_xor,Nat.testBit_or,ih j (by omega) (by omega),
        ih (j+1) (by omega) (by omega),ih (j+2) (by omega) (by omega),rule]
      have left : c+((j+1+1 : Nat) : Int)-1=c+((j+1 : Nat) : Int) := by omega
      have right : c+((j+1+1 : Nat) : Int)+1=c+((j+2+1 : Nat) : Int) := by omega
      change _=xor (s (T+t) (c+((j+1+1 : Nat) : Int)-1)) (_ || s (T+t) (c+((j+1+1 : Nat) : Int)+1))
      rw [left,right]

private def whites (w r : Nat) : Nat → Nat
  | 0 => mask w
  | j+1 => whites w r j &&& (mask w ^^^ plane w r j)

private theorem prefix_spec (w r x j : Nat) (inside : x<2^w) :
    (whites w r j).testBit x=true ↔ ∀ i, i<j → (plane w r i).testBit x=false := by
  induction j with
  | zero => rw [whites,mask_value w x inside]; exact ⟨fun _ i h => by omega,fun _ => rfl⟩
  | succ j ih =>
    rw [whites,Nat.testBit_and,Nat.testBit_xor,mask_value w x inside,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨prior,last⟩ i hi
      by_cases earlier : i<j
      · exact ih.mp prior i earlier
      · have same : i=j := by omega
        subst i
        cases h : (plane w r j).testBit x <;> simp_all
    · intro allWhite
      refine ⟨ih.mpr (fun i hi => allWhite i (by omega)),?_⟩
      rw [allWhite j (by omega)] <;> rfl

private def exactMask (w r j : Nat) := whites w r j &&& plane w r j

private def cover (w r : Nat) : List Nat → Nat
  | [] => 0
  | j::rest => exactMask w r j ||| cover w r rest

private theorem choose (w r x : Nat) (ls : List Nat) (yes : (cover w r ls).testBit x=true) :
    ∃ j∈ls, (exactMask w r j).testBit x=true := by
  induction ls with
  | nil =>
    simp only [cover,Nat.zero_testBit] at yes
    contradiction
  | cons j ls ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true_iff] at yes
    rcases yes with now | later
    · exact ⟨j,by simp,now⟩
    · obtain ⟨k,member,first⟩ := ih later
      exact ⟨k,List.mem_cons_of_mem j member,first⟩

private theorem cover_sound (w r : Nat) (ls : List Nat)
    (size : ∀ j∈ls, r+j<w) (cert : cover w r ls=mask w)
    (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ t, t<r → s (T+t) c=true) :
    ∃ j∈ls, FirstEast s (T+r) c j := by
  let x := pack (fun i => s T (c+((i+1 : Nat) : Int))) w 0
  have inside : x<2^w := packed_bound _ w 0
  obtain ⟨j,member,first⟩ := choose w r x ls (by rw [cert,mask_value w x inside])
  have fits := size j member
  rw [exactMask,Nat.testBit_and,Bool.and_eq_true_iff] at first
  have data := observation s ev T c w r black r
  refine ⟨j,member,fun i hi => ?_,?_⟩
  · exact (data i (Nat.le_refl _) (by omega)).symm.trans ((prefix_spec w r x j inside).mp first.1 i hi)
  · exact (data j (Nat.le_refl _) fits).symm.trans first.2

private theorem forbid_sound (w r j : Nat) (size : r+j<w) (cert : exactMask w r j=0)
    (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ t, t<r → s (T+t) c=true) : ¬FirstEast s (T+r) c j := by
  intro first
  let x := pack (fun i => s T (c+((i+1 : Nat) : Int))) w 0
  have inside : x<2^w := packed_bound _ w 0
  have data := observation s ev T c w r black r
  have bit : (exactMask w r j).testBit x=true := by
    rw [exactMask,Nat.testBit_and,Bool.and_eq_true_iff]
    refine ⟨(prefix_spec w r x j inside).mpr ?_,(data j (Nat.le_refl _) size).trans first.2⟩
    exact fun i hi => (data i (Nat.le_refl _) (by omega)).trans (first.1 i hi)
  rw [cert,Nat.zero_testBit] at bit
  contradiction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem four_table : exactMask 8 4 3=0 := by decide +kernel
private theorem six_table : cover 17 6 [0,1,4,5,6,7,8,9,10]=mask 17 := by decide +kernel
private theorem eight_table : cover 10 8 [0,1]=mask 10 := by decide +kernel

/-- After four black observations the nearest eastern black cannot
have distance four, even when the semi-infinite eastern row is arbitrary. -/
theorem four (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ t, t<4 → s (T+t) c=true) : ¬FirstEast s (T+4) c 3 :=
  forbid_sound 8 4 3 (by decide) four_table s ev T c black

/-- Six black observations force the nearest eastern black into the
sharp set of distances 1, 2, 5, 6, 7, 8, 9, 10, 11. -/
theorem six (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ t, t<6 → s (T+t) c=true) :
    ∃ j∈[0,1,4,5,6,7,8,9,10], FirstEast s (T+6) c j :=
  cover_sound 17 6 _ (by intro j hj; simp at hj; omega) six_table s ev T c black

theorem eight (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ t, t<8 → s (T+t) c=true) :
    ∃ j∈[0,1], FirstEast s (T+8) c j :=
  cover_sound 10 8 _ (by intro j hj; simp at hj; omega) eight_table s ev T c black

/-- Realizability with both exteriors zero outside a single finite window. -/
private def start (n e : Nat) (x : Int) : Bool :=
  if x < -7 ∨ 14 < x then false else
  if x<0 then n.testBit ((-x-1).toNat) else
  if x=0 then true else e.testBit (x.toNat-1)

private def path (n e : Nat) : Nat → Int → Bool
  | 0,x => start n e x
  | t+1,x => xor (path n e t (x-1)) (path n e t x || path n e t (x+1))

private def western : Nat → Nat
  | 6 => 10
  | 7 => 106
  | _ => 42

private def eastern : Nat → Nat → Nat
  | 6,0 => 7
  | 6,1 => 0
  | 6,4 => 28
  | 6,5 => 252
  | 6,6 => 60
  | 6,7 => 316
  | 6,8 => 4092
  | 6,9 => 2044
  | 6,10 => 10236
  | 7,0 => 28
  | 7,1 => 0
  | 7,4 => 37
  | 7,5 => 549
  | 7,6 => 19
  | 7,7 => 229
  | 7,8 => 1171
  | 7,9 => 4389
  | 7,10 => 7315
  | 8,0 => 19
  | 8,1 => 0
  | _,_ => 0

def Attainable (r j : Nat) : Prop :=
  ((r=6 ∨ r=7) ∧ j≤10 ∧ j≠2 ∧ j≠3) ∨ (r=8 ∧ j≤1)

private instance (r j : Nat) : Decidable (Attainable r j) := by unfold Attainable; infer_instance

private def Sample (r j : Nat) : Prop :=
  let s := path (western r) (eastern r j)
  (∀ t : Fin r, s t.val 0=true) ∧ s r 0=false ∧
    (∀ i : Fin j, s r ((i.val+1 : Nat) : Int)=false) ∧ s r ((j+1 : Nat) : Int)=true

private instance (r j : Nat) : Decidable (Sample r j) := by unfold Sample; infer_instance

private theorem samples : ∀ r : Fin 9, ∀ j : Fin 11, Attainable r.val j.val → Sample r.val j.val := by
  decide +kernel

/-- Every distance in the six- and eight-tick bounds occurs at an actual
release (the center is white on the next tick). The six-tick list is
also attained after exactly seven black ticks. -/
theorem attained (r j : Nat) (yes : Attainable r j) :
    ∃ s : Nat → Int → Bool, Evolves s ∧ (∀ x, x < -7 ∨ 14 < x → s 0 x=false) ∧
      (∀ t, t<r → s t 0=true) ∧ s r 0=false ∧ FirstEast s r 0 j := by
  have bounds : r<9 ∧ j<11 := by unfold Attainable at yes; omega
  obtain ⟨prior,last,pale,dark⟩ := samples ⟨r,bounds.1⟩ ⟨j,bounds.2⟩ yes
  let s := path (western r) (eastern r j)
  refine ⟨s,fun _ _ => rfl,?_,fun t ht => prior ⟨t,ht⟩,last,?_,?_⟩
  · intro x outside
    change start _ _ x=false
    rw [start,if_pos outside]
  · intro i hi
    simpa only [Int.zero_add] using pale ⟨i,hi⟩
  · simpa only [Int.zero_add] using dark

#print axioms attained

#print axioms four
#print axioms six
#print axioms eight
end W51.ShortBlackRelease
