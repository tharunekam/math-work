import OuterSix

namespace FourTermInterval.OuterTwenty
open FourTermInterval.Extrema

def board (left near tail i : Nat) : Bool :=
  if i < 45 then left.testBit i else joined near tail (i-45)

def physicalTest (left near tail : Nat) : Bool := decide
  (∀ i : Fin 90, ∀ d : Fin 30, 0 < d.val → i.val+3*d.val < 90 →
   board left near tail i.val = true → board left near tail (i.val+d.val) = true →
   board left near tail (i.val+2*d.val) = true →
   board left near tail (i.val+3*d.val) = true → False)

theorem physicalTest_iff {left near tail : Nat} :
    physicalTest left near tail = true ↔ Free (board left near tail) 90 := by
  simp only [physicalTest, decide_eq_true_eq]
  constructor
  · intro h i d pos room h0 h1 h2 h3
    exact h ⟨i,by omega⟩ ⟨d,by omega⟩ pos room h0 h1 h2 h3
  · intro h i d pos room
    exact h i.val d.val pos room

def physicalViable (left near : Nat) : Bool := fourteen.any (physicalTest left near)

theorem right_certificate {s : Nat → Bool} (left near : Nat) (free : Free s 90)
    (held : ∀ i, i < 45 → left.testBit i = true → s i = true)
    (allowed : ∀ i, i < 22 → s (45+i) = true → near.testBit i = true)
    (small : count near.testBit 0 22 ≤ 6) (big : 20 ≤ count s 45 45) :
    count near.testBit 0 22 = 6 ∧ physicalViable left near = true := by
  let t := fun j => s (45+j)
  have tf : Free t 45 := free_translate free (by decide : 45+45 ≤ 90)
  have shift : count t 0 45 = count s 45 45 := by
    simpa [t] using count_translate s 45 0 45
  obtain ⟨six,w,mem,agrees⟩ := completion_of_sparse near small tf (by omega) allowed
  have included (i : Nat) (hi : i < 90) (hit : board left near w i = true) : s i = true := by
    by_cases head : i < 45
    · exact held i head (by simpa only [board,if_pos head] using hit)
    · have right := agrees (i-45) (by omega)
      have index : 45+(i-45)=i := by omega
      simpa only [board,if_neg head,right,t,index] using hit
  refine ⟨six,List.any_eq_true.mpr ⟨w,mem,physicalTest_iff.mpr ?_⟩⟩
  intro i d pos room h0 h1 h2 h3
  exact free i d pos room (included _ (by omega) h0) (included _ (by omega) h1)
    (included _ (by omega) h2) (included _ room h3)

theorem right_upper {s : Nat → Bool} (left near : Nat) (free : Free s 90)
    (held : ∀ i, i < 45 → left.testBit i = true → s i = true)
    (allowed : ∀ i, i < 22 → s (45+i) = true → near.testBit i = true)
    (small : count near.testBit 0 22 ≤ 6)
    (closed : (decide (count near.testBit 0 22 = 6) && physicalViable left near) = false) :
    count s 45 45 ≤ 19 := by
  by_contra! big
  obtain ⟨six,yes⟩ := right_certificate left near free held allowed small (by omega)
  simp [six,yes] at closed


/-- A progression with three held left sites can forbid one new right site. -/
def blockedByLeft (left j : Nat) : Bool := decide (∃ d : Fin 23,
  0 < d.val ∧ 3*d.val ≤ 45+j ∧ 45+j-d.val < 45 ∧
  left.testBit (45+j-3*d.val) = true ∧ left.testBit (45+j-2*d.val) = true ∧
  left.testBit (45+j-d.val) = true)

def front (left : Nat) : Nat := mask (fun j => !(blockedByLeft left j)) 0 22

theorem front_allowed {s : Nat → Bool} (left : Nat) (free : Free s 90)
    (held : ∀ i, i < 45 → left.testBit i = true → s i = true)
    (j : Nat) (hj : j < 22) (hit : s (45+j) = true) : (front left).testBit j = true := by
  rw [front,mask_testBit _ 0 22 j hj]
  simp only [Nat.zero_add]
  cases h : blockedByLeft left j with
  | false => rfl
  | true =>
    simp only [blockedByLeft,decide_eq_true_eq] at h
    obtain ⟨d,pos,lo,below,h0,h1,h2⟩ := h
    let a := 45+j-3*d.val
    have a1 : a+d.val = 45+j-2*d.val := by dsimp [a]; omega
    have a2 : a+2*d.val = 45+j-d.val := by dsimp [a]; omega
    have a3 : a+3*d.val = 45+j := by dsimp [a]; omega
    have p0 := held a (by dsimp [a]; omega) h0
    have p1 := held (45+j-2*d.val) (by omega) h1
    have p2 := held (45+j-d.val) below h2
    exact False.elim (free a d.val pos (by omega) p0 (by rwa [a1]) (by rwa [a2]) (by rwa [a3]))

theorem computed_right_upper {s : Nat → Bool} (left : Nat) (free : Free s 90)
    (held : ∀ i, i < 45 → left.testBit i = true → s i = true)
    (small : count (front left).testBit 0 22 ≤ 6)
    (closed : (decide (count (front left).testBit 0 22 = 6) &&
      physicalViable left (front left)) = false) : count s 45 45 ≤ 19 :=
  right_upper left (front left) free held (front_allowed left free held) small closed

#print axioms front_allowed
#print axioms computed_right_upper
#print axioms physicalTest_iff
#print axioms right_certificate
#print axioms right_upper
end FourTermInterval.OuterTwenty
