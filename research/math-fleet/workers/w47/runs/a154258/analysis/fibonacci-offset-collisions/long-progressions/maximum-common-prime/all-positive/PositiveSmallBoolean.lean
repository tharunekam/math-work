import PositiveSmallData
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.MaximumCommonPrime.Positive

def presentB (n : ℕ) : Bool := decide (Present n)

def rejectB (x y : ℕ) : Bool :=
  !(x < y && y ≤ x + 30000000 &&
    presentB (x+2*(y-x)) && presentB (x+3*(y-x)) && presentB (x+4*(y-x)) &&
    presentB (x+5*(y-x)) && presentB (x+6*(y-x)))

def startB (x : ℕ) : Bool :=
  (band (x/30000000)).all (rejectB x) && (band (x/30000000+1)).all (rejectB x)

def entryB (i j : ℕ) : Bool :=
  if 2≤i && 2≤j then
    let x := Nat.fastFib i + (Nat.fastFib j)^2
    presentB x && (band (x/30000000)).contains x && startB x
  else true

theorem rejectB_sound {x y : ℕ} (h : rejectB x y = true) : Reject x y := by
  intro lo hi all
  obtain ⟨a,b,c,d,e⟩ := all
  simp [rejectB,presentB,lo,hi,a,b,c,d,e] at h

theorem startB_sound {x : ℕ} (h : startB x = true) : StartOK x := by
  simp only [startB,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨fun y hy => rejectB_sound (h.1 y hy), fun y hy => rejectB_sound (h.2 y hy)⟩

theorem entryB_sound {i j : ℕ} (h : entryB i j = true) : Entry i j := by
  intro a b
  simp only [entryB,a,b,decide_true,Bool.and_self,if_true,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1,List.contains_iff_mem.mp h.1.2,startB_sound h.2⟩

#print axioms entryB_sound

end A154258.MaximumCommonPrime.Positive
