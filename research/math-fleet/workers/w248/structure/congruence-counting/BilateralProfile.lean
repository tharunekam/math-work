import Lean

namespace MO515077.Bilateral

/-- Sentinel 100000 marks a boundary occupancy impossible at sizes zero or one. -/
def initial (s k : Nat) : Nat :=
  let row :=
    if s = 0 then [0,4,6,8,10,11,12]
    else if s = 1 ∨ s = 2 then [1,4,6,8,10,11,12]
    else if s = 3 then [2,5,7,9,10,12,13]
    else if s < 12 then [100000,3,5,7,9,10,12]
    else [100000,100000,4,6,8,9,10]
  row.getD k 100000

def profile (s k : Nat) : Nat :=
  if k < 3 then initial s k
  else initial s (3+(k-3)%4)+6*((k-3)/4)

theorem four_step (s k : Nat) (hk : 3 ≤ k) :
    profile s (k+4) = profile s k + 6 := by
  have h₁ : ¬k+4<3 := by omega
  have h₂ : ¬k<3 := by omega
  have hm : (k+4-3)%4=(k-3)%4 := by omega
  have hd : (k+4-3)/4=(k-3)/4+1 := by omega
  simp only [profile, if_neg h₁, if_neg h₂, hm, hd]
  omega

def bit (s p : Nat) : Nat := s / 2^p % 2
def seat (s : Nat) : Nat := bit s 3 + bit s 2
def covered (a b c d : Nat) : Nat := if a+b+c+d=0 then 0 else 1
def newCovered (s t : Nat) : Nat :=
  covered (bit s 3) (bit s 2) (bit s 1) (bit t 0) +
  covered (bit s 3) (bit s 2) (bit s 0) (bit t 3)
def left (s t : Nat) : Nat := 8*bit t 3+4*bit t 2+2*bit s 2+bit t 1
def right (s t : Nat) : Nat := 8*bit t 1+4*bit t 0+2*bit t 2+bit s 3

def good (s t i j : Nat) : Prop :=
  profile s (seat s+i+j) ≤ newCovered s t+profile (left s t) i+profile (right s t) j
instance (s t i j : Nat) : Decidable (good s t i j) := inferInstanceAs (Decidable (_ ≤ _))

def blocksOK : Bool :=
  (List.range 16).all fun s => (List.range 16).all fun t =>
    (List.range 7).all fun i => (List.range 7).all fun j => decide (good s t i j)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem finite_blocks : blocksOK = true := by decide

theorem small (s t i j : Nat) (hs : s<16) (ht : t<16) (hi : i<7) (hj : j<7) :
    good s t i j := by
  have h := finite_blocks
  unfold blocksOK at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s hs t ht i hi j hj

/-- The finite state certificate bounds every integral split, with no upper cutoff. -/
theorem every_split (s t i j : Nat) (hs : s<16) (ht : t<16) : good s t i j := by
  by_cases hi : i<7
  · by_cases hj : j<7
    · exact small s t i j hs ht hi hj
    · have prev := every_split s t i (j-4) hs ht
      unfold good at prev ⊢
      have a : 3 ≤ j-4 := by omega
      have b : 3 ≤ seat s+i+(j-4) := by omega
      have e₁ := four_step (right s t) (j-4) a
      have e₂ := four_step s (seat s+i+(j-4)) b
      have h₁ : j-4+4=j := by omega
      have h₂ : seat s+i+(j-4)+4=seat s+i+j := by omega
      rw [h₁] at e₁
      rw [h₂] at e₂
      omega
  · have prev := every_split s t (i-4) j hs ht
    unfold good at prev ⊢
    have a : 3 ≤ i-4 := by omega
    have b : 3 ≤ seat s+(i-4)+j := by omega
    have e₁ := four_step (left s t) (i-4) a
    have e₂ := four_step s (seat s+(i-4)+j) b
    have h₁ : i-4+4=i := by omega
    have h₂ : seat s+(i-4)+j+4=seat s+i+j := by omega
    rw [h₁] at e₁
    rw [h₂] at e₂
    omega
termination_by i+j
decreasing_by all_goals omega

theorem terminal_multiplicity (single double prev last : Nat)
    (mass : single+double=last) (bound : 2*single+2*double ≤ prev+last) :
    last ≤ prev := by omega

theorem triple_suffix (prev mid next : Nat)
    (expansion : 3*mid ≤ prev+mid+next) (descent : next<mid) :
    mid<prev := by omega

end MO515077.Bilateral

#print axioms MO515077.Bilateral.every_split
#print axioms MO515077.Bilateral.terminal_multiplicity
#print axioms MO515077.Bilateral.triple_suffix
