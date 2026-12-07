prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.SignedSixteenPartition

theorem deletion_values :
    16*255-13*313=11 ∧ 15*204=12*255 ∧
    (313:Int)-3*58+3*7=160 ∧ (313:Int)-4*58+6*7=123 ∧
    (313:Int)-5*58+10*7=93 ∧ (313:Int)-6*58+15*7=70 ∧ (313:Int)-7*58+21*7=54 := by decide

theorem deficit_two (s x : Int) (weight : x≤1) (three : 160+s-x≤161) : s≤2 := by omega

theorem two_high_ordinary (x : Int) (hi : x≤1) (three : 160+2-x≤161) : x=1 := by omega

theorem low_fork (x : Int) (w : x≤1) (tet : x≠1) (cap : 123+4-(3+x)≤124) : x=0 := by omega

theorem not_seven_zero (f : Int) (seven : f=313-7*58+21*7) (nine : f≤51) : False := by omega

def deficitSum : List Nat → Nat
  | [] => 0
  | a::xs => a+deficitSum xs

def countValue (v : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => (if a=v then 1 else 0)+countValue v xs

theorem zero_two_balance (xs : List Nat) (small : ∀ v, List.Mem v xs → v≤2) :
    xs.length+countValue 2 xs=deficitSum xs+countValue 0 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have localA := small a (List.Mem.head _)
    have tail := ih (fun v hv => small v (List.Mem.tail _ hv))
    have ac : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases ac with h | h | h
    · subst a
      change (xs.length+1)+(0+countValue 2 xs)=(0+deficitSum xs)+(1+countValue 0 xs)
      omega
    · subst a
      change (xs.length+1)+(0+countValue 2 xs)=(1+deficitSum xs)+(0+countValue 0 xs)
      omega
    · subst a
      change (xs.length+1)+(1+countValue 2 xs)=(2+deficitSum xs)+(0+countValue 0 xs)
      omega

theorem count_zeros (xs : List Nat) (n : xs.length=16) (sum : deficitSum xs=11)
    (small : ∀ v, List.Mem v xs → v≤2) :
    countValue 0 xs=5+countValue 2 xs := by
  have b := zero_two_balance xs small
  omega

theorem partition (z t : Nat) (balance : z=5+t) (seven : t≥1 → z≤6) :
    (z=5 ∧ t=0) ∨ (z=6 ∧ t=1) := by
  by_cases b : t=0
  · left; omega
  · have positive : t≥1 := by omega
    have cap := seven positive
    right; omega

def Fork (arc : Nat → Nat → Bool) (a b c : Nat) : Prop :=
  (arc a b=true ∧ arc a c=true) ∨ (arc b a=true ∧ arc b c=true) ∨
    (arc c a=true ∧ arc c b=true)

def Dominates (arc : Nat → Nat → Bool) (a : Nat) (xs : List Nat) : Prop :=
  ∀ b, List.Mem b xs → a≠b → arc a b=true

/-- An all-fork extension has a top vertex whenever the old set has a top vertex and a second point. -/
theorem top_insert (arc : Nat → Nat → Bool) (xs : List Nat) (p old y : Nat)
    (pMem : List.Mem p xs) (oldMem : List.Mem old xs) (different : p≠old)
    (pTop : Dominates arc p xs)
    (asym : ∀ a b, arc a b=true → arc b a=true → False)
    (allFork : ∀ x, List.Mem x xs → p≠x → Fork arc y p x) :
    ∃ v, List.Mem v (y::xs) ∧ Dominates arc v (y::xs) := by
  by_cases py : arc p y=true
  · refine ⟨p,List.Mem.tail _ pMem,?_⟩
    intro b hb pb
    cases hb with
    | head => exact py
    | tail _ hx => exact pTop b hx pb
  · have first (x : Nat) (xm : List.Mem x xs) (px : p≠x) : arc y p=true ∧ arc y x=true := by
      rcases allFork x xm px with f | f | f
      · exact f
      · exact False.elim (py f.1)
      · exact False.elim (asym p x (pTop x xm px) f.2)
    refine ⟨y,List.Mem.head _,?_⟩
    intro b hb yb
    cases hb with
    | head => exact False.elim (yb rfl)
    | tail _ hx =>
      by_cases pb : p=b
      · subst b; exact (first old oldMem different).1
      · exact (first b hx pb).2

theorem top_three (arc : Nat → Nat → Bool) (a b c : Nat) (f : Fork arc a b c) :
    ∃ v, List.Mem v [a,b,c] ∧ Dominates arc v [a,b,c] := by
  rcases f with h | h | h
  · refine ⟨a,List.Mem.head _,?_⟩
    intro x hx ax
    cases hx with
    | head => exact False.elim (ax rfl)
    | tail _ hb => cases hb with
      | head => exact h.1
      | tail _ hc => cases hc with
        | head => exact h.2
        | tail _ empty => cases empty
  · refine ⟨b,List.Mem.tail _ (List.Mem.head _),?_⟩
    intro x hx bx
    cases hx with
    | head => exact h.1
    | tail _ hb => cases hb with
      | head => exact False.elim (bx rfl)
      | tail _ hc => cases hc with
        | head => exact h.2
        | tail _ empty => cases empty
  · refine ⟨c,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),?_⟩
    intro x hx cx
    cases hx with
    | head => exact h.1
    | tail _ hb => cases hb with
      | head => exact h.2
      | tail _ hc => cases hc with
        | head => exact False.elim (cx rfl)
        | tail _ empty => cases empty

theorem top_outgoing_pair (forks holes : Nat) (signed : 9=8+forks+2*holes) :
    forks=1 ∧ holes=0 := by omega

theorem after_312 (f16 f17 f18 : Int) (small : f16≤312)
    (del17 : 14*f17≤17*f16) (del18 : 15*f18≤18*f17) :
    f17≤378 ∧ f18≤453 := by omega

end FleetHelpers.SignedSixteenPartition
#print axioms FleetHelpers.SignedSixteenPartition.count_zeros
#print axioms FleetHelpers.SignedSixteenPartition.partition
#print axioms FleetHelpers.SignedSixteenPartition.top_three
#print axioms FleetHelpers.SignedSixteenPartition.top_insert
#print axioms FleetHelpers.SignedSixteenPartition.after_312
