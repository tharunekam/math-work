import Orientation

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval

def RemainingShapes : Prop := ∀ {s : Nat → Bool}, Free s 90 → 41 ≤ count s 0 90 →
  (count s 0 45 = 21 ∧ count s 45 45 = 20) ∨
  (count s 0 45 = 20 ∧ count s 45 45 = 21) ∨
  (count s 0 45 = 21 ∧ count s 45 45 = 21)

private theorem append_count (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction a generalizing i with
  | zero => simp [count]
  | succ a ih =>
    have shift : i+(a+1) = (i+1)+a := by omega
    simp only [Nat.succ_add,count,ih,shift,Nat.add_assoc]

def FourSites (s : Nat → Bool) (a d : Nat) : Prop :=
  s a = true ∧ s (a+d) = true ∧ s (a+2*d) = true ∧ s (a+3*d) = true

def PassesOtherProgressions (s : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+3*d < 90 → (45 ≤ a+d ∨ a+2*d < 45) → ¬FourSites s a d

def HasBalancedCrossing (s : Nat → Bool) : Prop :=
  ∃ a d, 0 < d ∧ a+3*d < 90 ∧ a+d < 45 ∧ 45 ≤ a+2*d ∧ FourSites s a d

theorem split_crossings (s : Nat → Bool) :
    Free s 90 ↔ PassesOtherProgressions s ∧ ¬HasBalancedCrossing s := by
  constructor
  · intro free
    constructor
    · intro a d hd room _ sites
      exact free a d hd room sites.1 sites.2.1 sites.2.2.1 sites.2.2.2
    · rintro ⟨a,d,hd,room,_,_,sites⟩
      exact free a d hd room sites.1 sites.2.1 sites.2.2.1 sites.2.2.2
  · rintro ⟨other,none⟩ a d hd room h₀ h₁ h₂ h₃
    have sites : FourSites s a d := ⟨h₀,h₁,h₂,h₃⟩
    by_cases first : a+d < 45
    · by_cases last : 45 ≤ a+2*d
      · exact none ⟨a,d,hd,room,first,last,sites⟩
      · exact other a d hd room (Or.inr (by omega)) sites
    · exact other a d hd room (Or.inl (by omega)) sites

def BalancedPairTest (left right : Nat) : Prop :=
  ∀ s : Nat → Bool, count s 0 45 = left → count s 45 45 = right →
    PassesOtherProgressions s → HasBalancedCrossing s

theorem upper41_iff_balanced_pair_test (shapes : RemainingShapes) :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 41) ↔ BalancedPairTest 21 21 := by
  constructor
  · intro upper s left right preliminary
    by_contra missing
    have free := (split_crossings s).mpr ⟨preliminary,missing⟩
    have size := upper s free
    have total := append_count s 0 45 45
    omega
  · intro test s free
    by_contra large
    have split := shapes free (by omega)
    have total := append_count s 0 45 45
    obtain ⟨left,right⟩ | ⟨left,right⟩ | ⟨left,right⟩ := split
    · omega
    · omega
    · obtain ⟨preliminary,noCrossing⟩ := (split_crossings s).mp free
      exact noCrossing (test s left right preliminary)

theorem upper40_iff_two_pair_tests (shapes : RemainingShapes) :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40) ↔
      BalancedPairTest 21 20 ∧ BalancedPairTest 21 21 := by
  constructor
  · intro upper
    have force (s : Nat → Bool) (size : 41 ≤ count s 0 90)
        (preliminary : PassesOtherProgressions s) : HasBalancedCrossing s := by
      by_contra missing
      have cap := upper s ((split_crossings s).mpr ⟨preliminary,missing⟩)
      omega
    constructor
    · intro s left right preliminary
      have total := append_count s 0 45 45
      exact force s (by omega) preliminary
    · intro s left right preliminary
      have total := append_count s 0 45 45
      exact force s (by omega) preliminary
  · rintro ⟨unequal,equal⟩ s free
    by_contra large
    obtain ⟨left,right⟩ | ⟨left,right⟩ | ⟨left,right⟩ := shapes free (by omega)
    · obtain ⟨p,n⟩ := (split_crossings s).mp free
      exact n (unequal s left right p)
    · let t := Orientation.reflect 90 s
      have hleft : count t 0 45 = 21 := (Orientation.count_reflect s 90 0 45 (by decide)).trans right
      have hright : count t 45 45 = 20 := (Orientation.count_reflect s 90 45 45 (by decide)).trans left
      have mirrored : Free t 90 := Orientation.free_reflect free
      obtain ⟨p,n⟩ := (split_crossings t).mp mirrored
      exact n (unequal t hleft hright p)
    · obtain ⟨p,n⟩ := (split_crossings s).mp free
      exact n (equal s left right p)

#print axioms split_crossings
#print axioms upper41_iff_balanced_pair_test
#print axioms upper40_iff_two_pair_tests
end Erdos142Interval90.BalancedCrossing
