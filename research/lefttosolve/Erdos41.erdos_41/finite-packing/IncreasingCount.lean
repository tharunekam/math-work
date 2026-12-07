module
prelude
public import LastCountThreshold
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.LastCountThreshold

/-- Count the positive sites g(0)+1,g(1)+1,... through N. -/
def fromSites (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := fromSites g n
    if g k=n then k+1 else k

theorem fromSites_lt (g : Nat → Nat) (inc : ∀i j, i<j → g i<g j) (N : Nat) :
    ∀j, j<fromSites g N ↔ g j<N := by
  induction N with
  | zero =>
    intro j
    simp only [fromSites,Nat.not_lt_zero]
  | succ n ih =>
    let k := fromSites g n
    have barrier : n≤g k := by
      cases Nat.le_total n (g k) with
      | inl h => exact h
      | inr h =>
        have contra := (ih k).mpr
        change (g k<n → k<k) at contra
        omega
    intro j
    change j<(if g k=n then k+1 else k) ↔ g j<n+1
    cases Decidable.em (g k=n) with
    | inl eq =>
      rw [if_pos eq]
      constructor
      · intro small
        cases Nat.lt_or_ge j k with
        | inl lower => have h := inc j k lower; omega
        | inr higher =>
          have h : j=k := by omega
          rw [h]
          omega
      · intro small
        cases Nat.lt_or_ge k j with
        | inl higher => have h := inc k j higher; omega
        | inr lower => omega
    | inr ne =>
      rw [if_neg ne]
      constructor
      · intro h
        have lower := (ih j).mp h
        omega
      · intro low
        cases Nat.lt_or_ge j k with
        | inl earlier => exact earlier
        | inr later =>
          cases Nat.lt_or_ge k j with
          | inl higher => have h := inc k j higher; omega
          | inr lower =>
            have eq : j=k := by omega
            rw [eq] at low
            omega

theorem inverse_fromSites (g : Nat → Nat) (inc : ∀i j, i<j → g i<g j) :
    Inverse (fromSites g) g := by
  have iff := fromSites_lt g inc
  constructor
  · intro x y xy
    have h1 := iff x (fromSites g y)
    have h2 := iff y (fromSites g y)
    omega
  · intro i
    have h1 := iff (g i) i
    have h2 := iff (g i) (fromSites g (g i))
    cases Nat.lt_or_ge (fromSites g (g i)) i with
    | inl low => have h := inc _ _ low; omega
    | inr high => omega
  · intro x
    have h := iff x (fromSites g x)
    omega

end Erdos41.LastCountThreshold
#print axioms Erdos41.LastCountThreshold.fromSites_lt
#print axioms Erdos41.LastCountThreshold.inverse_fromSites
