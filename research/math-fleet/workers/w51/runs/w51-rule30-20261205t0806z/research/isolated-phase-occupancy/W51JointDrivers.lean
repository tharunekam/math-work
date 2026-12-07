import W51IsolatedOccupancy

namespace W51.JointDrivers
open W51.AllIsolatedPhases (off Clears Hits Isolated clears_iff)
open W51.IsolatedOccupancy (Good)
open W51.ForcedPrefixes (pad prefix_local)
open W51.ForcedHalf (Evolves alternating simulate simulate_evolves first_of_mismatch constant_black_exact)

def Full (p h : Nat) (u : Nat → Bool) :=
  ∀ w : Nat → Bool, (∀ t,w (t+p)=w t) → (∃ t,w t=true) → Hits w u h

abbrev FullRows (m p : Nat) := {a : Fin (m*p) → Bool // Full p (m*p) (pad a)}
abbrev Extra (m p : Nat) := {a : Good m p // ¬Full p (m*p) (pad a.val)}

theorem clears_of_full {p h : Nat} {u : Nat → Bool} (hfull : Full p h u) :
    Clears p h u := fun w clock nonempty _iso => hfull w clock nonempty

private def nested (m p : Nat) : {a : Good m p // Full p (m*p) (pad a.val)} ≃ FullRows m p where
  toFun a := ⟨a.val.val,a.property⟩
  invFun a := ⟨⟨a.val,clears_of_full a.property⟩,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem partition (m p : Nat) (hp : 2≤p) :
    Nat.card (FullRows m p)+Nat.card (Extra m p)=(2^m-1)^p := by
  classical
  have included : Nat.card (FullRows m p)≤Nat.card (Good m p) := by
    apply Nat.card_le_card_of_injective (fun a : FullRows m p => (⟨a.val,clears_of_full a.property⟩ : Good m p))
    intro a b same
    exact Subtype.ext (congrArg Subtype.val same)
  have lost : Nat.card (Extra m p)=Nat.card (Good m p)-Nat.card (FullRows m p) := by
    rw [←Nat.card_congr (nested m p)]
    simpa only [Nat.card_eq_fintype_card] using
      Fintype.card_subtype_compl (fun a : Good m p => Full p (m*p) (pad a.val))
  have total := W51.IsolatedOccupancy.exact_count m p hp
  omega

private def reference (t : Nat) : Nat → Bool
  | 0 => alternating t
  | j+1 => alternating (j+1)

private theorem reference_step : Evolves off reference := by
  constructor
  · intro t
    change !(alternating t)=xor true (alternating t || false)
    cases alternating t <;> rfl
  · intro t j
    cases j with
    | zero => rfl
    | succ j =>
      change (!(!alternating j))=xor (!(!(!alternating j))) ((!(!alternating j)) || (!alternating j))
      cases alternating j <;> rfl

private theorem odd_black (t : Nat) (odd : t%2=1) : alternating t=true := by
  have pairs (i : Nat) : alternating (2*i)=false ∧ alternating (2*i+1)=true := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have even : alternating (2*i+2)=false := by
        change !(alternating (2*i+1))=false
        rw [ih.2] <;> rfl
      have nextBit : alternating (2*i+2+1)=true := by
        change !(alternating (2*i+2))=true
        rw [even] <;> rfl
      simpa only [Nat.mul_succ] using And.intro even nextBit
  have div := Nat.div_add_mod t 2
  have eq : t=2*(t/2)+1 := by omega
  exact (congrArg alternating eq).trans (pairs (t/2)).2

private theorem constant_hit (u : Nat → Bool) (h : Nat) (clear : Clears 2 h u) :
    Hits (fun _ => true) u h := by
  by_contra missing
  have initial (j : Nat) (hj : j<h) : u j=alternating j := by
    by_contra differs
    obtain ⟨d,le,first⟩ := first_of_mismatch u alternating j differs
    have observed := (constant_black_exact (simulate (fun _ => true) u)
      (simulate_evolves _ _) d first).2
    exact missing ⟨d,by omega,rfl,observed⟩
  obtain ⟨t,ht,odd,white⟩ := (clears_iff 2 h (by decide) u).mp clear ⟨1,by decide⟩
  have agree (j : Nat) (hj : j<h) : simulate off u 0 j=reference 0 j := by
    cases j with
    | zero => exact initial 0 hj
    | succ j => exact initial (j+1) hj
  have same := prefix_local (simulate_evolves off u) reference_step h agree t 0 (by omega)
  change simulate off u t 0=alternating t at same
  rw [white,odd_black t odd] at same <;> contradiction

private theorem all_black (w : Nat → Bool) (clock : ∀ t,w (t+2)=w t)
    (t : Nat) (first : w t=true) (second : w (t+1)=true) : w=fun _ => true := by
  have reduce (i : Nat) : w i=w (i%2) := by
    have blocks (k : Nat) : w (i%2+2*k)=w (i%2) := by
      induction k with
      | zero => rw [Nat.mul_zero,Nat.add_zero]
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,clock,ih]
    simpa only [Nat.mod_add_div] using blocks (i/2)
  funext i
  rcases (show i%2=t%2 ∨ i%2=(t+1)%2 by omega) with e | e
  · exact (reduce i).trans ((congrArg w e).trans ((reduce t).symm.trans first))
  · exact (reduce i).trans ((congrArg w e).trans ((reduce (t+1)).symm.trans second))

/-- For period two the adjacent-black word contributes no extra exception. -/
theorem two_iff (u : Nat → Bool) (h : Nat) : Full 2 h u ↔ Clears 2 h u := by
  constructor
  · exact clears_of_full
  · intro clear w clock black
    by_cases iso : Isolated w
    · exact clear w clock black iso
    · have pair : ∃ t,w t=true ∧ w (t+1)=true := by
        by_contra absent
        apply iso
        intro t on
        cases col : w (t+1) with
        | false => rfl
        | true => exact False.elim (absent ⟨t,on,col⟩)
      obtain ⟨t,first,second⟩ := pair
      rw [all_black w clock t first second]
      exact constant_hit u h clear

theorem exact_two (m : Nat) : Nat.card (FullRows m 2)=(2^m-1)^2 := by
  let correspondence : FullRows m 2 ≃ Good m 2 :=
    { toFun := fun a => ⟨a.val,(two_iff _ _).mp a.property⟩
      invFun := fun a => ⟨a.val,(two_iff _ _).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr correspondence]
  exact W51.IsolatedOccupancy.exact_count m 2 (by decide)

#print axioms partition
#print axioms two_iff
#print axioms exact_two
end W51.JointDrivers
