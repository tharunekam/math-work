module

public import Pairwise
import all Pairwise

@[expose] public section
namespace A154258.Pairwise

/-- All conditions for use of a single row are finite arithmetic checks. -/
def WheelOK (k top W r : Nat) (xs : List Nat) : Prop :=
  xs.length=k ∧
  xs.all (fun x => decide (x≤top ∧ x≤r+W ∧ (x+1)%2=r%2)) = true ∧
  xs.Pairwise (fun x y => x<y ∧ y-x ∣ W^10 ∧ (r+W-x).Coprime (Nat.gcd W (y-x)))

instance (k top W r : Nat) (xs : List Nat) : Decidable (WheelOK k top W r xs) := by
  unfold WheelOK
  infer_instance

theorem hasFamily_of_wheel {k top W r n : Nat} {xs : List Nat}
    (checked : WheelOK k top W r xs) (large : top+3 ≤ n)
    (even : 2 ∣ W) (where_ : n ≡ r [MOD W])
    (source : ∀ x ∈ xs, NaturalShift x) : HasFamily n k := by
  obtain ⟨count,small,checks⟩ := checked
  have bounds (x : Nat) (hx : x∈xs) : x≤top ∧ x≤r+W ∧ (x+1)%2=r%2 :=
    of_decide_eq_true (List.all_eq_true.mp small x hx)
  have npar : n%2=r%2 := where_.of_dvd even
  have odd (x : Nat) (hx : x∈xs) : Odd (n-x) := by
    have h := bounds x hx
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨xs,count,checks.imp (fun h => h.1),?_,?_⟩
  · intro x hx
    have h := bounds x hx
    exact ⟨source x hx,by omega,odd x hx⟩
  · apply checks.imp_of_mem
    intro x y hx hy h
    have bx := bounds x hx
    have by' := bounds y hy
    exact wheel_pair (by omega) bx.2.1 h.1.le where_ (odd x hx) h.2.1 h.2.2

def SmallOK (k n : Nat) (xs : List Nat) : Prop :=
  xs.length=k ∧ xs.Pairwise (· < ·) ∧
  xs.all (fun x => decide (x+3≤n ∧ (n-x)%2=1)) = true ∧
  xs.Pairwise (fun x y => (n-x).Coprime (n-y))

instance (k n : Nat) (xs : List Nat) : Decidable (SmallOK k n xs) := by
  unfold SmallOK
  infer_instance

theorem hasFamily_of_small {k n : Nat} {xs : List Nat}
    (h : SmallOK k n xs) (hs : ∀ x ∈ xs, NaturalShift x) : HasFamily n k := by
  obtain ⟨count,ord,small,pairs⟩ := h
  refine ⟨xs,count,ord,?_,pairs⟩
  intro x hx
  obtain ⟨le,par⟩ := of_decide_eq_true (List.all_eq_true.mp small x hx)
  exact ⟨hs x hx,le,Nat.odd_iff.mpr par⟩

end A154258.Pairwise

#print axioms A154258.Pairwise.hasFamily_of_wheel
