import Init

namespace Erdos132.NineStarBudget

def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => below n p && p n

theorem below_sound {n : Nat} {p : Nat → Bool} (valid : below n p = true)
    {i : Nat} (bound : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp valid
    by_cases eq : i=n
    · simpa [eq] using last
    · exact ih prior (by omega)

def weighted : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | w::ws, f => w*f 0 + weighted ws (fun i => f (i+1))

theorem weighted_mono (w : List Nat) {f g : Nat → Nat} (order : ∀ i, f i ≤ g i) :
    weighted w f ≤ weighted w g := by
  induction w generalizing f g with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left w (order 0)) (ih (fun i => order (i+1)))

theorem weighted_four (w : List Nat) (a b c d : Nat → Nat) :
    weighted w (fun i => a i+b i+c i+d i) =
      weighted w a+weighted w b+weighted w c+weighted w d := by
  induction w generalizing a b c d with
  | nil => rfl
  | cons w ws ih =>
    simp only [weighted,Nat.mul_add]
    have tail := ih (fun i => a (i+1)) (fun i => b (i+1))
      (fun i => c (i+1)) (fun i => d (i+1))
    omega

structure Test where
  weights : List Nat
  room : List Nat
  profiles : List (List Nat)
deriving Repr

def Test.star (r : Test) (site label : Nat) : Nat := (r.profiles.getD site []).getD label 0

def Test.checked (r : Test) : Bool :=
  let cost := fun site => weighted r.weights (r.star site)
  let cap := weighted r.weights (fun h => r.room.getD h 0)
  below r.profiles.length fun l => below l fun k => below k fun j => below j fun i =>
    decide (cap < cost i+cost j+cost k+cost l)

/-- Each list element names a distinct attainable site. The four different
indices can be arranged in increasing order before applying the obstruction. -/
theorem Test.excludes {r : Test} (valid : r.checked = true) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<r.profiles.length) :
    ¬∀ q, r.star i q+r.star j q+r.star k q+r.star l q ≤ r.room.getD q 0 := by
  intro fits
  have a := below_sound (p := _) valid last
  have b := below_sound a kl
  have c := below_sound b jk
  have d := below_sound c ij
  have small : weighted r.weights (fun h => r.room.getD h 0) <
      weighted r.weights (r.star i)+weighted r.weights (r.star j)+
        weighted r.weights (r.star k)+weighted r.weights (r.star l) := of_decide_eq_true d
  have large := weighted_mono r.weights fits
  rw [weighted_four] at large
  exact (Nat.not_le_of_gt small) large

end Erdos132.NineStarBudget
#print axioms Erdos132.NineStarBudget.below_sound
#print axioms Erdos132.NineStarBudget.weighted_four
#print axioms Erdos132.NineStarBudget.Test.excludes
