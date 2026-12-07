prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

/-! Finite survivor accounting and three unit positions on a quotient row. -/
namespace W388RankProfile

def count (pred : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if pred x then 1 else 0) + count pred xs

def removed (rows : List (Nat × Nat)) (a : Nat) : Bool :=
  rows.any fun qc => a % qc.1 == qc.2 % qc.1

def expenditure (points : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | qc :: rows =>
    count (fun a => a % qc.1 == qc.2 % qc.1) points + expenditure points rows

theorem count_union_le (f g : α → Bool) (xs : List α) :
    count (fun a => f a || g a) xs ≤ count f xs + count g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> simp [count,hf,hg] <;> omega

theorem count_complement (f : α → Bool) (xs : List α) :
    count f xs + count (fun a => !(f a)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [count,h] <;> omega

theorem removed_le_expenditure (points : List Nat) (rows : List (Nat × Nat)) :
    count (removed rows) points ≤ expenditure points rows := by
  induction rows with
  | nil =>
    induction points with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simpa [removed,count,expenditure] using ih
  | cons qc rows ih =>
    have h := count_union_le (fun a : Nat => a % qc.1 == qc.2 % qc.1)
      (removed rows) points
    have eqn : removed (qc :: rows) =
        (fun a => (a % qc.1 == qc.2 % qc.1) || removed rows a) := rfl
    rw [eqn]
    exact Nat.le_trans h (Nat.add_le_add_left ih _)

theorem rank_survives (points : List Nat) (rows : List (Nat × Nat)) (r h : Nat)
    (width : r + h ≤ points.length) (loss : expenditure points rows ≤ h) :
    r ≤ count (fun a => !(removed rows a)) points := by
  have union := removed_le_expenditure points rows
  have total := count_complement (removed rows) points
  omega

/-- Three old units in one new row give quotient indices of a common parity
    missing one mod-3 residue. These indices have diameter at least six. -/
theorem triple_spacing (i j k c : Nat) (hij : i < j) (hjk : j < k)
    (parity1 : i%2 = j%2) (parity2 : j%2 = k%2)
    (miss1 : i%3 ≠ c%3) (miss2 : j%3 ≠ c%3) (miss3 : k%3 ≠ c%3) :
    i + 6 ≤ k := by
  by_cases long : i + 6 ≤ k
  · exact long
  · have forced : j = i+2 ∧ k = i+4 := by
      clear miss1 miss2 miss3
      omega
    rw [forced.1, Nat.add_mod] at miss2
    rw [forced.2, Nat.add_mod] at miss3
    have residues : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
    rcases residues with rem | rem | rem <;>
      rw [rem] at miss1 miss2 miss3 <;> omega

theorem row_triple_spacing (a q i j k c : Nat) (hij : i < j) (hjk : j < k)
    (parity1 : i%2 = j%2) (parity2 : j%2 = k%2)
    (miss1 : i%3 ≠ c%3) (miss2 : j%3 ≠ c%3) (miss3 : k%3 ≠ c%3) :
    (a + q*i) + q*6 ≤ a + q*k := by
  have h := Nat.mul_le_mul_left q (triple_spacing i j k c hij hjk parity1 parity2 miss1 miss2 miss3)
  have h' := Nat.add_le_add_left h a
  simpa [Nat.mul_add,Nat.add_assoc] using h'

#print axioms rank_survives
#print axioms triple_spacing
#print axioms row_triple_spacing
end W388RankProfile
