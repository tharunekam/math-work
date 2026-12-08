import Init

namespace SquareAdditiveSearch.ReciprocalGrid

/-- A numerator and denominator vector of length four has a common product.
Its cofactors clear the four denominators simultaneously. -/
def product4 (f : Fin 4 → Nat) : Nat := f 0 * f 1 * f 2 * f 3

def cofactor4 (f : Fin 4 → Nat) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => f 1 * f 2 * f 3
  | 1 => f 0 * f 2 * f 3
  | 2 => f 0 * f 1 * f 3
  | _ => f 0 * f 1 * f 2

theorem factor4 (f : Fin 4 → Nat) (i : Fin 4) :
    product4 f = f i * cofactor4 f i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with e | e | e | e <;> subst i <;> simp [product4, cofactor4] <;> grind

def rowRoot (p q s : Fin 4 → Nat) (i : Fin 4) : Nat :=
  cofactor4 p i * product4 s * q i

def colRoot (c : Nat) (p r s : Fin 4 → Nat) (j : Fin 4) : Nat :=
  product4 p * cofactor4 s j * c * r j

theorem squareSumOfEdge (c : Nat) (p q r s : Fin 4 → Nat) (i j : Fin 4) (h : Nat)
    (edge : (q i * s j)^2 + (c * p i * r j)^2 = h^2) :
    (rowRoot p q s i)^2 + (colRoot c p r s j)^2 =
      (cofactor4 p i * cofactor4 s j * h)^2 := by
  unfold rowRoot colRoot
  rw [factor4 p i, factor4 s j]
  calc
    _ = (cofactor4 p i * cofactor4 s j)^2 *
        ((q i * s j)^2 + (c * p i * r j)^2) := by grind
    _ = _ := by rw [edge]; grind

def squareLabel (root : Fin 4 → Nat) : Option (Fin 4) → Nat
  | none => 0
  | some i => (root i)^2

theorem injectiveSquareLabels (root : Fin 4 → Nat)
    (positive : ∀ i, 0 < root i) (distinct : ∀ i j, root i = root j → i = j) :
    ∀ x y, squareLabel root x = squareLabel root y → x = y := by
  intro x y eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j =>
      change 0 = (root j)^2 at eq
      exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (positive j))) eq.symm)
  | some i =>
    cases y with
    | none =>
      change (root i)^2 = 0 at eq
      exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (positive i))) eq)
    | some j =>
      change (root i)^2 = (root j)^2 at eq
      have same : root i = root j := by
        rcases Nat.lt_trichotomy (root i) (root j) with hij | hij | hij
        · have h := Nat.mul_self_lt_mul_self hij
          simp only [Nat.pow_two] at eq
          omega
        · exact hij
        · have h := Nat.mul_self_lt_mul_self hij
          simp only [Nat.pow_two] at eq
          omega
      exact congrArg some (distinct i j same)

/-- The index type has the four supplied elements and one additional zero.
Every one of the 25 pairs has a natural square witness. -/
theorem liftFourByFour (c : Nat) (p q r s : Fin 4 → Nat)
    (edge : ∀ i j, ∃ h : Nat, (q i * s j)^2 + (c * p i * r j)^2 = h^2)
    (rp : ∀ i, 0 < rowRoot p q s i) (cp : ∀ j, 0 < colRoot c p r s j)
    (rdis : ∀ i j, rowRoot p q s i = rowRoot p q s j → i = j)
    (cdis : ∀ i j, colRoot c p r s i = colRoot c p r s j → i = j) :
    ∃ A B : Option (Fin 4) → Nat,
      (∀ x y, A x = A y → x = y) ∧ (∀ x y, B x = B y → x = y) ∧
      ∀ x y, ∃ z : Nat, A x + B y = z^2 := by
  refine ⟨squareLabel (rowRoot p q s), squareLabel (colRoot c p r s),
    injectiveSquareLabels _ rp rdis, injectiveSquareLabels _ cp cdis, ?_⟩
  intro x y
  cases x with
  | none =>
    cases y with
    | none => exact ⟨0, rfl⟩
    | some j => exact ⟨colRoot c p r s j, Nat.zero_add _⟩
  | some i =>
    cases y with
    | none => exact ⟨rowRoot p q s i, Nat.add_zero _⟩
    | some j =>
      obtain ⟨h, hh⟩ := edge i j
      exact ⟨_, squareSumOfEdge c p q r s i j h hh⟩

end SquareAdditiveSearch.ReciprocalGrid
