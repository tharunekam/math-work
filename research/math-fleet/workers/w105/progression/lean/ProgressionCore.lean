import Init

namespace A308734Progression

/-- The expression defining OeisA308734.A at the pinned formal-conjectures revision. -/
def Represents (n : Nat) : Prop :=
  ∃ a b c d x y : Nat,
    n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2

/-- The four exponents occupy the low eight bits with widths 1, 3, 1, 3.
Each square root occupies the next 25 bits. -/
private def value (w : Nat) : Nat :=
  let a := w % 2
  let b := w / 2 % 8
  let c := w / 16 % 2
  let d := w / 32 % 8
  let x := w / 256 % 33554432
  let y := w / 8589934592
  (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2

private theorem value_represents (w : Nat) : Represents (value w) :=
  ⟨w % 2, w / 2 % 8, w / 16 % 2, w / 32 % 8,
    w / 256 % 33554432, w / 8589934592, rfl⟩

def checkRows (start step : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => (value w == start) && checkRows (start+step) step ws

def Covers (start step count : Nat) : Prop :=
  ∀ i : Nat, i < count → Represents (start + step*i)

theorem checked_rows {start step : Nat} (ws : List Nat)
    (h : checkRows start step ws = true) : Covers start step ws.length := by
  induction ws generalizing start with
  | nil =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | cons w ws ih =>
    have ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
    have hv : value w = start := eq_of_beq hw
    intro i hi
    cases i with
    | zero => simpa [← hv] using value_represents w
    | succ i =>
      have hi' : i < ws.length := by simpa using hi
      have hh := ih (start := start+step) ht i hi'
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using hh

theorem join {start step a b : Nat} (left : Covers start step a)
    (right : Covers (start+step*a) step b) : Covers start step (a+b) := by
  intro i hi
  by_cases h : i<a
  · exact left i h
  · have hi' : i-a < b := by omega
    have hh := right (i-a) hi'
    rw [Nat.add_assoc, ← Nat.mul_add, show a + (i-a) = i by omega] at hh
    exact hh

end A308734Progression
