import Rule30NoRemerge

/-! # Hidden modes for the core 101011 with at least seven white ticks

Mode 0 is the regular component. Modes 1, 2, 3, 4 denote A, B, C, D
in the exceptional component. Two paths starting together can first split
into A and C. Reading the next common block then sends them to B and D.
Once separated, the paths cannot meet while both stay in these components.
-/

namespace W51.RankedMixture

abbrev Mode := Fin 5
abbrev Gap := Fin 5

/-- Gap categories are seven, eight, nine, ten, and at least eleven. -/
def category (q : ℕ) : Gap :=
  if q=7 then 0 else if q=8 then 1 else if q=9 then 2 else if q=10 then 3 else 4

/-- The ten supplied bits are chronological from the least significant bit. -/
def reading (m : Mode) : ℕ :=
  match m.val with
  | 0 => 1013
  | 1 => 565
  | 2 => 957
  | 3 => 949
  | _ => 1021

def nextMode (q : Gap) (m m' : Mode) : Bool :=
  match m.val, q.val with
  | 0, _ => m' == 0
  | 1, 0 => m' == 2
  | 1, 2 => m' == 4
  | 1, 3 => m' == 1 || m' == 3
  | 2, 0 | 3, 0 => m' == 4
  | 2, 1 | 3, 1 => m' == 1 || m' == 3
  | 4, 0 => m' == 3
  | _, _ => false

private def comparable (a b : Mode) : Bool :=
  a == b || (a == 1 && b == 3) || (a == 3 && b == 1) ||
    (a == 2 && b == 4) || (a == 4 && b == 2) ||
    (a == 3 && b == 4) || (a == 4 && b == 3)

private theorem checked : ∀ (q a b x y : Fin 5), comparable a b = true →
    nextMode q a x = true → nextMode q b y = true →
    comparable x y = true ∧ (a ≠ b → x ≠ y) := by decide

/-- Two runs on the same stream of gaps can never rejoin after first separating. -/
theorem separated (g : ℕ → Gap) (x y : ℕ → Mode)
    (left : ∀ b, nextMode (g b) (x b) (x (b+1))=true)
    (right : ∀ b, nextMode (g b) (y b) (y (b+1))=true)
    (same : x 0=y 0) (k : ℕ) (different : x k ≠ y k) (h : ℕ) (late : k ≤ h) :
    x h ≠ y h := by
  have comp (n : ℕ) : comparable (x n) (y n)=true := by
    induction n with
    | zero => simp [comparable,same]
    | succ n ih => exact (checked _ _ _ _ _ ih (left n) (right n)).1
  have apart (n : ℕ) : x (k+n) ≠ y (k+n) := by
    induction n with
    | zero => exact different
    | succ n ih => exact (checked _ _ _ _ _ (comp (k+n)) (left _) (right _)).2 ih
  exact (show k+(h-k)=h by omega) ▸ apart (h-k)

/-- Whenever the gap stream is periodic, the mode track is periodic after some
epoch. The witness compares beginnings of two entire periods. -/
theorem periodic_modes (g : ℕ → Gap) (mode : ℕ → Mode) (B p : ℕ)
    (legal : ∀ b, B ≤ b → nextMode (g b) (mode b) (mode (b+1))=true)
    (per : ∀ b, B ≤ b → g (b+p) = g b) :
    ∃ i j : ℕ, i<j ∧ ∀ k, mode (B+p*i+k)=mode (B+p*j+k) := by
  have aligned (i k : ℕ) : g (B+p*i+k) = g (B+k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, show B+(p*i+p)+k = (B+p*i+k)+p by omega]
      exact (per _ (by omega)).trans ih
  apply W51.NoRemerge.equal_future mode (fun i => B+p*i)
  intro i j initial k fork h past
  apply separated (fun s => g (B+s)) (fun s => mode (B+p*i+s)) (fun s => mode (B+p*j+s)) _ _ initial k fork h past
  · intro s
    rw [←aligned i s]
    exact legal _ (by omega)
  · intro s
    rw [←aligned j s]
    exact legal _ (by omega)

end W51.RankedMixture
