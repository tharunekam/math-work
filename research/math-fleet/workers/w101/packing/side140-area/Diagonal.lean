import Init

namespace W101.Diagonal

/-- Three times the indicator for a single residue, minus one. -/
def weight (target c : Nat) : Int := if c % 3 = target % 3 then 2 else -1

def total (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, c => f c + total f n (c+1)

def rectangle (target w h c : Nat) : Int :=
  total (total (weight target) w) h c

private theorem weight_period (t c : Nat) : weight t (c+3) = weight t c := by
  unfold weight
  have eq : (c+3) % 3 = c % 3 := by omega
  rw [eq]

private theorem weight_triple (t c : Nat) :
    weight t c + weight t (c+1) + weight t (c+2) = 0 := by
  unfold weight
  split <;> split <;> split <;> omega

private theorem total_period (f : Nat → Int) (period : ∀ c, f (c+3) = f c)
    (n c : Nat) : total f n (c+3) = total f n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change f (c+3) + total f n ((c+1)+3) = f c + total f n (c+1)
    rw [period, ih]

private theorem total_triple (f : Nat → Int)
    (triple : ∀ c, f c + f (c+1) + f (c+2) = 0) (n c : Nat) :
    total f n c + total f n (c+1) + total f n (c+2) = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change (f c + total f n (c+1)) + (f (c+1) + total f n (c+2)) +
      (f (c+2) + total f n (c+3)) = 0
    have a := triple c
    have b : total f n (c+1) + total f n (c+2) + total f n (c+3) = 0 := by
      simpa only [Nat.add_assoc] using ih (c+1)
    omega

private theorem total_cycle (f : Nat → Int) (period : ∀ c, f (c+3) = f c)
    (triple : ∀ c, f c + f (c+1) + f (c+2) = 0) (n c : Nat) :
    total f (n+3) c = total f n c := by
  change f c + (f (c+1) + (f (c+2) + total f n (c+3))) = total f n c
  rw [total_period f period n c]
  have := triple c
  omega

private theorem total_mod (f : Nat → Int) (period : ∀ c, f (c+3) = f c)
    (triple : ∀ c, f c + f (c+1) + f (c+2) = 0) (n c : Nat) :
    total f n c = total f (n%3) c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 3
    · rw [Nat.mod_eq_of_lt h]
    · let m := n-3
      have sm : m < n := by dsimp [m]; omega
      have add : n = m+3 := by dsimp [m]; omega
      calc
        total f n c = total f (m+3) c := congrArg (fun k => total f k c) add
        _ = total f m c := total_cycle f period triple m c
        _ = total f (m%3) c := ih m sm
        _ = total f (n%3) c := by
          have eq : m%3 = n%3 := by omega
          rw [eq]

theorem rectangle_mod (t w h c : Nat) :
    rectangle t w h c = rectangle t (w%3) (h%3) c := by
  unfold rectangle
  have wh : total (weight t) w = total (weight t) (w%3) := by
    funext j
    exact total_mod (weight t) (weight_period t) (weight_triple t) w j
  calc
    total (total (weight t) w) h c = total (total (weight t) w) (h%3) c :=
      total_mod _ (total_period _ (weight_period t) w) (total_triple _ (weight_triple t) w) h c
    _ = _ := by rw [wh]

/-- In either orientation, a tile with label 1 modulo 3 has one deficient
diagonal color. Both other label classes give exactly balanced color sums. -/
theorem tile_score (t k w h c : Nat)
    (shape : (w=k ∧ h=k+1) ∨ (w=k+1 ∧ h=k)) :
    rectangle t w h c = if k%3=1 then -weight t (c+2) else 0 := by
  rw [rectangle_mod]
  have triple := weight_triple t c
  rcases shape with ⟨hw,hh⟩ | ⟨hw,hh⟩ <;> rw [hw,hh] <;>
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h0|h1|h2
  all_goals first
    | have j : (k+1)%3=1 := by omega
      simp [rectangle, total, h0, j]
    | have j : (k+1)%3=2 := by omega
      simp [rectangle, total, h1, j] <;> omega
    | have j : (k+1)%3=0 := by omega
      simp [rectangle, total, h2, j]

private theorem total_snoc (f : Nat → Int) (n c : Nat) :
    total f (n+1) c = total f n c + f (c+n) := by
  induction n generalizing c with
  | zero => simp [total]
  | succ n ih =>
    change f c + total f (n+1) (c+1) = (f c + total f n (c+1)) + f (c+(n+1))
    rw [ih]
    have a : c+1+n = c+(n+1) := by omega
    rw [a]
    omega

private theorem periodic_many (f : Nat → Int) (period : ∀ c, f (c+3)=f c)
    (n c : Nat) : f (c+3*n)=f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : c+3*(n+1) = (c+3*n)+3 := by omega
    rw [a,period,ih]

/-- Rows of the negative diagonal have starting residues c, c+2, c+4, ... . -/
def backwards (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, c => f c + backwards f n (c+2)

theorem backwards_eq (f : Nat → Int) (period : ∀ c, f (c+3)=f c) (h c : Nat) :
    backwards f h c = total f h (c+2*(h-1)) := by
  induction h generalizing c with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => simp [backwards,total]
    | succ h =>
      change f c + backwards f (h+1) (c+2) = total f ((h+1)+1) (c+2*(h+1))
      rw [ih, total_snoc f (h+1) (c+2*(h+1))]
      have a : c+2+2*((h+1)-1) = c+2*(h+1) := by omega
      have b : c+2*(h+1)+(h+1) = c+3*(h+1) := by omega
      rw [a,b,periodic_many f period]
      omega

theorem negative_tile_score (t k w h x y : Nat)
    (shape : (w=k ∧ h=k+1) ∨ (w=k+1 ∧ h=k)) :
    backwards (total (weight t) w) h (x+2*y) =
      if k%3=1 then -weight t (x+2*y+2*(h-1)+2) else 0 := by
  rw [backwards_eq _ (total_period _ (weight_period t) w)]
  exact tile_score t k w h (x+2*y+2*(h-1)) shape

#print axioms tile_score
#print axioms negative_tile_score
end W101.Diagonal
