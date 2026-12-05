import Rule30SixWindow
import Rule30MaskedDeadline

/-! A finite test for an arbitrary periodic center word. It propagates all
64 eastern windows, allowing either exterior bit at each tick, as in the
finite-strip method of the Rule 30 Prize Kit. At every block depth a
genuine singleton clock needs a white phase admitting both first bits. -/

namespace W51.StripLanguage

open W51.MixedClock

def bit (word : List Bool) (i : ℕ) := word.getD (i % word.length) false

def successors (wall : Bool) (a : Finset Window) : Finset Window :=
  a.image (step wall false) ∪ a.image (step wall true)

def support (word : List Bool) : ℕ → Finset Window
  | 0 => Finset.univ
  | n+1 => successors (bit word n) (support word n)

private theorem admitted (wall z : Bool) (a : Finset Window) (v : Window) (h : v ∈ a) :
    step wall z v ∈ successors wall a := by
  cases z with
  | false => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  | true => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem bit_shift (w : List Bool) (q k : ℕ) : bit w (w.length*q+k) = bit w k := by
  unfold bit
  rw [Nat.add_mod]
  simp

private theorem successors_mono (wall : Bool) {a c : Finset Window} (h : a ⊆ c) :
    successors wall a ⊆ successors wall c := by
  intro v hv
  rcases Finset.mem_union.mp hv with left | right
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp left
    exact admitted wall false c u (h hu)
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp right
    exact admitted wall true c u (h hu)

/-- Propagating one additional full period only shrinks each phase set. -/
theorem support_nested (w : List Bool) (n : ℕ) : support w (w.length+n) ⊆ support w n := by
  induction n with
  | zero => exact Finset.subset_univ _
  | succ n ih =>
    change successors (bit w (w.length+n)) (support w (w.length+n)) ⊆
      successors (bit w n) (support w n)
    rw [show bit w (w.length+n) = bit w n by simpa using bit_shift w 1 n]
    exact successors_mono _ ih

private theorem aligned (N : ℕ) (w : List Bool)
    (clock : ∀ k, Rule30.centerColumn (N+k) = bit w k) (q k : ℕ) :
    Rule30.centerColumn (N+w.length*q+k) = bit w k := by
  rw [Nat.add_assoc, clock, bit_shift]

private theorem aligned_support (N : ℕ) (w : List Bool)
    (clock : ∀ k, Rule30.centerColumn (N+k) = bit w k) (q n : ℕ) :
    take (N+w.length*q+n) ∈ support w n := by
  induction n with
  | zero => exact Finset.mem_univ _
  | succ n ih =>
    change take ((N+w.length*q+n)+1) ∈ successors (bit w n) (support w n)
    rw [take_succ, aligned N w clock q n]
    exact admitted _ _ _ _ ih

/-- A positive result records an ambiguous white phase after b complete
periods of propagation from the full strip. All quantifiers are finite. -/
def check (w : List Bool) (b : ℕ) : Bool :=
  decide (∃ j : Fin w.length, bit w j.val = false ∧
    ∃ x y : Window, x ∈ support w (w.length*b+j.val) ∧
      y ∈ support w (w.length*b+j.val) ∧ x.one ≠ y.one)

private theorem white_of_diff (v x y : Bool) (h : (v || x) ≠ (v || y)) :
    v = false ∧ x ≠ y := by
  cases v <;> simp_all

/-- A genuine periodic singleton center passes the test at every block.
The two physical windows are reached from starts exactly b blocks before
the witness phase, which retains even the early and transient tests. -/
theorem periodic_passes (N : ℕ) (w : List Bool) (hp : 0 < w.length)
    (clock : ∀ k, Rule30.centerColumn (N+k) = bit w k) (b : ℕ) : check w b = true := by
  let p := w.length
  let T := N+p*b
  let U := N+p*(b+1)
  have ages : T < U := by dsimp [T,U]; rw [Nat.mul_succ]; change 0 < p at hp; omega
  have clocks (k : ℕ) : Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) :=
    (aligned N w clock b k).trans (aligned N w clock (b+1) k).symm
  obtain ⟨k, h⟩ := masked_distinguishes T U ages clocks
  let j := k % p
  let q := k / p
  have hj : j < p := Nat.mod_lt _ hp
  have hk : j+p*q = k := Nat.mod_add_div k p
  have hv : bit w k = bit w j := by simp [bit, j, p]
  have left := aligned N w clock b k
  have right := aligned N w clock (b+1) k
  change Rule30.centerColumn (T+k) = bit w k at left
  change Rule30.centerColumn (U+k) = bit w k at right
  change (Rule30.centerColumn (T+k) || (take (T+k)).one) ≠
    (Rule30.centerColumn (U+k) || (take (U+k)).one) at h
  rw [left, right, hv] at h
  obtain ⟨white, diff⟩ := white_of_diff _ _ _ h
  have hT : N+p*q+(p*b+j) = T+k := by dsimp [T]; omega
  have hU : N+p*(q+1)+(p*b+j) = U+k := by dsimp [U]; simp only [Nat.mul_succ]; omega
  have x := aligned_support N w clock q (p*b+j)
  have y := aligned_support N w clock (q+1) (p*b+j)
  change take (N+p*q+(p*b+j)) ∈ _ at x
  change take (N+p*(q+1)+(p*b+j)) ∈ _ at y
  rw [hT] at x
  rw [hU] at y
  apply decide_eq_true
  exact ⟨⟨j,hj⟩, white, _, _, x, y, diff⟩

/-- A failing finite computation excludes the candidate at every onset. -/
theorem excludes_of_check_false (w : List Bool) (hp : 0 < w.length) (b : ℕ)
    (reject : check w b = false) (N : ℕ) :
    ¬ ∀ k, Rule30.centerColumn (N+k) = bit w k := by
  intro clock
  have pass := periodic_passes N w hp clock b
  rw [reject] at pass
  cases pass

end W51.StripLanguage
