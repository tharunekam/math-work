prelude
import SparseAnchor
import Init.Omega
import Init.Classical
import Init.Data.Nat.Lemmas

/-! Integer form of the limit of consecutive sparse-anchor ratios. -/

namespace Erdos39.SparseAnchor

private theorem ceilQuot_le_succ (x d : Nat) : ceilQuot x d ≤ x / d + 1 := by
  unfold ceilQuot
  split <;> omega

/-- Beyond a large enough width and starting value, one extra anchor increases
the exponent by at most the reciprocal of the chosen integer r, relatively. -/
theorem relative_increment {a d r : Nat} (hd : 4 * r ≤ d) (ha : 2 * r ≤ a) :
    r * ceilQuot (2 * a) d ≤ a := by
  let q := (2 * a) / d
  have hq : 4 * (r * q) ≤ 2 * a := calc
    4 * (r * q) = (4 * r) * q := (Nat.mul_assoc _ _ _).symm
    _ ≤ d * q := Nat.mul_le_mul_right _ hd
    _ ≤ 2 * a := Nat.mul_div_le _ _
  have hc : r * ceilQuot (2 * a) d ≤ r * q + r := calc
    _ ≤ r * (q + 1) := Nat.mul_le_mul_left _ (ceilQuot_le_succ _ _)
    _ = r * q + r := Nat.mul_succ _ _
  omega

theorem anchor_lt_succ (width : Nat → Nat) (hpos : ∀ n, 0 < width n) (n : Nat) :
    anchor width n < anchor width (n + 1) := by
  have hbase : 1 ≤ anchor width n :=
    anchor_mono (width := width) (Nat.zero_le n)
  have h := le_mul_ceilQuot (2 * anchor width n) (width n) (hpos n)
  have hn : 0 < ceilQuot (2 * anchor width n) (width n) := by
    by_cases hz : ceilQuot (2 * anchor width n) (width n) = 0
    · rw [hz, Nat.mul_zero] at h
      omega
    · omega
  change anchor width n < anchor width n + _
  omega

theorem index_lt_anchor (width : Nat → Nat) (hpos : ∀ n, 0 < width n) (n : Nat) :
    n < anchor width n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (anchor_lt_succ width hpos n)

/-- For every r, eventually the ratio of consecutive exponents is at most
(r+1)/r. Together with monotonicity this gives convergence to one. -/
theorem eventual_relative_step (width : Nat → Nat) (hpos : ∀ n, 0 < width n)
    (hgrows : ∀ b, ∃ N, ∀ n, N ≤ n → b ≤ width n) (r : Nat) :
    ∃ N, ∀ n, N ≤ n → r * anchor width (n + 1) ≤ (r + 1) * anchor width n := by
  obtain ⟨N, hN⟩ := hgrows (4 * r)
  refine ⟨max N (2 * r), ?_⟩
  intro n hn
  have hd := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have ha : 2 * r ≤ anchor width n :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_of_lt (index_lt_anchor _ hpos n))
  have hinc := relative_increment hd ha
  change r * (anchor width n + ceilQuot (2 * anchor width n) (width n)) ≤ _
  rw [Nat.mul_add, Nat.succ_mul r (anchor width n)]
  exact Nat.add_le_add_left hinc _

/-- A rate R certifies that a budget is at least b after R b. Advance the
width by one once that rate and a square waiting time have both elapsed. -/
def localWidth (R : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => let w := localWidth R n
             if max (R (w + 1)) ((w + 1) * (w + 1)) ≤ n + 1 then w + 1 else w

private theorem width_le_succ (R : Nat → Nat) (n : Nat) :
    localWidth R n ≤ localWidth R (n + 1) := by
  rw [localWidth]
  split <;> omega

private theorem width_mono {R : Nat → Nat} {i j : Nat} (hij : i ≤ j) :
    localWidth R i ≤ localWidth R j := by
  have aux (k : Nat) : localWidth R i ≤ localWidth R (i + k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (width_le_succ R (i + k))
  have h := aux (j - i)
  rwa [Nat.add_sub_of_le hij] at h

private theorem width_pos (R : Nat → Nat) (n : Nat) : 0 < localWidth R n :=
  width_mono (R := R) (Nat.zero_le n)

private theorem width_invariant (R : Nat → Nat) (n : Nat) :
    localWidth R n = 1 ∨ max (R (localWidth R n)) (localWidth R n * localWidth R n) ≤ n := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [localWidth]
    split
    next h => exact Or.inr h
    next _ =>
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_trans h (Nat.le_succ n))

theorem within_budget {H R : Nat → Nat} (hpos : ∀ n, 0 < H n)
    (hrate : ∀ b n, R b ≤ n → b ≤ H n) (n : Nat) :
    localWidth R n ≤ H n := by
  rcases width_invariant R n with h | h
  · rw [h]
    have hh := hpos n
    omega
  · exact hrate _ _ (Nat.le_trans (Nat.le_max_left _ _) h)

private theorem width_grows (R : Nat → Nat) (b : Nat) :
    ∃ N, ∀ n, N ≤ n → b ≤ localWidth R n := by
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    let T := max (R (b + 1)) ((b + 1) * (b + 1))
    let M := max T N
    have hprev : b ≤ localWidth R M := hN _ (Nat.le_max_right _ _)
    have hstep : b + 1 ≤ localWidth R (M + 1) := by
      by_cases he : localWidth R M = b
      · have hT : T ≤ M + 1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ M)
        rw [localWidth, he, if_pos hT]
        exact Nat.le_refl _
      · exact Nat.le_trans (by omega : b + 1 ≤ localWidth R M) (width_le_succ _ _)
    exact ⟨M + 1, fun n hn => Nat.le_trans hstep (width_mono hn)⟩

private theorem width_le_increment (R : Nat → Nat) (n : Nat) :
    localWidth R n ≤ ceilQuot (2 * anchor (localWidth R) n) (localWidth R n) := by
  let W := localWidth R
  have ha := index_lt_anchor W (width_pos R) n
  have h1 : W n * W n ≤ 2 * anchor W n := by
    rcases width_invariant R n with h | h
    · change W n = 1 at h
      rw [h]
      omega
    · have hs : W n * W n ≤ n := Nat.le_trans (Nat.le_max_right _ _) h
      omega
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans h1 (le_mul_ceilQuot _ _ (width_pos R n))) (width_pos R n)

/-- For any positive budget with any given divergence rate R, the same
integer exponents have growing additive gaps, vanishing relative gaps, and
the factor-three separation for all predecessors outside this budget. -/
theorem schedule_for_budget {H R : Nat → Nat} (hpos : ∀ n, 0 < H n)
    (hrate : ∀ b n, R b ≤ n → b ≤ H n) :
    (∀ n, localWidth R n ≤ H n) ∧
    (∀ r, ∃ N, ∀ n, N ≤ n →
      r * anchor (localWidth R) (n + 1) ≤ (r + 1) * anchor (localWidth R) n) ∧
    (∀ b, ∃ N, ∀ n, N ≤ n →
      anchor (localWidth R) n + b ≤ anchor (localWidth R) (n + 1)) ∧
    (∀ i n, i + H n ≤ n → 3 * anchor (localWidth R) i ≤ anchor (localWidth R) n) := by
  refine ⟨within_budget hpos hrate,
    eventual_relative_step _ (width_pos R) (width_grows R), ?_, ?_⟩
  · intro b
    obtain ⟨N, hN⟩ := width_grows R b
    exact ⟨N, fun n hn => Nat.add_le_add_left
      (Nat.le_trans (hN n hn) (width_le_increment R n)) _⟩
  · intro i n hi
    apply far_index (width_pos R) (fun h => width_mono h)
    exact Nat.le_trans (Nat.add_le_add_left (within_budget hpos hrate n) i) hi

/-- The arithmetic anchor-selection theorem with only positivity and divergence
assumed about the requested comparison budget. -/
theorem exists_anchors (H : Nat → Nat) (hpos : ∀ n, 0 < H n)
    (hdiv : ∀ b, ∃ N, ∀ n, N ≤ n → b ≤ H n) :
    ∃ a : Nat → Nat,
      (∀ n, a n < a (n + 1)) ∧
      (∀ r, ∃ N, ∀ n, N ≤ n → r * a (n + 1) ≤ (r + 1) * a n) ∧
      (∀ b, ∃ N, ∀ n, N ≤ n → a n + b ≤ a (n + 1)) ∧
      (∀ i n, i + H n ≤ n → 3 * a i ≤ a n) := by
  let R (b : Nat) := Classical.choose (hdiv b)
  have hR : ∀ b n, R b ≤ n → b ≤ H n := fun b => Classical.choose_spec (hdiv b)
  obtain ⟨_, hrel, hgap, hfar⟩ := schedule_for_budget hpos hR
  exact ⟨anchor (localWidth R), anchor_lt_succ _ (width_pos R), hrel, hgap, hfar⟩

end Erdos39.SparseAnchor

#print axioms Erdos39.SparseAnchor.eventual_relative_step
#print axioms Erdos39.SparseAnchor.schedule_for_budget
#print axioms Erdos39.SparseAnchor.exists_anchors
