import FirstBoundary

/-!
# A forced leftward displacement in the 198-square inventory

The left edge has height 198. If no tile shifts left by more than 40,
only six labels can start there. Their possible heights force label 31
and all four labels 40 through 43. The first tile to end is thus 31.
Its replacement height is 31 or 32. Each incoming height is between
19 and 28 or is at least 34, so their sum cannot replace it.
-/

namespace W101N52
open OMA.S_mo_314229 OblongColumnFlow

def labels : Finset ℕ := {1, 4, 7, 10, 11, 12, 13, 16, 19, 22, 25, 26, 27, 28, 31, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52}

/-- Original horizontal starts of the 32 distinct oblongs on this inventory. -/
def seedX : ℕ → ℕ
  | 1 => 76
  | 4 => 76
  | 7 => 104
  | 10 => 81
  | 11 => 113
  | 12 => 92
  | 13 => 111
  | 16 => 87
  | 19 => 67
  | 22 => 42
  | 25 => 124
  | 26 => 43
  | 27 => 42
  | 28 => 76
  | 31 => 0
  | 34 => 32
  | 35 => 41
  | 36 => 113
  | 37 => 113
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 69
  | 45 => 105
  | 46 => 67
  | 47 => 150
  | 48 => 150
  | 49 => 149
  | 50 => 95
  | 51 => 43
  | 52 => 145
  | _ => 0

def leftLabels : Finset ℕ := {31, 34, 40, 41, 42, 43}

private theorem left_filter : labels.filter (fun k => seedX k ≤ 40) = leftLabels := by
  decide +kernel

private theorem numeric {k : ℕ} (hk : k ∈ labels) :
    0 < k ∧ (seedX k ≤ 72 → k = 31 ∨ (19 ≤ k ∧ k ≤ 27) ∨ 34 ≤ k) := by
  have tab : ∀ j : Fin 53, j.val ∈ labels →
      0 < j.val ∧ (seedX j.val ≤ 72 → j.val = 31 ∨ (19 ≤ j.val ∧ j.val ≤ 27) ∨ 34 ≤ j.val) := by
    decide +kernel
  have bound : labels ⊆ Finset.range 53 := by decide +kernel
  exact tab ⟨k, Finset.mem_range.mp (bound hk)⟩ hk

private theorem lengths (k : ℕ) (rot : Bool) :
    k ≤ wd k rot ∧ wd k rot ≤ k+1 ∧ k ≤ ht k rot ∧ ht k rot ≤ k+1 := by
  cases rot <;> simp [wd, ht]

private theorem edgeArithmetic (a b c d e f : ℕ)
    (ha : a = 0 ∨ 31 ≤ a ∧ a ≤ 32) (hb : b = 0 ∨ 34 ≤ b ∧ b ≤ 35)
    (hc : c = 0 ∨ 40 ≤ c ∧ c ≤ 41) (hd : d = 0 ∨ 41 ≤ d ∧ d ≤ 42)
    (he : e = 0 ∨ 42 ≤ e ∧ e ≤ 43) (hf : f = 0 ∨ 43 ≤ f ∧ f ≤ 44)
    (total : a+b+c+d+e+f = 198) : 0 < a ∧ b = 0 := by
  omega

private def gap (n : ℕ) : Prop := n = 0 ∨ (19 ≤ n ∧ n ≤ 28) ∨ 34 ≤ n

private theorem gap_add {a b : ℕ} (ha : gap a) (hb : gap b) : gap (a+b) := by
  unfold gap at *
  omega

private theorem gap_sum (A : Finset ℕ) (v : ℕ → ℕ) (ok : ∀ k ∈ A, gap (v k)) :
    gap (∑ k ∈ A, v k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [gap]
  | @insert k A fresh ih =>
    rw [Finset.sum_insert fresh]
    exact gap_add (ok k (Finset.mem_insert_self k A))
      (ih (fun j hj => ok j (Finset.mem_insert_of_mem hj)))

/-- In every perfect placement, some actual tile starts at least 41 units left
of its listed start. Its vertical movement and orientation are unrestricted. -/
theorem must_move_left (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ labels, x k + wd k (r k) ≤ 198 ∧ y k + ht k (r k) ≤ 198)
    (cover : ∀ a < 198, ∀ b < 198, ∃! k, k ∈ labels ∧ x k ≤ a ∧ a < x k + wd k (r k) ∧
      y k ≤ b ∧ b < y k + ht k (r k)) :
    ∃ k ∈ labels, x k + 40 < seedX k := by
  classical
  by_contra! stays
  let heightAt (i k : ℕ) := if x k = i then ht k (r k) else 0
  have pos (k : ℕ) (hk : k ∈ labels) : 0 < wd k (r k) ∧ 0 < ht k (r k) := by
    have kpos := (numeric hk).1
    have extents := lengths k (r k)
    omega
  have edge (k : ℕ) (hk : k ∈ labels) (hx : x k = 0) : k ∈ leftLabels := by
    rw [← left_filter]
    apply Finset.mem_filter.mpr
    exact ⟨hk, by simpa [hx] using stays k hk⟩
  have allHeight : (∑ k ∈ labels, heightAt 0 k) = 198 := by
    rw [← column_load labels 198 x y r bounds cover 0 (by decide)]
    unfold loadAt
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hx : x k = 0
    · simp [heightAt, hx, (pos k hk).1]
    · have hp : ¬ x k ≤ 0 := by omega
      simp [heightAt, hx, hp]
  have subset : leftLabels ⊆ labels := by decide +kernel
  have total : (∑ k ∈ leftLabels, heightAt 0 k) = 198 := by
    rw [← allHeight]
    apply Finset.sum_subset subset
    intro k hk out
    have hx : x k ≠ 0 := fun h => out (edge k hk h)
    simp [heightAt, hx]
  have each (k : ℕ) : heightAt 0 k = 0 ∨ k ≤ heightAt 0 k ∧ heightAt 0 k ≤ k+1 := by
    by_cases h : x k = 0
    · exact Or.inr (by simpa [heightAt, h] using (lengths k (r k)).2.2)
    · exact Or.inl (by simp [heightAt, h])
  have addHeight : heightAt 0 31 + heightAt 0 34 + heightAt 0 40 + heightAt 0 41 +
      heightAt 0 42 + heightAt 0 43 = 198 := by
    simpa [leftLabels, Nat.add_assoc] using total
  obtain ⟨at31, absent34⟩ := edgeArithmetic _ _ _ _ _ _
    (each 31) (each 34) (each 40) (each 41) (each 42) (each 43) addHeight
  have x31 : x 31 = 0 := by
    by_contra h
    simp [heightAt, h] at at31
  have x34 : x 34 ≠ 0 := by
    intro h
    have ht34 := (lengths 34 (r 34)).2.2.1
    simp [heightAt, h] at absent34
    omega
  let m := wd 31 (r 31)
  have mlo : 31 ≤ m := (lengths 31 (r 31)).1
  have mhi : m ≤ 32 := (lengths 31 (r 31)).2.1
  have atLeft (k : ℕ) (hk : k ∈ labels) (hx : x k = 0) :
      k = 31 ∨ 40 ≤ k := by
    have member := edge k hk hx
    simp [leftLabels] at member
    omega
  have minWidth (k : ℕ) (hk : k ∈ labels) (hx : x k = 0) : m ≤ wd k (r k) := by
    rcases atLeft k hk hx with rfl | high
    · exact le_rfl
    · have bound := (lengths k (r k)).1
      omega
  have boundary : (∑ k ∈ labels, heightAt m k) =
      ∑ k ∈ labels, if x k = 0 ∧ wd k (r k) = m then ht k (r k) else 0 := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have first := first_exchange labels 198 i x y r pos bounds cover (by omega)
      (fun k hk hx => (show i+1 ≤ wd k (r k) by simpa [hi] using minWidth k hk hx))
    simpa only [heightAt, hi] using first
  have endHeight : (∑ k ∈ labels, if x k = 0 ∧ wd k (r k) = m then ht k (r k) else 0) =
      ht 31 (r 31) := by
    rw [Finset.sum_eq_single 31]
    · simp [x31, m]
    · intro k hk ne
      by_cases h : x k = 0
      · have high : 40 ≤ k := (atLeft k hk h).resolve_left ne
        have kw := (lengths k (r k)).1
        have diff : wd k (r k) ≠ m := by omega
        simp [diff]
      · simp [h]
    · intro missing
      exact False.elim (missing (by decide +kernel))
  have noSum := gap_sum labels (heightAt m) (by
    intro k hk
    by_cases h : x k = m
    · have close : seedX k ≤ 72 := by have := stays k hk; omega
      have sizes := (lengths k (r k)).2.2
      have ne : k ≠ 31 := by rintro rfl; omega
      have possibilities := ((numeric hk).2 close).resolve_left ne
      unfold gap
      rw [show heightAt m k = ht k (r k) by simp [heightAt, h]]
      omega
    · simp [heightAt, h, gap])
  rw [boundary, endHeight] at noSum
  have ht31 := (lengths 31 (r 31)).2.2
  unfold gap at noSum
  omega

#print axioms must_move_left
end W101N52
