import RowCheck

namespace MO121687.GridDP.Fast
open Finset

/-- Every valid Bellman lower-bound table is bounded above by the computed
table. This allows compact certificates other than literal row values. -/
theorem check_of_valid {a b : ℕ} {W P : Grid} (hP : Valid a b W P) : check a b W = true := by
  obtain ⟨h0,hmono,hstep,hfin⟩ := hP
  have lower : ∀ i ≤ a, ∀ k ≤ b, P i (b-k) ≤ read (rows b W i) k := by
    intro i hi
    induction i with
    | zero =>
      intro k hk
      have h := h0 (b-k) (mem_range.mpr (by omega))
      simpa [rows,read,show k<b+1 by omega] using h
    | succ i prev =>
      intro k hk
      have hia : i ∈ range a := mem_range.mpr (by omega)
      change P (i+1) (b-k) ≤ read (scan b (W i) (rows b W i) b).values k
      rw [scan_stable _ _ _ hk]
      induction k with
      | zero =>
        have hs := hstep i hia b (mem_range.mpr (by omega))
        rw [suffix_end,add_zero] at hs
        have hp := prev (by omega) 0 (Nat.zero_le _)
        rw [Nat.sub_zero] at hp
        simpa [scan,read] using hs.trans hp
      | succ k ih =>
        rw [scan_last,scan_cost _ _ _ _ hk]
        apply le_min
        · have hbound : b-(k+1)<b := by omega
          have hs := hmono i hia (b-(k+1)) (mem_range.mpr hbound)
          rw [show b-(k+1)+1=b-k by omega] at hs
          exact hs.trans (ih (by omega))
        · exact (hstep i hia (b-(k+1)) (mem_range.mpr (by omega))).trans
            (add_le_add (prev (by omega) (k+1) hk) le_rfl)
  apply decide_eq_true
  exact hfin.trans (by simpa using lower a le_rfl b le_rfl)

def tailState (b : ℕ) (f : ℕ → ℤ) : ℕ → ℤ × Bool
  | 0 => (0,true)
  | k+1 =>
    let p := tailState b f k
    let v := p.1 + f (b-1-k)
    (v, p.2 && decide (0 ≤ v))

def tailPass (b : ℕ) (f : ℕ → ℤ) : Bool := (tailState b f b).2

theorem tailPass_sound {b i : ℕ} {f : Grid} (h : tailPass b (f i) = true) :
    ∀ j ≤ b, 0 ≤ suffix b f i j := by
  have hs : ∀ k ≤ b, (tailState b (f i) k).1 = suffix b f i (b-k) := by
    intro k hk
    induction k with
    | zero => simp [tailState,suffix_end]
    | succ k ih =>
      change (tailState b (f i) k).1 + f i (b-1-k) = _
      rw [ih (by omega),suffix_adj b f i (b-(k+1)) (by omega)]
      rw [show b-(k+1)+1=b-k by omega,show b-1-k=b-(k+1) by omega]
  have hp : ∀ k, (tailState b (f i) k).2 = true →
      ∀ m ≤ k, 0 ≤ (tailState b (f i) m).1 := by
    intro k hk m hm
    induction k with
    | zero =>
      have he : m=0 := by omega
      subst m
      exact le_rfl
    | succ k ih =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hk
      rcases Nat.lt_or_ge k m with hkm|hmk
      · have : m=k+1 := by omega
        subst m
        exact of_decide_eq_true hr
      · exact ih hl hmk
  intro j hj
  have H := hp b h (b-j) (Nat.sub_le _ _)
  rwa [hs _ (Nat.sub_le _ _),show b-(b-j)=j by omega] at H

theorem check_of_row_tails {a b : ℕ} {W : Grid}
    (hr : ∀ i < a, tailPass b (W i) = true) : check a b W = true := by
  apply check_of_valid (P:=fun _ _ => 0)
  refine ⟨by simp,by simp,?_,by simp⟩
  intro i hi j hj
  simpa using tailPass_sound (hr i (mem_range.mp hi)) j (mem_range_succ_iff.mp hj)

theorem check_of_column_tails {a b : ℕ} {W : Grid}
    (hc : ∀ j < b, tailPass a (fun i => W i j) = true) : check a b W = true := by
  let V : Grid := fun j i => W i j
  let T : Grid := fun i j => suffix a V j i
  have ht : ∀ i ≤ a, ∀ j < b, 0 ≤ T i j := fun i hi j hj =>
    tailPass_sound (f:=V) (i:=j) (hc j hj) i hi
  have hlin (i : ℕ) (hi : i<a) (j : ℕ) :
      suffix b T i j = suffix b T (i+1) j + suffix b W i j := by
    unfold suffix
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases h : j ≤ v
    · simp only [h,ite_true]
      exact suffix_adj a V v i hi
    · simp [h]
  apply check_of_valid (P:=fun i j => -(suffix b T i j))
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    apply neg_nonpos.mpr
    apply sum_nonneg
    intro v hv
    by_cases hjv : j ≤ v
    · simpa [hjv] using ht 0 (by omega) v (mem_range.mp hv)
    · simp [hjv]
  · intro i hi j hj
    have he := suffix_adj b T (i+1) j (mem_range.mp hj)
    have non := ht (i+1) (mem_range.mp hi) j (mem_range.mp hj)
    linarith
  · intro i hi j _
    have he := hlin i (mem_range.mp hi) j
    linarith
  · have : suffix b T a 0 = 0 := by
      unfold suffix
      apply sum_eq_zero
      intro j _
      simp [T,suffix_end]
    simp [this]

end MO121687.GridDP.Fast

namespace MO121687.FiniteGrid
open MO121687.GridDP MO121687.TopBox

theorem coreCheck_of_row_tails (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (h : ∀ i < r.h, Fast.tailPass r.w (recordGrid r d i) = true) :
    coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_row_tails h

theorem coreCheck_of_column_tails (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (h : ∀ j < r.w, Fast.tailPass r.h (fun i => recordGrid r d i j) = true) :
    coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_column_tails h

end MO121687.FiniteGrid
