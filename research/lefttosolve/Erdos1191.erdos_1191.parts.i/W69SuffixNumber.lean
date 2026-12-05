import W69Suffix
import W69ShortGaps

/-! # Short residue representatives for the numerical image of a context-free grammar -/

namespace W69SuffixNumber

open W69CNF

def numerals {V b} (G : Grammar V b) : Set ℕ :=
  {x | ∃ w, Generates G G.start w ∧ value w = x}

private theorem value_append {b : ℕ} (p u : List (Fin b)) :
    value (p++u) = value p * b^u.length + value u := by
  induction p with
  | nil => simp [value]
  | cons d p ih => simp [value,ih,pow_add]; ring

private theorem below_power {b : ℕ} (w : List (Fin b)) : value w < b^w.length := by
  induction w with
  | nil => simp [value]
  | cons d w ih =>
    change d.val * b^w.length + value w < b^(w.length+1)
    rw [pow_succ]
    calc
      _ < d.val * b^w.length + b^w.length := Nat.add_lt_add_left ih _
      _ = (d.val+1)*b^w.length := by ring
      _ ≤ b^w.length*b := by
        rw [Nat.mul_comm (b^w.length) b]
        exact Nat.mul_le_mul_right _ d.isLt

private theorem suffix_congr {b n : ℕ} (p u : List (Fin b)) (hlen : u.length = n) :
    value (p++u) ≡ value u [MOD b^n] := by
  simp [Nat.ModEq,value_append,hlen,Nat.add_mod]

/-- Every occupied residue has a representative with a bounded number of digits,
even when the initial witness has arbitrarily many digits. -/
theorem short_representatives {V : Type*} [Fintype V] {b : ℕ}
    (G : Grammar V b) (hb : 1 < b) :
    ∃ C : ℕ, ∀ n > 0, ∀ a ∈ numerals G, ∃ u ∈ numerals G,
      u < b^(C*n) ∧ a ≡ u [MOD b^n] := by
  obtain ⟨C,hC⟩ := W69Suffix.linear_completion G
  refine ⟨C+1, fun n hn a ha => ?_⟩
  obtain ⟨w,hw,rfl⟩ := ha
  by_cases small : w.length ≤ n
  · refine ⟨value w,⟨w,hw,rfl⟩,?_,Nat.ModEq.refl _⟩
    apply (below_power w).trans_le
    apply Nat.pow_le_pow_right (by omega)
    rw [Nat.add_mul,one_mul]
    omega
  · let k := w.length-n
    have hk : k < w.length := by dsimp [k]; omega
    have hlen : (w.drop k).length = n := by simp only [List.length_drop, k]; omega
    obtain ⟨p,hp,hl⟩ := hC hw k hk
    refine ⟨value (p++w.drop k),⟨_,hp,rfl⟩,?_,?_⟩
    · apply (below_power _).trans_le
      apply Nat.pow_le_pow_right (by omega)
      rw [hlen] at hl
      rw [Nat.add_mul,one_mul]
      omega
    · have orig := suffix_congr (w.take k) (w.drop k) hlen
      rw [List.take_append_drop] at orig
      exact orig.trans (suffix_congr p (w.drop k) hlen).symm

noncomputable def prefixValues {V b} (G : Grammar V b) (bound : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range bound).filter (fun x => x ∈ numerals G)

/-- The finite occupied-residue estimate bounds all positive differences through
the given power of the base. An entry d of D represents positive gap d+1. -/
theorem gap_count_from_prefix {V : Type*} [Fintype V] {b : ℕ}
    (G : Grammar V b) (hb : 1 < b) :
    ∃ C : ℕ, ∀ n > 0, ∀ D : Finset ℕ,
      (∀ d ∈ D, d < b^n ∧ ∃ a ∈ numerals G, a+(d+1) ∈ numerals G) →
      D.card ≤ (prefixValues G (b^(C*n))).card^2 := by
  classical
  obtain ⟨C,h⟩ := short_representatives G hb
  refine ⟨C, fun n hn D hd => ?_⟩
  apply W69ShortGaps.card_le_square (numerals G) _ D (b^n) _ hd
  intro a ha
  obtain ⟨u,hu,hlt,he⟩ := h n hn a ha
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hu⟩,he⟩

end W69SuffixNumber
