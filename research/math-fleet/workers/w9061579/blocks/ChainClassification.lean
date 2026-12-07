import Prefix
import Consecutive

namespace A087597.ChainClassification

open A087597.Consecutive

/-- Read adjacent digit differences from the leading digits towards the units. -/
def adjacent (z : Nat) : Nat :=
  if h : z < 10 then 0
  else 10 * adjacent (z / 10) + digitDiff ((z / 10) % 10) (z % 10)
termination_by z
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def triangular (z : Nat) : Prop := ∃ k : Nat, T k = z

def term (z : Nat) : Prop := triangular z ∧ triangular (adjacent z)

/-- Three positive terms obtained by appending one decimal digit at each step. -/
def chain (z : Nat) : Prop :=
  0 < z / 100 ∧ term (z / 100) ∧ term (z / 10) ∧ term z

private theorem double_T (n : Nat) : 2 * T n = n * (n + 1) := by
  have even : n * (n + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : n % 2 = 0
    · simp [h]
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [h']
  unfold T
  have divmod := Nat.mod_add_div (n * (n + 1)) 2
  omega

private theorem monotone_T {a b : Nat} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private theorem first_index_bound {n k z : Nat} (hn : T n = z / 100)
    (hk : T k = z) : n ≤ 16 := by
  have hₗ : 100 * n * (n+1) ≤ k * (k+1) := by
    rw [Nat.mul_assoc, ← double_T n, ← double_T k, hn, hk]
    omega
  have hᵤ : k * (k+1) < 100 * n * (n+1) + 200 := by
    rw [Nat.mul_assoc, ← double_T n, ← double_T k, hn, hk]
    omega
  have castL := Int.ofNat_le.mpr hₗ
  have castU := Int.ofNat_lt.mpr hᵤ
  have gap : A087597.Prefix.admitsExtension (n : Int) 5 := by
    refine ⟨(k : Int), by omega, ?_, ?_⟩
    · change (100 : Int) * (n : Int) * ((n : Int)+1) ≤ (k : Int) * ((k : Int)+1)
      simpa using castL
    · change (k : Int) * ((k : Int)+1) < (100 : Int) * (n : Int) * ((n : Int)+1) + 200
      simpa using castU
  have hn' := (A087597.Prefix.exact_gap (n : Int) 5 (by omega) (by decide)).mp gap
  omega

private theorem mem_table {v : Nat} (hv : v < 13700) (tr : triangular v) :
    v ∈ triangleTable := by
  obtain ⟨k, hk⟩ := tr
  have bound : k < 166 := by
    by_cases h : 166 ≤ k
    · have mono := monotone_T h
      have direct : T 166 = 13861 := by decide
      omega
    · omega
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr bound, hk⟩

theorem forty_two_not_triangular : ¬ triangular 42 := by
  intro tr
  obtain ⟨k, hk⟩ := tr
  by_cases h : k ≤ 8
  · have mono := monotone_T h
    have direct : T 8 = 36 := by decide
    omega
  · have h' : 9 ≤ k := by omega
    have mono := monotone_T h'
    have direct : T 9 = 45 := by decide
    omega

/-- Complete list before any constraint on adjacent differences. -/
theorem triangular_chain_candidates {z : Nat} (hpos : 0 < z / 100)
    (tr₁ : triangular (z / 100)) (tr₂ : triangular (z / 10)) (tr₃ : triangular z) :
    z = 105 ∨ z = 153 ∨ z = 666 := by
  obtain ⟨n, hn⟩ := tr₁
  obtain ⟨k, hk⟩ := tr₃
  have hi := first_index_bound hn hk
  have mono := monotone_T hi
  have direct : T 16 = 136 := by decide
  have hlo : 100 ≤ z := by omega
  have hlt : z < 13700 := by omega
  have mem₁ := mem_table (v := z / 100) (by omega) ⟨n,hn⟩
  have mem₂ := mem_table (v := z / 10) (by omega) tr₂
  have mem₃ := mem_table hlt ⟨k,hk⟩
  have ends : z ∈ tripleEnds := by
    apply List.mem_filter.mpr
    refine ⟨mem₃, ?_⟩
    simp [hlo, hlt, mem₁, mem₂]
  rw [table_exact] at ends
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ends
  exact ends

/-- The terminal digit-difference condition alone discards the third triangular chain. -/
theorem terminal_classification {z : Nat} (hpos : 0 < z / 100)
    (tr₁ : triangular (z / 100)) (tr₂ : triangular (z / 10)) (tr₃ : triangular z)
    (hdiff : triangular (adjacent z)) : z = 105 ∨ z = 666 := by
  rcases triangular_chain_candidates hpos tr₁ tr₂ tr₃ with hz | hz | hz
  · exact Or.inl hz
  · subst z
    have dirty : adjacent 153 = 42 := by decide
    rw [dirty] at hdiff
    exact False.elim (forty_two_not_triangular hdiff)
  · exact Or.inr hz

/-- Exact characterization, including the two sequences 1,10,105 and 6,66,666. -/
theorem chain_iff (z : Nat) : chain z ↔ z = 105 ∨ z = 666 := by
  constructor
  · intro hc
    obtain ⟨hpos, h₁, h₂, h₃⟩ := hc
    exact terminal_classification hpos h₁.1 h₂.1 h₃.1 h₃.2
  · intro h
    rcases h with h | h
    · subst z
      exact ⟨by decide, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨14, by decide⟩, ⟨5, by decide⟩⟩⟩
    · subst z
      exact ⟨by decide, ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨11, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨36, by decide⟩, ⟨0, by decide⟩⟩⟩

#print axioms triangular_chain_candidates
#print axioms terminal_classification
#print axioms chain_iff
end A087597.ChainClassification
