import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

namespace PrefixNormalization

open private SharpCheck.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-- Scaling the ratio components by one positive factor preserves the exact prefix invariant. -/
theorem inv_scale_iff (T : Finset ℕ) (k n d : ℕ) (ts : List ℕ) (last sp : ℕ) (hk : 0 < k) :
    SharpCheck.Inv T (k*n) (k*d) ts last sp ↔ SharpCheck.Inv T n d ts last sp := by
  have posiff : 0 < k*d ↔ 0 < d := by
    constructor
    · intro hh
      by_contra! hd
      obtain rfl : d = 0 := by omega
      simp at hh
    · exact Nat.mul_pos hk
  have ratio : ((k*n : ℕ) : ℚ) / ((k*d : ℕ) : ℚ) = (n : ℚ) / d := by
    by_cases hd : d = 0
    · simp [hd]
    · have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
      push_cast
      field_simp [hkq, hdq] <;> ring
  unfold SharpCheck.Inv
  rw [posiff, ratio]

theorem reduced_root (T : Finset ℕ) :
    SharpCheck.Inv T 15166992579077162926080 9479582671675574521855 [1531,1471,127,73,43,31] 1531 4 ↔
    SharpCheck.Inv T 44530220924928 27832011418543 [1531,1471,127,73,43,31] 1531 4 := by
  exact inv_scale_iff T 340599985 44530220924928 27832011418543 _ _ _ (by decide)

/-- Cross-multiplication update when the new shift consumes top product g. -/
theorem normalized_step (n d p g rest a v j e : ℕ)
    (old : n * (g*rest) = d * (2^a * 3^v)) (form : p+1 = 2^j * 3^e * g) :
    (n*(p+1)) * (p*rest) = (d*p) * (2^(a+j) * 3^(v+e)) := by
  calc
    (n*(p+1))*(p*rest) = p*(2^j*3^e)*(n*(g*rest)) := by rw [form]; ring
    _ = p*(2^j*3^e)*(d*(2^a*3^v)) := by rw [old]
    _ = (d*p)*(2^(a+j)*3^(v+e)) := by rw [pow_add, pow_add]; ring

end PrefixNormalization
