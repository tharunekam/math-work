import QueueUpperAtomAll

noncomputable section
namespace WastlundQueueUpperAtom
open WastlundQueueOccupationRow

/-- Atomic mass jointly with the actual number h of terminal survivors.
The law after division by k!/k^k is binomial with success probability s/(s+k). -/
theorem all_history_binomial (s n j h : ℕ) (hn : j+1 ≤ n) (hh : h ≤ j+1) :
    gatedStages (s+(j+1)) n (j+1) (j+1) h * (unused (j+1) s h:ℂ) =
      (((j+1).factorial:ℂ)/(j+1:ℕ)^(j+1)) * ((j+1).choose h:ℂ) *
      ((s:ℂ)/((s:ℂ)+(j+1:ℕ)))^h *
      (((j+1:ℕ):ℂ)/((s:ℂ)+(j+1:ℕ)))^(j+1-h) := by
  let k := j+1
  have hk : 0 < k := by dsimp [k]; omega
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : (s:ℂ)+(k:ℂ) ≠ 0 := by
    exact_mod_cast (show s+k ≠ 0 by omega)
  have split (x : ℂ) : x^k = x^h*x^(k-h) := by
    rw [← pow_add,show h+(k-h)=k by dsimp [k]; omega]
  have he : gatedStages (s+(j+1)) n (j+1) (j+1) h * (unused (j+1) s h:ℂ) =
      (terminalAtom k (s:ℝ) h:ℂ) := by
    rw [final_row s n j hn,endpoint_padded (by omega) hh,actual_prefix s n j hn]
    simp [k,terminalAtom]
  rw [he,terminal_binomial hk s (by positivity) h hh]
  change _ = ((k.factorial:ℂ)/(k:ℂ)^k)*(k.choose h:ℂ)*
    ((s:ℂ)/((s:ℂ)+(k:ℂ)))^h*((k:ℂ)/((s:ℂ)+(k:ℂ)))^(k-h)
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_add,
    Complex.ofReal_pow,div_pow]
  rw [split (k:ℂ),split ((s:ℂ)+(k:ℂ))]
  field_simp [hk0,hm] <;> ring

end WastlundQueueUpperAtom
