import MultiSectorLinear
import MultiSectorResidues

namespace MultiSectorGrowth

open MultiSectorLinear

set_option exponentiation.threshold 110000
set_option maxRecDepth 16000

/-- Combine two small exact comparisons and cancel the denominator.
No large numerator of the form 53^(702*6285) is evaluated. -/
private theorem combine_steps {x y u v n : Nat} (hx : 0 < x)
    (h₁ : u*y ≤ v*x) (h₂ : v^n < 2*u^n) : y^n < x^n*2 := by
  have raised := Nat.pow_le_pow_left h₁ n
  rw [Nat.mul_pow, Nat.mul_pow] at raised
  apply Nat.lt_of_mul_lt_mul_left (a := u^n)
  calc
    _ ≤ v^n*x^n := raised
    _ < (2*u^n)*x^n := Nat.mul_lt_mul_of_pos_right h₂ (Nat.pow_pos hx)
    _ = _ := by ac_rfl

private theorem dyadic_step : (53^702 : Nat)^6285 < (2^4021)^6285*2 := by
  exact combine_steps (Nat.pow_pos (by decide))
    (by decide : 9067*53^702 ≤ 9068*2^4021) (by decide : 9068^6285 < 2*9067^6285)

/-- A strict joint cap costs less than sixteen bits after raising to 702. -/
private theorem raise_cap {d b : Nat} (hc : den*2^b < num*53^d) :
    2^(702*b) < 2^16*(53^702)^d := by
  have raised := Nat.pow_lt_pow_left hc (by decide : 702 ≠ 0)
  have h : den^702*2^(702*b) < num^702*(53^702)^d := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b 702, Nat.mul_comm d 702] using raised
  apply Nat.lt_of_mul_lt_mul_left (a := den^702)
  calc
    _ < num^702*(53^702)^d := h
    _ ≤ (den^702*2^16)*(53^702)^d :=
      Nat.mul_le_mul_right _ (by decide : num^702 ≤ den^702*2^16)
    _ = _ := by rw [Nat.mul_assoc]

/-- Global bound from the strict cap, for arbitrary total deficit and width. -/
theorem weight_growth {d b : Nat} (hc : den*2^b < num*53^d) :
    6285*(702*b) < 6285*(4021*d+16)+d := by
  have raw := Nat.pow_lt_pow_left (raise_cap hc) (by decide : 6285 ≠ 0)
  apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
  calc
    2^(6285*(702*b)) = (2^(702*b))^6285 := by rw [Nat.mul_comm 6285, Nat.pow_mul]
    _ < (2^16*(53^702)^d)^6285 := raw
    _ = (2^16)^6285*((53^702)^6285)^d := by
      rw [Nat.mul_pow, ← Nat.pow_mul (53^702), Nat.mul_comm d 6285, Nat.pow_mul]
    _ ≤ (2^16)^6285*(((2^4021)^6285)*2)^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt dyadic_step) d)
    _ = 2^(6285*(4021*d+16)+d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
        ← Nat.pow_add]
      congr 1
      omega

theorem weight_growth6200 {d b : Nat} (hc : den*2^b < num*53^d) :
    6200*(702*b) < 6200*(4021*d+16)+d := by
  have h := weight_growth hc
  by_cases hcmp : 702*b ≤ 4021*d+16 <;> omega

private theorem length_le_sum (ws : List Nat) (h : ∀ w ∈ ws, 0 < w) : ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    have hfirst := h a (List.mem_cons_self ..)
    have hrest := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Every strict individual gap consumes at least one integer weight. -/
theorem sector_growth (xs : List (Nat × Nat))
    (hpos : ∀ x ∈ xs, 53^x.1 < 2^x.2)
    (hc : den*2^(xs.map Prod.snd).sum < num*53^(xs.map Prod.fst).sum) :
    6285*xs.length < (xs.map Prod.fst).sum + 6285*16 := by
  obtain ⟨ws, hl, hp, he, _⟩ := MultiSectorResidues.decompose xs
    (fun x hx => weight_pos (hpos x hx))
  have hg := weight_growth hc
  have hn := length_le_sum ws hp
  omega

/-- If individual gaps follow below a cutoff k, either the total reaches k
or the linear growth bound applies. Truncated subtraction also covers r<16. -/
theorem conditional_growth (xs : List (Nat × Nat)) (k : Nat)
    (hpos : (xs.map Prod.fst).sum < k → ∀ x ∈ xs, 53^x.1 < 2^x.2)
    (hc : den*2^(xs.map Prod.snd).sum < num*53^(xs.map Prod.fst).sum) :
    min k (6285*xs.length+1-6285*16) ≤ (xs.map Prod.fst).sum := by
  by_cases h : (xs.map Prod.fst).sum < k
  · have g := sector_growth xs (hpos h) hc
    exact Nat.le_trans (Nat.min_le_right ..) (by omega)
  · exact Nat.le_trans (Nat.min_le_left ..) (by omega)

end MultiSectorGrowth
