import RankFourSharpData

noncomputable section

open scoped BigOperators

namespace WastlundRankFourSharpEndpoint

open WastlundRankFourSharpData WastlundRankFourSharpSeparator WastlundRankFourSeparator

def endpoint (X Y t : ℝ) : ℝ := ∑ p : Index, power p X Y t*(A p : ℝ)

theorem family_one (X Y t : ℝ) : family X Y t 1 = (endpoint X Y t : ℂ) := by
  unfold endpoint family row
  push_cast
  simp [shape]

private def gain (p : Index) (X Y t : ℝ) : ℝ :=
  if p.1=(0,0) then 0 else power p X Y t*(A p : ℝ)

private theorem split (p : Index) (X Y t : ℝ) :
    power p X Y t*(A p : ℝ) = power p 0 0 t*(A p : ℝ) + gain p X Y t := by
  obtain ⟨⟨i,j⟩,s⟩ := p
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; simp [gain, power]
    · have h : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [gain, power, hj, zero_pow h]
  · have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [gain, power, hi, zero_pow h]

/-- At parameters where the four-square endpoint vanishes, all other boards
have strictly positive endpoint. Both one-step dimension offsets occur with
positive coefficients and are retained in the proof. -/
theorem rigidity {X Y t : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : 0 ≤ t)
    (h0 : endpoint 0 0 t = 0) :
    0 ≤ endpoint X Y t ∧ (endpoint X Y t = 0 ↔ X=0 ∧ Y=0) := by
  classical
  have hp (p : Index) (h : p.1 ≠ (0,0)) : 0 < (A p : ℝ) := by
    exact_mod_cast (numeric p).1 h
  have hn (p : Index) : 0 ≤ gain p X Y t := by
    unfold gain
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hX _) (pow_nonneg hY _))
        (pow_nonneg ht _)) (hp p h).le
  have he : endpoint X Y t = ∑ p : Index, gain p X Y t := by
    calc
      _ = endpoint 0 0 t + ∑ p : Index, gain p X Y t := by
        unfold endpoint
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun p _ => split p X Y t)
      _ = _ := by rw [h0,zero_add]
  have lower (p : Index) : gain p X Y t ≤ endpoint X Y t := by
    rw [he]
    exact Finset.single_le_sum (f := fun q : Index => gain q X Y t)
      (fun q _ => hn q) (Finset.mem_univ p)
  refine ⟨he.symm ▸ Finset.sum_nonneg (fun p _ => hn p), ?_⟩
  constructor
  · intro hnul
    have gx := lower ((1,0),0)
    have gy := lower ((0,1),0)
    rw [hnul] at gx gy
    have ax := hp ((1,0),0) (by decide)
    have ay := hp ((0,1),0) (by decide)
    have gx' : X*(A (((1,0),0) : Index) : ℝ) ≤ 0 := by simpa [gain,power] using gx
    have gy' : Y*(A (((0,1),0) : Index) : ℝ) ≤ 0 := by simpa [gain,power] using gy
    exact ⟨le_antisymm (nonpos_of_mul_nonpos_left gx' ax) hX,
      le_antisymm (nonpos_of_mul_nonpos_left gy' ay) hY⟩
  · rintro ⟨rfl,rfl⟩
    exact h0

theorem family_zero_iff {X Y t : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : 0 ≤ t)
    (h0 : endpoint 0 0 t = 0) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    family X Y t w = 0 ↔ w=1 ∧ X=0 ∧ Y=0 := by
  classical
  have hr := rigidity hX hY ht h0
  have hweight (p : Index) : 0 ≤ power p X Y t :=
    mul_nonneg (mul_nonneg (pow_nonneg hX _) (pow_nonneg hY _)) (pow_nonneg ht _)
  have hpos : ∃ p : Index, 0 < power p X Y t := ⟨((0,0),0), by simp [power]⟩
  have gap (p : Index) : (∑ j, |(C p j : ℝ)|) < (A p : ℝ)/2+(B p : ℝ) := by
    have h : (2:ℝ)*(∑ j, |(C p j : ℝ)|) < (A p : ℝ)+2*(B p : ℝ) := by
      exact_mod_cast (numeric p).2
    linarith
  have hv := zero_iff (fun p : Index => power p X Y t)
    (fun p => (A p : ℝ)) (fun p => (B p : ℝ)) (fun p j => (C p j : ℝ))
    hweight hpos hr.1 gap w hw
  change family X Y t w = 0 ↔ w = 1 ∧ endpoint X Y t = 0 at hv
  rw [hv, hr.2]

end WastlundRankFourSharpEndpoint
