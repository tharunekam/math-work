import W390WeightedBlowup

/-! Weighted edit costs in a finite blowup with individually prescribed
multiplicities and two independent scale factors. -/

namespace W390UnequalWeights

open W390Representatives W390WeightedTransversals W390WeightedBlowup

variable {I : Type*} [DecidableEq I]

def classSize (b : I → ℕ) (heavy : Finset I) (q M : ℕ) (i : I) : ℕ :=
  b i * (if i ∈ heavy then M else q)

def coefficient (b : I → ℕ) (e : Finset I) : ℕ := ∏ i ∈ e, b i

private theorem scale_product (heavy e : Finset I) (q M : ℕ) :
    (∏ i ∈ e, if i ∈ heavy then M else q) =
      M^(e ∩ heavy).card * q^(e \ heavy).card := by
  have fh : e.filter (fun i => i ∈ heavy) = e ∩ heavy := by ext i; simp
  have fl : e.filter (fun i => i ∉ heavy) = e \ heavy := by ext i; simp
  have split := Finset.prod_filter_mul_prod_filter_not e (fun i => i ∈ heavy)
    (fun i => if i ∈ heavy then M else q)
  rw [fh, fl] at split
  have high : (∏ i ∈ e ∩ heavy, if i ∈ heavy then M else q) = M^(e ∩ heavy).card := by
    calc
      _ = ∏ _i ∈ e ∩ heavy, M := Finset.prod_congr rfl (fun _ hi => if_pos (Finset.mem_inter.mp hi).2)
      _ = _ := by simp
  have low : (∏ i ∈ e \ heavy, if i ∈ heavy then M else q) = q^(e \ heavy).card := by
    calc
      _ = ∏ _i ∈ e \ heavy, q := Finset.prod_congr rfl (fun _ hi => if_neg (Finset.mem_sdiff.mp hi).2)
      _ = _ := by simp
  exact split.symm.trans (congrArg₂ (· * ·) high low)

/-- Each selected class contributes its own multiplicity and the scale of its group. -/
theorem weight_eq {V : Type*} [Fintype V] (c : V → I) (b : I → ℕ)
    (heavy e : Finset I) (q M : ℕ) (sizes : ∀ i, Fintype.card (Fiber c i) = classSize b heavy q M i) :
    weight c e = coefficient b e * (M^(e ∩ heavy).card * q^(e \ heavy).card) := by
  calc
    weight c e = ∏ i ∈ e, b i * (if i ∈ heavy then M else q) :=
      Finset.prod_congr rfl (fun i _ => sizes i)
    _ = (∏ i ∈ e, b i) * (∏ i ∈ e, if i ∈ heavy then M else q) := Finset.prod_mul_distrib
    _ = _ := congrArg (fun x => coefficient b e * x) (scale_product heavy e q M)

/-- The cost on any family of triples with exactly two heavy labels factors
as the sum of the fixed coefficients times qM². -/
theorem sum_two_heavy {V : Type*} [Fintype V] (c : V → I) (b : I → ℕ)
    (heavy : Finset I) (F : Finset (Finset I)) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize b heavy q M i)
    (uniform : ∀ e ∈ F, e.card = 3) (two : ∀ e ∈ F, (e ∩ heavy).card = 2) :
    (∑ e ∈ F, weight c e) = (∑ e ∈ F, coefficient b e) * (q*M^2) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have count := Finset.card_inter_add_card_sdiff e heavy
  have card := uniform e he
  have h₂ := two e he
  have one : (e \ heavy).card = 1 := by omega
  rw [weight_eq c b heavy e q M sizes, h₂, one, pow_one, mul_comm (M^2) q]

end W390UnequalWeights
