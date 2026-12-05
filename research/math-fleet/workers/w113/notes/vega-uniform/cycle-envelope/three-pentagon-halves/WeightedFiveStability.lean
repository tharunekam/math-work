import WeightedFiveExact

open scoped BigOperators
namespace VegaWeightedFive
noncomputable section

def pairMass (a : Point) (i : Fin 5) : ℝ := a i + a (hop i 2)
def variance (a : Point) : ℝ := total (fun i => (pairMass a i - 2/5)^2)
def imbalance (a : Point) : ℝ := total (fun i => deficit a i * |a i - a (hop i 2)|)

private theorem twice_minimum (x y : ℝ) : 2 * min x y = x+y-|x-y| := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem sum_five (x : Point) : (∑ i,x i) = total x := by
  unfold total
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

/-- The cheaper of the two feasible halves per independent pair gives a
variance term and an absolute-difference term in the light chamber. -/
theorem quantitative_bound (a : Point) (mass : (∑ i,a i)=1) (light : ∀ i,0<deficit a i) :
    optimum a ≤ 1/50 - variance a/10 - imbalance a/10 := by
  have row (i : Fin 5) : 2*optimum a ≤ deficit a i * pairMass a i -
      deficit a i * |a i-a (hop i 2)| := by
    have upper := optimum_le a i
    rw [pairCost, max_eq_right (light i).le] at upper
    have value : 2*(deficit a i*min (a i) (a (hop i 2))) =
        deficit a i*pairMass a i-deficit a i*|a i-a (hop i 2)| := by
      calc
        _ = deficit a i*(2*min (a i) (a (hop i 2))) := by ring
        _ = _ := by rw [twice_minimum]; unfold pairMass; ring
    linarith only [upper,value]
  have sumrow : 10*optimum a ≤ total (fun i => deficit a i*pairMass a i) - imbalance a := by
    unfold total imbalance
    dsimp only
    linarith only [row 0,row 1,row 2,row 3,row 4]
  have identity : total (fun i => deficit a i * pairMass a i) = 1/5 - variance a := by
    rw [sum_five] at mass
    unfold total at mass
    norm_num [total,deficit,pairMass,variance,hop] <;> nlinarith only [mass]
  rw [identity] at sumrow
  linarith only [sumrow]

private theorem balanced_at (a : Point) (mass : (∑ i,a i)=1)
    (hp : ∀ i, pairMass a i=2/5) : ∀ i, a i=1/5 := by
  rw [sum_five] at mass
  unfold total at mass
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  norm_num [pairMass,hop] at h0 h1 h2 h3 h4
  intro i
  fin_cases i <;> linarith only [mass,h0,h1,h2,h3,h4]

/-- A normalized capacity distribution attains the sharp constant precisely
when each of its five class masses is one fifth. -/
theorem optimum_eq_iff (a : Point) (mass : (∑ i,a i)=1) :
    optimum a=1/50 ↔ ∀ i, a i=1/5 := by
  constructor
  · intro eq
    have light (i : Fin 5) : 0<deficit a i := by
      by_contra h
      have bound := optimum_le a i
      rw [pairCost,max_eq_left (le_of_not_gt h),zero_mul] at bound
      linarith only [eq,bound]
    have imb : 0 ≤ imbalance a := by
      have h0 := light 0
      have h1 := light 1
      have h2 := light 2
      have h3 := light 3
      have h4 := light 4
      unfold imbalance total
      positivity
    have allsmall : variance a ≤ 0 := by
      linarith only [quantitative_bound a mass light,eq,imb]
    unfold variance total at allsmall
    have sqs (i : Fin 5) := sq_nonneg (pairMass a i-2/5)
    apply balanced_at a mass
    intro i
    have sqz : (pairMass a i-2/5)^2=0 := by
      fin_cases i <;> linarith only [allsmall,sqs 0,sqs 1,sqs 2,sqs 3,sqs 4]
    have prod : (pairMass a i-2/5)*(pairMass a i-2/5)=0 := by
      simpa only [pow_two] using sqz
    rcases mul_eq_zero.mp prod with h | h <;> linarith only [h]
  · intro bal
    norm_num [optimum,pairCost,deficit,bal]

end
end VegaWeightedFive
#print axioms VegaWeightedFive.quantitative_bound
#print axioms VegaWeightedFive.optimum_eq_iff
