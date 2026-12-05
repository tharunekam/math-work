import FleetHelpers.BlankGraphRigidity
import FleetHelpers.IncompleteAveraging

namespace FleetHelpers.IncompleteEquality

open Finset FleetHelpers.BlankGraphRigidity

variable {I : Type*} [Fintype I]

/-- Equality for the small-atom branch of the local missing-mass bound
forces six equally weighted positive colors. The index type is taken
to be the positive support. -/
theorem six_uniform (b : I → I → Bool) (bs : ∀ i j, b i j = b j i)
    (x o : I → ℝ) (pos : ∀ i, 0<x i) (mass : ∑ i, x i = 1)
    (small : ∀ i, x i<1/3) (cover : ∀ i, x i+3*neighbours b x i ≤ 2/3)
    (balance : 2*(∑ i, x i*o i) = 1-(∑ i,x i^2)-(∑ i,x i*neighbours b x i))
    (score : (5/9:ℝ) ≤ 1-(∑ i,x i^3)-3*(∑ i,x i*o i^2)-3*(∑ i,x i^2*neighbours b x i)) :
    Fintype.card I = 6 ∧ (∀ i, x i=1/6) ∧ (∀ i, o i=1/3 ∧ neighbours b x i=1/6) := by
  let u := neighbours b x
  let f (i : I) := x i*(3*(o i-1/3)^2+(1/3-x i)*(2/3-x i-3*u i))
  have upper := IncompleteTournament.gap x o u (5/9) mass balance score
  change (∑ i,f i) ≤ 5/9-5/9 at upper
  have two (i : I) : 0 ≤ 2/3-x i-3*u i := by
    change 0 ≤ 2/3-x i-3*neighbours b x i
    linarith only [cover i]
  have one (i : I) : 0 ≤ (1/3-x i)*(2/3-x i-3*u i) :=
    mul_nonneg (sub_nonneg.mpr (small i).le) (two i)
  have nonneg (i : I) : 0 ≤ f i :=
    mul_nonneg (pos i).le (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (one i))
  have eqs (i : I) : o i=1/3 ∧ 3*u i=2/3-x i := by
    have single := single_le_sum (f := f) (fun j _ => nonneg j) (mem_univ i)
    have fi : f i=0 := le_antisymm (by linarith only [upper,single]) (nonneg i)
    have prod := (mul_eq_zero.mp fi).resolve_left (pos i).ne'
    have sq : (o i-1/3)^2=0 := by linarith only [prod,one i,sq_nonneg (o i-1/3)]
    have ot := sub_eq_zero.mp (sq_eq_zero_iff.mp sq)
    have factor : (1/3-x i)*(2/3-x i-3*u i)=0 := by linarith only [prod,sq]
    have zero := (mul_eq_zero.mp factor).resolve_left (sub_pos.mpr (small i)).ne'
    exact ⟨ot,by linarith only [zero]⟩
  have outmass : (∑ i,x i*o i)=1/3 := calc
    _ = (∑ i,x i)*(1/3) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [(eqs i).1]
    _ = _ := by rw [mass,one_mul]
  have holemass : 3*(∑ i,x i*u i) = (2/3)*(∑ i,x i)-(∑ i,x i^2) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    calc
      _ = x i*(3*u i) := by ring
      _ = _ := by rw [(eqs i).2]; ring
  rw [mass,mul_one] at holemass
  change 2*(∑ i,x i*o i) = 1-(∑ i,x i^2)-(∑ i,x i*u i) at balance
  have sqmass : (∑ i,x i^2)=1/6 := by linarith only [outmass,holemass,balance]
  let z (i : I) := 6*x i
  have nm (i : I) : neighbours b z i = 6*u i := by
    unfold neighbours
    change (∑ j,if b i j then z j else 0) = 6*(∑ j,if b i j then x j else 0)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    cases q : b i j <;> simp [z]
  have mom : (∑ i,z i^2) = ∑ i,z i := calc
    _ = 36*(∑ i,x i^2) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by dsimp only [z]; ring
    _ = 6*(∑ i,x i) := by rw [mass,sqmass]; norm_num
    _ = _ := by rw [mul_sum]
  have zz := all_one b bs z (fun i => mul_pos (by norm_num) (pos i))
    (fun i => by dsimp only [z]; linarith only [small i]) (fun i => by
      rw [nm]; dsimp only [z]; linarith only [(eqs i).2]) mom
  have total : (∑ i,z i)=6 := by
    change (∑ i,6*x i)=6
    rw [← mul_sum,mass,mul_one]
  have card : (Fintype.card I : ℝ)=6 := by simpa only [zz,sum_const,card_univ,nsmul_eq_mul,mul_one] using total
  have uniform (i : I) : x i=1/6 := by
    have hi := zz i
    dsimp only [z] at hi
    linarith only [hi]
  refine ⟨by exact_mod_cast card,uniform,fun i => ⟨(eqs i).1,?_⟩⟩
  change u i=1/6
  linarith only [(eqs i).2,uniform i]


/-- Apply the rigidity result directly to the Boolean tensor. At equality
the missing-pair graph has one partner per color and the remaining
orientation has outdegree two. -/
theorem actual [DecidableEq I] {p : I → I → I → Bool} (h : IncompletePattern.FourFree p)
    (s12 : ∀ i j k,p i j k = p j i k) (s23 : ∀ i j k,p i j k = p i k j)
    (x : I → ℝ) (pos : ∀ i,0 < x i) (mass : ∑ i,x i=1)
    (small : ∀ i,x i<1/3)
    (cover : ∀ i,x i+3*IncompleteAveraging.missing p x i≤2/3)
    (attains : IncompleteAveraging.score p x=5/9) :
    Fintype.card I=6 ∧ (∀ i,x i=1/6) ∧
      (∀ i, IncompleteAveraging.out p x i=1/3 ∧ IncompleteAveraging.missing p x i=1/6) := by
  let b (i j : I) := decide (IncompletePattern.hole p i j=1)
  have bs (i j : I) : b i j=b j i := by
    dsimp only [b]
    by_cases eq : i=j
    · subst j
      rfl
    · simp [IncompletePattern.hole,eq,Ne.symm eq,Bool.or_comm]
  have nm (i : I) : neighbours b x i = IncompleteAveraging.missing p x i := by
    unfold neighbours IncompleteAveraging.missing
    apply sum_congr rfl
    intro j _
    by_cases eq : i=j
    · subst j
      simp [b,IncompletePattern.hole]
    · cases a : p i i j <;> cases c : p j j i <;>
        simp [b,IncompletePattern.hole,IncompletePattern.bit,eq,a,c]
  have pair := IncompleteAveraging.balance h s12 s23 x mass
  have sc := IncompleteAveraging.score_bound h s12 s23 x (fun i => (pos i).le) mass
  rw [attains] at sc
  have result := six_uniform b bs x (IncompleteAveraging.out p x) pos mass small
    (fun i => by simpa only [nm] using cover i) (by simpa only [nm] using pair)
    (by simpa only [nm] using sc)
  simpa only [nm] using result

#print axioms actual
#print axioms six_uniform
end FleetHelpers.IncompleteEquality
