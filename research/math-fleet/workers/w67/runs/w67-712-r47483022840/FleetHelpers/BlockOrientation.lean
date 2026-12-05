import FleetHelpers.BlockDeficit
import FleetHelpers.TournamentPattern

noncomputable section
namespace FleetHelpers.BlockOrientation
open Finset FleetHelpers.TournamentPattern
variable {I B : Type*} [Fintype I] [Fintype B]

/-- Total mass carried by one class of the partition. -/
def mass (c : I → B) (x : I → ℝ) (b : B) : ℝ :=
  ∑ i, x i * flag (c i = b)

theorem group_sum (c : I → B) (x : I → ℝ) (f : B → ℝ) :
    (∑ i, x i * f (c i)) = ∑ b, mass c x b * f b := by
  classical
  unfold mass
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [flag, mul_ite, ite_mul]

theorem mass_sum (c : I → B) (x : I → ℝ) (hx : ∑ i,x i = 1) : ∑ b,mass c x b = 1 := by
  simpa only [mul_one, hx] using (group_sum c x (fun _ => (1:ℝ))).symm

omit [Fintype B] in
theorem mass_nonneg (c : I → B) (x : I → ℝ) (hx : ∀ i,0 ≤ x i) (b : B) :
    0 ≤ mass c x b := by
  classical
  exact sum_nonneg fun i _ => mul_nonneg (hx i) (by by_cases h : c i=b <;> simp [flag,h])

/-- The maximal tensor on an oriented complete multipartite graph excludes
triples in one part and triples where one of the positions points to both others. -/
def entry (c : I → B) (r : I → I → Prop) (i j k : I) : ℝ :=
  flag (¬(c j=c i ∧ c k=c i) ∧
    ¬(r i j ∧ r i k) ∧ ¬(r j k ∧ r j i) ∧ ¬(r k i ∧ r k j))

omit [Fintype I] [Fintype B] in
theorem entry_eq (c : I → B) (r : I → I → Prop)
    (inside : ∀ {i j},c i=c j → ¬r i j) (i j k : I) :
    entry c r i j k = entries r i j k + flag (i=j ∧ j=k) -
      top (fun a b => c b=c a) i j k := by
  classical
  by_cases h : c j=c i ∧ c k=c i
  · have hij := inside h.1.symm
    have hjk := inside (h.1.trans h.2.symm)
    have hki := inside h.2
    by_cases d : i=j ∧ j=k <;> simp [entry,entries,allowed,flag,top,h,d,hij,hjk,hki]
  · have d : ¬(i=j ∧ j=k) := by
      rintro ⟨rfl,rfl⟩
      exact h ⟨rfl,rfl⟩
    simp only [entry,entries,allowed,top,h,d,not_false_eq_true,true_and]
    simp [flag]

theorem monochromatic_score (c : I → B) (x : I → ℝ) :
    score (top (fun a b => c b=c a)) x = ∑ b,(mass c x b)^3 := by
  rw [score_top]
  change (∑ i,x i*(mass c x (c i))^2) = _
  rw [group_sum c x (fun b => (mass c x b)^2)]
  exact sum_congr rfl fun b _ => by ring

/-- Exact weighted three-draw count; edge directions between two blocks may vary. -/
theorem score_identity (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (x : I → ℝ) (hx : ∑ i,x i=1) :
    score (entry c r) x = 1-(∑ b,(mass c x b)^3)-3*(∑ i,x i*(outMass r x i)^2) := by
  have split : score (entry c r) x = score (entries r) x +
      score (fun i j k => flag (i=j ∧ j=k)) x -
      score (top (fun a b => c b=c a)) x := by
    simp only [score, entry_eq c r inside, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
  rw [TournamentPattern.score_identity r asym x hx, score_mono, monochromatic_score] at split
  linarith only [split]

theorem pair_identity (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (hx : ∑ i,x i=1) :
    2*(∑ i,x i*outMass r x i) = 1-∑ b,(mass c x b)^2 := by
  classical
  have pair (i j : I) : flag (r i j)+flag (r j i)=1-flag (c j=c i) := by
    by_cases h : c j=c i
    · simp [flag,h,inside h,inside h.symm]
    · rcases across (Ne.symm h) with hh | hh <;> simp [flag,h,hh,asym hh]
  have orbit : (∑ i,∑ j,x i*x j*flag (r j i)) = ∑ i,∑ j,x i*x j*flag (r i j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  have diag : (∑ i,∑ j,x i*x j*flag (c j=c i)) = ∑ b,(mass c x b)^2 := by
    calc
      (∑ i,∑ j,x i*x j*flag (c j=c i)) = ∑ i,x i*mass c x (c i) := by
        simp only [mass,mul_sum,mul_assoc]
      _ = _ := by
        rw [group_sum c x (mass c x)]
        simp only [sq]
  have pairs : (∑ i,∑ j,x i*x j) = 1 := by
    simp only [← mul_sum,hx,mul_one]
  have degree : (∑ i,x i*outMass r x i)=∑ i,∑ j,x i*x j*flag (r i j) := by
    simp only [outMass,mul_sum,mul_assoc]
  have split : (∑ i,∑ j,x i*x j*(flag (r i j)+flag (r j i))) =
      ∑ i,∑ j,x i*x j*(1-flag (c j=c i)) := by simp only [pair]
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib] at split
  rw [orbit,diag,pairs,← degree] at split
  linarith only [split]

theorem exact_gap (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (x : I → ℝ) (hx : ∑ i,x i=1) :
    3*(∑ i,x i*(outMass r x i-1/3)^2)+
      (∑ b,mass c x b*(1/3-mass c x b)*(2/3-mass c x b)) = 5/9-score (entry c r) x := by
  rw [score_identity c r asym inside x hx]
  exact BlockDeficit.exact_gap x (outMass r x) (mass c x) hx (mass_sum c x hx)
    (pair_identity c r asym inside across x hx)

theorem cap (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) (small : ∀ b,mass c x b≤1/3) :
    score (entry c r) x ≤ 5/9 :=
  BlockDeficit.cap x (outMass r x) (mass c x) _ xn (mass_nonneg c x xn) hx (mass_sum c x hx)
    small (pair_identity c r asym inside across x hx) (score_identity c r asym inside x hx).le

theorem equality (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) (small : ∀ b,mass c x b≤1/3)
    (exactScore : score (entry c r) x = 5/9) :
    (∀ i,0<x i → outMass r x i=1/3) ∧ (∀ b,0<mass c x b → mass c x b=1/3) :=
  BlockDeficit.equality x (outMass r x) (mass c x) xn (mass_nonneg c x xn) hx (mass_sum c x hx)
    small (pair_identity c r asym inside across x hx)
    (by rw [← exactScore, score_identity c r asym inside x hx])

#print axioms score_identity
#print axioms pair_identity
#print axioms exact_gap
#print axioms cap
#print axioms equality
end FleetHelpers.BlockOrientation
