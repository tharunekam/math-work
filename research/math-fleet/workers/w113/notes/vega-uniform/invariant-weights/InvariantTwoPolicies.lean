import H1Bridge
import Transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace VegaInvariantPolicies
open W113Vega13
open W113Vega13.AffineSelectors (energy)
open W113Vega13.FlatVega (graph)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 0

abbrev V := Fin 13

/-- Per-vertex capacity on the four original automorphism orbits A,B,C,D. -/
def capacity (a b c d : ℝ) (i : V) : ℝ :=
  match i.val with
  | 0 | 3 | 11 | 12 => a
  | 1 | 2 | 7 | 10 => b
  | 4 => c
  | _ => d

def onOriginal (x : V → ℝ) (v : Vertex) := x (FlatVega.flatten v)

private theorem sum13 {T : Type*} [AddCommMonoid T] (f : V → T) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc] <;> rfl

theorem original_capacity (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (total : 4*a+4*b+c+4*d=1) :
    (∀ v, 0≤onOriginal (capacity a b c d) v) ∧
      (∑ v, onOriginal (capacity a b c d) v)=1 := by
  have positive (i : V) : 0≤capacity a b c d i := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  refine ⟨fun v => positive (FlatVega.flatten v),?_⟩
  calc
    (∑ v,onOriginal (capacity a b c d) v) = ∑ i,capacity a b c d i :=
      FlatVega.flatten.sum_comp (capacity a b c d)
    _ = 4*a+4*b+c+4*d := by
      rw [sum13]
      change a+b+b+a+c+d+d+b+d+d+b+a+a=_
      ring
    _ = 1 := total

def Feasible (w s : Vertex → ℝ) : Prop :=
  (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧ (∑ v, s v) = 1/2

def residualP (c d : ℝ) := 1/2-c-3*d
def residualQ (a b d : ℝ) := 1/2-a-2*b-2*d
def costP (c d : ℝ) := d*(1/2-c-2*d)
def costQ (a b d : ℝ) := d*(1/2-a-b-2*d)

def flag (mask : Nat) (i : V) : Nat := if mask.testBit i.val then 1 else 0
def part (mask : Nat) (z : ℝ) (i : V) : ℝ := z * (flag mask i : ℝ)
private def card (mask : Nat) : Nat := ∑ i : V, flag mask i
private def links (m n : Nat) : Nat :=
  ∑ i : V, ∑ j : V, if graph i j then flag m i * flag n j else 0

/-- Take the full original mask 368={4,5,6,8}, with residual at vertex 9. -/
def first (c d : ℝ) : V → ℝ := part 16 c + part 352 d + part 512 (residualP c d)

/-- Take the full original mask 428={2,3,5,7,8}, with residual at vertex 10. -/
def second (a b d : ℝ) : V → ℝ :=
  part 8 a + part 132 b + part 288 d + part 1024 (residualQ a b d)

private theorem part_mass (m : Nat) (z : ℝ) : (∑ i, part m z i) = z*(card m : ℝ) := by
  simp only [part,card,Nat.cast_sum,Finset.mul_sum]

private theorem add_left (x y z : V → ℝ) :
    VegaTransport.form graph (x+y) z = VegaTransport.form graph x z + VegaTransport.form graph y z := by
  unfold VegaTransport.form
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases g : graph i j <;> simp [g,Pi.add_apply,add_mul]

private theorem add_right (x y z : V → ℝ) :
    VegaTransport.form graph x (y+z) = VegaTransport.form graph x y + VegaTransport.form graph x z := by
  unfold VegaTransport.form
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases g : graph i j <;> simp [g,Pi.add_apply,mul_add]

private theorem part_form (m n : Nat) (x y : ℝ) :
    VegaTransport.form graph (part m x) (part n y) = (x*y)*(links m n : ℝ) := by
  unfold VegaTransport.form links
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases g : graph i j <;> simp [g,part,Nat.cast_mul] <;> ring

private theorem first_counts :
    card 16=1 ∧ card 352=3 ∧ card 512=1 ∧
    links 16 16=0 ∧ links 16 352=0 ∧ links 16 512=0 ∧
    links 352 16=0 ∧ links 352 352=2 ∧ links 352 512=1 ∧
    links 512 16=0 ∧ links 512 352=1 ∧ links 512 512=0 := by decide +kernel

private theorem second_counts :
    card 8=1 ∧ card 132=2 ∧ card 288=2 ∧ card 1024=1 ∧
    links 8 8=0 ∧ links 8 132=0 ∧ links 8 288=0 ∧ links 8 1024=0 ∧
    links 132 8=0 ∧ links 132 132=0 ∧ links 132 288=1 ∧ links 132 1024=0 ∧
    links 288 8=0 ∧ links 288 132=1 ∧ links 288 288=0 ∧ links 288 1024=1 ∧
    links 1024 8=0 ∧ links 1024 132=0 ∧ links 1024 288=1 ∧ links 1024 1024=0 := by decide +kernel

private theorem flat_first (c d : ℝ) :
    (∑ i, first c d i)=1/2 ∧ energy graph (first c d)/2=costP c d := by
  obtain ⟨s0,s1,s2,e00,e01,e02,e10,e11,e12,e20,e21,e22⟩ := first_counts
  constructor
  · simp only [first,Pi.add_apply,Finset.sum_add_distrib,part_mass,s0,s1,s2,residualP]
    <;> norm_num <;> ring
  · change VegaTransport.form graph (first c d) (first c d)/2=costP c d
    simp only [first,add_left,add_right,part_form,e00,e01,e02,e10,e11,e12,e20,e21,e22,costP,residualP]
    <;> norm_num <;> ring

private theorem flat_second (a b d : ℝ) :
    (∑ i, second a b d i)=1/2 ∧ energy graph (second a b d)/2=costQ a b d := by
  obtain ⟨s0,s1,s2,s3,e00,e01,e02,e03,e10,e11,e12,e13,e20,e21,e22,e23,e30,e31,e32,e33⟩ :=
    second_counts
  constructor
  · simp only [second,Pi.add_apply,Finset.sum_add_distrib,part_mass,s0,s1,s2,s3,residualQ]
    <;> norm_num <;> ring
  · change VegaTransport.form graph (second a b d) (second a b d)/2=costQ a b d
    simp only [second,add_left,add_right,part_form,e00,e01,e02,e03,e10,e11,e12,e13,
      e20,e21,e22,e23,e30,e31,e32,e33,costQ,residualQ]
    <;> norm_num <;> ring

private theorem lift_pair (w x : V → ℝ) (E : ℝ) (fit : ∀ i, 0 ≤ x i ∧ x i ≤ w i)
    (mass : (∑ i,x i)=1/2) (value : energy graph x/2=E) :
    Feasible (onOriginal w) (onOriginal x) ∧ energy Adj (onOriginal x)/2=E := by
  refine ⟨⟨fun v => fit (FlatVega.flatten v),(FlatVega.flatten.sum_comp x).trans mass⟩,?_⟩
  unfold onOriginal
  rw [FlatTransport.energy_transport FlatVega.flatten Adj graph FlatVega.graph_agrees x]
  exact value

private theorem flag16_value : ∀ i : V, flag 16 i = (match i.val with
    | 4 => 1
    | _ => 0) := by decide +kernel

private theorem flag352_value : ∀ i : V, flag 352 i = (match i.val with
    | 5 | 6 | 8 => 1
    | _ => 0) := by decide +kernel

private theorem flag512_value : ∀ i : V, flag 512 i = (match i.val with
    | 9 => 1
    | _ => 0) := by decide +kernel

private theorem flag8_value : ∀ i : V, flag 8 i = (match i.val with
    | 3 => 1
    | _ => 0) := by decide +kernel

private theorem flag132_value : ∀ i : V, flag 132 i = (match i.val with
    | 2 | 7 => 1
    | _ => 0) := by decide +kernel

private theorem flag288_value : ∀ i : V, flag 288 i = (match i.val with
    | 5 | 8 => 1
    | _ => 0) := by decide +kernel

private theorem flag1024_value : ∀ i : V, flag 1024 i = (match i.val with
    | 10 => 1
    | _ => 0) := by decide +kernel

theorem two_original_policies (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hp : 0≤residualP c d ∧ residualP c d≤d)
    (hq : 0≤residualQ a b d ∧ residualQ a b d≤b) :
    (Feasible (onOriginal (capacity a b c d)) (onOriginal (first c d)) ∧
      energy Adj (onOriginal (first c d))/2=costP c d) ∧
    (Feasible (onOriginal (capacity a b c d)) (onOriginal (second a b d)) ∧
      energy Adj (onOriginal (second a b d))/2=costQ a b d) := by
  obtain ⟨hm,hE⟩ := flat_first c d
  obtain ⟨kn,kE⟩ := flat_second a b d
  constructor
  · refine lift_pair _ _ _ ?_ hm hE
    intro i
    fin_cases i <;> constructor <;> norm_num [first,part,flag16_value,flag352_value,flag512_value,capacity,Pi.add_apply] <;>
      linarith only [ha,hb,hc,hd,hp.1,hp.2]
  · refine lift_pair _ _ _ ?_ kn kE
    intro i
    fin_cases i <;> constructor <;> norm_num [second,part,flag8_value,flag132_value,flag288_value,flag1024_value,capacity,Pi.add_apply] <;>
      linarith only [ha,hb,hc,hd,hq.1,hq.2]

theorem weighted_average (a b c d : ℝ) (total : 4*a+4*b+c+4*d=1) :
    (costP c d+4*costQ a b d)/5 = 3/160-(6/5)*(d-1/8)^2 := by
  have substitute : c=1-4*a-4*b-4*d := by linarith
  rw [substitute]
  unfold costP costQ
  ring

theorem minimum_polynomial_upper (a b c d : ℝ) (total : 4*a+4*b+c+4*d=1) :
    min (costP c d) (costQ a b d) ≤ 3/160-(6/5)*(d-1/8)^2 := by
  have av := weighted_average a b c d total
  rcases le_total (costP c d) (costQ a b d) with h|h
  · rw [min_eq_left h]
    linarith only [h,av]
  · rw [min_eq_right h]
    linarith only [h,av]

/-- On the joint feasibility region at least one explicit original selector has
unordered cost at most the completed-square bound. Equality of the minimum
with 3/160 forces the three orbit-weight equations. -/
theorem original_upper_and_equality (a b c d : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (total : 4*a+4*b+c+4*d=1)
    (hp : 0≤residualP c d ∧ residualP c d≤d)
    (hq : 0≤residualQ a b d ∧ residualQ a b d≤b) :
    (∃ s : Vertex → ℝ, Feasible (onOriginal (capacity a b c d)) s ∧
      energy Adj s/2 ≤ 3/160-(6/5)*(d-1/8)^2) ∧
    ((∀ s : Vertex → ℝ, Feasible (onOriginal (capacity a b c d)) s → 3/160 ≤ energy Adj s/2) →
      d=1/8 ∧ c=1/10 ∧ a+b=1/10) := by
  obtain ⟨⟨fp,ep⟩,⟨fq,eq⟩⟩ := two_original_policies a b c d ha hb hc hd hp hq
  have av := weighted_average a b c d total
  constructor
  · rcases le_total (costP c d) (costQ a b d) with h|h
    · refine ⟨onOriginal (first c d),fp,?_⟩
      rw [ep]
      linarith only [av,h]
    · refine ⟨onOriginal (second a b d),fq,?_⟩
      rw [eq]
      linarith only [av,h]
  · intro minimum
    have pl := minimum _ fp
    have ql := minimum _ fq
    rw [ep] at pl
    rw [eq] at ql
    have zero : (d-1/8)*(d-1/8)=0 := by
      nlinarith only [av,pl,ql,sq_nonneg (d-(1/8:ℝ))]
    have fixed : d=1/8 := by
      rcases mul_eq_zero.mp zero with h|h <;> linarith
    refine ⟨fixed,?_,?_⟩
    all_goals
      rw [fixed] at total pl ql
      unfold costP at pl
      unfold costQ at ql
      linarith only [total,pl,ql]

def lineCapacity (t : ℝ) : Vertex → ℝ :=
  onOriginal (capacity (t/10) ((1-t)/10) (1/10) (1/8))

/-- Both original witnesses are feasible and have the same exact cost along this
interval. The separate finite lower certificate decides where this is minimal. -/
theorem equality_line_witnesses (t : ℝ) (ht : 0≤t) (ht' : t≤1/4) :
    (Feasible (lineCapacity t) (onOriginal (first (1/10) (1/8))) ∧
      energy Adj (onOriginal (first (1/10) (1/8)))/2=3/160) ∧
    (Feasible (lineCapacity t) (onOriginal (second (t/10) ((1-t)/10) (1/8))) ∧
      energy Adj (onOriginal (second (t/10) ((1-t)/10) (1/8)))/2=3/160) := by
  have hp : 0≤residualP (1/10) (1/8) ∧ residualP (1/10) (1/8)≤1/8 := by norm_num [residualP]
  have hq : 0≤residualQ (t/10) ((1-t)/10) (1/8) ∧ residualQ (t/10) ((1-t)/10) (1/8)≤(1-t)/10 := by
    unfold residualQ
    constructor <;> linarith
  obtain ⟨⟨fp,ep⟩,⟨fq,eq⟩⟩ := two_original_policies (t/10) ((1-t)/10) (1/10) (1/8)
    (by linarith) (by linarith) (by norm_num) (by norm_num) hp hq
  exact ⟨⟨fp,ep.trans (by norm_num [costP])⟩,
    ⟨fq,eq.trans (by unfold costQ; ring)⟩⟩

end
end VegaInvariantPolicies
#print axioms VegaInvariantPolicies.original_capacity
#print axioms VegaInvariantPolicies.two_original_policies
#print axioms VegaInvariantPolicies.minimum_polynomial_upper
#print axioms VegaInvariantPolicies.weighted_average
#print axioms VegaInvariantPolicies.original_upper_and_equality
#print axioms VegaInvariantPolicies.equality_line_witnesses
