import FleetHelpers.FiniteMultipartite
import FleetHelpers.MultipartiteStability
import FleetHelpers.RepeatedWords

noncomputable section
namespace FleetHelpers.FiniteMultipartiteError
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry)
open FleetHelpers.FiniteMultipartite (Face)
variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

omit [DecidableEq V] in
theorem variance (w z : V → ℝ) (wn : ∀ i,0≤w i) (wt : ∑ i,w i=1) (t : ℝ) :
    ((∑ i,w i*z i)-t)^2 ≤ ∑ i,w i*(z i-t)^2 := by
  let m := ∑ i,w i*z i
  have nonneg := sum_nonneg (s:=(univ:Finset V)) (fun i _=>mul_nonneg (wn i) (sq_nonneg (z i-m)))
  have eq (i : V) : w i*(z i-m)^2 = w i*(z i-t)^2 + (2*(t-m))*(w i*z i) +
      (m^2-t^2)*w i := by ring
  simp only [eq,sum_add_distrib,← mul_sum,wt,mul_one] at nonneg
  change 0≤(∑ i,w i*(z i-t)^2)+2*(t-m)*m+(m^2-t^2) at nonneg
  change (m-t)^2≤_
  linarith only [nonneg]

theorem complete_square (n e D M V : ℝ) (hn : 0≤n)
    (vr : (M-1/3)^2≤V) (gap : (3/4)*V≤5/9-D)
    (count : 6*e+3*n^2*M ≤ n^3*D) :
    6*e≤(5/9)*n^3-n^2+3*n := by
  have t := mul_nonneg hn (sq_nonneg (n*(M-1/3)+2))
  have g := mul_le_mul_of_nonneg_left gap (pow_nonneg hn 3)
  have v := mul_le_mul_of_nonneg_left vr (pow_nonneg hn 3)
  linarith only [t,g,v,count]

omit [DecidableEq V] in
theorem pair_count (R : V→V→Prop)
    [DecidablePred (fun t : V×V=>R t.1 t.2)] (n : 0<Fintype.card V) :
    (Fintype.card V:ℝ)^2 * (∑ i,((1:ℝ)/Fintype.card V)*
       outMass R (fun _=>(1:ℝ)/Fintype.card V) i) =
      ((univ.filter (fun t : V×V=>R t.1 t.2)).card:ℝ) := by
  classical
  have count : (∑ t : V×V,flag (R t.1 t.2)) =
      ((univ.filter (fun t : V×V=>R t.1 t.2)).card:ℝ) := by
    calc
      _ = ∑ t ∈ univ.filter (fun t : V×V=>R t.1 t.2),(1:ℝ)  := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases h : R p.1 p.2 <;> simp [flag,h]
      _ = _ := by simp
  simp only [Fintype.sum_prod_type] at count
  rw [← count]
  simp only [outMass,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have nz : (Fintype.card V:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt n
  field_simp

/-- Ordinary finite families represented by a complete multipartite
Fon-der-Flaass orientation satisfy a second-order upper bound. -/
theorem second_order (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (f : V → I) (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r (f i) (f j) (f k)) :
    54*H.card+9*(Fintype.card V)^2 ≤ 5*(Fintype.card V)^3+27*Fintype.card V := by
  classical
  by_cases n : 0<Fintype.card V
  · let w := fun _ : V=>(1:ℝ)/Fintype.card V
    let R := fun i j : V=>r (f i) (f j)
    let C := fun i : V=>c (f i)
    let P := Face C R
    let A := univ.filter (fun t : V×V=>R t.1 t.2)
    have pos : 0<(Fintype.card V:ℝ) := by exact_mod_cast n
    have unit : ∑ i,w i=1 := by simp [w,div_eq_mul_inv,pos.ne']
    have wn (i : V) : 0≤w i := div_nonneg zero_le_one pos.le
    have loops (p : V×V) (hp : p∈A) : p.1≠p.2 := by
      have h := (mem_filter.mp hp).2
      intro eq
      exact inside (congrArg C eq) h
    have reps (p : V×V) (hp : p∈A) : P p.1 p.1 p.2 ∧ P p.1 p.2 p.1 ∧ P p.2 p.1 p.1 := by
      have h : R p.1 p.2 := (mem_filter.mp hp).2
      have rev : ¬R p.2 p.1 := asym h
      have cneq : C p.1≠C p.2 := fun same=>inside same h
      have norefl : ¬R p.1 p.1 := inside rfl
      simp [P,Face,cneq,Ne.symm cneq,rev,norefl]
    have count := RepeatedWords.augmented H hu P sub A loops reps
    have countR : (6:ℝ)*H.card+3*(A.card:ℝ)≤
        ((univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card:ℝ) := by exact_mod_cast count
    have pairs := pair_count R n
    have words := FiniteMultipartite.uniform_count P n
    change (Fintype.card V:ℝ)^2*(∑ i,w i*outMass R w i)=(A.card:ℝ) at pairs
    change (Fintype.card V:ℝ)^3*score (entry C R) w=_ at words
    rw [← pairs,← words] at countR
    have scaled : (6:ℝ)*H.card+3*(Fintype.card V:ℝ)^2*(∑ i,w i*outMass R w i)≤
        (Fintype.card V:ℝ)^3*score (entry C R) w := by linarith only [countR]
    have gap := MultipartiteStability.variance_gap C R (fun h=>asym h) (fun h=>inside h)
      (fun h=>across h) (fun i j k l=>free (f i) (f j) (f k) (f l)) w wn unit
    have raw := complete_square _ _ _ _ _ pos.le (variance w (outMass R w) wn unit (1/3)) gap scaled
    have integral : (54:ℝ)*H.card+9*(Fintype.card V:ℝ)^2≤
        5*(Fintype.card V:ℝ)^3+27*(Fintype.card V:ℝ) := by linarith only [raw]
    exact_mod_cast integral
  · have z : Fintype.card V=0 := Nat.eq_zero_of_not_pos n
    have h := FiniteMultipartite.edge_bound H hu f c r asym inside across free sub
    simpa [z] using h

#print axioms complete_square
#print axioms second_order
end FleetHelpers.FiniteMultipartiteError
