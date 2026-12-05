import FleetHelpers.MultipartiteOrder
import FleetHelpers.MultipartiteDeficit

noncomputable section
namespace FleetHelpers.MultipartiteOrientation
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

omit [DecidableEq I] [Fintype B] in
theorem union_mass (c : I → B) (x : I → ℝ) {p q : B} (dif : q≠p) :
    SinkOrder.weight x (univ.filter (fun i=>c i=p ∨ c i=q)) =
      mass c x p+mass c x q := by
  classical
  have pair (i : I) : flag (c i=p ∨ c i=q)=flag (c i=p)+flag (c i=q) := by
    by_cases hp : c i=p
    · simp [flag,hp,Ne.symm dif]
    · by_cases hq : c i=q
      · simp [flag,hq,dif]
      · simp [flag,hp,hq]
  have w : SinkOrder.weight x (univ.filter (fun i=>c i=p ∨ c i=q)) =
      ∑ i,x i*flag (c i=p ∨ c i=q) := by
    simp [SinkOrder.weight,sum_filter,flag,mul_ite]
  rw [w]
  simp only [pair,mul_add,sum_add_distrib,BlockOrientation.mass]

omit [Fintype B] in
theorem two_heavy (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1)
    (p q : B) (dif : q≠p) (hp : 1/3<mass c x p) (hq : 1/3<mass c x q) :
    (1/3-(1-mass c x p-mass c x q))^3 ≤
      3*∑ i,x i*(outMass r x i-1/3)^2 := by
  classical
  let S : Finset I := univ.filter (fun i=>c i=p ∨ c i=q)
  have two := MultipartiteOrder.two_parts c p q S (fun _ h=>(mem_filter.mp h).2)
  obtain ⟨l,uniq,order,mem⟩ := MultipartiteOrder.order_on c r asym inside across free S two
  have eq : l.toFinset=S := by ext i; simpa using mem i
  have weight : SinkOrder.weight x l.toFinset=mass c x p+mass c x q := by
    rw [eq]
    exact union_mass c x dif
  apply SinkOrder.variance r x xn hx (fun _ h=>asym h h) l uniq order
  · linarith only [hp,hq]
  · rw [weight]
    ring

/-- The complete multipartite Fon-der-Flaass tensor has weighted density
at most five ninths on every finite probability distribution, when its
induced two-part orientations contain no directed square. -/
theorem upper (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) : score (entry c r) x≤5/9 := by
  have gap := (BlockOrientation.exact_gap c r asym inside across x hx).symm
  have vn := sum_nonneg (s:=(univ : Finset I))
    (fun i _=>mul_nonneg (xn i) (sq_nonneg (outMass r x i-1/3)))
  exact MultipartiteDeficit.weighted_upper (mass c x) (BlockOrientation.mass_nonneg c x xn)
    (BlockOrientation.mass_sum c x hx) _ _ vn gap (two_heavy c r asym inside across free x xn hx)

#print axioms two_heavy
#print axioms upper
end FleetHelpers.MultipartiteOrientation
