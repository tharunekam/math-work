import Mathlib.Tactic

noncomputable section

namespace Erdos132.PositiveSiteBudget

/-- Retain only sites that have positive cost over the earlier ones. -/
inductive Tower : ℕ → ℕ → ℕ → ℕ → Prop
  | anchors : Tower 2 0 0 1
  | two {j d b D D' : ℕ} (previous : Tower j d b D)
      (fresh : D+j ≤ D') : Tower (j+1) (d+2) b D'
  | one {j d b D D' : ℕ} (previous : Tower j d b D)
      (fresh : D+j ≤ D'+1) : Tower (j+1) (d+1) (b+1) D'

theorem Tower.counts {j d b D : ℕ} (h : Tower j d b D) :
    2*j=d+b+4 ∧ j*j ≤ 2*(D+b)+j := by
  induction h with
  | anchors => decide
  | two previous fresh ih =>
    obtain ⟨sites,pairs⟩ := ih
    constructor
    · omega
    · nlinarith
  | one previous fresh ih =>
    obtain ⟨sites,pairs⟩ := ih
    constructor
    · omega
    · nlinarith

theorem palette {a b D : ℕ} (tower : Tower (a+b+2) (2*a+b) b D) :
    (a+b+2)*(a+b+1) ≤ 2*(D+b) := by
  have bound := tower.counts.2
  nlinarith

theorem even_minimum {a b r D : ℕ} (rank : 2*a+b=2*r)
    (rich : (a+b+2)*(a+b+1) ≤ 2*(D+b)) :
    (r+1)*(r+2) ≤ 2*D := by
  obtain ⟨u,ub,ur⟩ : ∃ u : ℕ, b=2*u ∧ r=a+u := ⟨r-a,by omega,by omega⟩
  subst b
  subst r
  cases u with
  | zero => nlinarith
  | succ u => nlinarith [Nat.zero_le (a*u),Nat.zero_le (u*u)]

theorem odd_minimum {a b r D : ℕ} (rank : 2*a+b=2*r+1)
    (rich : (a+b+2)*(a+b+1) ≤ 2*(D+b)) :
    (r+2)*(r+3) ≤ 2*(D+1) := by
  obtain ⟨u,ub,ur⟩ : ∃ u : ℕ, b=2*u+1 ∧ r=a+u := ⟨r-a,by omega,by omega⟩
  subst b
  subst r
  nlinarith [Nat.zero_le (a*u),Nat.zero_le (u*u)]

/-- Algebraic bookkeeping for the rank-defect squared bound. The hypothesis
is the doubled finite spectrum estimate with all subtractions removed. -/
theorem rank_defect_square {b z gap : ℕ}
    (budget : 2*gap+z ≤ b^2+10*b*z+5*z^2+b) :
    gap≤(b+2*z)^2 := by
  have hint : 2*(gap:ℤ)+z ≤ (b:ℤ)^2+10*b*z+5*(z:ℤ)^2+b := by exact_mod_cast budget
  have integer_gap : (0:ℤ)≤((b:ℤ)-z)*((b:ℤ)-z-1) := by
    by_cases h : (b:ℤ)≤z
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have out : (gap:ℤ)≤((b:ℤ)+2*z)^2 := by nlinarith [sq_nonneg (z:ℤ)]
  exact_mod_cast out

/-- The one extra transcendence parameter in a positive-rank observer saves
one intersection in each rank-one versus zero-site row comparison. -/
theorem rank_defect_refined {b z gap : ℕ}
    (budget : 2*gap+z ≤ b^2+8*b*z+5*z^2+b) :
    56*gap≤44*(b+2*z)^2+4*(b+2*z)+9 := by
  have hint : 2*(gap:ℤ)+z ≤ (b:ℤ)^2+8*b*z+5*(z:ℤ)^2+b := by exact_mod_cast budget
  have out : 56*(gap:ℤ)≤44*((b:ℤ)+2*z)^2+4*((b:ℤ)+2*z)+9 := by
    nlinarith [sq_nonneg (4*((b:ℤ)+2*z)-14*z-3)]
  exact_mod_cast out

abbrev Point := ℝ × ℝ
def sq (u v : Point) : ℝ := (u.1-v.1)^2+(u.2-v.2)^2
def mid (u v : Point) : Point := ((u.1+v.1)/2,(u.2+v.2)/2)
def front (u v : Point) : Point := ((u.1+v.1)/2-(v.2-u.2),(u.2+v.2)/2+(v.1-u.1))
def bisector (u v : Point) : Set Point := {x | sq x u = sq x v}

theorem bisector_probes {u v : Point} (different : u≠v) :
    mid u v∈bisector u v ∧ front u v∈bisector u v ∧ mid u v≠front u v := by
  refine ⟨?_,?_,?_⟩
  · change sq (mid u v) u = sq (mid u v) v
    unfold sq mid
    ring
  · change sq (front u v) u = sq (front u v) v
    unfold sq front
    ring
  · intro same
    have X := congrArg Prod.fst same
    have Y := congrArg Prod.snd same
    change (u.1+v.1)/2=(u.1+v.1)/2-(v.2-u.2) at X
    change (u.2+v.2)/2=(u.2+v.2)/2+(v.1-u.1) at Y
    exact different (Prod.ext (by linarith) (by linarith))

/-- A pair involving a newly retained point cannot share an old pair's
perpendicular bisector. Both characteristic probes and their squared
distances to the earlier partner are available in the prior field. -/
theorem new_bisector {K : Set Point} {u v s p : Point} (different : u≠v)
    (first : mid u v∈K) (second : front u v∈K) (known : s∈K) (outside : p∉K)
    (twoPins : ∀ x∈K, ∀ y∈K, x≠y → ∀ z∈K, ∀ w : Point,
      sq x z=sq x w → sq y z=sq y w → w∈K) :
    bisector s p ≠ bisector u v := by
  intro same
  obtain ⟨hm,hf,apart⟩ := bisector_probes different
  rw [←same] at hm hf
  exact outside (twoPins _ first _ second apart _ known _ hm hf)

/-- Distinct segments sharing the most recently inserted site always
have different perpendicular bisectors. -/
theorem same_endpoint {p u v : Point} (same : bisector p u=bisector p v) : u=v := by
  have left : mid p u∈bisector p u := by change sq _ _=sq _ _; unfold sq mid; ring
  have right : mid p v∈bisector p v := by change sq _ _=sq _ _; unfold sq mid; ring
  rw [same] at left
  rw [←same] at right
  change sq (mid p u) p = sq (mid p u) v at left
  change sq (mid p v) p = sq (mid p v) u at right
  unfold sq mid at left right
  have zero : (u.1-v.1)^2+(u.2-v.2)^2=0 := by nlinarith [left,right]
  apply Prod.ext
  · apply sub_eq_zero.mp
    by_contra h
    have positive := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (u.2-v.2)]
  · apply sub_eq_zero.mp
    by_contra h
    have positive := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (u.1-v.1)]

end Erdos132.PositiveSiteBudget

#print axioms Erdos132.PositiveSiteBudget.Tower.counts
#print axioms Erdos132.PositiveSiteBudget.even_minimum
#print axioms Erdos132.PositiveSiteBudget.odd_minimum
#print axioms Erdos132.PositiveSiteBudget.new_bisector
#print axioms Erdos132.PositiveSiteBudget.same_endpoint

#print axioms Erdos132.PositiveSiteBudget.rank_defect_square
#print axioms Erdos132.PositiveSiteBudget.rank_defect_refined
