module
prelude
public import Init
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.RationalCarryBudget

def coefficient (p q : Nat) (g : Nat → Int) (i : Nat) : Int :=
  (q:Int)*g i - (p:Int)*g (i+1)

def budget (f : Nat → Nat) (d : Nat) := ((List.range d).map f).sum

private theorem extend (f : Nat → Nat) (d : Nat) : budget f (d+1)=budget f d+f d := by
  simp [budget,List.range_succ,List.sum_append]

private theorem one (f : Nat → Nat) (d i : Nat) (hi : i<d) : f i≤budget f d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [extend]
    by_cases h : i=d
    · subst i; omega
    · have := ih (by omega); omega

private theorem two (f : Nat → Nat) (d i j : Nat) (hi : i<d) (hj : j<d)
    (ne : i≠j) : f i+f j≤budget f d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [extend]
    by_cases a : i=d
    · subst i; have := one f d j (by omega); omega
    · by_cases b : j=d
      · subst j; have := one f d i (by omega); omega
      · have := ih (by omega) (by omega); omega

private theorem down_step (g : Nat → Int) (n : Nat) (start : 0≤g 0) (neg : g n<0) :
    ∃ i, i<n ∧ 0≤g i ∧ g (i+1)<0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : g n<0
    · obtain ⟨i,lt,pa,pb⟩ := ih h
      exact ⟨i,by omega,pa,pb⟩
    · exact ⟨n,by omega,by omega,neg⟩

private theorem exit_step (g : Nat → Int) (j n : Nat) (pos : 0<g j) (endv : g (j+n)≤0) :
    ∃ i, j≤i ∧ i<j+n ∧ 0<g i ∧ g (i+1)≤0 := by
  induction n with
  | zero => simp at endv; omega
  | succ n ih =>
    by_cases h : g (j+n)≤0
    · obtain ⟨i,lo,hi,pa,pb⟩ := ih h
      exact ⟨i,lo,by omega,pa,pb⟩
    · exact ⟨j+n,by omega,by omega,by omega,endv⟩

/-- If an integer carry vector starts and ends at zero and assumes both
signs, the positive coefficient mass of (qX-p) times this vector is ≥p+q. -/
theorem mixed_carry (p q d : Nat) (g : Nat → Int) (start : g 0=0) (finish : g d=0)
    (negative : ∃ i, i<d ∧ g i<0) (positive : ∃ j, j<d ∧ 0<g j) :
    p+q≤budget (fun i => (coefficient p q g i).toNat) d := by
  obtain ⟨i,il,ni⟩ := negative
  obtain ⟨j,jl,pj⟩ := positive
  obtain ⟨u,ul,pre,neg⟩ := down_step g i (by omega) ni
  have jd : j+(d-j)=d := by omega
  obtain ⟨v,_,vl,pos,post⟩ := exit_step g j (d-j) pj (by rw [jd,finish]; decide)
  rw [jd] at vl
  have qi : (0:Int)≤q := by omega
  have pi : (0:Int)≤p := by omega
  have zeroL : 0≤(q:Int)*g u := Int.mul_nonneg qi pre
  have minusP : (p:Int)*g (u+1)≤-(p:Int) := by
    have h := Int.mul_le_mul_of_nonneg_left (show g (u+1)≤ -1 by omega) pi
    simpa using h
  have plusQ : (q:Int)≤(q:Int)*g v := by
    have h := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤g v by omega) qi
    simpa using h
  have zeroR : (p:Int)*g (v+1)≤0 := Int.mul_nonpos_of_nonneg_of_nonpos pi post
  let f := fun k => (coefficient p q g k).toNat
  change p+q≤budget f d
  by_cases eq : u=v
  · subst v
    have large : p+q≤f u := by dsimp [f,coefficient]; omega
    exact Nat.le_trans large (one f d u (by omega))
  · have pa : p≤f u := by dsimp [f,coefficient]; omega
    have qb : q≤f v := by dsimp [f,coefficient]; omega
    exact Nat.le_trans (Nat.add_le_add pa qb) (two f d u v (by omega) vl eq)

end Erdos41.RationalCarryBudget
#print axioms Erdos41.RationalCarryBudget.mixed_carry
