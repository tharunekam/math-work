module
prelude
public import PairRowCharges
public import Init.ByCases

@[expose] public section
namespace Erdos41.OldGapPairBudget
open IntegerHistogram PrimitiveQuadFibres

private theorem pay {α : Type} [DecidableEq α] (x : α) (f : α → Int)
    (pos : ∀ t, 0≤f t) (l : List α) :
    0≤total (fun t => if x=t then f x else 0) l ∧
    (x∈l → f x≤total (fun t => if x=t then f x else 0) l) := by
  induction l with
  | nil => simp [total]
  | cons y ys ih =>
    by_cases h : x=y
    · simp only [total,if_pos h]
      exact ⟨Int.add_nonneg (pos _) ih.1,fun _ => by omega⟩
    · simp only [total,if_neg h,Int.zero_add]
      exact ⟨ih.1,fun hx => ih.2 ((List.mem_cons.mp hx).resolve_left h)⟩

private theorem once {α : Type} [DecidableEq α] (x : α) (f : α → Int)
    (l : List α) (nd : l.Nodup) :
    total (fun t => if t=x then f t else 0) l = (if x∈l then f x else 0) := by
  induction l with
  | nil => simp [total]
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have h := ih ht
    by_cases same : y=x
    · subst y
      simp [total,h,hn]
    · have xy : x≠y := Ne.symm same
      simp [total,h,same,xy]

/-- Distinct entries may be charged to any covering list, including
a list with repeated entries. -/
theorem cover_total {α : Type} [DecidableEq α] (rows table : List α)
    (nd : rows.Nodup) (inside : ∀r∈rows,r∈table)
    (f : α → Int) (pos : ∀r,0≤f r) : total f rows≤total f table := by
  let g (r t : α) := if r=t then f r else 0
  have low : total f rows≤total (fun r => total (g r) table) rows :=
    PrimitiveQuarticMass.total_mono _ _ _ (fun r hr => (pay r f pos table).2 (inside r hr))
  rw [PrimitiveQuarticMass.total_flip] at low
  have high : total (fun t => total (fun r => g r t) rows) table ≤ total f table := by
    apply PrimitiveQuarticMass.total_mono
    intro t _
    change total (fun r => if r=t then f r else 0) rows≤f t
    rw [once t f rows nd]
    split <;> first | exact Int.le_refl _ | exact pos t
  exact Int.le_trans low high

private def orientations (x y z : Nat) : List Quad :=
  [⟨x,z,y,z⟩, ⟨x,z,z,y⟩, ⟨z,x,y,z⟩, ⟨z,x,z,y⟩]

private def cost (w : Nat → Int) (r : Quad) := w r.a+w r.b+w r.c+w r.e

private theorem total_append {α : Type} (l k : List α) (f : α → Int) :
    total f (l++k)=total f l+total f k := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,ih]; omega

private theorem orientation_total (sites : List Nat) (x y : Nat) (w : Nat → Int) :
    total (cost w) (sites.flatMap (orientations x y)) =
      (sites.length:Int)*(4*(w x+w y)) + 8*total w sites := by
  induction sites with
  | nil => simp [total]
  | cons z zs ih =>
    have len : ((z::zs).length:Int)=(zs.length:Int)+1 := by simp
    rw [len,Int.add_mul,Int.one_mul,List.flatMap_cons,total_append,ih]
    simp only [orientations,cost,total]
    omega

private theorem times_four {α : Type} (f : α → Int) (l : List α) :
    total (fun r => 4*f r) l=4*total f l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih]; omega

private theorem rows_in_orientations {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {x y : Nat} (hx : P x) (hy : P y) (different : x≠y)
    (rows : List Quad) (sites : List Nat)
    (valid : ∀r∈rows,P r.a ∧ P r.b ∧ P r.c ∧ P r.e)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (fixed : ∀r∈rows,r.a+r.b+y=r.c+r.e+x) :
    ∀r∈rows,r∈sites.flatMap (orientations x y) := by
  intro r hr
  obtain ⟨ha,hb,hc,he⟩ := valid r hr
  obtain ⟨ma,mb,_,_⟩ := covered r hr
  obtain ⟨z,left,right⟩ := PairRowCharges.old_gap_row unique hx hy ha hb hc he different (fixed r hr)
  apply List.mem_flatMap.mpr
  refine ⟨z,?_,?_⟩
  · rcases left with ⟨_,h⟩|⟨_,h⟩
    · exact h ▸ mb
    · exact h ▸ ma
  · cases r with
    | mk a b c e =>
      rcases left with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
        rcases right with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
        simp_all [orientations]

/-- Sharp old-gap contribution for arbitrary pair coefficients. The two
fixed gap endpoints have rank-dependent charges, as do the free sites. -/
theorem old_gap_budget (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (x y : Nat) (hx : P x) (hy : P y) (different : x≠y)
    (rows : List Quad) (sites : List Nat) (nd : rows.Nodup)
    (valid : ∀r∈rows,P r.a ∧ P r.b ∧ P r.c ∧ P r.e)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (fixed : ∀r∈rows,r.a+r.b+y=r.c+r.e+x)
    (w : Nat → Int) (pos : ∀z,0≤w z) (pair : Nat → Nat → Int)
    (cap : ∀a∈sites,∀b∈sites,2*(pair a b)^2≤w a+w b) :
    total (fun r : Quad => pair r.a r.b * pair r.c r.e) rows ≤
      (sites.length:Int)*(w x+w y) + 2*total w sites := by
  classical
  let table := sites.flatMap (orientations x y)
  have includeRow := rows_in_orientations unique hx hy different rows sites valid covered fixed
  have costPos (r : Quad) : 0≤cost w r := by
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (pos _) (pos _)) (pos _)) (pos _)
  have charge := cover_total rows table nd includeRow (cost w) costPos
  change total (cost w) rows≤total (cost w) (sites.flatMap (orientations x y)) at charge
  rw [orientation_total] at charge
  have sum := PrimitiveQuarticMass.total_mono rows
    (fun r : Quad => 4*(pair r.a r.b * pair r.c r.e)) (cost w)
    (fun r hr => PairRowCharges.row_charge _ _ _ _ _ _
      (cap _ (covered r hr).1 _ (covered r hr).2.1)
      (cap _ (covered r hr).2.2.1 _ (covered r hr).2.2.2))
  rw [times_four] at sum
  have eq : (sites.length:Int)*(4*(w x+w y))=4*((sites.length:Int)*(w x+w y)) := by grind
  rw [eq] at charge
  omega

private def pairCost (v : Nat → Nat → Int) (r : Quad) : Int :=
  v r.a r.b * v r.c r.e

private theorem pair_orientation_total (sites : List Nat) (x y : Nat)
    (v : Nat → Nat → Int) (symm : ∀ u z, v u z = v z u) :
    total (pairCost v) (sites.flatMap (orientations x y)) =
      4 * total (fun z => v x z * v y z) sites := by
  induction sites with
  | nil => simp [total]
  | cons z zs ih =>
    rw [List.flatMap_cons,total_append,ih]
    simp only [orientations,pairCost,total]
    rw [symm z x, symm z y]
    omega

private theorem twice_dot_le (sites : List Nat) (f g : Nat → Int) :
    2 * total (fun z => f z * g z) sites ≤
      total (fun z => (f z)^2) sites + total (fun z => (g z)^2) sites := by
  induction sites with
  | nil => simp [total]
  | cons z zs ih =>
    simp only [total]
    have h := Int.sq_nonneg (f z - g z)
    have e : (f z - g z)^2 = (f z)^2 + (g z)^2 - 2*(f z * g z) := by grind
    omega

/-- At a nonzero old difference all terms have a shared site. The full
ordered contribution is at most four times the largest squared row norm.
This bound pays the actual tapered coefficients at the two endpoints. -/
theorem old_gap_row_norm {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {x y : Nat} (hx : P x) (hy : P y) (different : x≠y)
    (rows : List Quad) (sites : List Nat) (nd : rows.Nodup)
    (valid : ∀r∈rows,P r.a ∧ P r.b ∧ P r.c ∧ P r.e)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (fixed : ∀r∈rows,r.a+r.b+y=r.c+r.e+x)
    (v : Nat → Nat → Int) (pos : ∀ u z, 0≤v u z)
    (symm : ∀ u z, v u z = v z u) (R : Int)
    (nx : total (fun z => (v x z)^2) sites ≤ R)
    (ny : total (fun z => (v y z)^2) sites ≤ R) :
    total (fun r : Quad => v r.a r.b * v r.c r.e) rows ≤ 4*R := by
  classical
  have included := rows_in_orientations unique hx hy different rows sites valid covered fixed
  have mass := cover_total rows (sites.flatMap (orientations x y)) nd included
    (pairCost v) (fun r => Int.mul_nonneg (pos r.a r.b) (pos r.c r.e))
  rw [pair_orientation_total sites x y v symm] at mass
  change total (pairCost v) rows ≤ 4*R
  have dot := twice_dot_le sites (v x) (v y)
  omega

end Erdos41.OldGapPairBudget

#print axioms Erdos41.OldGapPairBudget.cover_total
#print axioms Erdos41.OldGapPairBudget.old_gap_budget
#print axioms Erdos41.OldGapPairBudget.old_gap_row_norm
