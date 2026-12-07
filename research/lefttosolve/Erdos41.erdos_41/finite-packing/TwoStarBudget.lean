module
prelude
public import PositiveGapWord
public import PrimitiveQuarticMass
public import Init.Data.Int.OfNat
public import Init.Data.List.Sublist

@[expose] public section
namespace Erdos41.TwoStarBudget
open PositiveGapWord IntegerHistogram PrimitiveQuarticMass

private def degree (rows : List Edge) (coord : Edge → Nat) (x : Nat) :=
  (rows.filter fun e => decide (coord e=x)).length

private def weight (rows : List Edge) (coord : Edge → Nat) (x : Nat) : Int :=
  if degree rows coord x≤1 then 2 else 1

private theorem supportCharge (xs : List Nat) (x : Nat) (w : Nat → Int) (hw : ∀u,0≤w u) :
    (x∈xs → w x≤ total (fun u => if x=u then w u else 0) xs) ∧
    0≤total (fun u => if x=u then w u else 0) xs := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    by_cases h : x=y
    · simp only [total,if_pos h]
      have same : w x = w y := congrArg w h
      constructor
      · intro _
        have := ih.2
        omega
      · have := hw x
        have := ih.2
        omega
    · simp only [total,if_neg h,Int.zero_add]
      exact ⟨fun m => ih.1 ((List.mem_cons.mp m).resolve_left h),ih.2⟩

private theorem fiber (rows : List Edge) (coord : Edge → Nat) (x : Nat) (w : Int) :
    total (fun e => if coord e=x then w else 0) rows=(degree rows coord x:Int)*w := by
  induction rows with
  | nil => simp [total,degree]
  | cons e es ih =>
    by_cases h : coord e=x
    · simp [total,degree,h,ih,Int.add_mul,Int.add_comm]
    · simp [total,degree,h,ih]

private theorem flat {α : Type} (xs : List α) (w : Int) :
    total (fun _ => w) xs=w*(xs.length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Int.mul_add,Int.add_comm]

private theorem budget (rows : List Edge) (sites : List Nat) (coord : Edge → Nat)
    (inside : ∀e∈rows,coord e∈sites) (cap : ∀x∈sites,degree rows coord x≤2) :
    total (fun e => weight rows coord (coord e)) rows ≤ 2*(sites.length:Int) := by
  let w := weight rows coord
  have nonneg : ∀x,0≤w x := by intro x; simp only [w,weight]; split <;> decide
  let f (e : Edge) (x : Nat) : Int := if coord e=x then w x else 0
  have lo : total (fun e => w (coord e)) rows ≤ total (fun e => total (f e) sites) rows :=
    total_mono _ _ _ (fun e he => (supportCharge sites (coord e) w nonneg).1 (inside e he))
  rw [total_flip] at lo
  have hi : total (fun x => total (fun e => f e x) rows) sites≤total (fun _ => 2) sites := by
    apply total_mono
    intro x hx
    change total (fun e => if coord e=x then w x else 0) rows ≤ 2
    rw [fiber]
    have cx := cap x hx
    by_cases b : degree rows coord x≤1
    · simp only [w,weight,if_pos b]; omega
    · simp only [w,weight,if_neg b,Int.mul_one]; omega
  rw [flat] at hi
  exact Int.le_trans lo hi

private theorem one (rows : List Edge) (distinct : rows.Nodup) (coord : Edge → Nat)
    (e : Edge) (single : ∀v∈rows,coord v=coord e → v=e) :
    degree rows coord (coord e)≤1 := by
  let keep := rows.filter fun v => decide (coord v=coord e)
  have nd : keep.Nodup := distinct.sublist List.filter_sublist
  have sub : keep⊆[e] := by
    intro v hv
    obtain ⟨h,m⟩ := List.mem_filter.mp hv
    simpa only [List.mem_singleton] using single v h (of_decide_eq_true m)
  exact nd.length_le_of_subset sub

/-- Each incident edge belongs to a star, and each vertex has degree at most two. -/
theorem bound (rows : List Edge) (sites : List Nat) (distinct : rows.Nodup)
    (inside : ∀e∈rows,e.1∈sites ∧ e.2∈sites)
    (upper : ∀x∈sites,(rows.filter fun e => decide (e.1=x)).length≤2)
    (lower : ∀x∈sites,(rows.filter fun e => decide (e.2=x)).length≤2)
    (path_free : ¬HasPath rows) : 3*rows.length≤4*sites.length := by
  classical
  have point (e : Edge) (he : e∈rows) :
      3≤weight rows Prod.fst e.1+weight rows Prod.snd e.2 := by
    have leaves : (∀v∈rows,v.1=e.1 → v=e) ∨ (∀v∈rows,v.2=e.2 → v=e) := by
      by_cases hl : ∀v∈rows,v.1=e.1 → v=e
      · exact Or.inl hl
      · right
        intro y hy ey
        apply Classical.byContradiction
        intro ny
        apply hl
        intro x hx ex
        apply Classical.byContradiction
        intro nx
        apply path_free
        refine ⟨e.1,e.2,x.2,y.1,he,?_,?_,?_,?_⟩
        · rwa [←ex]
        · rwa [←ey]
        · exact fun eq => nx (Prod.ext ex eq.symm)
        · exact fun eq => ny (Prod.ext eq.symm ey)
    rcases leaves with lh|rh
    · have h := one rows distinct Prod.fst e lh
      simp only [weight,if_pos h]
      split <;> decide
    · have h := one rows distinct Prod.snd e rh
      simp only [weight,if_pos h]
      split <;> decide
  have lb := total_mono rows (fun _ => 3) _ point
  rw [flat,total_add] at lb
  have u := budget rows sites Prod.fst (fun e h => (inside e h).1) upper
  have l := budget rows sites Prod.snd (fun e h => (inside e h).2) lower
  omega

end Erdos41.TwoStarBudget
#print axioms Erdos41.TwoStarBudget.bound
