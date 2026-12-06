module

prelude
public import FiniteWindowDuality
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.List.Sublist
public import Init.Data.List.Nat.Range
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.WindowOverlapCapacity
open IntegerHistogram PrimitiveQuarticMass FiniteWindowDuality

def grid (vs : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | u::us => vs.map (fun v => (u,v)) ++ grid vs us

theorem grid_length (us vs : List Nat) : (grid vs us).length=us.length*vs.length := by
  induction us with
  | nil => simp [grid]
  | cons u us ih => simp [grid,ih,Nat.add_mul,Nat.add_comm]

private theorem grid_mem {u v : Nat} (us vs : List Nat) (hu : u∈us) (hv : v∈vs) :
    (u,v)∈grid vs us := by
  induction us with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · exact List.mem_append.mpr (Or.inr (ih h))

def offsetGrid (H : Nat) : List (Nat × Nat) := grid (List.range H) (List.range H)

def offsetMatches (x y : Int) (p : Nat × Nat) : Bool :=
  decide (x-y=(p.1:Int)-p.2)

def hits (centers : List Int) (H : Nat) (x y : Int) : List Int :=
  centers.filter fun t => band H x t && band H y t

private theorem constraints {centers : List Int} {H : Nat} {x y t : Int}
    (ht : t∈hits centers H x y) : t≤x ∧ x<t+H ∧ t≤y ∧ y<t+H := by
  obtain ⟨_,yes⟩ := List.mem_filter.mp ht
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  have p : t≤x ∧ x<t+H := of_decide_eq_true a
  have q : t≤y ∧ y<t+H := of_decide_eq_true b
  exact ⟨p.1,p.2,q.1,q.2⟩

private theorem hits_distinct (centers : List Int) (nd : centers.Nodup) (H : Nat) (x y : Int) :
    (hits centers H x y).Nodup :=
  List.Pairwise.sublist List.filter_sublist nd

/-- At most one center corresponds to each offset of the first value. -/
theorem single (centers : List Int) (nd : centers.Nodup) (H : Nat) (x y : Int) :
    (hits centers H x y).length≤H := by
  let ts := hits centers H x y
  let code (t : Int) := (x-t).toNat
  have distinct : (ts.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (hits_distinct centers nd H x y)
    intro t u ht hu neq eq
    obtain ⟨atx,xtop,aty,ytop⟩ := constraints ht
    obtain ⟨aux,xutop,auy,yutop⟩ := constraints hu
    change (x-t).toNat=(x-u).toNat at eq
    apply neq
    omega
  have sub : ts.map code ⊆ List.range H := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    obtain ⟨atx,xtop,aty,ytop⟩ := constraints ht
    apply List.mem_range.mpr
    change (x-t).toNat<H
    omega
  simpa only [List.length_map,List.length_range] using distinct.length_le_of_subset sub

/-- A common center gives an injectively determined pair of offsets with
the prescribed signed displacement. -/
theorem paired (centers : List Int) (nd : centers.Nodup) (H : Nat) (x y : Int) :
    (hits centers H x y).length ≤
      ((offsetGrid H).filter (offsetMatches x y)).length := by
  let ts := hits centers H x y
  let code (t : Int) := ((x-t).toNat,(y-t).toNat)
  have distinct : (ts.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (hits_distinct centers nd H x y)
    intro t u ht hu neq eq
    obtain ⟨atx,xtop,aty,ytop⟩ := constraints ht
    obtain ⟨aux,xutop,auy,yutop⟩ := constraints hu
    have e := congrArg Prod.fst eq
    change (x-t).toNat=(x-u).toNat at e
    apply neq
    omega
  have sub : ts.map code ⊆ (offsetGrid H).filter (offsetMatches x y) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨atx,xtop,aty,ytop⟩ := constraints ht
    apply List.mem_filter.mpr
    constructor
    · apply grid_mem (List.range H) (List.range H) <;>
        apply List.mem_range.mpr <;> omega
    · apply decide_eq_true
      change x-y=((x-t).toNat:Int)-(y-t).toNat
      omega
  simpa only [List.length_map] using distinct.length_le_of_subset sub

theorem filter_count {α : Type} (xs : List α) (p : α → Bool) :
    total (fun x => if p x then 1 else 0) xs=((xs.filter p).length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases h : p x <;> simp [total,h,ih,Int.add_comm]

theorem const_total {α : Type} (xs : List α) (c : Int) :
    total (fun _ => c) xs=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Int.add_mul,Int.add_comm]

/-- The square-width budget for a fixed-displacement bound, without
constructing a triangular kernel on the signed integers. -/
theorem primitive {α : Type} (rows : List α) (x y w : α → Int) (centers : List Int)
    (nd : centers.Nodup) (H : Nat) (C : Int) (pos : ∀r∈rows,0≤w r)
    (capacity : ∀ d : Int, total (fun r => if x r-y r=d then w r else 0) rows≤C) :
    total (fun r => w r*((hits centers H (x r) (y r)).length:Int)) rows ≤
      ((H*H:Nat):Int)*C := by
  let pairs := offsetGrid H
  let f (r : α) (p : Nat × Nat) := if offsetMatches (x r) (y r) p then w r else 0
  have step : total (fun r => w r*((hits centers H (x r) (y r)).length:Int)) rows ≤
      total (fun r => total (f r) pairs) rows := by
    apply total_mono
    intro r hr
    have h := paired centers nd H (x r) (y r)
    have hi : ((hits centers H (x r) (y r)).length:Int) ≤
        ((pairs.filter (offsetMatches (x r) (y r))).length:Int) := by
      dsimp only [pairs]
      omega
    have point := Int.mul_le_mul_of_nonneg_left hi (pos r hr)
    rw [←filter_count] at point
    rw [←total_left] at point
    have same : (fun p => w r*(if offsetMatches (x r) (y r) p then 1 else 0))=f r := by
      funext p
      cases z : offsetMatches (x r) (y r) p <;> simp [f,z]
    rwa [same] at point
  rw [total_flip] at step
  have upper : total (fun p => total (fun r => f r p) rows) pairs ≤ total (fun _ => C) pairs := by
    apply total_mono
    intro p _
    simpa only [f,offsetMatches,decide_eq_true_eq] using capacity ((p.1:Int)-p.2)
  have shape : pairs.length=H*H := by simp [pairs,offsetGrid,grid_length]
  rw [const_total,shape] at upper
  exact Int.le_trans step upper

/-- The linear-width bound for exceptional quadruples. -/
theorem shared {α : Type} (rows : List α) (x y w : α → Int) (centers : List Int)
    (nd : centers.Nodup) (H : Nat) (pos : ∀r∈rows,0≤w r) :
    total (fun r => w r*((hits centers H (x r) (y r)).length:Int)) rows ≤
      total w rows*(H:Int) := by
  rw [←total_right]
  apply total_mono
  intro r hr
  have h := single centers nd H (x r) (y r)
  have cast : ((hits centers H (x r) (y r)).length:Int)≤H := by omega
  exact Int.mul_le_mul_of_nonneg_left cast (pos r hr)

end Erdos41.WindowOverlapCapacity
#print axioms Erdos41.WindowOverlapCapacity.single
#print axioms Erdos41.WindowOverlapCapacity.paired
#print axioms Erdos41.WindowOverlapCapacity.primitive
#print axioms Erdos41.WindowOverlapCapacity.shared
