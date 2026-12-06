module

prelude
public import WindowEnergyExpansion

@[expose] public section
namespace Erdos41.WindowTestLower
open IntegerHistogram PrimitiveQuarticMass FiniteWindowDuality WindowOverlapCapacity

/-- Distinct offsets from a fixed pair sum give a full width of observation
centers. This statement permits additional centers elsewhere. -/
theorem complete_centers (centers : List Int) (H : Nat) (x : Int)
    (contains : ∀u : Nat,u<H → x-u∈centers) :
    H≤(centers.filter (band H x)).length := by
  let code (u : Nat) := x-(u:Int)
  have nd : ((List.range H).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j _ _ neq eq
    change x-(i:Int)=x-(j:Int) at eq
    apply neq
    omega
  have sub : (List.range H).map code ⊆ centers.filter (band H x) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have bound := List.mem_range.mp hu
    apply List.mem_filter.mpr
    refine ⟨contains u bound,?_⟩
    apply decide_eq_true
    change x-(u:Int)≤x ∧ x<x-(u:Int)+H
    constructor <;> omega
  simpa only [List.length_map,List.length_range] using nd.length_le_of_subset sub

/-- Every one-sided test contributes at least H copies of a prescribed
nonnegative lower value. Ordering of physical values enters through
the pointwise comparison inside each observed band. -/
theorem «local» (centers : List Int) (H : Nat) (x : Int) (g : Int → Int) (lower : Int)
    (positive : 0≤lower) (contains : ∀u : Nat,u<H → x-u∈centers)
    (bounded : ∀t∈centers, band H x t=true → lower≤g t) :
    (H:Int)*lower ≤ total (fun t => if band H x t then g t else 0) centers := by
  have cardinal := complete_centers centers H x contains
  have hi : (H:Int)≤((centers.filter (band H x)).length:Int) := by omega
  have lo := Int.mul_le_mul_of_nonneg_right hi positive
  rw [←filter_count,←total_right] at lo
  apply Int.le_trans lo
  apply total_mono
  intro t ht
  cases q : band H x t with
  | false => simp
  | true => simpa [q] using bounded t ht q

/-- A complete list of one-sided centers proves the width-normalized test
bound used in the finite cubic obstruction. -/
theorem full {α : Type} (entries : List α) (value weight : α → Int)
    (width : Nat) (centers : List Int) (g : Int → Int) (model : α → Int)
    (wpos : ∀e∈entries,0≤weight e) (pos : ∀e∈entries,0≤model e)
    (contains : ∀e∈entries,∀u : Nat,u<width → value e-u∈centers)
    (bounded : ∀e∈entries,∀t∈centers,band width (value e) t=true → model e≤g t) :
    ((width:Int)*total (fun e => weight e*model e) entries)^2 ≤
      total (fun t => (mass entries value weight width t)^2) centers *
      total (fun t => (g t)^2) centers := by
  let target (e : α) := (width:Int)*model e
  have positive : 0≤total (fun e => weight e*target e) entries := by
    have nonneg (xs : List α) (h : ∀e∈xs,0≤weight e*target e) :
        0≤total (fun e => weight e*target e) xs := by
      induction xs with
      | nil => simp [total]
      | cons e es ih =>
        exact Int.add_nonneg (h e (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem e hy)))
    apply nonneg
    intro e he
    exact Int.mul_nonneg (wpos _ he) (Int.mul_nonneg (by omega) (pos _ he))
  have h := certified_test entries value weight width centers g target wpos
    (fun e he => «local» centers width (value e) g (model e) (pos _ he)
      (contains _ he) (bounded _ he)) positive
  have scale : total (fun e => weight e*target e) entries =
      (width:Int)*total (fun e => weight e*model e) entries := by
    rw [←total_left]
    apply congrArg (fun f => total f entries)
    funext e
    simp only [target,Int.mul_left_comm]
  rwa [scale] at h

end Erdos41.WindowTestLower
#print axioms Erdos41.WindowTestLower.complete_centers
#print axioms Erdos41.WindowTestLower.«local»
#print axioms Erdos41.WindowTestLower.full
