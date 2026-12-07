import Mathlib
set_option autoImplicit false
set_option warningAsError true
namespace W868.CoverSearch

universe u v

/-- The indicated pool contains a colouring that survives every allowed
list of attachments within the edge budget. -/
def SafePool {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget : Nat) : Prop :=
  ∀ xs : List A, (xs.map cost).sum ≤ budget → ∃ c, pool c ∧ ∀ s ∈ xs, ¬blocks s c

/-- A node chooses a proper colouring still compatible with all previously
accounted-for attachments. Every attachment that blocks this colouring
leads to a cheaper remaining instance. A dominating replacement may
remove additional colourings while charging a smaller cost. -/
theorem pivot {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (replace : A → A)
    (price : ∀ s, blocks s c → cost s ≤ budget → cost (replace s) ≤ cost s)
    (stronger : ∀ s, blocks s c → cost s ≤ budget → ∀ t, blocks s t → blocks (replace s) t)
    (branches : ∀ s, blocks s c → cost s ≤ budget →
      SafePool cost blocks (fun t => pool t ∧ ¬blocks (replace s) t) (budget-cost (replace s))) :
    SafePool cost blocks pool budget := by
  intro xs fits
  by_cases clean : ∀ s ∈ xs, ¬blocks s c
  · exact ⟨c,member,clean⟩
  · obtain ⟨s,proof⟩ := Classical.not_forall.mp clean
    have inside : s ∈ xs := Classical.byContradiction (fun no => proof (fun h => False.elim (no h)))
    have hit : blocks s c := Classical.byContradiction (fun no => proof (fun _ => no))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits
    have affordable : cost s ≤ budget := by omega
    have cheaper := price s hit affordable
    have left : ((pre++post).map cost).sum ≤ budget - cost (replace s) := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool,miss⟩,other⟩ := branches s hit affordable (pre++post) left
    refine ⟨d,inPool,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with before | tail
    · exact other t (List.mem_append_left _ before)
    · rcases List.mem_cons.mp tail with eq | after
      · exact fun h => miss (stronger s hit affordable d (by simpa only [eq] using h))
      · exact other t (List.mem_append_right _ after)

/-- If every attachment that blocks the chosen colouring already exceeds
the residual edge budget, the node closes immediately. -/
theorem terminal {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (expensive : ∀ s, blocks s c → budget < cost s) : SafePool cost blocks pool budget := by
  apply pivot c member id
  · exact fun _ _ _ => Nat.le_refl _
  · exact fun _ _ _ _ h => h
  · intro s hit low
    exact False.elim ((Nat.not_lt_of_ge low) (expensive s hit))

end W868.CoverSearch

#print axioms W868.CoverSearch.pivot
#print axioms W868.CoverSearch.terminal

namespace W868.CoverSearch

universe u v

/-- The attachment count is fixed, and only attachments costing at least
four are retained. The pool describes the proper colourings still available. -/
def CountSafe {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget m : Nat) : Prop :=
  ∀ xs : List A, xs.length = m → (∀ s ∈ xs, 4 ≤ cost s) → (xs.map cost).sum ≤ budget →
    ∃ c, pool c ∧ ∀ s ∈ xs, ¬ blocks s c

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem remove_cheap {A : Type v} {C : Type u} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} (xs : List A)
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s) :
    ∃ ys : List A, (ys.map cost).sum ≤ (xs.map cost).sum ∧ (∀ s ∈ ys, 4 ≤ cost s) ∧
      ∀ c, pool c → (∀ s ∈ ys, ¬blocks s c) → ∀ s ∈ xs, ¬blocks s c := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h),fun _ _ h => h⟩
  | cons s xs ih =>
    obtain ⟨ys,fits,floor,restore⟩ := ih
    by_cases large : 4 ≤ cost s
    · refine ⟨s :: ys,?_,?_,?_⟩
      · exact Nat.add_le_add_left fits (cost s)
      · intro a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact large
        · exact floor a tail
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact clear _ List.mem_cons_self
        · exact restore c hc (fun t ht => clear t (List.mem_cons_of_mem _ ht)) a tail
    · refine ⟨ys,?_,floor,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        omega
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact fun hit => large (price _ c hc hit)
        · exact restore c hc clear a tail

theorem safe_of_counts {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget : Nat}
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s)
    (checked : ∀ m, 4*m ≤ budget → CountSafe cost blocks pool budget m) :
    SafePool cost blocks pool budget := by
  intro xs fits
  obtain ⟨ys,cheaper,floor,restore⟩ := remove_cheap xs price
  have small := Nat.le_trans cheaper fits
  obtain ⟨c,inPool,clear⟩ := checked ys.length (Nat.le_trans (floor_sum ys floor) small) ys rfl floor small
  exact ⟨c,inPool,restore c inPool clear⟩

theorem counted_pivot {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget m : Nat}
    (c : C) (inPool : pool c)
    (checked : ∀ s, blocks s c → 4 ≤ cost s → cost s + 4*m ≤ budget →
      CountSafe cost blocks (fun d => pool d ∧ ¬blocks s d) (budget-cost s) m) :
    CountSafe cost blocks pool budget (m+1) := by
  intro xs size floor fits
  by_cases clear : ∀ s ∈ xs, ¬ blocks s c
  · exact ⟨c,inPool,clear⟩
  · obtain ⟨s,fails⟩ := Classical.not_forall.mp clear
    have member : s ∈ xs := Classical.byContradiction (fun no => fails (fun h => False.elim (no h)))
    have blocked : blocks s c := Classical.byContradiction (fun no => fails (fun _ => no))
    have large := floor s member
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    have kept : ∀ a ∈ pre ++ post, 4 ≤ cost a := by
      intro a alive
      rcases List.mem_append.mp alive with front | back
      · exact floor _ (List.mem_append_left _ front)
      · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ back))
    have length : (pre ++ post).length = m := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have rest := floor_sum (pre ++ post) kept
    rw [length] at rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits rest
    have available : cost s + 4*m ≤ budget := by omega
    have smaller : ((pre ++ post).map cost).sum ≤ budget - cost s := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool',miss⟩,other⟩ := checked s blocked large available (pre++post) length kept smaller
    refine ⟨d,inPool',?_⟩
    intro a ha
    rcases List.mem_append.mp ha with front | tail
    · exact other _ (List.mem_append_left _ front)
    · rcases List.mem_cons.mp tail with rfl | back
      · exact miss
      · exact other _ (List.mem_append_right _ back)

end W868.CoverSearch

#print axioms W868.CoverSearch.safe_of_counts
#print axioms W868.CoverSearch.counted_pivot

namespace W868.PositiveCover

universe u v

def mass {C : Type u} : List (C × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def charge {C : Type u} {A : Type v} (blocks : A → C → Bool) (s : A) :
    List (C × Nat) → Nat
  | [] => 0
  | (c,w) :: rest => (if blocks s c then w else 0) + charge blocks s rest

def load {C : Type u} {A : Type v} (blocks : A → C → Bool) : List A → List (C × Nat) → Nat
  | [], _ => 0
  | s :: xs, colors => charge blocks s colors + load blocks xs colors

private theorem separate {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (c : C) (w : Nat) (colors : List (C × Nat)) :
    load blocks xs ((c,w)::colors) = load blocks xs [(c,w)] + load blocks xs colors := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [load,charge,ih]
    omega

private theorem hit_once {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {xs : List A} {c : C} (w : Nat) {s : A} (inside : s ∈ xs) (hits : blocks s c = true) :
    w ≤ load blocks xs [(c,w)] := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons a xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · simp only [load,charge,hits,ite_true,Nat.add_zero]
      omega
    · have smaller := ih tail
      simp only [load]
      omega

private theorem hit_every {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (colors : List (C × Nat))
    (hit : ∀ p ∈ colors, ∃ s ∈ xs, blocks s p.1 = true) :
    mass colors ≤ load blocks xs colors := by
  induction colors with
  | nil => exact Nat.zero_le _
  | cons p colors ih =>
    obtain ⟨s,mem,yes⟩ := hit p List.mem_cons_self
    have left := hit_once p.2 mem yes
    have right := ih (fun q hq => hit q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨c,w⟩
    change w ≤ load blocks xs [(c,w)] at left
    rw [separate]
    change w + mass colors ≤ _
    omega

private theorem price_sum {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (cost : A → Nat) (xs : List A) (colors : List (C × Nat)) (scale offset : Int)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset) :
    (load blocks xs colors : Int) ≤ scale * ((xs.map cost).sum : Int) + offset * (xs.length : Int) := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have head := price a List.mem_cons_self
    have tail := ih (fun s hs => price s (List.mem_cons_of_mem _ hs))
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

/-- The certificate gives nonnegative integer weights as natural numbers.
A signed offset charges each attachment, and the total charge is bounded
using the exact attachment count. -/
theorem weighted_list {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {cost : A → Nat} {pool : C → Prop} (xs : List A) (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (budget : Nat)
    (scaleNonneg : 0 ≤ scale) (fits : (xs.map cost).sum ≤ budget)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int)) :
    ∃ c, pool c ∧ ∀ s ∈ xs, blocks s c = false := by
  by_contra missing
  have hit (p : C × Nat) (inside : p ∈ colors) : ∃ s ∈ xs, blocks s p.1 = true := by
    by_contra nobody
    apply missing
    refine ⟨p.1,valid p inside,?_⟩
    intro s mem
    cases yes : blocks s p.1 with
    | false => rfl
    | true => exact False.elim (nobody ⟨s,mem,yes⟩)
  have lower := hit_every blocks xs colors hit
  have upper := price_sum blocks cost xs colors scale offset price
  have castFits : ((xs.map cost).sum : Int) ≤ (budget : Int) := by omega
  have monotone := Int.mul_le_mul_of_nonneg_left castFits scaleNonneg
  omega

end W868.PositiveCover

#print axioms W868.PositiveCover.weighted_list

namespace W868.PositiveCover

open W868.CoverSearch

universe u v

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem member_budget {A : Type v} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := floor_sum (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

theorem constant_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (c : C) (valid : pool c)
    (clear : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget → blocks s c = false) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  refine ⟨c,valid,?_⟩
  intro s inside hit
  have empty := clear s (floor s inside) (member_budget xs size floor fits inside)
  exact Bool.false_ne_true (empty.symm.trans hit)

/-- A weight leaf with a signed per-attachment offset. All terms checked by
a concrete certificate are integer expressions and Boolean lookups. -/
theorem weighted_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (prices : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass colors : Int)) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  have exactExcess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int) := by
    rw [size]
    exact excess
  obtain ⟨c,belongs,clear⟩ := weighted_list xs colors valid scale offset budget scaleNonneg fits
    (fun s inside => prices s (floor s inside) (member_budget xs size floor fits inside)) exactExcess
  exact ⟨c,belongs,fun s inside h => Bool.false_ne_true ((clear s inside).symm.trans h)⟩

end W868.PositiveCover

#print axioms W868.PositiveCover.member_budget
#print axioms W868.PositiveCover.constant_leaf
#print axioms W868.PositiveCover.weighted_leaf
