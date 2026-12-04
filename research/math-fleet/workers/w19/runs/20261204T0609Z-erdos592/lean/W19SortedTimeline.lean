/-
SPDX-License-Identifier: Apache-2.0
Sampling two finite labeled streams by increasing time reproduces their
strictly sorted union. Each stream is defined from its own vertex alone.
-/
import Mathlib.Data.List.Sort
namespace W19SortedTimeline

structure Event (V : Type) where
  time : ℕ
  side : Bool
  val : V

def sideList {V} (o : Bool) : List (Event V) → List (ℕ × V)
  | [] => []
  | e::es => if e.side = o then (e.time,e.val)::sideList o es else sideList o es

def look {V} : List (ℕ × V) → ℕ → Option V
  | [], _ => none
  | (s,x)::xs, t => if s=t then some x else look xs t

theorem absent {V} (o : Bool) (xs : List (Event V)) (t : ℕ)
    (ht : t ∉ xs.map Event.time) : look (sideList o xs) t = none := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ht
    by_cases hs : e.side=o <;> simp [sideList,hs,look,Ne.symm ht.1,ih ht.2]

theorem sample_at {V} (es : List (Event V)) (hd : (es.map Event.time).Nodup)
    (e : Event V) (he : e ∈ es) (o : Bool) :
    look (sideList o es) e.time = if e.side=o then some e.val else none := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    have h := List.nodup_cons.mp hd
    rcases List.mem_cons.mp he with rfl | he
    · by_cases hs : e.side=o <;> simp [sideList,look,hs,absent _ _ _ h.1]
    · have hne : x.time ≠ e.time := by
        intro eq
        exact h.1 (eq ▸ List.mem_map_of_mem he)
      by_cases hs : x.side=o <;> simp [sideList,look,hs,hne,ih h.2 he]

private theorem filter_drop {A B} (xs : List A) (p : A → Bool) (f : A → List B)
    (h : ∀ x, p x=false → f x=[]) : xs.flatMap f = (xs.filter p).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx,h x,ih]

/-- Any sampler which returns exactly one output at each keyed event and
nothing at other times reproduces all events, in the original order. -/
theorem sample_sorted {V A} (es : List (Event V)) (m : ℕ)
    (hs : (es.map Event.time).Pairwise (· < ·)) (hm : ∀ e ∈ es, e.time < m)
    (out : Event V → A) (f : ℕ → List A)
    (yes : ∀ e ∈ es, f e.time = [out e])
    (no : ∀ t, t ∉ es.map Event.time → f t = []) :
    (List.range m).flatMap f = es.map out := by
  let ks := es.map Event.time
  let p : ℕ → Bool := fun t => decide (t ∈ ks)
  have eq : (List.range m).filter p = ks := by
    apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) hs
    intro t
    simp only [List.mem_filter,List.mem_range,p,decide_eq_true_eq]
    refine ⟨fun h => h.2, fun ht => ⟨?_,ht⟩⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact hm e he
  rw [filter_drop _ p f (by intro t ht; apply no; exact of_decide_eq_false ht),eq]
  change (es.map Event.time).flatMap f = es.map out
  rw [List.flatMap_map]
  have aux (xs : List (Event V)) (h : ∀ e ∈ xs, f e.time = [out e]) :
      xs.flatMap (f ∘ Event.time) = xs.map out := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.flatMap_cons,List.map_cons,Function.comp_apply,
        h e List.mem_cons_self,List.singleton_append]
      exact congrArg (out e :: ·) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
  exact aux es yes

end W19SortedTimeline
