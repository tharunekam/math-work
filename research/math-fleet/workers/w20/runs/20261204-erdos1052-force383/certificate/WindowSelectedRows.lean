import Mathlib

/- List-level conversion between the Boolean-selected window choices and
   the actual support subset. Requires WindowFollow and WindowErasureExists. -/
open scoped BigOperators

namespace FleetCertificate

def windowSelect (E : Finset ℕ) (r : WindowRow) : Bool := decide (r.choice.value ∈ E)

theorem window_map_injective_on {α β : Type*} (f : α → β) (xs : List α)
    (unique : (xs.map f).Nodup) :
    ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
  classical
  induction xs with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with rfl | ax <;> rcases List.mem_cons.mp hb with rfl | bx
    · rfl
    · exact False.elim (absent (List.mem_map.mpr ⟨b,bx,eq.symm⟩))
    · exact False.elim (absent (List.mem_map.mpr ⟨a,ax,eq⟩))
    · exact ih tail a ax b bx eq

theorem window_map_filter_nodup {α β : Type*} (f : α → β) (p : α → Bool) (xs : List α)
    (unique : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    cases hit : p x with
    | false => simpa [hit] using ih tail
    | true =>
      simp only [List.filter_cons_of_pos hit,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      rintro h
      obtain ⟨a,member,eq⟩ := List.mem_map.mp h
      exact absent (List.mem_map.mpr ⟨a,(List.mem_filter.mp member).1,eq⟩)

theorem window_map_lift {α β : Type*} (f : α → β) (g : ℕ → β) (v : α → ℕ) (xs : List α)
    (equal : ∀ r ∈ xs, f r = g (v r)) :
    xs.map f = (xs.map v).map g := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons]
    rw [equal r List.mem_cons_self,ih (fun x hx => equal x (List.mem_cons_of_mem _ hx))]

theorem window_selected_set (E : Finset ℕ) (rows : List WindowRow)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q) :
    (windowPickedValues (windowSelect E) rows).toFinset = E := by
  classical
  ext q
  constructor
  · intro h
    have hlist : q ∈ windowPickedValues (windowSelect E) rows := by simpa using h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hlist
    have member : r.choice.value ∈ E := of_decide_eq_true (List.mem_filter.mp hr).2
    exact eq ▸ member
  · intro h
    obtain ⟨r,hr,eq⟩ := cover q h
    have selected : windowSelect E r = true := decide_eq_true (eq.symm ▸ h)
    have hlist : q ∈ windowPickedValues (windowSelect E) rows :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,selected⟩,eq⟩
    simpa using hlist

theorem window_picked_prod_finset {α : Type*} [CommMonoid α] (E : Finset ℕ) (rows : List WindowRow)
    (f : WindowRow → α) (g : ℕ → α)
    (unique : (rows.map (fun r => r.choice.value)).Nodup)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q)
    (agree : ∀ r ∈ rows, r.choice.value ∈ E → f r = g r.choice.value) :
    windowPickedProd (windowSelect E) f rows = ∏ q ∈ E, g q := by
  classical
  let xs := rows.filter (windowSelect E)
  have equal := window_map_lift f g (fun r : WindowRow => r.choice.value) xs
    (fun r hr => agree r (List.mem_filter.mp hr).1 (of_decide_eq_true (List.mem_filter.mp hr).2))
  have distinct := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    (windowSelect E) rows unique
  change (xs.map f).prod = _
  rw [equal,window_list_prod _ _ distinct]
  exact congrArg (fun F : Finset ℕ => ∏ q ∈ F, g q) (window_selected_set E rows cover)

theorem window_picked_dyadic_finset (E : Finset ℕ) (rows : List WindowRow)
    (unique : (rows.map (fun r => r.choice.value)).Nodup)
    (cover : ∀ q ∈ E, ∃ r ∈ rows, r.choice.value = q)
    (agree : ∀ r ∈ rows, r.choice.value ∈ E →
      r.choice.dyadicExponent = (r.choice.value+1).factorization 2) :
    windowPickedDyadic (windowSelect E) rows = FleetTerminalWindow.dyadicSpend E := by
  classical
  let xs := rows.filter (windowSelect E)
  have equal := window_map_lift (fun r : WindowRow => r.choice.dyadicExponent)
    (fun q : ℕ => (q+1).factorization 2) (fun r : WindowRow => r.choice.value) xs
    (fun r hr => agree r (List.mem_filter.mp hr).1 (of_decide_eq_true (List.mem_filter.mp hr).2))
  have distinct := window_map_filter_nodup (fun r : WindowRow => r.choice.value)
    (windowSelect E) rows unique
  change (xs.map (fun r => r.choice.dyadicExponent)).sum = _
  rw [equal,window_list_sum _ _ distinct]
  exact congrArg (fun F : Finset ℕ => ∑ q ∈ F, (q+1).factorization 2)
    (window_selected_set E rows cover)

theorem window_picked_dyadic_le (yes : WindowRow → Bool) (rows : List WindowRow) :
    windowPickedDyadic yes rows ≤ (rows.map (fun r => r.choice.dyadicExponent)).sum := by
  induction rows with
  | nil => simp [windowPickedDyadic]
  | cons r rs ih =>
    cases hit : yes r with
    | false => simpa [windowPickedDyadic,hit] using
        ih.trans (Nat.le_add_left _ r.choice.dyadicExponent)
    | true => simpa [windowPickedDyadic,hit] using Nat.add_le_add_left ih r.choice.dyadicExponent

end FleetCertificate
