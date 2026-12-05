prelude
import Init.Data.List.Perm
import Init.Data.List.Count
import Init.Omega

namespace A401119.FibreEnumeration

/-- Any finite derivative fibre preserved by a fixed-point-free involution
splits into pairs. The ordering is used only to choose one point per pair. -/
theorem pair_count {α : Type} (points : List α) (turn : α → α)
    (rank : α → Nat) (hr : ∀ x, rank x ≠ rank (turn x))
    (hi : ∀ x, turn (turn x) = x) (hp : (points.map turn).Perm points)
    (fibre : α → Bool) (hf : ∀ x, fibre (turn x) = fibre x) :
    ∃ k, points.countP fibre = 2*k := by
  let left : α → Bool := fun x => decide (rank x < rank (turn x))
  let lo : α → Bool := fun x => fibre x && left x
  let high : α → Bool := fun x => fibre x && !(left x)
  have hs (x : α) : left (turn x) = !left x := by
    simp only [left, hi]
    by_cases h : rank x < rank (turn x)
    · have nh : ¬ rank (turn x) < rank x := by omega
      simp [h, nh]
    · have hh := hr x
      have hh' : rank (turn x) < rank x := by omega
      simp [h,hh']
  have ts (x : α) : lo (turn x) = high x := by simp [lo, high, hf, hs]
  have hc : points.countP high = points.countP lo := by
    have hh := hp.countP_eq lo
    rw [List.countP_map] at hh
    simpa [Function.comp_def, ts] using hh
  have split (l : List α) : l.countP fibre = l.countP high + l.countP lo := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases a : fibre x <;> by_cases b : left x <;>
        simp [high, lo, a, b, ih] <;> omega
  exact ⟨points.countP lo, by have := split points; omega⟩

/-- Counts of unordered-step differences are even for every function, including
a power map, on an explicitly enumerated domain. For a field of characteristic
two and a nonzero increment, take turn x = x+a and combine = addition. -/
theorem even_derivative {α β : Type} [DecidableEq β] (points : List α)
    (complete : ∀ x, x ∈ points) (unique : points.Nodup)
    (turn : α → α) (involutive : ∀ x, turn (turn x) = x)
    (free : ∀ x, turn x ≠ x) (rank : α → Nat)
    (rank_inj : ∀ {x y}, rank x = rank y → x = y)
    (f : α → β) (combine : β → β → β) (symm : ∀ x y, combine x y = combine y x)
    (b : β) : ∃ k, points.countP
      (fun x => decide (combine (f (turn x)) (f x) = b)) = 2*k := by
  have injective : ∀ {x y}, turn x = turn y → x = y := by
    intro x y h
    simpa only [involutive] using congrArg turn h
  have nd : (points.map turn).Nodup :=
    List.pairwise_map.mpr (unique.imp (fun h e => h (injective e)))
  have perm : (points.map turn).Perm points := by
    apply (List.perm_ext_iff_of_nodup nd unique).2
    intro x
    constructor
    · exact fun _ => complete x
    · intro _
      exact List.mem_map.mpr ⟨turn x, complete _, involutive x⟩
  apply pair_count points turn rank (fun x h => free x (rank_inj h).symm) involutive perm
  intro x
  simp only [involutive, symm (f x) (f (turn x))]

end A401119.FibreEnumeration
#print axioms A401119.FibreEnumeration.pair_count
#print axioms A401119.FibreEnumeration.even_derivative
