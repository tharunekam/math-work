import Magnitude
import Relabel

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem walkCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j)
    (start finish : Nat) (mid : List Nat) (hs : start < k) (hf : finish < k)
    (hm : ∀ x ∈ mid, x < k) : walkCost w start mid finish = walkCost w' start mid finish := by
  induction mid generalizing start with
  | nil => exact agree start finish hs hf
  | cons x xs ih =>
    have hx : x < k := hm x (by simp)
    change w start x + walkCost w x xs finish = w' start x + walkCost w' x xs finish
    rw [agree start x hs hx, ih x hx (fun y hy => hm y (List.mem_cons_of_mem _ hy))]

theorem tourCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    tourCost w t = tourCost w' t := by
  cases t with
  | nil => rfl
  | cons x xs =>
    have bounds : ∀ y ∈ x::xs, y < k := fun y hy => List.mem_range.mp (order.mem_iff.mp hy)
    have hx := bounds x (by simp)
    exact walkCost_congr_range w w' agree x x xs hx hx
      (fun y hy => bounds y (List.mem_cons_of_mem _ hy))

theorem admissibleTour_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissibleTour k w t ↔ admissibleTour k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← tourCost_congr_range w w' h.1 agree, ← tourCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [tourCost_congr_range w w' h.1 agree, tourCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem effectiveWeight_agree (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) (hi : i<n) (hj : j<n) :
    effectiveWeight n w i j = undirected w i j :=
  undirected_agree_on_range (inputWeight n w) w
    (fun _ _ ha hb => if_pos ⟨ha,hb⟩) i j hi hj

theorem effectivePath_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissiblePath n (effectiveWeight n w) t ↔ admissiblePath n (undirected w) t :=
  admissiblePath_congr _ _ t (effectiveWeight_agree n w)

theorem effectiveTour_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissibleTour n (effectiveWeight n w) t ↔ admissibleTour n (undirected w) t :=
  admissibleTour_congr _ _ t (effectiveWeight_agree n w)

end OMA.TspRecovery
