import ClippedDiameter

/-! Superadditivity and cutoff comparisons for admissible tuple diameters. -/

namespace WheelClipped
open WheelAdmissible

theorem cutoff_mono {x y : ℕ} (xy : x≤y) (k : ℕ) : diameter x k ≤ diameter y k := by
  obtain ⟨b,S,card,good,inside⟩ := diameter_witness y k
  exact diameter_le ⟨b,S,card,(fun p px hp => good p (px.trans xy) hp),inside⟩

theorem le_full (x k : ℕ) : diameter x k ≤ minDiameter k := by
  calc
    diameter x k ≤ diameter (max x k) k := cutoff_mono (Nat.le_max_left _ _) _
    _ = minDiameter k := equals_full (Nat.le_max_right _ _)

theorem clipped_superadditive (x m n : ℕ) :
    diameter x (m+1) + diameter x (n+1) ≤ diameter x (m+n+1) := by
  classical
  apply (exact_threshold (x := x) (m := m+n)).mpr
  intro b S bounded good
  let u := diameter x (m+1)
  let v := diameter x (n+1)
  let left := S.filter (fun j => j < b+u)
  let right := S.filter (fun j => ¬ j < b+u)
  have restrict {T : Finset ℕ} (sub : T ⊆ S) : AdmissibleBelow x T := by
    intro p px hp
    obtain ⟨r,rp,miss⟩ := good p px hp
    exact ⟨r,rp,fun j hj => miss j (sub hj)⟩
  have leftin : left ⊆ Finset.Ico b (b+u) := by
    intro j hj
    obtain ⟨hs,cut⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (bounded hs)).1,cut⟩
  have rightin : right ⊆ Finset.Ico (b+u) (b+u+v) := by
    intro j hj
    obtain ⟨hs,cut⟩ := Finset.mem_filter.mp hj
    have hi := (Finset.mem_Ico.mp (bounded hs)).2
    change j < b+(u+v) at hi
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have l : left.card ≤ m :=
    (exact_threshold.mp (Nat.le_refl (diameter x (m+1)))) b left leftin
      (restrict (fun _ h => (Finset.mem_filter.mp h).1))
  have r : right.card ≤ n :=
    (exact_threshold.mp (Nat.le_refl (diameter x (n+1)))) (b+u) right rightin
      (restrict (fun _ h => (Finset.mem_filter.mp h).1))
  have both : left.card+right.card=S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun j => j < b+u)
  omega

theorem full_superadditive (m n : ℕ) :
    minDiameter (m+1)+minDiameter (n+1) ≤ minDiameter (m+n+1) := by
  have h := clipped_superadditive (m+n+1) m n
  simpa only [equals_full (x := m+n+1) (k := m+1) (by omega),
    equals_full (x := m+n+1) (k := n+1) (by omega),equals_full (x := m+n+1) le_rfl] using h

/-- Each pair consists of an old cutoff and the size of its fresh-prime budget.
The bound holds without any ordering or disjointness hypothesis. To compare with a
physical fleet schedule one additionally bounds the sum of budgets by its distinct primes. -/
theorem schedule_bound (schedule : List (ℕ × ℕ)) :
    (schedule.map (fun e => diameter e.1 (e.2+1))).sum ≤
      minDiameter ((schedule.map Prod.snd).sum+1) := by
  induction schedule with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Nat.add_le_add (le_full e.1 (e.2+1)) ih).trans (full_superadditive _ _)

#print axioms cutoff_mono
#print axioms le_full
#print axioms clipped_superadditive
#print axioms full_superadditive
#print axioms schedule_bound

end WheelClipped
