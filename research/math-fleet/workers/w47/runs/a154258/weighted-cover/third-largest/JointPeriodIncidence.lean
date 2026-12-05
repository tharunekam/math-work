prelude
import JointPeriodCapacity

namespace A154258.PeriodBound

private theorem sum_of_measures (ps : List Nat) (f g : Nat → Nat) :
    (ps.map (fun p => f p + g p)).sum = (ps.map f).sum + (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_mono_on (ps : List Nat) (f g : Nat → Nat)
    (h : ∀ p ∈ ps, f p ≤ g p) : (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := h p (by simp)
    have r := ih (fun t ht => h t (by simp [ht]))
    exact Nat.add_le_add a r

/-- A covered finite list contributes at least its length to the incidence
sum. Multiplicities, overlaps, and repeated points or representatives are allowed. -/
theorem length_le_incidence (ps points : List Nat) (incidence : Nat → Nat → Nat)
    (h : ∀ j ∈ points, 1 ≤ (ps.map (fun p => incidence p j)).sum) :
    points.length ≤ (ps.map (fun p => (points.map (incidence p)).sum)).sum := by
  induction points with
  | nil => simp
  | cons j js ih =>
    have hj := h j (by simp)
    have hr := ih (fun t ht => h t (by simp [ht]))
    change js.length + 1 ≤ (ps.map (fun p => incidence p j + (js.map (incidence p)).sum)).sum
    rw [sum_of_measures]
    omega

/-- Pointwise coverage with a per-period multiplicity bound on each
surviving fiber implies the joint period bounds for the complete list. -/
theorem joint_bounds_of_incidence {b stride : Nat} {periods : List Nat}
    (pos : ∀ p ∈ periods, 0 < p)
    (coverage : ∀ chosen todo : List Nat, (chosen ++ todo).Perm periods → todo ≠ [] →
      ∃ (points : List Nat) (incidence : Nat → Nat → Nat),
        0 < points.length ∧
        (∀ j ∈ points, 1 ≤ (todo.map (fun p => incidence p j)).sum) ∧
        ∀ p ∈ todo, (points.map (incidence p)).sum ≤
          b * (points.length / (p / Nat.gcd (joint stride chosen) p))) :
    joint stride periods ≤ stride * growth b periods.length ∧
    joint stride periods ∣ stride * universal b periods.length := by
  apply joint_bounds_of_capacity pos
  intro chosen todo ht hn
  obtain ⟨points, incidence, hpts, cover, cap⟩ := coverage chosen todo ht hn
  exact ⟨points.length, hpts, Nat.le_trans (length_le_incidence todo points incidence cover)
    (sum_mono_on todo _ _ cap)⟩

#print axioms length_le_incidence
#print axioms joint_bounds_of_incidence

end A154258.PeriodBound
