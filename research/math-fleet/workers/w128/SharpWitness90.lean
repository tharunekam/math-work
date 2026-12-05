import Std

/-!
# A 40-element subset of [1, 90] with no four-term arithmetic progression

The n = 90 row is from the sets compiled by Fausto A. C. Cariboni at
https://oeis.org/A003003/a003003_1.txt. The table attributes the values
for 53 ≤ n ≤ 112 to Z. Shao, F. Deng, M. Liang and X. Xu (2012).
-/

namespace FourAP90

def points : List Nat :=
  [1, 2, 3, 5, 6, 8, 9, 10, 15, 16, 17, 19, 30, 34, 35, 37, 38, 39,
   43, 45, 46, 48, 50, 63, 64, 66, 67, 68, 72, 74, 75, 77, 78, 79,
   83, 85, 86, 88, 89, 90]

theorem points_length : points.length = 40 := rfl

theorem points_nodup : points.Nodup := by decide

theorem points_bounds {x : Nat} (hx : x ∈ points) : 1 ≤ x ∧ x ≤ 90 := by
  have h : points.all (fun n => decide (1 ≤ n ∧ n ≤ 90)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private def avoids (a d : Nat) : Prop :=
  ¬(a ∈ points ∧ a + d ∈ points ∧ a + 2*d ∈ points ∧ a + 3*d ∈ points)

private instance (a d : Nat) : Decidable (avoids a d) := by
  unfold avoids
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
private theorem checked : ∀ a : Fin 91, ∀ d : Fin 30,
    0 < d.val → avoids a.val d.val := by decide +kernel

theorem points_free (a d : Nat) (hd : 0 < d) :
    ¬(a ∈ points ∧ a + d ∈ points ∧ a + 2*d ∈ points ∧ a + 3*d ∈ points) := by
  intro h
  have ha := points_bounds h.1
  have hl := points_bounds h.2.2.2
  exact checked ⟨a, by omega⟩ ⟨d, by omega⟩ hd h

end FourAP90
