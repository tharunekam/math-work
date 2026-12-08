prelude
import ExtendedSeed53Orders

namespace ExtendedSeed53Avoidance

private def multiplierProduct : List (Nat × Nat) → Nat
  | [] => 1
  | x :: xs => x.1 * multiplierProduct xs

private theorem product_pos (xs : List (Nat × Nat)) (positive : ∀ a ∈ xs, 0 < a.1) :
    0 < multiplierProduct xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    apply Nat.mul_pos (positive a (.head _))
    exact ih (fun x hx => positive x (.tail _ hx))

private theorem divides_product (xs : List (Nat × Nat)) {a : Nat × Nat} (mem : a ∈ xs) :
    a.1 ∣ multiplierProduct xs := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

set_option maxRecDepth 16000 in
private theorem greater_one (a : Nat × Nat) (mem : a ∈ ExtendedSeed53.seeds) : 1 < a.1 := by
  have computed : ExtendedSeed53.seeds.all (fun x => decide (1 < x.1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp computed a mem)

/-- For every bound there is a larger odd cofactor undetected by all 263 seeds. -/
theorem unbounded_avoiding_cofactors (bound : Nat) :
    ∃ t : Nat, bound < t ∧ t % 2 = 1 ∧
      ∀ d q : Nat, (d,q) ∈ ExtendedSeed53.seeds → ¬ q ∣ 53^(262144*t) + 1 := by
  let m := multiplierProduct ExtendedSeed53.seeds
  have positive : 0 < m := product_pos _ (fun a h => Nat.lt_trans (by decide) (greater_one a h))
  have lower : bound ≤ bound*m := Nat.le_mul_of_pos_right bound positive
  let t := 1 + 2*(bound*m)
  have odd : t % 2 = 1 := Nat.add_mul_mod_self_left 1 2 (bound*m)
  refine ⟨t, (by dsimp [t]; omega), odd, ?_⟩
  intro d q row hit
  have dm : d ∣ m := divides_product _ row
  have multiple : d ∣ 2*(bound*m) :=
    Nat.dvd_trans (Nat.dvd_trans dm (Nat.dvd_mul_left m bound)) (Nat.dvd_mul_left _ 2)
  have dt : d ∣ t := (ExtendedSeed53Orders.seed_iff_dvd_cofactor row t odd).mp hit
  have one : d ∣ 1 := (Nat.dvd_add_iff_left multiple).mpr dt
  exact Nat.not_le_of_gt (greater_one (d,q) row) (Nat.le_of_dvd (by decide) one)

end ExtendedSeed53Avoidance
