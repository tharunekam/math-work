import FiniteBaseCount
import HorizontalCRT

namespace Erdos203Work.PeriodicDiagonal

def liftedBlock (b : Fin 45) : ℕ :=
  ((List.range 16).map fun j =>
    ((List.range 720).map fun k =>
      (List.range 253).countP (fun t => baseHit k (16*b.val+j) || extraHit t)).sum).sum

private theorem weighted_count {α : Type*} (xs : List α) (hit : α → Bool) :
    (xs.map (fun k => (List.range 253).countP (fun t => hit k || extraHit t))).sum =
      220 * xs.countP hit + 33 * xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    rw [List.map_cons, List.sum_cons, ih, lift_multiplicity]
    cases h : hit k <;> simp [List.countP_cons, h] <;> omega

private theorem sum_linear {α : Type*} (xs : List α) (f : α → ℕ) (a c : ℕ) :
    (xs.map (fun x => a * f x + c)).sum = a * (xs.map f).sum + c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_succ]
    omega

private theorem fold_map_sum {α : Type*} (xs : List α) (f : α → ℕ) (z : ℕ) :
    xs.foldl (fun a x => a + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem lift_generic {α β : Type*} (js : List α) (ks : List β) (good : α → β → Bool) :
    (js.map (fun j => (ks.map (fun k => (List.range 253).countP
      (fun t => good j k || extraHit t))).sum)).sum =
    220 * js.foldl (fun n j => n + ks.countP (good j)) 0 + 33 * ks.length * js.length := by
  have he : js.map (fun j => (ks.map (fun k => (List.range 253).countP
      (fun t => good j k || extraHit t))).sum) =
      js.map (fun j => 220 * ks.countP (good j) + 33 * ks.length) :=
    List.map_congr_left (fun j _ => weighted_count ks (good j))
  rw [he, sum_linear, fold_map_sum, Nat.zero_add]

theorem liftedBlock_eval (b : Fin 45) :
    liftedBlock b = 220 * blockCount b + 33 * 720 * 16 := by
  simpa only [List.length_range] using
    lift_generic (List.range 16) (List.range 720) (fun j k => baseHit k (16*b.val+j))

private theorem total_linear {ι : Type*} [Fintype ι] (f g : ι → ℕ) (a c s : ℕ)
    (h : ∀ i, g i = a*f i+c) (hs : (∑ i, f i) = s) :
    (∑ i, g i) = a*s + Fintype.card ι*c := by
  calc
    _ = ∑ i, (a*f i+c) := Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp

/-- An exact count of covered coordinates before the disjoint horizontal CRT lift. -/
theorem disjoint_lift_count : (∑ b : Fin 45, liftedBlock b) = 87721920 :=
  total_linear blockCount liftedBlock 220 (33*720*16) 320976 liftedBlock_eval base_count_exact

end Erdos203Work.PeriodicDiagonal
