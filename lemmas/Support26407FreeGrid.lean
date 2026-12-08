prelude
import Support53791TailGeometry
import Init.Data.List.Perm
import Init.Data.List.Erase
import Init.Data.List.Range
import Init.Data.List.Nat.Sum

/-! A two-dimensional geometric bound on finitely many distinct exponent
pairs. The input need not be ordered or rectangular. No rounding is applied
to an individual supplied weight. -/
namespace Support26407FreeGrid
open Erdos1052.Support53791.Tail

private theorem range_order (start len : Nat) : From id start (List.range' start len) := by
  induction len generalizing start with
  | zero => trivial
  | succ n ih => exact ⟨Nat.le_refl _, ih (start+1)⟩

private theorem map_sum_le_grid {α : Type u} (key : α → Nat × Nat) (cost : α → Nat)
    (cell : Nat × Nat → Nat) (xs : List α) (grid : List (Nat × Nat))
    (distinct : (xs.map key).Nodup) (inside : xs.map key ⊆ grid)
    (small : ∀ x ∈ xs, cost x ≤ cell (key x)) :
    (xs.map cost).sum ≤ (grid.map cell).sum := by
  induction xs generalizing grid with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have existsCell : key x ∈ grid := inside (List.mem_cons_self ..)
    have rest : xs.map key ⊆ grid.erase (key x) := by
      intro p hp
      have ne : p ≠ key x := fun eq => fresh (eq ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (inside (List.mem_cons_of_mem _ hp))
    have remaining := ih (grid.erase (key x)) tail rest
      (fun y hy => small y (List.mem_cons_of_mem _ hy))
    have split := ((List.perm_cons_erase existsCell).map cell).sum_nat
    rw [split]
    exact Nat.add_le_add (small x (List.mem_cons_self ..)) remaining

private def rectangle (as bs : List Nat) : List (Nat × Nat) :=
  as.flatMap (fun a => bs.map (fun b => (a,b)))

private theorem rectangle_sum (as bs : List Nat) (cell : Nat × Nat → Nat) :
    ((rectangle as bs).map cell).sum = (as.map (fun a => (bs.map (fun b => cell (a,b))).sum)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [rectangle, List.flatMap_cons, List.map_append, List.sum_append_nat,
      List.map_map, Function.comp_def, List.map_cons, List.sum_cons] at *
    rw [ih]

private theorem power_low {R s lo len i : Nat} (hr : 0 < R)
    (mem : i ∈ List.range' lo len) : s*R^lo ≤ s*R^i :=
  Nat.mul_le_mul_left s (Nat.pow_le_pow_right hr (from_mem (range_order lo len) i mem))

private def cellCost (K : Nat) (ij : Nat × Nat) := K/(2^ij.1*41^ij.2)

private theorem dense_bound (a0 b0 na nb K : Nat) :
    (40*2^a0*41^b0)*(((rectangle (List.range' a0 na) (List.range' b0 nb)).map (cellCost K)).sum)
      ≤ 82*K := by
  let row (a : Nat) := ((List.range' b0 nb).map (fun b => cellCost K (a,b))).sum
  have inner (a : Nat) : (40*(2^a*41^b0))*row a ≤ 41*K := by
    apply geometric (index:=id) (R:=41) (s:=2^a) (floor:=2^a*41^b0) (by decide) (range_order b0 nb)
    · exact fun _ hb => power_low (by decide) hb
    · exact fun b _ => Nat.mul_div_le K (2^a*41^b)
  let scale := 40*41^b0
  have outerCap (a : Nat) (_ : a ∈ List.range' a0 na) : (scale*2^a)*row a ≤ 41*K := by
    calc
      _ = (40*(2^a*41^b0))*row a := by dsimp [scale]; ac_rfl
      _ ≤ _ := inner a
  have bound := geometric (index:=id) (R:=2) (s:=scale) (floor:=scale*2^a0)
    (by decide) (range_order a0 na) (fun _ h => power_low (by decide) h) outerCap
  rw [rectangle_sum]
  change (40*2^a0*41^b0)*((List.range' a0 na).map row).sum ≤ 82*K
  change (1*(scale*2^a0))*((List.range' a0 na).map row).sum ≤ 2*(41*K) at bound
  calc
    _ = (1*(scale*2^a0))*((List.range' a0 na).map row).sum := by dsimp [scale]; rw [Nat.one_mul]; ac_rfl
    _ ≤ 2*(41*K) := bound
    _ = _ := (Nat.mul_assoc 2 41 K).symm

private theorem value_le_sum {n : Nat} {xs : List Nat} (mem : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons h xs ih =>
    change n ≤ h+xs.sum
    rcases List.mem_cons.mp mem with eq | tail
    · omega
    · have := ih tail
      omega

private theorem in_interval (key : α → Nat) (xs : List α) (lo : Nat) (x : α)
    (hx : x ∈ xs) (low : lo ≤ key x) : key x ∈ List.range' lo ((xs.map key).sum+1) := by
  have high := value_le_sum (List.mem_map.mpr ⟨x,hx,rfl⟩ : key x ∈ xs.map key)
  apply List.mem_range'.mpr
  refine ⟨key x-lo, by omega, ?_⟩
  rw [Nat.one_mul]
  omega

/-- The finite sum over distinct cells is dominated by the product of the
binary and 41-adic geometric series. Each supplied cost is an integer charge
with an arbitrary common denominator absorbed into K. -/
theorem grid_bound {α : Type u} (xs : List α) (a b weight : α → Nat) (a0 b0 K : Nat)
    (distinct : (xs.map (fun x => (a x,b x))).Nodup)
    (lower : ∀ x ∈ xs, a0 ≤ a x ∧ b0 ≤ b x)
    (cap : ∀ x ∈ xs, (2^(a x)*41^(b x))*weight x ≤ K) :
    (40*2^a0*41^b0)*(xs.map weight).sum ≤ 82*K := by
  let as := List.range' a0 ((xs.map a).sum+1)
  let bs := List.range' b0 ((xs.map b).sum+1)
  have inside : xs.map (fun x => (a x,b x)) ⊆ rectangle as bs := by
    intro pair hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb⟩ := lower x hx
    exact List.mem_flatMap.mpr ⟨a x, in_interval a xs a0 x hx ha,
      List.mem_map.mpr ⟨b x, in_interval b xs b0 x hx hb, rfl⟩⟩
  have scaled (x : α) (hx : x ∈ xs) : weight x ≤ cellCost K (a x,b x) := by
    have pos : 0 < 2^(a x)*41^(b x) := Nat.mul_pos
      (Nat.pow_pos_iff.mpr (Or.inl (by decide))) (Nat.pow_pos_iff.mpr (Or.inl (by decide)))
    exact (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm ..) ▸ cap x hx)
  have bounded := map_sum_le_grid (fun x => (a x,b x)) weight (cellCost K) xs
    (rectangle as bs) distinct inside scaled
  exact Nat.le_trans (Nat.mul_le_mul_left _ bounded) (dense_bound a0 b0 _ _ K)

#print axioms grid_bound
end Support26407FreeGrid
