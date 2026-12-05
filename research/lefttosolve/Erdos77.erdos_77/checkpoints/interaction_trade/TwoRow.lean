import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Basic

namespace Erdos77TwoRow

/-- Five incident edges include three edges of one color. -/
private theorem five_edges (a b c d e : Bool) :
    (a = b ∧ b = c) ∨ (a = b ∧ b = d) ∨ (a = b ∧ b = e) ∨
    (a = c ∧ c = d) ∨ (a = c ∧ c = e) ∨ (a = d ∧ d = e) ∨
    (b = c ∧ c = d) ∨ (b = c ∧ c = e) ∨ (b = d ∧ d = e) ∨
    (c = d ∧ d = e) := by
  decide +revert

private theorem opposite_edges_eq (c x y z : Bool) (hx : c ≠ x)
    (hy : c ≠ y) (hz : c ≠ z) : x = y ∧ y = z := by
  cases c <;> cases x <;> cases y <;> cases z <;> simp_all

/-- On n numbered vertices, triangle avoidance bounds the order by five.
Only edges with increasing endpoints less than n are queried. -/
theorem triangle_avoider_order_le_five (n : Nat) (color : Nat → Nat → Bool)
    (avoid : ∀ i j k, i < j → j < k → k < n →
      ¬ (color i j = color i k ∧ color i k = color j k)) : n ≤ 5 := by
  by_cases hn : n ≤ 5
  · exact hn
  exfalso
  let p := color 0
  have bad (i j k : Nat) (hi : 0 < i) (hij : i < j) (hjk : j < k)
      (hk : k ≤ 5) (same : p i = p j ∧ p j = p k) : False := by
    have xy : p i ≠ color i j := fun h =>
      avoid 0 i j hi hij (by omega) ⟨same.1, same.1.symm.trans h⟩
    have xz : p i ≠ color i k := fun h =>
      avoid 0 i k hi (by omega) (by omega)
        ⟨same.1.trans same.2, (same.1.trans same.2).symm.trans h⟩
    have yz : p i ≠ color j k := fun h =>
      avoid 0 j k (by omega) hjk (by omega)
        ⟨same.2, (same.1.trans same.2).symm.trans h⟩
    exact avoid i j k hij hjk (by omega)
      (opposite_edges_eq (p i) (color i j) (color i k) (color j k) xy xz yz)
  rcases five_edges (p 1) (p 2) (p 3) (p 4) (p 5) with
    h | h | h | h | h | h | h | h | h | h
  · exact bad 1 2 3 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 1 2 4 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 1 2 5 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 1 3 4 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 1 3 5 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 1 4 5 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 2 3 4 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 2 3 5 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 2 4 5 (by decide) (by decide) (by decide) (by decide) h
  · exact bad 3 4 5 (by decide) (by decide) (by decide) (by decide) h

/-- A complete avoiding paint of the retained, old and new endpoints leaves
at most two old endpoints or at most two new endpoints. -/
theorem small_side_of_complete_paint (old new kept : Nat) (color : Nat → Nat → Bool)
    (avoid : ∀ i j k, i < j → j < k → k < old + new + kept →
      ¬ (color i j = color i k ∧ color i k = color j k)) :
    old + new + kept ≤ 5 ∧ (old ≤ 2 ∨ new ≤ 2) := by
  have bound := triangle_avoider_order_le_five (old + new + kept) color avoid
  omega

/-- Endpoint offsets are positive. The interaction factors may be signed. -/
def Represented {I J : Type*} (w : I → J → ℝ) : Prop :=
  ∃ (u f : I → ℝ) (v g : J → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
    ∀ i j, w i j = u i + v j + f i * g j

/-- A positive finite matrix with two rows has an exact one-interaction representation. -/
theorem two_rows {J : Type*} [Fintype J] (w : Bool → J → ℝ)
    (positive : ∀ i j, 0 < w i j) : Represented w := by
  classical
  by_cases nonempty : Nonempty J
  · obtain ⟨j₀⟩ := nonempty
    obtain ⟨j, _, least⟩ := Finset.exists_min_image (Finset.univ : Finset J) (w false)
      ⟨j₀, Finset.mem_univ j₀⟩
    let ε := w false j / 2
    have hε : 0 < ε := half_pos (positive false j)
    have hbelow (t : J) : ε < w false t :=
      (half_lt_self (positive false j)).trans_le (least t (Finset.mem_univ t))
    refine ⟨fun _ => ε, fun i => if i then 1 else 0,
      fun t => w false t - ε, fun t => w true t - w false t,
      fun _ => hε, fun t => sub_pos.mpr (hbelow t), ?_⟩
    intro i t
    rw [add_comm ε (w false t - ε), sub_add_cancel]
    cases i with
    | false => simp
    | true => simp [add_comm (w false t)]
  · exact ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0,
      fun _ => zero_lt_one, fun _ => zero_lt_one, fun _ j => (nonempty ⟨j⟩).elim⟩

/-- Padding handles one-row and empty-row matrices as well. -/
theorem at_most_two_rows {n : Nat} {J : Type*} [Fintype J] (hn : n ≤ 2)
    (w : Fin n → J → ℝ) (positive : ∀ i j, 0 < w i j) : Represented w := by
  classical
  let idx (b : Bool) : Nat := if b then 1 else 0
  let tag (i : Fin n) : Bool := decide (i.val = 1)
  have tag_correct (i : Fin n) : idx (tag i) = i.val := by
    by_cases h : i.val = 1
    · simp [idx, tag, h]
    · have hzero : i.val = 0 := by omega
      simp [idx, tag, h, hzero]
  let padded (b : Bool) (j : J) : ℝ := if h : idx b < n then w ⟨idx b, h⟩ j else 1
  have hpos (b : Bool) (j : J) : 0 < padded b j := by
    unfold padded
    split
    · exact positive _ _
    · exact zero_lt_one
  obtain ⟨u, f, v, g, hu, hv, hform⟩ := two_rows padded hpos
  refine ⟨fun i => u (tag i), fun i => f (tag i), v, g, fun i => hu (tag i), hv, ?_⟩
  intro i j
  have valid : idx (tag i) < n := by rw [tag_correct i]; exact i.isLt
  have hval : padded (tag i) j = w i j := by
    unfold padded
    rw [dif_pos valid]
    exact congrArg (fun t : Fin n => w t j) (Fin.ext (tag_correct i))
  exact hval.symm.trans (hform (tag i) j)

theorem of_transpose {I J : Type*} {w : I → J → ℝ}
    (h : Represented (fun j i => w i j)) : Represented w := by
  obtain ⟨u, f, v, g, hu, hv, hform⟩ := h
  refine ⟨v, g, u, f, hv, hu, ?_⟩
  intro i j
  simpa only [add_comm (u j) (v i), mul_comm (f j) (g i)] using hform j i

/-- Full triangle avoidance permits every positive interface cost matrix to be
reproduced by one interaction, on either orientation of the two clause colors. -/
theorem complete_paint_represents_costs (old new kept : Nat) (color : Nat → Nat → Bool)
    (avoid : ∀ i j k, i < j → j < k → k < old + new + kept →
      ¬ (color i j = color i k ∧ color i k = color j k))
    (w : Fin old → Fin new → ℝ) (positive : ∀ i j, 0 < w i j) : Represented w := by
  obtain ⟨_, h | h⟩ := small_side_of_complete_paint old new kept color avoid
  · exact at_most_two_rows h w positive
  · exact of_transpose (at_most_two_rows h (fun j i => w i j) (fun j i => positive i j))

/-- A feasible finite set contains a feasible subset that is inclusion-minimal
among all feasible sets. Any opposite-color avoidance passes to subsets. -/
theorem exists_minimal_feasible {P : Type*} (S : Finset P) (feasible : Finset P → Prop)
    (hS : feasible S) : ∃ H ⊆ S, feasible H ∧ ∀ T, feasible T → T ⊆ H → H = T := by
  classical
  let candidates := S.powerset.filter feasible
  have mem (T : Finset P) : T ∈ candidates ↔ T ⊆ S ∧ feasible T := by
    simp [candidates]
  obtain ⟨H, hH, least⟩ := Finset.exists_min_image candidates Finset.card
    ⟨S, (mem S).mpr ⟨Finset.Subset.rfl, hS⟩⟩
  obtain ⟨hHS, hfeas⟩ := (mem H).mp hH
  refine ⟨H, hHS, hfeas, ?_⟩
  intro T hT hTH
  exact (Finset.eq_of_subset_of_card_le hTH
    (least T ((mem T).mpr ⟨hTH.trans hHS, hT⟩))).symm

#print axioms triangle_avoider_order_le_five
#print axioms small_side_of_complete_paint
#print axioms two_rows
#print axioms at_most_two_rows
#print axioms of_transpose
#print axioms complete_paint_represents_costs
#print axioms exists_minimal_feasible

end Erdos77TwoRow
