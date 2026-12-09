prelude
import Support26407FreeGrid
import Support26407FreePhysical
import Support26407FreeCeilings

namespace Support26407FreeApplication
open Force8191Euler Support26407PackingMass Support26407PackingCosts
open Support26407ForestPhysical Support26407FreePhysical Support26407FreeGrid
open Support26407FreeCeilings

/-- Total exterior charge for any subfamily of the actual anchor-free chains. -/
theorem off_box {outside anchors : List Nat} {free : List (List Nat)}
    {paid : List (Nat × List Nat)} (physical : PhysicalChains outside anchors free paid)
    (distinct : outside.Nodup) (large : ∀ p ∈ outside, 2 < p)
    (group : List (List Nat)) (included : group.Sublist free) (coords : Nat → Nat × Nat)
    (rep : ∀ q ∈ heads group, q+1 = 2^(coords q).1 * 41^(coords q).2)
    (positive : ∀ c ∈ group, 1 ≤ (coords (c.headD 0)).1)
    (beyond : ∀ c ∈ group, 52 < (coords (c.headD 0)).1 ∨ 10 ≤ (coords (c.headD 0)).2) :
    mass (cost outside) group.flatten ≤ 1217*denominator outside := by
  let a := fun c : List Nat => (coords (c.headD 0)).1
  let b := fun c : List Nat => (coords (c.headD 0)).2
  obtain ⟨nd,cap⟩ := subfamily_cells physical distinct large group included coords rep
  rw [← mass_flatten]
  exact partition_exterior group a b (mass (cost outside)) _ positive beyond (by
    intro ys sub i j lower
    exact grid_bound ys a b _ i j (4*L*denominator outside)
      ((sub.map (fun c => coords (c.headD 0))).nodup nd) lower
      (fun c hc => cap c (sub.subset hc)))

private theorem heads_mono {cs ds : List (List Nat)} (h : cs.Sublist ds) :
    (heads cs).Sublist (heads ds) := by
  induction h with
  | slnil => exact .slnil
  | cons c _ ih => cases c with
    | nil => exact ih
    | cons q _ => exact .cons q ih
  | cons_cons c _ ih => cases c with
    | nil => exact ih
    | cons q _ => exact .cons_cons q ih

def inBox (coords : Nat → Nat × Nat) (c : List Nat) : Bool :=
  decide ((coords (c.headD 0)).1 ≤ 52 ∧ (coords (c.headD 0)).2 < 10)

/-- Leaves inside the finite sieve rectangle retain their exact mass. Every
other leaf is covered by the two aggregate ceilings in the published search. -/
theorem free_with_finite_remainder {outside anchors : List Nat} {free : List (List Nat)}
    {paid : List (Nat × List Nat)} (physical : PhysicalChains outside anchors free paid)
    (distinct : outside.Nodup) (large : ∀ p ∈ outside, 2 < p) (coords : Nat → Nat × Nat)
    (rep : ∀ q ∈ heads free, q+1 = 2^(coords q).1 * 41^(coords q).2)
    (positive : ∀ c ∈ free, 1 ≤ (coords (c.headD 0)).1) :
    mass (cost outside) free.flatten ≤
      mass (cost outside) (free.filter (inBox coords)).flatten + 1217*denominator outside := by
  let tail := free.filter (fun c => !(inBox coords c))
  have sub : tail.Sublist free := List.filter_sublist
  have paidTail := off_box physical distinct large tail sub coords
    (fun q h => rep q ((heads_mono sub).subset h))
    (fun c hc => positive c (sub.subset hc)) (by
      intro c hc
      have h := (List.mem_filter.mp hc).2
      simpa [inBox] using h)
  have order := ((List.filter_append_perm (inBox coords) free).flatten.map (cost outside)).sum_nat
  change _ ≤ _ + _
  calc
    _ = mass (cost outside) (((free.filter (inBox coords)) ++ tail).flatten) := order.symm
    _ = mass (cost outside) (free.filter (inBox coords)).flatten + mass (cost outside) tail.flatten := by simp [mass]
    _ ≤ _ := Nat.add_le_add_left paidTail _

private theorem actual_head {q : Nat} {later : List Nat} (cs : List (List Nat))
    (hc : q::later ∈ cs) : q ∈ heads cs := by
  induction cs with
  | nil => simp at hc
  | cons c cs ih =>
    rcases List.mem_cons.mp hc with eq | tail
    · cases eq
      exact List.mem_cons_self ..
    · cases c with
      | nil => exact ih tail
      | cons _ _ => exact List.mem_cons_of_mem _ (ih tail)

/-- A factorization witness for each actual anchor-free leaf suffices. Oddness
of the vertices forces the positive binary exponent. -/
theorem from_leaf_factorizations {outside anchors : List Nat} {free : List (List Nat)}
    {paid : List (Nat × List Nat)} (physical : PhysicalChains outside anchors free paid)
    (distinct : outside.Nodup) (large : ∀ p ∈ outside, 2 < p)
    (odd : ∀ p ∈ outside, p % 2 = 1)
    (factor : ∀ q ∈ heads free, ∃ a b : Nat, q+1 = 2^a*41^b) :
    ∃ coords : Nat → Nat × Nat, (∀ q ∈ heads free, q+1 = 2^(coords q).1*41^(coords q).2) ∧
      mass (cost outside) free.flatten ≤ mass (cost outside) (free.filter (inBox coords)).flatten
        + 1217 * denominator outside := by
  obtain ⟨coords,h⟩ := choose_coordinates (heads free) (fun _ _ _ => True) (by
    intro q hq
    obtain ⟨a,b,eq⟩ := factor q hq
    exact ⟨a,b,eq,trivial⟩)
  have rep := fun q hq => (h q hq).1
  refine ⟨coords,rep,free_with_finite_remainder physical distinct large coords rep ?_⟩
  intro c hc
  obtain ⟨q,later,rfl,_,_,_⟩ := physical.freePaths c hc
  change 1 ≤ (coords q).1
  have inside : q ∈ outside := physical.cover.mem_iff.mpr (List.mem_append_left _
    (List.mem_flatten.mpr ⟨q::later,hc,List.mem_cons_self ..⟩))
  have oq := odd q inside
  have eq := rep q (actual_head free hc)
  by_cases z : (coords q).1 = 0
  · rw [z, Nat.pow_zero, Nat.one_mul] at eq
    have powOdd : 41^(coords q).2 % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    rw [← eq] at powOdd
    omega
  · omega

#print axioms from_leaf_factorizations
#print axioms off_box
#print axioms free_with_finite_remainder
end Support26407FreeApplication
