module

public import Mathlib.Combinatorics.Hall.Finite
public import PrimeBitSlots

@[expose] public section

namespace PrimeWidth.Conditional59

open PrimeWidth.BitSlots

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

abbrev Row := ↥primes.toFinset

private def neighbors (first : Nat) (p : Row) : Finset Nat :=
  (Finset.range 111).filter (fun y => p.val ∣ first+y)

/-- The Hall cardinality statement for the seventeen rows gives a matching at every translate. -/
theorem match111 (uniform : ∀ (first : Nat) (keep : Nat → Bool),
    (primes.filter keep).length ≤
      (slots 111 (occupied 111 first (primes.filter keep) 0)).length) (first : Nat) : ∃ f : Row → Nat, Function.Injective f ∧
    ∀ p, f p < 111 ∧ p.val ∣ first + f p := by
  classical
  have hall : ∀ D : Finset Row, D.card ≤ (D.biUnion (neighbors first)).card := by
    intro D
    let dirs : Finset Nat := D.image Subtype.val
    let keep (p : Nat) := decide (p ∈ dirs)
    let ds := primes.filter keep
    let U := slots 111 (occupied 111 first ds 0)
    have selected (p : Nat) : p ∈ ds ↔ p ∈ dirs := by
      change p ∈ primes.filter (fun z => decide (z ∈ dirs)) ↔ p ∈ dirs
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · exact And.right
      · intro hp
        obtain ⟨q, _, same⟩ := Finset.mem_image.mp hp
        exact ⟨same ▸ List.mem_toFinset.mp q.property, hp⟩
    have dsEq : ds.toFinset = dirs := Finset.ext (fun p => List.mem_toFinset.trans (selected p))
    have dsNodup : ds.Nodup :=
      List.Nodup.sublist List.filter_sublist (by decide : primes.Nodup)
    have count : ds.length = D.card := by
      rw [← List.toFinset_card_of_nodup dsNodup, dsEq]
      exact Finset.card_image_of_injective D Subtype.val_injective
    have unionEq : U.toFinset = D.biUnion (neighbors first) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hlim, d, hd, hit⟩ := (neighbor_spec 111 first y ds).mp (List.mem_toFinset.mp hy)
        obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp ((selected d).mp hd)
        have qhit : q.val ∣ first+y := by rw [eq]; exact hit
        exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlim, qhit⟩⟩
      · intro hy
        obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨hlim, hit⟩ := Finset.mem_filter.mp h
        have hd : q.val ∈ dirs := Finset.mem_image.mpr ⟨q, hq, rfl⟩
        exact List.mem_toFinset.mpr ((neighbor_spec 111 first y ds).mpr
          ⟨Finset.mem_range.mp hlim, q.val, (selected q.val).mpr hd, hit⟩)
    calc
      D.card = ds.length := count.symm
      _ ≤ U.length := uniform first keep
      _ = U.toFinset.card := (List.toFinset_card_of_nodup (slots_nodup _ _)).symm
      _ = _ := congrArg Finset.card unionEq
  obtain ⟨f, inj, all⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (neighbors first)).mp hall
  exact ⟨f, inj, fun p => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (all p)).1,
    (Finset.mem_filter.mp (all p)).2⟩⟩

#print axioms match111

end PrimeWidth.Conditional59
