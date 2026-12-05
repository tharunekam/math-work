import TriangleLists

namespace W64.PairPalette

open Finset

/-- Extend distinct list representatives from the subtype of pairs to a
total, proper coloring on those pairs. -/
theorem total_listed_of_sdr {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (sdr : ∃ f : P → Fin n, Function.Injective f ∧ ∀ a : P, f a ∈ supportList H c a.val) :
    ∃ g : Finset (Fin n) → Fin n, (∀ a ∈ P, g a ∈ supportList H c a) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b := by
  classical
  obtain ⟨f, injective, allowed⟩ := sdr
  let g (a : Finset (Fin n)) := if h : a ∈ P then f ⟨a, h⟩ else c ∅
  refine ⟨g, ?_, ?_⟩
  · intro a ha
    simpa only [g, dif_pos ha] using allowed ⟨a, ha⟩
  · intro a ha b hb ne _ same
    have eq : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by simpa only [g, dif_pos ha, dif_pos hb] using same
    exact ne (congrArg Subtype.val (injective eq))

/-- Assemble a proper coloring from the given colors on the heavy supports
and any proper coloring of the pairs respecting the available lists. -/
theorem assemble_listed_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ a ∈ P, a.card = 2)
    (large : ∀ a ∈ H, 3 ≤ a.card) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (g : Finset (Fin n) → Fin n) (listed : ∀ a ∈ P, g a ∈ supportList H c a)
    (proper : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b) :
    ∃ color : Finset (Fin n) → Fin n, (∀ a ∈ H, color a = c a) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → color a ≠ color b := by
  classical
  have separate (a) (hh : a ∈ H) : a ∉ P := by
    intro hp
    have small := pair a hp
    have big := large a hh
    omega
  have cross (a) (ha : a ∈ P) (B) (hB : B ∈ H) (hit : (a ∩ B).Nonempty) : g a ≠ c B := by
    intro eq
    exact (not_mem_supportList_iff.mpr ⟨B, hB, hit, eq.symm⟩) (listed a ha)
  let color (a : Finset (Fin n)) := if a ∈ P then g a else c a
  refine ⟨color, fun a h => if_neg (separate a h), ?_⟩
  intro a ha b hb ne hit
  by_cases ap : a ∈ P
  · by_cases bp : b ∈ P
    · simpa only [color, if_pos ap, if_pos bp] using proper a ap b bp ne hit
    · have bh := (mem_union.mp hb).resolve_left bp
      simpa only [color, if_pos ap, if_neg bp] using cross a ap b bh hit
  · have ah := (mem_union.mp ha).resolve_left ap
    by_cases bp : b ∈ P
    · have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
      simpa only [color, if_neg ap, if_pos bp] using (cross b bp a ah rev).symm
    · have bh := (mem_union.mp hb).resolve_left bp
      have hne : c a ≠ c b := fun eq => ne (inj ah bh eq)
      simpa only [color, if_neg ap, if_neg bp] using hne

end W64.PairPalette
