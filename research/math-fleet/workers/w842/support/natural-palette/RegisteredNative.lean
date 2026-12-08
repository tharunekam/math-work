import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1
import NativeIntegration

namespace Erickson.EnumeratedPalette

open OMA.S_opg_exact_colorings_of_graphs

/-- An actually onto coloring of ordered pairs which is symmetric gives an
exact coloring of Sym2. The finite color set has the same cardinality as its
duplicate-free enumeration. -/
theorem not_P_of_avoiding {c m : ℕ} (h : Avoiding c m) : ¬ P c m := by
  classical
  obtain ⟨χ, symmetric, onto, avoids⟩ := h
  let col : Sym2 ℕ → Fin c := Sym2.lift ⟨χ, symmetric⟩
  have seen (T : Set ℕ) (k : Fin c) : k ∈ colorsOn col T ↔ Seen χ (fun i => i ∈ T) k := by
    simp only [colorsOn, Set.mem_setOf_eq, Seen, col, Sym2.lift_mk]
  have full : colorsOn col Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    exact (seen Set.univ k).mpr (onto k)
  intro hP
  obtain ⟨S, infinite, hm⟩ := hP col full
  have unbounded (n : ℕ) : ∃ j, n ≤ j ∧ j ∈ S := by
    by_contra missing
    apply infinite
    apply (Finset.range n).finite_toSet.subset
    intro j hj
    exact Finset.mem_range.mpr (lt_of_not_ge (fun ge => missing ⟨j, ge, hj⟩))
  let finite : (colorsOn col S).Finite := Set.toFinite _
  let colors := finite.toFinset
  have entries (k : Fin c) : Seen χ (fun i => i ∈ S) k ↔ k ∈ colors.toList :=
    (seen S k).symm.trans (finite.mem_toFinset.symm.trans Finset.mem_toList.symm)
  have bad := avoids (fun i => i ∈ S) unbounded colors.toList colors.nodup_toList entries
  exact bad ((Finset.length_toList colors).trans
    ((Set.ncard_eq_toFinset_card (colorsOn col S) finite).symm.trans hm))

theorem registered_gap_family {m k : ℕ} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) (hk : k < 336367) :
    ¬ P (m+(1292+1294*k)) m :=
  not_P_of_avoiding (gap_family lo hi hk)

theorem registered_gap405000000 {m : ℕ} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) :
    ¬ P (m+405000000) m :=
  not_P_of_avoiding (gap405000000 lo hi)

end Erickson.EnumeratedPalette
#print axioms Erickson.EnumeratedPalette.not_P_of_avoiding
#print axioms Erickson.EnumeratedPalette.registered_gap_family
#print axioms Erickson.EnumeratedPalette.registered_gap405000000
