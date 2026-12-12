import E128Session82f0.Compact.Data
import E128Session82f0.QPrototype.Definitions

set_option autoImplicit false

namespace E128Session82f0.Compact

/- This is only original q leaf3. The accepted Definitions module supplies
the literal conditional contract; the accepted Cell proof is not imported. -/
noncomputable def sourceFacet (r : Fin 28) (w : W) : ℝ := tab [E128Session82f0.QPrototype.f0, E128Session82f0.QPrototype.f1, E128Session82f0.QPrototype.f2, E128Session82f0.QPrototype.f3, E128Session82f0.QPrototype.f4, E128Session82f0.QPrototype.f5, E128Session82f0.QPrototype.f6, E128Session82f0.QPrototype.f7, E128Session82f0.QPrototype.f8, E128Session82f0.QPrototype.f9, E128Session82f0.QPrototype.f10, E128Session82f0.QPrototype.f11, E128Session82f0.QPrototype.f12, E128Session82f0.QPrototype.f13, E128Session82f0.QPrototype.f14, E128Session82f0.QPrototype.f15, E128Session82f0.QPrototype.f16, E128Session82f0.QPrototype.f17, E128Session82f0.QPrototype.f18, E128Session82f0.QPrototype.f19, E128Session82f0.QPrototype.f20, E128Session82f0.QPrototype.path0, E128Session82f0.QPrototype.path1, E128Session82f0.QPrototype.path2, E128Session82f0.QPrototype.path3, E128Session82f0.QPrototype.path4, E128Session82f0.QPrototype.path5, E128Session82f0.QPrototype.path6] r w

theorem leaf3_mass_eq (w : W) : mass w = E128Session82f0.QPrototype.mass w := by
  norm_num [mass, E128Session82f0.QPrototype.mass, Fin.sum_univ_succ, Fin.succ]; ring1!

theorem leaf3_energy_eq (w : W) : energy leaf3Graph w = E128Session82f0.QPrototype.energy w := by
  norm_num [energy, quad, leaf3Graph, leaf3Adj, tab, E128Session82f0.QPrototype.energy, Fin.sum_univ_succ, Fin.succ, Fin.val_zero, Fin.val_one]; ring1!

theorem leaf3_normal_eq (r : Fin 28) (w : W) :
    lin (leaf3System.normal r) w = 40 * sourceFacet r w := by
  fin_cases r <;> norm_num [sourceFacet, leaf3System, LinearSystem.normal, affine40, tab, lin, mass, E128Session82f0.QPrototype.mass, Fin.sum_univ_succ, Fin.succ, Fin.val_zero, Fin.val_one, E128Session82f0.QPrototype.f0, E128Session82f0.QPrototype.f1, E128Session82f0.QPrototype.f2, E128Session82f0.QPrototype.f3, E128Session82f0.QPrototype.f4, E128Session82f0.QPrototype.f5, E128Session82f0.QPrototype.f6, E128Session82f0.QPrototype.f7, E128Session82f0.QPrototype.f8, E128Session82f0.QPrototype.f9, E128Session82f0.QPrototype.f10, E128Session82f0.QPrototype.f11, E128Session82f0.QPrototype.f12, E128Session82f0.QPrototype.f13, E128Session82f0.QPrototype.f14, E128Session82f0.QPrototype.f15, E128Session82f0.QPrototype.f16, E128Session82f0.QPrototype.f17, E128Session82f0.QPrototype.f18, E128Session82f0.QPrototype.f19, E128Session82f0.QPrototype.f20, E128Session82f0.QPrototype.path0, E128Session82f0.QPrototype.path1, E128Session82f0.QPrototype.path2, E128Session82f0.QPrototype.path3, E128Session82f0.QPrototype.path4, E128Session82f0.QPrototype.path5, E128Session82f0.QPrototype.path6] <;> ring1!

theorem leaf3 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ E128Session82f0.QPrototype.f0 w)
    (h14 : 0 ≤ E128Session82f0.QPrototype.f1 w)
    (h15 : 0 ≤ E128Session82f0.QPrototype.f2 w)
    (h16 : 0 ≤ E128Session82f0.QPrototype.f3 w)
    (h17 : 0 ≤ E128Session82f0.QPrototype.f4 w)
    (h18 : 0 ≤ E128Session82f0.QPrototype.f5 w)
    (h19 : 0 ≤ E128Session82f0.QPrototype.f6 w)
    (h20 : 0 ≤ E128Session82f0.QPrototype.f7 w)
    (h21 : 0 ≤ E128Session82f0.QPrototype.f8 w)
    (h22 : 0 ≤ E128Session82f0.QPrototype.f9 w)
    (h23 : 0 ≤ E128Session82f0.QPrototype.f10 w)
    (h24 : 0 ≤ E128Session82f0.QPrototype.f11 w)
    (h25 : 0 ≤ E128Session82f0.QPrototype.f12 w)
    (h26 : 0 ≤ E128Session82f0.QPrototype.f13 w)
    (h27 : 0 ≤ E128Session82f0.QPrototype.f14 w)
    (h28 : 0 ≤ E128Session82f0.QPrototype.f15 w)
    (h29 : 0 ≤ E128Session82f0.QPrototype.f16 w)
    (h30 : 0 ≤ E128Session82f0.QPrototype.f17 w)
    (h31 : 0 ≤ E128Session82f0.QPrototype.f18 w)
    (h32 : 0 ≤ E128Session82f0.QPrototype.f19 w)
    (h33 : 0 ≤ E128Session82f0.QPrototype.f20 w)
    (h34 : 0 ≤ E128Session82f0.QPrototype.path0 w)
    (h35 : 0 ≤ E128Session82f0.QPrototype.path1 w)
    (h36 : 0 ≤ E128Session82f0.QPrototype.path2 w)
    (h37 : 0 ≤ E128Session82f0.QPrototype.path3 w)
    (h38 : 0 ≤ E128Session82f0.QPrototype.path4 w)
    (h39 : 0 ≤ E128Session82f0.QPrototype.path5 w)
    (h40 : 0 ≤ E128Session82f0.QPrototype.path6 w) : E128Session82f0.QPrototype.Good w := by
  have hsource : ∀ r : Fin 28, 0 ≤ sourceFacet r w := by
    intro r
    fin_cases r
    · simpa [sourceFacet, tab] using h13
    · simpa [sourceFacet, tab] using h14
    · simpa [sourceFacet, tab] using h15
    · simpa [sourceFacet, tab] using h16
    · simpa [sourceFacet, tab] using h17
    · simpa [sourceFacet, tab] using h18
    · simpa [sourceFacet, tab] using h19
    · simpa [sourceFacet, tab] using h20
    · simpa [sourceFacet, tab] using h21
    · simpa [sourceFacet, tab] using h22
    · simpa [sourceFacet, tab] using h23
    · simpa [sourceFacet, tab] using h24
    · simpa [sourceFacet, tab] using h25
    · simpa [sourceFacet, tab] using h26
    · simpa [sourceFacet, tab] using h27
    · simpa [sourceFacet, tab] using h28
    · simpa [sourceFacet, tab] using h29
    · simpa [sourceFacet, tab] using h30
    · simpa [sourceFacet, tab] using h31
    · simpa [sourceFacet, tab] using h32
    · simpa [sourceFacet, tab] using h33
    · simpa [sourceFacet, tab] using h34
    · simpa [sourceFacet, tab] using h35
    · simpa [sourceFacet, tab] using h36
    · simpa [sourceFacet, tab] using h37
    · simpa [sourceFacet, tab] using h38
    · simpa [sourceFacet, tab] using h39
    · simpa [sourceFacet, tab] using h40
  have hs : leaf3System.Holds w := by
    intro r
    rw [leaf3_normal_eq]
    exact mul_nonneg (by norm_num) (hsource r)
  obtain ⟨t, hcap, hmass, henergy⟩ := leaf_sound leaf3System leaf3Graph leaf3Data leaf3_checked w hw hs
  refine ⟨t, hcap, ?_, ?_⟩
  · simpa only [leaf3_mass_eq] using hmass
  · simpa only [leaf3_energy_eq, leaf3_mass_eq] using henergy

end E128Session82f0.Compact
