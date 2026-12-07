import WilsonPolynomialSectors

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

theorem constant_mem {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) (c : ℂ) :
    MvPolynomial.C c ∈ sector B d := by
  constructor
  · apply (MvPolynomial.monomial_mem_restrictSupport ℂ).mpr
    left
    change Finsupp.weight (fun i : B.Key => i.1+2) 0 ≤ d
    simp
  · intro u A
    change (B.eval _) (algebraMap ℂ B.Pol c) = (B.eval _) (algebraMap ℂ B.Pol c)
    simp only [AlgHom.commutes]

theorem mul_mem_sector {g : GaugeGroup} (B : Maxwell.Coordinates g) {a b : ℕ}
    {p q : B.Pol} (hp : p ∈ sector B a) (hq : q ∈ sector B b) : p*q ∈ sector B (a+b) := by
  classical
  constructor
  · apply (MvPolynomial.mem_restrictSupport_iff ℂ).mpr
    intro s hs
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
    have wi : Finsupp.weight (fun k : B.Key => k.1+2) i ≤ a :=
      (MvPolynomial.mem_restrictSupport_iff ℂ).mp hp.1 hi
    have wj : Finsupp.weight (fun k : B.Key => k.1+2) j ≤ b :=
      (MvPolynomial.mem_restrictSupport_iff ℂ).mp hq.1 hj
    change Finsupp.weight (fun k : B.Key => k.1+2) (i+j) ≤ a+b
    rw [map_add]
    exact add_le_add wi wj
  · intro u A
    simp only [map_mul,hp.2 u A,hq.2 u A]

theorem eq_constant_of_degree_le_one {g : GaugeGroup} (B : Maxwell.Coordinates g) {d : ℕ}
    (hd : d ≤ 1) {p : B.Pol} (hp : p ∈ sector B d) :
    p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  classical
  apply MvPolynomial.ext
  intro s
  by_cases zero : s = 0
  · subst s
    simp [MvPolynomial.constantCoeff_eq]
  · have absent : s ∉ p.support := by
      intro hs
      have hw : Finsupp.weight (fun i : B.Key => i.1+2) s ≤ d :=
        (MvPolynomial.mem_restrictSupport_iff ℂ).mp hp.1 hs
      apply zero
      ext i
      by_contra h
      change ¬ s i = 0 at h
      have hk := (Finsupp.le_weight_of_ne_zero' (fun i : B.Key => i.1+2) h).trans hw
      omega
    rw [MvPolynomial.notMem_support_iff.mp absent,MvPolynomial.coeff_C_of_ne_zero zero _]

noncomputable def lowSectorEquiv {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ)
    (hd : d ≤ 1) : sector B d ≃ₗ[ℂ] ℂ where
  toFun p := MvPolynomial.constantCoeff p.val
  invFun c := ⟨MvPolynomial.C c,constant_mem B d c⟩
  left_inv p := Subtype.ext (eq_constant_of_degree_le_one B hd p.property).symm
  right_inv := MvPolynomial.constantCoeff_C _
  map_add' p q := map_add MvPolynomial.constantCoeff p.val q.val
  map_smul' c p := MvPolynomial.constantCoeff_smul c p.val

theorem finrank_low {g : GaugeGroup} (B : Maxwell.Coordinates g) (d : ℕ) (hd : d ≤ 1) :
    Module.finrank ℂ (sector B d) = 1 := by
  simpa using (lowSectorEquiv B d hd).finrank_eq

end W9061591.MaxwellSectors
