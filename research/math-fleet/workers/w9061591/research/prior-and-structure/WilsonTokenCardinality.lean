import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace W9061591.WilsonReconstruction
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

theorem degrees_surjective {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (R : T.Reconstructed) : Function.Surjective (fun v : C.Token => (T.project v).1) := by
  intro n
  obtain ⟨v,hv⟩ := R.represents (⟨n,0⟩ : T.Tag)
  exact ⟨v,congrArg Sigma.fst hv⟩

theorem complex_token_embedding {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (R : T.Reconstructed) : Nonempty (ℂ ↪ C.Token) := by
  classical
  obtain ⟨a,f,active⟩ := R.acts
  let tagged := fun c : ℂ => (⟨a.1,c • a.2⟩ : T.Tag)
  choose token property using fun c : ℂ => R.represents (tagged c)
  let op := fun v : C.Token => T.theory.fields.field (T.toLabel (T.project v).1 (T.project v).2) f
  have image (c : ℂ) : op (token c) = c • T.theory.fields.field (T.toLabel a.1 a.2) f := by
    dsimp only [op]
    rw [property]
    simp [tagged]
  refine ⟨⟨token,?_⟩⟩
  intro c d eq
  have same := congrArg op eq
  rw [image,image] at same
  have vanish : (c-d) • T.theory.fields.field (T.toLabel a.1 a.2) f = 0 := by rw [sub_smul,same,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp vanish).resolve_right active)

end W9061591.WilsonReconstruction
