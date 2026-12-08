import SparseHeightRelations
import ActualModulusWords

namespace DenseSidon.MixedRadix.HeightTags

open ActualVolume (coords height primeLabel)

noncomputable def taggedSet : Set ℕ := word coords '' {p | coords.survives primeLabel p}

private theorem modulus_pos (j : ℕ) : 0<coords.q j := (primeModulus_spec j).1.pos

theorem word_injective {a b : ℕ} (ha : primeLabel a) (hb : primeLabel b)
    (eq : word coords a=word coords b) : a=b := by
  have q := collision_reflects coords modulus_pos (ActualVolume.valid ha) (ActualVolume.valid ha)
    (ActualVolume.valid hb) (ActualVolume.valid hb) (by rw [eq])
  exact ActualVolume.injective_words ha hb (by omega)

theorem taggedSet_sidon : IsSidon taggedSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  have old := collision_reflects coords modulus_pos (ActualVolume.valid ha.1) (ActualVolume.valid hb.1)
    (ActualVolume.valid hc.1) (ActualVolume.valid hd.1) eq
  rcases coords.survivors_sidon primeLabel ha hb hc hd old with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact Or.inl ⟨congrArg _ (ActualVolume.injective_words ha.1 hc.1 ac),
      congrArg _ (ActualVolume.injective_words hb.1 hd.1 bd)⟩
  · exact Or.inr ⟨congrArg _ (ActualVolume.injective_words ha.1 hd.1 ad),
      congrArg _ (ActualVolume.injective_words hb.1 hc.1 bc)⟩

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.taggedSet_sidon
