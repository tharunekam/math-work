import W96PrescribedPrefix
import W96RangeCount
import W96CountTransfer

/-! Prescribing any finite Sidon prefix preserves at least half of the original
critical lower density. The count and normalization are those of Erdős 1191(i). -/

namespace W96DensityAfterPrefix

open Set Filter

/-- Critical lower density of the positive marks of an increasing natural sequence. -/
noncomputable def lowerDensity (a : ℕ → ℕ) : ENNReal :=
  liminf (fun x => ENNReal.ofReal (W96CountTransfer.critical
    (fun n => (range a ∩ Icc 1 n).ncard) x)) atTop

/-- The conclusion also applies to zero and infinite critical lower densities. -/
theorem prescribe_with_half_density {l : ℕ} (p : Fin l → ℕ)
    (hp : StrictMono p) (hs : IsSidon (range p)) {a : ℕ → ℕ}
    (ha : StrictMono a) (hA : IsSidon (range a)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ IsSidon (range b) ∧
      (∀ i : Fin l, b i.val = p i) ∧ lowerDensity a / 2 ≤ lowerDensity b := by
  obtain ⟨b, q, C, hb, hB, hfirst, tail⟩ := W96PrescribedPrefix.embed_after_prefix p hp hs ha hA
  refine ⟨b, hb, hB, hfirst, ?_⟩
  exact W96CountTransfer.half_liminf_le (W96CountTransfer.count_monotone (range b))
    (W96CountTransfer.range_count_tendsto hb)
    (Filter.Eventually.of_forall (W96RangeCount.count_transfer_affine ha hb tail))

end W96DensityAfterPrefix
