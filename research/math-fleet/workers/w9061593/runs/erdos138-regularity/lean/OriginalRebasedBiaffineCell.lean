import OriginalPairedHeightInterpolation
import StraightenAllRebasedOriginalPairs

namespace E138Regularity.PhysicalProbeSampling

/-- The endpoint model on one rebased block upgrades inherited full
vertical row laws to a vector-valued biaffine model in the original
field. The auxiliary prime indexes the horizontal block only.
Neither defining height needs to remain in the final height subcell. -/
theorem original_rebased_biaffine_cell {p P L W : ℕ} [Fact p.Prime] [NeZero P]
    {G I : Type*} [AddCommGroup G] (F : G → Fin W → I → ZMod p)
    (a q : G) (x : Fin L → ZMod P) (s t : Fin W) (distinct : s≠t) (verticalFits : W≤p)
    (marks : Set (Fin L × Fin W)) (D : Finset (ZMod P))
    (paired : ∀ j h, (j,h) ∈ marks → x j ∈ D)
    (row : ∀ j h, (j,h) ∈ marks → ∃ c m : I → ZMod p, ∀ i,
      F (a+(x j).val • q) h i=c i+(h.val:ZMod p)*m i ∧
      F (a+(x j).val • q) s i=c i+(s.val:ZMod p)*m i ∧
      F (a+(x j).val • q) t i=c i+(t.val:ZMod p)*m i)
    (c₀ e₀ c₁ e₁ : I → ZMod p)
    (models : ∀ j, x j ∈ D → F (a+(x j).val • q) s=c₀+j.val • e₀ ∧
      F (a+(x j).val • q) t=c₁+j.val • e₁) :
    ∃ A B C E : I → ZMod p, ∀ j h, (j,h) ∈ marks → ∀ i,
      F (a+(x j).val • q) h i=A i+(j.val:ZMod p)*B i+(h.val:ZMod p)*C i+
        ((j.val:ZMod p)*(h.val:ZMod p))*E i := by
  have difference : (t.val:ZMod p)≠(s.val:ZMod p) := by
    intro eq
    have cast := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (t.isLt.trans_le verticalFits),
      ZMod.val_natCast_of_lt (s.isLt.trans_le verticalFits)] at cast
    exact distinct (Fin.ext cast.symm)
  apply original_paired_height_interpolation_on (fun j => F (a+(x j).val • q))
    (fun j => (j.val:ZMod p)) (fun h => (h.val:ZMod p)) marks s t difference c₀ e₀ c₁ e₁ row
  · intro j h hm i
    have law := congrFun (models j (paired j h hm)).1 i
    simpa only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] using law
  · intro j h hm i
    have law := congrFun (models j (paired j h hm)).2 i
    simpa only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] using law

end E138Regularity.PhysicalProbeSampling
