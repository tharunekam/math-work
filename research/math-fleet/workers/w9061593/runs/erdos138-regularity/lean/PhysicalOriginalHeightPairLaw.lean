import FrozenOriginalPlanarBoxLaws

open E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- A local affine law in the actual index of a nonzero progression is
one affine law in the original field height, simultaneously on every
retained height. Its coefficient is the actual row increment divided
by the actual physical stride. -/
theorem original_affine_height_coordinates {K I : Type*} [Field K] (K₀ : ℕ)
    (y q : K) (qn : q≠0) (J : Finset (Fin K₀)) (F : K → (I → K)) (B V : I → K)
    (row : ∀ j ∈ J, F (y+j.val • q)=B+j.val • V) :
    ∃ c m : I → K, (∀ i, m i=V i/q) ∧ ∀ j ∈ J, ∀ i,
      F (y+j.val • q) i=c i+(y+j.val • q)*m i := by
  refine ⟨fun i => B i-y*(V i/q),fun i => V i/q,fun _ => rfl,?_⟩
  intro j hj i
  rw [row j hj]
  change B i+j.val • V i=B i-y*(V i/q)+(y+j.val • q)*(V i/q)
  simp only [nsmul_eq_mul]
  have inverse : q*(V i/q)=V i := by rw [mul_comm,div_mul_cancel₀ _ qn]
  rw [add_mul,mul_assoc,inverse]
  ring

/-- Two distinct marked height indices in an injective original
progression give the two different original ordinates used by the
registered reconstruction. -/
theorem distinct_original_height_pair {p K : ℕ} [Fact p.Prime] (fit : K≤p)
    (y q : ZMod p) (qn : q≠0) (j k : Fin K) (distinct : j≠k) :
    y+k.val • q ≠ y+j.val • q := by
  intro eq
  have same : (k.val:ZMod p)=(j.val:ZMod p) := mul_right_cancel₀ qn (by
    simpa only [nsmul_eq_mul] using add_left_cancel eq)
  have e := congrArg ZMod.val same
  rw [ZMod.val_natCast_of_lt (k.isLt.trans_le fit),ZMod.val_natCast_of_lt (j.isLt.trans_le fit)] at e
  exact distinct (Fin.ext e.symm)

end E138Regularity.PhysicalProbeSampling
