import FiveCyclicClasses

namespace BealCM.FiveFibre

noncomputable def classReflect {k : Type*} [Field k] [CharP k 5] (c r i : k)
    (hr : r^5-r= -2*c) (hi : i^2= -1) : ClassGroup (CurveRing c)→*ClassGroup (CurveRing c) :=
  classEnd _ (tameReflect_injective c r i hr hi)

theorem class_tame_four {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k] (c r i : k)
    (hr : r^5-r= -2*c) (hi : i^2= -1) (D : ClassGroup (CurveRing c)) :
    let Q := classReflect c r i hr hi
    Q (Q (Q (Q D)))=D := by
  haveI := geometric_curve_dedekind c
  let φ := tameReflect c r i hr hi
  have hfour : φ.comp (φ.comp (φ.comp φ))=RingHom.id _ := by
    ext x : 1
    exact tameReflect_four c r i hr hi x
  simp only [classReflect,classEnd_comp]
  rw [hfour,classEnd_id]

theorem class_reverse {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k] (c r i : k)
    (hr : r^5-r= -2*c) (hi : i^2= -1) (D : ClassGroup (CurveRing c)) :
    let T := wildClassShift c 1
    let Q := classReflect c r i hr hi
    T (Q (T D))=Q D := by
  haveI := geometric_curve_dedekind c
  let φ := tameReflect c r i hr hi
  let τ := pullShift c 1
  have rev : τ.comp (φ.comp τ)=φ := by
    ext x : 1
    exact five_curve_reverse _ _ _ _ _ _ _ x
  simp only [wildClassShift,classReflect,classEnd_comp]
  rw [rev]

noncomputable def projectiveReflect {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    letI := geometric_curve_dedekind c
    ProjectivePicZero (CurveRing c) →* ProjectivePicZero (CurveRing c) := by
  haveI := geometric_curve_dedekind c
  let e := forgetInfinity (CurveRing c)
  exact e.symm.toMonoidHom.comp ((classReflect c r i hr hi).comp e.toMonoidHom)

theorem projective_inertia_identities {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    letI := geometric_curve_dedekind c
    let T := projectiveWildShift c 1
    let Q := projectiveReflect c r i hr hi
    ∀ x, T (T (T (T x)))*T (T (T x))*T (T x)*T x*x=1 ∧
      T (Q (T x))=Q x ∧ Q (Q (Q (Q x)))=x := by
  haveI := geometric_curve_dedekind c
  intro x
  let e := forgetInfinity (CurveRing c)
  refine ⟨e.injective ?_,e.injective ?_,e.injective ?_⟩
  · simpa [projectiveWildShift,e] using cyclic_five_class_identity c (e x)
  · simpa [projectiveWildShift,projectiveReflect,e] using class_reverse c r i hr hi (e x)
  · simpa [projectiveReflect,e] using class_tame_four c r i hr hi (e x)

#print axioms class_reverse
#print axioms projective_inertia_identities
end BealCM.FiveFibre
