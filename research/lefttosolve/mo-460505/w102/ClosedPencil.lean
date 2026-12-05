import HullPlane

namespace OMA.S_mo_460505.ClosedPencil

open PlaneIntersection

variable {S : Type} [Finite S] {L : Set (Set S)}

/-- A plane through a point outside a closed set meets that set in exactly the
line, provided their intersection contains the line. -/
theorem trace_eq_line (hL : IsLinearSpace L) (hb : IsBalanced L)
    {F Q A : Set S} (hF : IsClosed L F) (hQ : IsPlane L Q)
    {o : S} (hoQ : o ∈ Q) (hoF : o ∉ F)
    (hA : A ∈ L) (hAF : A ⊆ F) (hAQ : A ⊆ Q) : F ∩ Q = A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hL.1 A hA
  apply Set.Subset.antisymm _ (Set.subset_inter hAF hAQ)
  intro z hz
  by_contra hza
  have hxz : x ≠ z := fun e => hza (e ▸ hx)
  have hyz : y ≠ z := fun e => hza (e ▸ hy)
  have hn : ¬ Collinear L {x,y,z} := by
    rintro ⟨B, hB, hT⟩
    have he : B = A := (hL.2 x y hxy).unique
      ⟨hB, hT (by simp), hT (by simp)⟩ ⟨hA, hx, hy⟩
    exact hza (he ▸ hT (show z ∈ ({x,y,z} : Set S) by simp))
  let R := hull L {x,y,z}
  have hR : IsPlane L R := ⟨x,y,z,hxy,hxz,hyz,hn,rfl⟩
  have hRF : R ⊆ F := hull_subset_closed
    (Set.insert_subset (hAF hx) (Set.insert_subset (hAF hy)
      (Set.singleton_subset_iff.mpr hz.1))) hF
  have hRQ : R ⊆ Q := hull_subset_closed
    (Set.insert_subset (hAQ hx) (Set.insert_subset (hAQ hy)
      (Set.singleton_subset_iff.mpr hz.2))) (plane_isClosed hQ)
  have he : R = Q := Set.eq_of_subset_of_ncard_le hRQ (hb.2 Q R hQ hR).le
  exact hoF (hRF (he.symm ▸ hoQ))

/-- Project the lines of F through x to planes through the exterior joining line T. -/
theorem pencil_embedding (hL : IsLinearSpace L) (hb : IsBalanced L)
    {F T : Set S} (hF : IsClosed L F) {x o : S} (hxF : x ∈ F) (hoF : o ∉ F)
    (hT : T ∈ L) (hxT : x ∈ T) (hoT : o ∈ T) :
    Nonempty ({A : Set S // A ∈ L ∧ x ∈ A ∧ A ⊆ F} ↪
      {Q : Set S // IsPlane L Q ∧ T ⊆ Q}) := by
  classical
  let Source := {A : Set S // A ∈ L ∧ x ∈ A ∧ A ⊆ F}
  have hxo : x ≠ o := fun e => hoF (e ▸ hxF)
  have planes (A : Source) : ∃ Q : Set S, IsPlane L Q ∧ A.val ⊆ Q ∧ o ∈ Q :=
    (unique_plane_through_line_and_point hL hb A.property.1
      (fun ho => hoF (A.property.2.2 ho))).exists
  let lift (A : Source) : Set S := Classical.choose (planes A)
  have spec (A : Source) : IsPlane L (lift A) ∧ A.val ⊆ lift A ∧ o ∈ lift A :=
    Classical.choose_spec (planes A)
  have contains (A : Source) : T ⊆ lift A := (plane_isClosed (spec A).1) T hT
    x ((spec A).2.1 A.property.2.1) o (spec A).2.2 hxo hxT hoT
  have trace (A : Source) : F ∩ lift A = A.val := trace_eq_line hL hb hF (spec A).1
    (spec A).2.2 hoF A.property.1 A.property.2.2 (spec A).2.1
  refine ⟨⟨fun A => ⟨lift A, (spec A).1, contains A⟩, ?_⟩⟩
  intro A B hab
  apply Subtype.ext
  have he : lift A = lift B := congrArg Subtype.val hab
  exact (trace A).symm.trans ((congrArg (fun P : Set S => F ∩ P) he).trans (trace B))

#print axioms trace_eq_line
#print axioms pencil_embedding

end OMA.S_mo_460505.ClosedPencil
