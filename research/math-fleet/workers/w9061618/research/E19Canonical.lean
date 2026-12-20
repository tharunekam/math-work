import E19Incidence
import Init.Data.List.Perm

/-! Comparing multisets of point incidence signatures suffices to certify a
canonical representative of an ordered family of lines. -/
namespace E19Canonical

private theorem lift_perm {V K : Type} (code : V → K) {a b : List K} (perm : a.Perm b) :
    ∀ s : List V, s.map code = a → ∃ t : List V, s.Perm t ∧ t.map code = b := by
  induction perm with
  | nil =>
    intro s eq
    exact ⟨s,List.Perm.refl _,eq⟩
  | cons k p ih =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x rest =>
      obtain ⟨h,tail⟩ := List.cons.inj eq
      obtain ⟨t,pt,et⟩ := ih rest tail
      exact ⟨x :: t,pt.cons x,by simp [h,et]⟩
  | swap k l rest =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x s =>
      cases s with
      | nil => simp at eq
      | cons y tail =>
        obtain ⟨h,restEq⟩ := List.cons.inj eq
        obtain ⟨j,tailEq⟩ := List.cons.inj restEq
        exact ⟨y::x::tail,List.Perm.swap _ _ _,by simp [h,j,tailEq]⟩
  | trans p q ip iq =>
    intro s hs
    obtain ⟨t,pt,et⟩ := ip s hs
    obtain ⟨u,pu,eu⟩ := iq t et
    exact ⟨u,pt.trans pu,eu⟩

/-- Equality of incidence signatures as multisets, after any chosen ordering
of the lines, yields an isomorphism of the two line families. It fixes every
point outside both listed supports, in particular a common unused hole. -/
theorem represent {I V : Type} (A B : I → V → Prop) (xs ys : List V)
    (dx : xs.Nodup) (dy : ys.Nodup)
    (listedA : ∀ i v, A i v → v ∈ xs) (listedB : ∀ i v, B i v → v ∈ ys)
    (key : (xs.map (E19Incidence.signature A)).Perm (ys.map (E19Incidence.signature B))) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, A i x ↔ B i (f x)) ∧ (∀ x, x ∉ xs → x ∉ ys → f x = x) := by
  classical
  obtain ⟨zs,per,eq⟩ := lift_perm (E19Incidence.signature B) key.symm ys rfl
  have len : xs.length = zs.length := by
    simpa using congrArg List.length eq.symm
  obtain ⟨f,g,gf,fg,onto,fix⟩ := E19Incidence.align_fresh xs zs dx (per.nodup_iff.mp dy) len
  have info : (xs.map (E19Incidence.signature A)) = xs.map (E19Incidence.signature B ∘ f) := by
    rw [←List.map_map,onto,eq]
  refine ⟨f,g,gf,fg,?_,?_⟩
  · intro i x
    by_cases inside : x ∈ xs
    · exact Iff.of_eq (congrFun (List.map_inj_left.mp info x inside) i)
    · have outside : f x ∉ ys := by
        intro mem
        have hz := per.mem_iff.mp mem
        rw [←onto] at hz
        obtain ⟨y,hy,e⟩ := List.mem_map.mp hz
        have yx : y = x := (gf y).symm.trans ((congrArg g e).trans (gf x))
        exact inside (yx ▸ hy)
      exact ⟨fun h => (inside (listedA i x h)).elim,fun h => (outside (listedB i _ h)).elim⟩
  · intro x hx hy
    exact fix x hx (fun h => hy (per.mem_iff.mpr h))

end E19Canonical
#print axioms E19Canonical.represent
