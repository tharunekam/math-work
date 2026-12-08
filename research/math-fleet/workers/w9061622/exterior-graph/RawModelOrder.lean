module

public import RawLowClassification

@[expose] public section

namespace Erdos552.RawSquareHost

/-- The bijection in an explicit finite host model determines the number
of host vertices. -/
theorem model_order {n t : Nat} {E : Fin n → Fin n → Prop} (iso : HostCubic.IsModel E t) : t=n := by
  obtain ⟨f,inj,onto,_⟩ := iso
  let images := (List.finRange t).map f
  have nd : images.Nodup := List.Pairwise.map _ (fun _ _ ne e => ne (inj e)) (List.nodup_finRange _)
  have one := nd.length_le_of_subset (l₂:=List.finRange n) (fun {_} _ => List.mem_finRange _)
  have two := (List.nodup_finRange n).length_le_of_subset (l₂:=images) (by
    intro x _
    obtain ⟨j,h⟩ := onto x
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,h⟩)
  simp [images] at one two
  omega

/-- If a raw family is cubic, not only the host order but the exact model
is pinned to the exterior size. -/
theorem cubic_raw_models {p s : Nat} (T : TwoExterior p s) (hp : 0<p)
    (cube : ∀ i a,degree T.graph (Fin.castAdd s (T.label i a))=3) :
    p=1 ∧ ((s=6 ∧ HostCubic.IsModel (fun u v => T.graph.edge u v=true) 10) ∨
      (s=7 ∧ HostCubic.IsModel (fun u v => T.graph.edge u v=true) 11)) := by
  let i : Fin p := ⟨0,hp⟩
  have small := cube i 0
  obtain ⟨p1,_,iso⟩ := raw_low_family_classification T hp ⟨i,0,by omega⟩
  refine ⟨p1,?_⟩
  rcases iso with h|h
  · have card := model_order h
    exact .inl ⟨by omega,h⟩
  · have card := model_order h
    exact .inr ⟨by omega,h⟩

#print axioms cubic_raw_models

end Erdos552.RawSquareHost
