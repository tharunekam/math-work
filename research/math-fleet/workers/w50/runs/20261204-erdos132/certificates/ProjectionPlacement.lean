module
public import ProfileProjection
public section
namespace Erdos132.Coverage.ProjectionPlacement
open Erdos132.Coverage.ProfileProjection Erdos132.Coverage.ProfileOrbit

@[expose] def placement {k t n : Nat} (p : Fin k → Fin n) (q : Fin t → Fin n)
    (i : Fin (k+t)) : Fin n :=
  if h : i.val<k then p ⟨i.val,h⟩ else q ⟨i.val-k,by have := i.isLt; omega⟩

theorem on_old {k t n : Nat} (p : Fin k → Fin n) (q : Fin t → Fin n) (i : Fin k) :
    placement p q (old i) = p i := by
  simp [placement,old,i.isLt]

theorem on_fresh {k t n : Nat} (p : Fin k → Fin n) (q : Fin t → Fin n) (i : Fin t) :
    placement p q (fresh i) = q i := by
  have h : ¬ k + i.val < k := by omega
  simp [placement,fresh,h]

/-- The prefix and fresh vertices may be embedded in arbitrary, disjoint
positions of a larger graph. All off-diagonal edges are covered by three cases. -/
theorem embed {k t n : Nat} (localG : Graph (k+t)) (ambient : Graph n)
    (ls : ∀ i j, localG i j=localG j i) (asym : ∀ i j, ambient i j=ambient j i)
    (p : Fin k → Fin n) (q : Fin t → Fin n)
    (pi : ∀ a b, p a=p b → a=b) (qi : ∀ a b, q a=q b → a=b)
    (dis : ∀ a v, p a≠q v) (π : Fin 4 → Fin 4)
    (colour : ∀ a b, π a=π b → a=b)
    (inherited : ∀ a b, a≠b → ambient (p a) (p b)=π (localG (old a) (old b)))
    (incoming : ∀ a v, ambient (p a) (q v)=π (localG (old a) (fresh v)))
    (cross : ∀ u v, u≠v → ambient (q u) (q v)=π (localG (fresh u) (fresh v))) :
    Embeds localG ambient := by
  refine ⟨placement p q,π,?_,colour,?_⟩
  · intro i j eq
    rcases old_or_fresh i with ⟨a,rfl⟩ | ⟨u,rfl⟩
    · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
      · exact congrArg old (pi a b (by simpa only [on_old] using eq))
      · exact False.elim (dis a v (by simpa only [on_old,on_fresh] using eq))
    · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
      · exact False.elim (dis b u (by simpa only [on_old,on_fresh] using eq.symm))
      · exact congrArg fresh (qi u v (by simpa only [on_fresh] using eq))
  · intro i j ne
    rcases old_or_fresh i with ⟨a,rfl⟩ | ⟨u,rfl⟩
    · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
      · simpa only [on_old] using inherited a b (fun h => ne (congrArg old h))
      · simpa only [on_old,on_fresh] using incoming a v
    · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
      · rw [on_old,on_fresh,asym,ls]
        exact incoming b u
      · simpa only [on_fresh] using cross u v (fun h => ne (congrArg fresh h))

end Erdos132.Coverage.ProjectionPlacement
#print axioms Erdos132.Coverage.ProjectionPlacement.embed
