module
public import ProfileProjection
public section
namespace Erdos132.Coverage.ProjectionChange
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileProjection

@[expose] def extend {k t : Nat} (p : Fin k → Fin k) (i : Fin (k+t)) : Fin (k+t) :=
  if h : i.val<k then old (p ⟨i.val,h⟩) else i

theorem extend_old {k t : Nat} (p : Fin k → Fin k) (a : Fin k) :
    extend (t:=t) p (old a) = old (p a) := by
  simp [extend,old,a.isLt]

theorem extend_fresh {k t : Nat} (p : Fin k → Fin k) (v : Fin t) :
    extend p (fresh v) = fresh v := by
  have h : ¬ k+v.val<k := by omega
  simp [extend,fresh,h]

theorem extend_injective {k t : Nat} (p : Fin k → Fin k) (pi : ∀ a b, p a=p b → a=b)
    (i j : Fin (k+t)) (eq : extend p i = extend p j) : i=j := by
  rcases old_or_fresh i with ⟨a,rfl⟩ | ⟨u,rfl⟩
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · rw [extend_old,extend_old] at eq
      have values := congrArg (fun z : Fin (k+t) => z.val) eq
      change (p a).val=(p b).val at values
      exact congrArg old (pi a b (Fin.ext values))
    · rw [extend_old,extend_fresh] at eq
      have impossible := congrArg Fin.val eq
      change (p a).val=k+v.val at impossible
      have := (p a).isLt
      omega
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · rw [extend_fresh,extend_old] at eq
      have impossible := congrArg Fin.val eq
      change k+u.val=(p b).val at impossible
      have := (p b).isLt
      omega
    · simpa only [extend_fresh] using eq

@[expose] def remap {k : Nat} (p : Fin k → Fin k) (π : Fin 4 → Fin 4) (x : Nat) : Nat :=
  encodeRow k (fun i => π (digit x (p i).val))

theorem digit_remap {k : Nat} (p : Fin k → Fin k) (π : Fin 4 → Fin 4)
    (x : Nat) (i : Fin k) : digit (remap p π x) i.val = π (digit x (p i).val) :=
  digit_encodeRow _ _ _

/-- Reordering inherited sites and colours preserves the complete local
obstruction whenever the old prefix and the projected new rows match. -/
theorem embed_of_relabelling {k t : Nat} (G H : Graph (k+t))
    (gs : ∀ i j, G i j=G j i) (hs : ∀ i j, H i j=H j i)
    (p : Fin k → Fin k) (pi : ∀ a b, p a=p b → a=b)
    (forward inverse : Fin 4 → Fin 4) (iinj : ∀ a b, inverse a=inverse b → a=b)
    (inv : ∀ c, inverse (forward c)=c)
    (base : ∀ a b : Fin k, a≠b →
      forward (H (old (p a)) (old (p b))) = G (old a) (old b))
    (rows : ∀ v : Fin t, remap p forward (projected H v) = projected G v)
    (cross : ∀ u v : Fin t, u≠v →
      forward (H (fresh u) (fresh v)) = G (fresh u) (fresh v)) : Embeds G H := by
  refine ⟨extend p,inverse,extend_injective p pi,iinj,?_⟩
  have incoming (a : Fin k) (v : Fin t) :
      H (old (p a)) (fresh v) = inverse (G (old a) (fresh v)) := by
    have h := congrArg (fun w => digit w a.val) (rows v)
    simp only [digit_remap,decoded_projected] at h
    simpa only [inv] using congrArg inverse h
  intro i j ne
  rcases old_or_fresh i with ⟨a,rfl⟩ | ⟨u,rfl⟩
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · have ab : a≠b := fun e => ne (congrArg old e)
      simpa only [extend_old,inv] using congrArg inverse (base a b ab)
    · simpa only [extend_old,extend_fresh] using incoming a v
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · rw [extend_fresh,extend_old,hs (fresh u) (old (p b)),gs (fresh u) (old b)]
      exact incoming b u
    · have uv : u≠v := fun e => ne (congrArg fresh e)
      simpa only [extend_fresh,inv] using congrArg inverse (cross u v uv)

end Erdos132.Coverage.ProjectionChange
#print axioms Erdos132.Coverage.ProjectionChange.extend_injective
#print axioms Erdos132.Coverage.ProjectionChange.embed_of_relabelling
