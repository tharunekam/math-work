module
public import ProfileOrbit
public section
namespace Erdos132.Coverage.ProfileProjection
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.Catalogue
open Erdos132.Coverage.ReducedExcluded

@[expose] def old {k t : Nat} (i : Fin k) : Fin (k+t) := ⟨i.val,by omega⟩
@[expose] def fresh {k t : Nat} (v : Fin t) : Fin (k+t) := ⟨k+v.val,by omega⟩

theorem old_or_fresh {k t : Nat} (i : Fin (k+t)) :
    (∃ a : Fin k, i = old a) ∨ (∃ b : Fin t, i = fresh b) := by
  by_cases h : i.val<k
  · exact Or.inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  · refine Or.inr ⟨⟨i.val-k,by have := i.isLt; omega⟩,Fin.ext ?_⟩
    change i.val = k+(i.val-k)
    omega

@[expose] def baseRow {k t : Nat} (G : Graph (k+t)) (a : Fin k) : Nat :=
  encodeRow k (fun b => if a=b then 0 else G (old a) (old b))

@[expose] def projected {k t : Nat} (G : Graph (k+t)) (v : Fin t) : Nat :=
  encodeRow k (fun a => G (old a) (fresh v))

theorem decoded_projected {k t : Nat} (G : Graph (k+t)) (v : Fin t) (a : Fin k) :
    digit (projected G v) a.val = G (old a) (fresh v) := digit_encodeRow _ _ _

theorem decoded_base {k t : Nat} (G : Graph (k+t)) (a b : Fin k) (h : a≠b) :
    digit (baseRow G a) b.val = G (old a) (old b) := by
  simp only [baseRow,digit_encodeRow,if_neg h]

/-- Equality of the inherited rows, projected new profiles and mutual
colours determines the labelled subgraph at every off-diagonal entry. -/
theorem all_edges {k t : Nat} (G H : Graph (k+t))
    (gs : ∀ i j, G i j = G j i) (hs : ∀ i j, H i j = H j i)
    (base : ∀ a : Fin k, baseRow G a = baseRow H a)
    (incoming : ∀ v : Fin t, projected G v = projected H v)
    (cross : ∀ u v : Fin t, u≠v → G (fresh u) (fresh v) = H (fresh u) (fresh v))
    (i j : Fin (k+t)) (ne : i≠j) : G i j = H i j := by
  have horizontal (a : Fin k) (v : Fin t) : G (old a) (fresh v) = H (old a) (fresh v) := by
    simpa only [decoded_projected] using congrArg (fun w => digit w a.val) (incoming v)
  rcases old_or_fresh i with ⟨a,rfl⟩ | ⟨u,rfl⟩
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · have ab : a≠b := fun h => ne (congrArg old h)
      simpa only [decoded_base _ _ _ ab] using congrArg (fun w => digit w b.val) (base a)
    · exact horizontal a v
  · rcases old_or_fresh j with ⟨b,rfl⟩ | ⟨v,rfl⟩
    · exact (gs _ _).trans ((horizontal b u).trans (hs _ _))
    · exact cross u v (fun h => ne (congrArg fresh h))

theorem model_symmetric (m code : Nat) (i j : Fin m) : model m code i j = model m code j i := by
  by_cases h : i=j
  · subst j; rfl
  · by_cases ij : i≤j
    · have ji : ¬j≤i := by omega
      simp [model,lower,upper,ij,ji]
    · have ji : j≤i := by omega
      simp [model,lower,upper,ij,ji]

@[expose] def restrict {m n : Nat} (G : Graph n) (f : Fin m → Fin n) : Graph m :=
  fun i j => G (f i) (f j)

@[expose] def repaint {m : Nat} (π : Fin 4 → Fin 4) (G : Graph m) : Graph m :=
  fun i j => π (G i j)

/-- Each geometric orbit is certified once. Any ambient placement matching
its projected rows and mutual colour then contains its excluded model. -/
theorem forbidden_of_features {k t n code word : Nat}
    (checked : ProfileOrbit.check ⟨k+t,code,word⟩ = true)
    (G : Graph n) (symm : ∀ i j, G i j = G j i)
    (f : Fin (k+t) → Fin n) (fi : ∀ a b, f a=f b → a=b)
    (π : Fin 4 → Fin 4) (pii : ∀ a b, π a=π b → a=b)
    (base : ∀ a : Fin k, baseRow (restrict G f) a = baseRow (repaint π (model (k+t) code)) a)
    (incoming : ∀ v : Fin t, projected (restrict G f) v = projected (repaint π (model (k+t) code)) v)
    (cross : ∀ u v : Fin t, u≠v →
      restrict G f (fresh u) (fresh v) = repaint π (model (k+t) code) (fresh u) (fresh v)) :
    ∃ j : Id, excluded j = true ∧ Embeds (model (sites j) (codes j)) G := by
  apply forbidden_of_subgraph ⟨k+t,code,word⟩ checked G
  refine ⟨f,π,fi,pii,?_⟩
  exact all_edges (restrict G f) (repaint π (model (k+t) code))
    (fun i j => symm _ _) (fun i j => congrArg π (model_symmetric _ _ i j))
    base incoming cross

end Erdos132.Coverage.ProfileProjection
#print axioms Erdos132.Coverage.ProfileProjection.all_edges
#print axioms Erdos132.Coverage.ProfileProjection.forbidden_of_features
