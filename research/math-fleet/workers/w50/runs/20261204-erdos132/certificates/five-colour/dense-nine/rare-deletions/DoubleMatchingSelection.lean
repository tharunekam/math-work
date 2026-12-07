module
prelude
public import Init.ByCases
public import Init.Data.Prod
public section

universe u v w
namespace Erdos132.DoubleMatchingSelection

/-- Three distinct endpoint incidences in two matchings include two incidences
with different red and different blue edges. Matchings have only two endpoints
per edge, so all three red edge IDs and all three blue edge IDs cannot agree. -/
theorem two_independent {α : Type u} {β : Type v} (a b c : α) (u v w : β)
    (distinct : a=b → u≠v) (red : ¬(a=b ∧ b=c)) (blue : ¬(u=v ∧ v=w)) :
    (a≠b ∧ u≠v) ∨ (a≠c ∧ u≠w) ∨ (b≠c ∧ v≠w) := by
  by_cases ab : a=b
  · have uv : u≠v := distinct ab
    have bc : b≠c := fun h => red ⟨ab,h⟩
    have ac : a≠c := fun h => bc (ab.symm.trans h)
    by_cases uw : u=w
    · exact Or.inr (Or.inr ⟨bc,fun h => uv (uw.trans h.symm)⟩)
    · exact Or.inr (Or.inl ⟨ac,uw⟩)
  · by_cases uv : u=v
    · have vw : v≠w := fun h => blue ⟨uv,h⟩
      have uw : u≠w := fun h => vw (uv.symm.trans h)
      by_cases ac : a=c
      · exact Or.inr (Or.inr ⟨fun h => ab (ac.trans h.symm),vw⟩)
      · exact Or.inr (Or.inl ⟨ac,uw⟩)
    · exact Or.inl ⟨ab,uv⟩

def endpoint {α : Type u} (p : α) (e : α × α) : Prop := p=e.1 ∨ p=e.2

/-- Select one endpoint of every red edge, including two prescribed shared
endpoints. The two indicated blue edges are then hit by the same selection. -/
theorem choose_cover {ι : Type u} {κ : Type v} {α : Type w} [DecidableEq ι] (r : ι → α × α) (b : κ → α × α)
    (i j : ι) (hij : i≠j) (k l : κ) (p q : α)
    (pri : endpoint p (r i)) (qrj : endpoint q (r j))
    (pbk : endpoint p (b k)) (qbl : endpoint q (b l)) :
    ∃ f : ι → α, (∀ t, endpoint (f t) (r t)) ∧ endpoint (f i) (b k) ∧ endpoint (f j) (b l) := by
  let f := fun t => if t=i then p else if t=j then q else (r t).1
  have fi : f i=p := by simp [f]
  have fj : f j=q := by simp [f,hij.symm]
  refine ⟨f,?_,?_,?_⟩
  · intro t
    by_cases first : t=i
    · subst t
      simpa only [fi] using pri
    · by_cases second : t=j
      · subst t
        simpa only [fj] using qrj
      · exact Or.inl (by simp [f,first,second])
  · simpa only [fi] using pbk
  · simpa only [fj] using qbl

end Erdos132.DoubleMatchingSelection
#print axioms Erdos132.DoubleMatchingSelection.two_independent
#print axioms Erdos132.DoubleMatchingSelection.choose_cover
