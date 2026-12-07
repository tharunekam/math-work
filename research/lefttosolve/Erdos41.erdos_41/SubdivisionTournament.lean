module
prelude
public import Init.Data.Int.Lemmas
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.SubdivisionTournament

/-- The membership consequence of ordinary three-term sum uniqueness. -/
def TripleMember (P : Int → Prop) : Prop :=
  ∀ {a b c x y z : Int}, P a → P b → P c → P x → P y → P z →
    a+b+c=x+y+z → a=x ∨ a=y ∨ a=z

private theorem transitive {P : Int → Prop} (unique : TripleMember P)
    {a b B C : Int} (first : a≠b) (last : B≠C)
    (ij : P (a+B)) (jk : P (b+C)) (ik : P (a+C)) (middle : P (b+B)) :
    False := by
  have step := unique ij jk ik ik middle ik (by omega)
  rcases step with h | h | h <;> omega

/-- The two increasing integer coordinates encode a strictly internal
rational subdivision after a common scaling of the three old vertices.
An edge allows either of its two orientations as a subdivision in P. -/
theorem no_triangle {P : Int → Prop} (unique : TripleMember P)
    {a b c A B C : Int} (ab : a<b) (bc : b<c) (small : A<B) (large : B<C)
    (first : P (a+A)) (second : P (b+B)) (third : P (c+C))
    (one : P (a+B) ∨ P (b+A)) (two : P (b+C) ∨ P (c+B))
    (long : P (a+C) ∨ P (c+A)) : False := by
  rcases one with i | i <;> rcases two with j | j <;> rcases long with k | k
  · exact transitive unique (by omega) (by omega) i j k second
  · have cycle := unique first second third i j k (by omega)
    rcases cycle with h | h | h <;> omega
  · exact transitive unique (by omega) (by omega) k j i third
  · exact transitive unique (by omega) (by omega) k i j first
  · exact transitive unique (by omega) (by omega) i k j first
  · exact transitive unique (by omega) (by omega) j k i third
  · have cycle := unique first second third i j k (by omega)
    rcases cycle with h | h | h <;> omega
  · exact transitive unique (by omega) (by omega) j i k second

end Erdos41.SubdivisionTournament

#print axioms Erdos41.SubdivisionTournament.no_triangle
