module
prelude
public import GapCharacterization
public import Init.ByCases

@[expose] public section
namespace Erdos41.GapPathOnly

/-- A nontrivial parallelogram with its two smaller arcs beginning
at its least vertex. Coincident middle vertices are allowed. -/
def StarFree (P : Nat → Prop) : Prop :=
  ∀ {a b c d : Nat}, P a → P b → P c → P d →
    a<b → a<c → b+c=a+d → False

theorem star_of_path {P : Nat → Prop} (path : GapCharacterization.PathGaps P) :
    StarFree P := by
  intro a b c d ha hb hc hd hab hac eq
  have h := path ha hb ha hc ha hd hab hac (by omega) (by omega)
  omega

private theorem pin_positive {P : Nat → Prop} (star : StarFree P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a<b) (hcd : c<d) (eq : b+c=a+d) : a=c ∧ b=d := by
  by_cases ac : a=c
  · exact ⟨ac,by omega⟩
  · by_cases small : a<c
    · exact False.elim (star ha hb hc hd hab small eq)
    · exact False.elim (star hc hd ha hb hcd (by omega) (by omega))

theorem unique_of_star {P : Nat → Prop} (star : StarFree P) :
    GapCharacterization.UniqueGaps P := by
  intro a b c d ha hb hc hd diff eq
  by_cases small : a<b
  · exact pin_positive star ha hb hc hd small (by omega) (by omega)
  · have h := pin_positive star hb ha hd hc (by omega) (by omega) (by omega)
    exact ⟨h.2,h.1⟩

theorem star_iff_unique (P : Nat → Prop) :
    StarFree P ↔ GapCharacterization.UniqueGaps P := by
  constructor
  · exact unique_of_star
  · intro pin a b c d ha hb hc hd hab hac eq
    have h := pin hb ha hd hc (by omega) (by omega)
    omega

/-- The path property alone characterizes B₃ on finite or infinite rows.
It already excludes repeated positive differences via the two arcs from
the same least vertex of their parallelogram. -/
theorem iff_paths (P : Nat → Prop) :
    ListTripleBridge.Unique P ↔ GapCharacterization.PathGaps P := by
  constructor
  · intro h
    exact ((GapCharacterization.iff_unique_path P).mp h).2
  · intro h
    exact (GapCharacterization.iff_unique_path P).mpr ⟨unique_of_star (star_of_path h),h⟩

end Erdos41.GapPathOnly
#print axioms Erdos41.GapPathOnly.star_iff_unique
#print axioms Erdos41.GapPathOnly.iff_paths
