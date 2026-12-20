prelude
import GreedyProfile

namespace DenseSidon.Blocks

open DenseSidon.Greedy

/-- A positive difference between two elements in one block. -/
def positiveDifference (P : Nat → Prop) (t : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ a < b ∧ b - a = t

/-- Comparison with the difference list used by the finite certificate checker. -/
theorem sidon_iff_unique_positive_differences (P : Nat → Prop) :
    Sidon P ↔ ∀ a b c d, P a → P b → P c → P d → a < b → c < d →
      b-a = d-c → a=c ∧ b=d := by
  constructor
  · intro hs a b c d ha hb hc hd ab cd delta
    have eq := hs b c d a hb hc hd ha (by omega)
    rcases eq with ⟨bd, ca⟩ | ⟨ba, _⟩
    · exact ⟨ca.symm, bd⟩
    · exact False.elim ((Nat.ne_of_lt ab) ba.symm)
  · intro unique a b c d ha hb hc hd total
    by_cases ac : a < c
    · have h := unique a c d b ha hc hd hb ac (by omega) (by omega)
      exact Or.inr ⟨h.1, h.2.symm⟩
    by_cases ca : c < a
    · have h := unique c a b d hc ha hb hd ca (by omega) (by omega)
      exact Or.inr ⟨h.2, h.1.symm⟩
    exact Or.inl ⟨by omega, by omega⟩

/-- One low plus one high point has a unique ordered representation exactly
when the blocks share no positive difference. -/
theorem mixed_sums_iff_disjoint_positive_differences (P Q : Nat → Prop) :
    (∀ a b x y, P a → P b → Q x → Q y → a+x=b+y → a=b ∧ x=y) ↔
      (∀ t, positiveDifference P t → positiveDifference Q t → False) := by
  constructor
  · intro mixed t hp hq
    obtain ⟨a,b,ha,hb,ab,delta⟩ := hp
    obtain ⟨x,y,hx,hy,xy,same⟩ := hq
    have eq := mixed b a x y hb ha hx hy (by omega)
    exact (Nat.ne_of_lt ab) eq.1.symm
  · intro noCross a b x y ha hb hx hy eq
    by_cases ab : a < b
    · exact False.elim (noCross (b-a) ⟨a,b,ha,hb,ab,rfl⟩ ⟨y,x,hy,hx,by omega,by omega⟩)
    by_cases ba : b < a
    · exact False.elim (noCross (a-b) ⟨b,a,hb,ha,ba,rfl⟩ ⟨x,y,hx,hy,by omega,by omega⟩)
    exact ⟨by omega, by omega⟩

/-- The two interval inequalities separate low-low, low-high and high-high sums.
Inside the mixed band, checking the intersection of positive differences suffices. -/
theorem sidon_union_of_separated_sum_bands {P Q : Nat → Prop} {lo hi lo' hi' : Nat}
    (ps : Sidon P) (qs : Sidon Q) (old : ∀ a, P a → lo ≤ a ∧ a ≤ hi)
    (new : ∀ x, Q x → lo' ≤ x ∧ x ≤ hi') (firstGap : hi+hi < lo+lo')
    (secondGap : hi+hi' < lo'+lo')
    (noCross : ∀ t, positiveDifference P t → positiveDifference Q t → False) :
    Sidon (fun z => P z ∨ Q z) := by
  have mixed := (mixed_sums_iff_disjoint_positive_differences P Q).mpr noCross
  intro a b c d ha hb hc hd eq
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  case inl.inl.inl.inl => exact ps a b c d ha hb hc hd eq
  case inr.inr.inr.inr => exact qs a b c d ha hb hc hd eq
  case inl.inr.inl.inr =>
    exact Or.inl (mixed a c b d ha hc hb hd eq)
  case inl.inr.inr.inl =>
    have h := mixed a d b c ha hd hb hc (by omega)
    exact Or.inr h
  case inr.inl.inl.inr =>
    have h := mixed b c a d hb hc ha hd (by omega)
    exact Or.inr ⟨h.2,h.1⟩
  case inr.inl.inr.inl =>
    have h := mixed b d a c hb hd ha hc (by omega)
    exact Or.inl ⟨h.2,h.1⟩
  all_goals
    repeat first
      | (obtain ⟨lower, upper⟩ := old _ (by assumption); clear ‹P _›)
      | (obtain ⟨lower, upper⟩ := new _ (by assumption); clear ‹Q _›)
    omega

/-- Under the interval tests, the two component Sidon properties and the
difference test are also necessary for the union to be Sidon. -/
theorem sidon_union_iff_of_separated_sum_bands {P Q : Nat → Prop} {lo hi lo' hi' : Nat}
    (old : ∀ a, P a → lo ≤ a ∧ a ≤ hi) (new : ∀ x, Q x → lo' ≤ x ∧ x ≤ hi')
    (firstGap : hi+hi < lo+lo') (secondGap : hi+hi' < lo'+lo') :
    Sidon (fun z => P z ∨ Q z) ↔
      Sidon P ∧ Sidon Q ∧ ∀ t, positiveDifference P t → positiveDifference Q t → False := by
  constructor
  · intro hs
    constructor
    · intro a b c d ha hb hc hd
      exact hs a b c d (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)
    constructor
    · intro a b c d ha hb hc hd
      exact hs a b c d (Or.inr ha) (Or.inr hb) (Or.inr hc) (Or.inr hd)
    apply (mixed_sums_iff_disjoint_positive_differences P Q).mp
    intro a b x y ha hb hx hy eq
    rcases hs a x b y (Or.inl ha) (Or.inr hx) (Or.inl hb) (Or.inr hy) eq with h | h
    · exact h
    · have la := (old a ha).1
      have ua := (old a ha).2
      have ly := (new y hy).1
      have ay := h.1
      omega
  · intro h
    exact sidon_union_of_separated_sum_bands h.1 h.2.1 old new firstGap secondGap h.2.2

/-- Upper differences exceeding the lower diameter can be skipped by the checker. -/
theorem no_cross_difference_of_short_test {P Q : Nat → Prop} {lo hi : Nat}
    (bounds : ∀ a, P a → lo ≤ a ∧ a ≤ hi)
    (short : ∀ t, t ≤ hi-lo → positiveDifference P t → positiveDifference Q t → False) :
    ∀ t, positiveDifference P t → positiveDifference Q t → False := by
  intro t hp hq
  obtain ⟨a,b,ha,hb,ab,eq⟩ := hp
  have lower := (bounds a ha).1
  have upper := (bounds b hb).2
  exact short t (by omega) ⟨a,b,ha,hb,ab,eq⟩ hq

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.sidon_iff_unique_positive_differences
#print axioms DenseSidon.Blocks.mixed_sums_iff_disjoint_positive_differences
#print axioms DenseSidon.Blocks.sidon_union_of_separated_sum_bands
#print axioms DenseSidon.Blocks.sidon_union_iff_of_separated_sum_bands
#print axioms DenseSidon.Blocks.no_cross_difference_of_short_test
