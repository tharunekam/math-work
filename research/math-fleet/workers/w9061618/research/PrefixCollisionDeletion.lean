prelude
import SparseSidonCriterion

namespace DenseSidon.Sparse
open DenseSidon.Greedy

/-- The greatest entry in a nontrivial repeated pair sum of the original set.
All four entries are allowed to vary, including repeated entries within a pair. -/
def collisionMaximum (P : Nat → Prop) (x : Nat) : Prop :=
  ∃ a b c d : Nat, P a ∧ P b ∧ P c ∧ P d ∧ a+b=c+d ∧
    ¬((a=c ∧ b=d) ∨ (a=d ∧ b=c)) ∧ x=max (max a b) (max c d)

def retained (P : Nat → Prop) (x : Nat) : Prop := P x ∧ ¬collisionMaximum P x

def discarded (P : Nat → Prop) (x : Nat) : Prop := P x ∧ collisionMaximum P x

private theorem mem_maximum {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) : P (max a b) := by
  cases Nat.le_total a b with
  | inl h => simpa only [Nat.max_eq_right h] using hb
  | inr h => simpa only [Nat.max_eq_left h] using ha

/-- The same simultaneous deletion works on every prefix. -/
theorem retained_sidon (P : Nat → Prop) : Sidon (retained P) := by
  intro a b c d ha hb hc hd sum
  apply Classical.byContradiction
  intro bad
  have top := mem_maximum (P:=retained P) (mem_maximum ha hb) (mem_maximum hc hd)
  exact top.2 ⟨a,b,c,d,ha.1,hb.1,hc.1,hd.1,sum,bad,rfl⟩

theorem restrict_collision {P : Nat → Prop} {x N : Nat} (hx : x≤N) :
    collisionMaximum (fun t => P t ∧ t≤N) x ↔ collisionMaximum P x := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,sum,nontrivial,eq⟩
    exact ⟨a,b,c,d,ha.1,hb.1,hc.1,hd.1,sum,nontrivial,eq⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,sum,nontrivial,eq⟩
    have ab := Nat.le_trans (Nat.le_max_left (max a b) (max c d)) (eq ▸ hx)
    have cd := Nat.le_trans (Nat.le_max_right (max a b) (max c d)) (eq ▸ hx)
    exact ⟨a,b,c,d,⟨ha,Nat.le_trans (Nat.le_max_left a b) ab⟩,
      ⟨hb,Nat.le_trans (Nat.le_max_right a b) ab⟩,⟨hc,Nat.le_trans (Nat.le_max_left c d) cd⟩,
      ⟨hd,Nat.le_trans (Nat.le_max_right c d) cd⟩,sum,nontrivial,eq⟩

/-- Exact loss in [1,N], counting each spoiled maximum only once. -/
theorem prefix_count_partition (P : Nat → Prop) (N : Nat) :
    count (retained P) N + count (discarded P) N = count P N := by
  classical
  unfold count points
  generalize List.range (N+1) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : 0<x <;> by_cases hm : P x <;> by_cases hb : collisionMaximum P x <;>
      simp [retained,discarded,hx,hm,hb] at * <;> omega

/-- An arbitrary finite set may replace a Sidon witness if its actual prefix
count surplus after collision charges suffices. -/
def finiteSurplus (m : Nat) (D : Nat → Nat) : Prop :=
  ∃ P : Nat → Prop, (∀ x, P x → 0<x ∧ x≤m) ∧
    D=fun N => count P N-count (discarded P) N

theorem finite_surplus_iff (m : Nat) (D : Nat → Nat) : finiteSurplus m D ↔ finiteSidon m D := by
  constructor
  · rintro ⟨P,support,rfl⟩
    refine ⟨retained P,fun _ h => support _ h.1,retained_sidon P,?_⟩
    funext N
    have eq := prefix_count_partition P N
    omega
  · rintro ⟨P,support,good,rfl⟩
    have same : retained P=P := by
      funext x
      apply propext
      constructor
      · exact And.left
      · intro hx
        refine ⟨hx,?_⟩
        rintro ⟨a,b,c,d,ha,hb,hc,hd,hs,hbad,_⟩
        exact hbad (good _ _ _ _ ha hb hc hd hs)
    refine ⟨P,support,?_⟩
    funext N
    have eq := prefix_count_partition P N
    rw [same] at eq
    omega

/-- Necessary and sufficient unrestricted finite construction problem for the
integer all-exponents Sidon conjecture. The same exponent schedule is used on
all horizons, and removal is simultaneous across every counted prefix. -/
theorem diagonal_surplus_iff_global : Diagonal finiteSurplus ↔ Global := by
  rw [← diagonal_finite_sidon_iff_global]
  have eq : finiteSurplus=finiteSidon := by
    funext m D
    exact propext (finite_surplus_iff m D)
  rw [eq]

end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.retained_sidon
#print axioms DenseSidon.Sparse.restrict_collision
#print axioms DenseSidon.Sparse.prefix_count_partition
#print axioms DenseSidon.Sparse.finite_surplus_iff
#print axioms DenseSidon.Sparse.diagonal_surplus_iff_global
