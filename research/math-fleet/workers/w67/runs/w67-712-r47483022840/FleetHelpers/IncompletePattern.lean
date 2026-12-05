import FleetHelpers.IncompleteTournament
import Mathlib.Tactic.NormNum

namespace FleetHelpers.IncompletePattern

variable {I : Type*} [DecidableEq I]

def bit (a : Bool) : ℕ := if a then 1 else 0

def diag (i j : I) : ℕ := if i=j then 1 else 0

def hole (p : I → I → I → Bool) (i j : I) : ℕ :=
  if i=j then 0 else bit (!(p i i j || p j j i))

/-- Repeated labels are allowed in the test, as they occur in blow-ups. -/
def FourFree (p : I → I → I → Bool) : Prop :=
  ∀ i j k l, (p i j k && p i j l && p i k l && p j k l) = false

omit [DecidableEq I] in
theorem no_loop {p : I → I → I → Bool} (h : FourFree p) (i : I) :
    p i i i = false := by
  have hh := h i i i i
  cases b : p i i i <;> simp_all

omit [DecidableEq I] in
theorem reciprocal {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (i j : I) : (p i i j && p j j i) = false := by
  have repeated : p i j j = p j j i := (s12 i j j).trans (s23 j i j)
  have hh := h i i j j
  rw [repeated] at hh
  cases a : p i i j <;> cases b : p j j i <;> simp_all

omit [DecidableEq I] in
theorem no_source {p : I → I → I → Bool} (h : FourFree p) (i j k : I) :
    (p i j k && p i i j && p i i k) = false := by
  have hh := h i i j k
  cases a : p i j k <;> cases b : p i i j <;> cases c : p i i k <;> simp_all

theorem partition {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (i j : I) : bit (p i i j)+bit (p j j i)+hole p i j+diag i j = 1 := by
  by_cases e : i=j
  · subst j
    simp [bit,hole,diag,no_loop h]
  · have reci := reciprocal h s12 s23 i j
    cases a : p i i j <;> cases b : p j j i <;> simp_all [bit,hole,diag]

private theorem distinct_bound : ∀ t a b c d e f : Bool,
    (a && b) = false → (c && d) = false → (e && f) = false →
    (t && a && c) = false → (t && e && b) = false → (t && d && f) = false →
    bit t+bit a*bit c+bit e*bit b+bit d*bit f ≤ 1 := by decide +kernel

/-- On each ordered triple this counts disjoint forbidden patterns: all
three colors equal, an oriented source, or a missing pair with a double. -/
theorem triple {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (i j k : I) :
    bit (p i j k)+diag i j*diag j k+
      bit (p i i j)*bit (p i i k)+bit (p j j k)*bit (p j j i)+bit (p k k i)*bit (p k k j)+
      diag i j*hole p i k+diag j k*hole p j i+diag k i*hole p k j ≤ 1 := by
  by_cases ij : i=j
  · subst j
    by_cases ik : i=k
    · subst k
      simp [bit,diag,hole,no_loop h]
    · have reci := reciprocal h s12 s23 i k
      cases a : p i i k <;> cases b : p k k i <;>
        simp_all [bit,diag,hole,no_loop h,Ne.symm ik]
  by_cases ik : i=k
  · subst k
    have reci := reciprocal h s12 s23 i j
    have mid : p i j i = p i i j := s23 i j i
    cases a : p i i j <;> cases b : p j j i <;>
      simp_all [bit,diag,hole,no_loop h,Ne.symm ij]
  by_cases jk : j=k
  · subst k
    have reci := reciprocal h s12 s23 i j
    have twice : p i j j = p j j i := (s12 i j j).trans (s23 j i j)
    rw [twice]
    cases a : p i i j <;> cases b : p j j i <;>
      simp [a,b] at reci <;> simp [bit,diag,hole,no_loop h,ij,Ne.symm ij,a,b]
  have second := no_source h j k i
  rw [s23 j k i,s12 j i k] at second
  have third := no_source h k i j
  rw [s12 k i j,s23 i k j] at third
  have yes := distinct_bound (p i j k) (p i i j) (p j j i) (p i i k) (p k k i)
    (p j j k) (p k k j) (reciprocal h s12 s23 i j) (reciprocal h s12 s23 i k)
    (reciprocal h s12 s23 j k) (no_source h i j k) second third
  simpa [diag,ij,ik,jk,Ne.symm ik] using yes

#print axioms partition
#print axioms triple
end FleetHelpers.IncompletePattern
