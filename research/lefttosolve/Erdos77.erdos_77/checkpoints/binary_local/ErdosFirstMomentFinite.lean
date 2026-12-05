import ErdosFirstMomentExternal
import RamseyBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Erdős's first-moment lower bound for the pinned diagonal Ramsey number

The finite coloring theorem is attributed to Erdős, *Some remarks on
the theory of graphs*, Bull. Amer. Math. Soc. 53 (1947), 292–294.
We import the existing formalization in the independently pinned
ProbMethodCombinatorics/Ramsey.lean and transfer its actual coloring
to the FormalConjectures definition.
-/

namespace Erdos77FirstMoment

private def graphOf {n : ℕ} (c : Fin n→Fin n→Bool) (sym : ∀i j,c i j=c j i) :
    SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ c x y=true
  symm := ⟨fun x y h => ⟨h.1.symm,(sym y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem classical_first_moment (n k : ℕ) (hk : 2≤k)
    (small : 2*n.choose k<2^(k.choose 2)) : n<SimpleGraph.diagonalRamsey k := by
  classical
  obtain ⟨c,sym,avoid⟩:=ProbMethodCombinatorics.exists_coloring_no_isMonochromatic n k hk small
  let G:=graphOf c sym
  apply Nat.lt_of_not_ge
  intro large
  have card:SimpleGraph.classicalRamsey k k≤(Finset.univ : Finset (Fin n)).card:=by
    simpa only [Finset.card_univ,Fintype.card_fin,SimpleGraph.diagonalRamsey] using large
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k Finset.univ card with
    ⟨S,_,hit⟩|⟨S,_,hit⟩
  · apply avoid S hit.card_eq
    exact ⟨true,fun x hx y hy ne => (hit.isClique hx hy ne).2⟩
  · apply avoid S hit.card_eq
    refine ⟨false,?_⟩
    intro x hx y hy ne
    have off:¬G.Adj x y := (hit.isClique hx hy ne).2
    cases h:c x y with
    | false => rfl
    | true => exact (off ⟨ne,h⟩).elim

/-- Uniform integer form at every k≥2t+2, including both parities. -/
theorem two_pow_lt_diagonalRamsey (t k : ℕ) (ht : 0<t) (hk : 2*t+2≤k) :
    2^t<SimpleGraph.diagonalRamsey k := by
  apply classical_first_moment (2^t) k (by omega)
  have h0:2*t+1≤k-1:=by omega
  have h1:=Nat.mul_le_mul_right k h0
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm (k-1) k] at h1
  have exponent:t*k+1<k.choose 2:=by rw [Nat.choose_two_right];omega
  calc
    2*(2^t).choose k≤2*((2^t)^k) := Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)
    _ = 2^(t*k+1) := by rw [←Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]
    _ < 2^(k.choose 2) := Nat.pow_lt_pow_right (by decide) exponent

end Erdos77FirstMoment

#print axioms ProbMethodCombinatorics.exists_coloring_no_isMonochromatic
#print axioms Erdos77FirstMoment.classical_first_moment
#print axioms Erdos77FirstMoment.two_pow_lt_diagonalRamsey
