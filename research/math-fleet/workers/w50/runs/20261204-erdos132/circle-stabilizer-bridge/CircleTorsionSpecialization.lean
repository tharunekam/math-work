import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

namespace Erdos132.CircleTorsionSpecialization

open MvPolynomial
open scoped Classical

noncomputable def root (n : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I/(n+1:ℕ))

theorem primitive (n : ℕ) : IsPrimitiveRoot (root n) (n+1) :=
  Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)

theorem root_injective : Function.Injective root := by
  intro i j h
  have e := congrArg orderOf h
  rw [←(primitive i).eq_orderOf,←(primitive j).eq_orderOf] at e
  omega

/-- Simultaneous nonvanishing at roots of unity, with one common period. -/
theorem avoid {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) (nonzero : P≠0) :
    ∃ y : ι→ℂ, ∃ m : ℕ, 0<m ∧ (∀i, (y i)^m=1) ∧ eval y P≠0 := by
  classical
  have inf : (Set.range root).Infinite := Set.infinite_range_of_injective root_injective
  have witness : ∃ y : ι→ℂ, (∀i,y i∈Set.range root) ∧ eval y P≠0 := by
    by_contra! zero
    apply nonzero
    apply MvPolynomial.funext_set (fun _ : ι => Set.range root) (fun _ => inf)
    intro y hy
    rw [map_zero]
    exact zero y (fun i => hy i (Set.mem_univ _))
  obtain ⟨y,hy,good⟩ := witness
  choose j hj using hy
  let m := ∏ i, (j i+1)
  refine ⟨y,m,Finset.prod_pos (fun i _ => Nat.succ_pos _),?_,good⟩
  intro i
  have div : j i+1∣m := Finset.dvd_prod_of_mem (fun k => j k+1) (Finset.mem_univ i)
  obtain ⟨k,eq⟩ := div
  rw [eq,pow_mul,←hj i,(primitive (j i)).pow_eq_one,one_pow]

/-- All polynomial incidences valid on algebraically independent coordinates
persist, while any specified finite list of inequations stays valid
at a common finite-order tuple. -/
theorem specialize {ι K : Type*} [Fintype ι] [Field K] [Algebra K ℂ]
    (x : ι→ℂ) (independent : AlgebraicIndependent K x)
    (constraints : Finset (MvPolynomial ι K))
    (good : ∀ p∈constraints, aeval x p≠0) :
    ∃ y : ι→ℂ, ∃ m : ℕ, 0<m ∧ (∀i, (y i)^m=1) ∧
      (∀ p : MvPolynomial ι K, aeval x p=0 → aeval y p=0) ∧
      (∀ p∈constraints, aeval y p≠0) := by
  classical
  let P := ∏ p∈constraints, MvPolynomial.map (algebraMap K ℂ) p
  have identities (z : ι→ℂ) : eval z P=∏ p∈constraints, aeval z p := by
    simp only [P,map_prod,MvPolynomial.eval_map,MvPolynomial.aeval_def]
  have atX : eval x P≠0 := by rw [identities];exact Finset.prod_ne_zero_iff.mpr good
  have nonzero : P≠0 := fun h => atX (by rw [h,map_zero])
  obtain ⟨y,m,hm,period,atY⟩ := avoid P nonzero
  refine ⟨y,m,hm,period,?_,?_⟩
  · intro p hp
    rw [independent.eq_zero_of_aeval_eq_zero p hp,map_zero]
  · rw [identities] at atY
    exact Finset.prod_ne_zero_iff.mp atY

/-- Counting old incidences with their inverse labels charges both observer
edges of a popular length a second time. For the torsion bound M=44 this
leaves at least h−22 canonically rare lengths. -/
theorem rarity_budget (h old hits frequent distinct rare incidences : ℕ)
    (core : h≤2*old+1) (newValues : h+2*old≤2*distinct+hits)
    (extraWitness : hits+2*frequent≤incidences)
    (split : distinct=rare+frequent) :
    2*h≤2*rare+incidences+1 := by omega

theorem forty_four (h old hits frequent distinct rare : ℕ)
    (core : h≤2*old+1) (newValues : h+2*old≤2*distinct+hits)
    (extraWitness : hits+2*frequent≤44) (split : distinct=rare+frequent) :
    h≤rare+22 := by
  have bound := rarity_budget h old hits frequent distinct rare 44 core newValues extraWitness split
  omega

end Erdos132.CircleTorsionSpecialization

#print axioms Erdos132.CircleTorsionSpecialization.avoid
#print axioms Erdos132.CircleTorsionSpecialization.specialize
#print axioms Erdos132.CircleTorsionSpecialization.forty_four
