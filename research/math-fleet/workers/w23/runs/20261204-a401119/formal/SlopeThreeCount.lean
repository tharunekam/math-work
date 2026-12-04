import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AbsoluteArtinSchreier
import Mathlib

namespace MathFleet.W23.A401119

/-- A half-sized subset of the whole field that omits zero must meet its
inverse inside the multiplicative group, which has one fewer element. -/
theorem exists_inverse_pair_in_half_finset {K : Type*} [Field K] [Fintype K]
    (A : Finset K) (hzero : 0 ∉ A) (hhalf : Fintype.card K ≤ A.card+A.card) :
    ∃ u ∈ A, u⁻¹ ∈ A := by
  classical
  let B:=A.image (fun u : K => u⁻¹)
  have hB : B.card=A.card := Finset.card_image_of_injective _ inv_injective
  by_contra h
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hxb
    exact h ⟨u,hu,he.symm ▸ hx⟩
  have hnot : (0:K)∉A∪B := by
    intro hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact hzero hz
    · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hz
      exact hzero ((inv_eq_zero.mp he) ▸ hu)
  have hlt:=Finset.card_lt_univ_of_notMem hnot
  rw [Finset.card_union_of_disjoint hdis,hB] at hlt
  exact (Nat.not_lt_of_ge hhalf) hlt

theorem asTraceSum_add {K : Type*} [Field K] [CharP K 2] (m : ℕ) (a b : K) :
    asTraceSum m (a+b)=asTraceSum m a+asTraceSum m b := by
  simp only [asTraceSum,add_pow_char_pow,Finset.sum_add_distrib]

theorem asTraceSum_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (m : ℕ) (x : K) : f (asTraceSum m x)=asTraceSum m (f x) := by
  simp only [asTraceSum,map_sum,map_pow]

theorem asTraceSum_one_zero_even {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (hm : Even m) : asTraceSum m (1:K)=0 := by
  obtain ⟨r,hr⟩:=hm
  rw [hr]
  exact asTraceSum_double_of_fixed (one_pow (2^r))

/-- Both an element and its reciprocal have absolute trace one, for any
positive binary extension degree. Surjectivity gives the half-size estimate
by translation; no Kloosterman bound is needed. -/
theorem exists_mutual_trace_one {m : ℕ} (hm : m≠0) :
    ∃ u : GaloisField 2 m, asTraceSum m u=1 ∧ asTraceSum m u⁻¹=1 := by
  classical
  let K:=GaloisField 2 m
  let _ : Fintype K:=Fintype.ofFinite _
  let T:=Algebra.trace (ZMod 2) K
  let A:Finset K:=Finset.univ.filter (fun x=>T x=1)
  obtain ⟨v,hv⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have hv' : T v=1 := hv
  have memA (x : K) : x∈A ↔ T x=1 := by simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have hzero : 0∉A := by rw [memA,map_zero]; exact zero_ne_one
  have bits (z : ZMod 2) : z=0 ∨ z=1 := by fin_cases z <;> decide
  let B:=A.image (fun x : K=>x+v)
  have sub : (Finset.univ : Finset K) ⊆ A∪B := by
    intro x _
    rcases bits (T x) with hx|hx
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨x+v,(memA _).mpr ?_,?_⟩
      · rw [map_add,hx,hv',zero_add]
      · rw [CharTwo.add_cancel_right]
    · exact Finset.mem_union.mpr (Or.inl ((memA _).mpr hx))
  have hi : Function.Injective (fun x : K => x+v) := fun _ _ e => add_right_cancel e
  have hb : B.card=A.card := Finset.card_image_of_injective _ hi
  have hhalf := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  rw [Finset.card_univ,hb] at hhalf
  obtain ⟨u,hu,hu'⟩ := exists_inverse_pair_in_half_finset A hzero hhalf
  have trans (x : K) (hx : x∈A) : asTraceSum m x=1 := by
    rw [←algebraMap_trace_eq_asTraceSum hm]
    have e:= (memA x).mp hx
    change Algebra.trace (ZMod 2) K x=1 at e
    rw [e,map_one]
  exact ⟨u,trans u hu,trans u⁻¹ hu'⟩

end MathFleet.W23.A401119
