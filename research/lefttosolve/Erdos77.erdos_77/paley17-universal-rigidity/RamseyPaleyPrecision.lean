prelude
import Init.Classical
import Init.Omega
import Init.Data.List.Basic

namespace Erdos77PaleyPrecision

universe u

/-- A set containing no three different points is covered by a two-element list. -/
theorem two_exceptions {V : Type u} (bad : V → Prop)
    (few : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → bad i → bad j → bad k → False) :
    ∃ xs : List V, xs.length ≤ 2 ∧ ∀ i, i ∉ xs → ¬ bad i := by
  by_cases some : ∃ i, bad i
  · cases some with
    | intro i hi =>
      by_cases more : ∃ j, j ≠ i ∧ bad j
      · cases more with
        | intro j hj =>
          refine ⟨[i,j],by change 2 ≤ 2; decide,?_⟩
          intro k outside hk
          have ki : k ≠ i := by
            intro eq
            exact outside (eq ▸ List.Mem.head _)
          have kj : k ≠ j := by
            intro eq
            exact outside (eq ▸ List.Mem.tail _ (List.Mem.head _))
          exact few i j k (Ne.symm hj.1) (Ne.symm ki) (Ne.symm kj) hi hj.2 hk
      · refine ⟨[i],by change 1 ≤ 2; decide,?_⟩
        intro k outside hk
        apply more
        refine ⟨k,?_,hk⟩
        intro eq
        exact outside (eq ▸ List.Mem.head _)
  · exact ⟨[],by change 0 ≤ 2; decide,fun i _ hi => some ⟨i,hi⟩⟩

/-- If every three distinct valuations sum to at least t, at most two sites can
fall below ceiling(t/3). -/
theorem third_precision {V : Type u} (v : V → Nat) (t : Nat)
    (triples : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → t ≤ v i + v j + v k) :
    ∃ xs : List V, xs.length ≤ 2 ∧ ∀ i, i ∉ xs → (t+2)/3 ≤ v i := by
  have stop := two_exceptions (fun i => 3*v i < t) (by
    intro i j k ij ik jk bi bj bk
    have sum := triples i j k ij ik jk
    omega)
  cases stop with
  | intro xs h =>
    exact ⟨xs,h.1,fun i outside => by have := h.2 i outside; omega⟩

/-- With one unit site, the third-smallest valuation is at least ceiling(t/2). -/
theorem half_precision_of_unit {V : Type u} (v : V → Nat) (t : Nat)
    (triples : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → t ≤ v i + v j + v k)
    (u : V) (unit : v u = 0) :
    ∃ xs : List V, xs.length ≤ 2 ∧ ∀ i, i ∉ xs → (t+1)/2 ≤ v i := by
  have pair (i j : V) (ui : u ≠ i) (uj : u ≠ j) (ij : i ≠ j) :
      t ≤ v i + v j := by
    have h := triples u i j ui uj ij
    omega
  have stop := two_exceptions (fun i => 2*v i < t) (by
    intro i j k ij ik jk bi bj bk
    by_cases ui : u = i
    · have h := pair j k (ui ▸ ij) (ui ▸ ik) jk
      omega
    · by_cases uj : u = j
      · have h := pair i k ui (uj ▸ jk) ik
        omega
      · have h := pair i j ui uj ij
        omega)
  cases stop with
  | intro xs h =>
    exact ⟨xs,h.1,fun i outside => by have := h.2 i outside; omega⟩

/-- Two different unit sites leave the full remaining precision at every other site. -/
theorem full_precision_of_two_units {V : Type u} (v : V → Nat) (t : Nat)
    (triples : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → t ≤ v i + v j + v k)
    (i j : V) (ij : i ≠ j) (hi : v i = 0) (hj : v j = 0)
    (k : V) (ik : i ≠ k) (jk : j ≠ k) : t ≤ v k := by
  have h := triples i j k ij ik jk
  omega

end Erdos77PaleyPrecision

#print axioms Erdos77PaleyPrecision.two_exceptions
#print axioms Erdos77PaleyPrecision.third_precision
#print axioms Erdos77PaleyPrecision.half_precision_of_unit
#print axioms Erdos77PaleyPrecision.full_precision_of_two_units
