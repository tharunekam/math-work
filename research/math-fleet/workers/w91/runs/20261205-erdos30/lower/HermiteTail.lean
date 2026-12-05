import HermiteNodes
import Mathlib.GroupTheory.OrderOfElement

/-! The three omitted directions are the only contributors to the critical sum. -/

namespace W91.HermiteTail

open W91.HermiteNodes

variable {K : Type*} [Field K]

private theorem unique_tail_index (w : K) (r : ℕ) (hr : 2 ≤ r) (ho : orderOf w=r+2)
    {i j : ℕ} (hi : i<2*r+1) (hj : r-1≤j) (hj' : j<r+2) (he : w^i=w^j) : i=j := by
  have inj {u v : ℕ} (hu : u<r+2) (hv : v<r+2) (h : w^u=w^v) : u=v :=
    pow_injOn_Iio_orderOf (x := w) (by change u<orderOf w; omega)
      (by change v<orderOf w; omega) h
  by_cases hshort : i<r+2
  · exact inj hshort hj' he
  · have hw : w^(r+2)=1 := ho ▸ pow_orderOf_eq_one w
    have he' : w^(i-(r+2))=w^j := by
      calc
        _ = w^(i-(r+2))*w^(r+2) := by rw [hw,mul_one]
        _ = w^i := by rw [← pow_add]; congr 1 <;> omega
        _ = w^j := he
    have hbad := inj (u := i-(r+2)) (v := j) (by omega) hj' he'
    omega

theorem three_term_sum (w : K) (A : ℕ → K) (r : ℕ) (hr : 2≤r)
    (ho : orderOf w=r+2) (hc : (r:K)+1=0) :
    let a := w^(r-1)
    let b := w^r
    let c := w^(r+1)
    (∑ i ∈ Finset.range (2*r+1), A i * homogeneous [a,b,c,w^i] r) =
      A (r-1)*(1/((a-b)*(a-c))) +
      A r*(1/((b-a)*(b-c))) + A (r+1)*(1/((c-a)*(c-b))) := by
  classical
  let a := w^(r-1)
  let b := w^r
  let c := w^(r+1)
  change (∑ i ∈ Finset.range (2*r+1), A i*homogeneous [a,b,c,w^i] r) = _
  have hroot (i : ℕ) : (w^i)^(r+2)=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← ho,pow_orderOf_eq_one,one_pow]
  have distinct {i j : ℕ} (hi : i<r+2) (hj : j<r+2) (hij : i≠j) : w^i≠w^j := by
    intro h
    apply hij
    exact pow_injOn_Iio_orderOf (x := w) (by change i<orderOf w; omega)
      (by change j<orderOf w; omega) h
  have hab : a≠b := distinct (by omega) (by omega) (by omega)
  have hac : a≠c := distinct (by omega) (by omega) (by omega)
  have hbc : b≠c := distinct (by omega) (by omega) (by omega)
  have hA : homogeneous [a,b,c,a] r = 1/((a-b)*(a-c)) := by
    have hp : [a,b,c,a].Perm [b,c,a,a] :=
      (List.perm_middle (a := a) (l₁ := [b,c]) (l₂ := [a])).symm
    rw [congrFun (homogeneous_perm hp) r]
    exact four_repeat r a b c hc (hroot _) (hroot _) (hroot _) hab hac hbc
  have hB : homogeneous [a,b,c,b] r = 1/((b-a)*(b-c)) := by
    have hp : [a,b,c,b].Perm [a,c,b,b] := List.Perm.cons a (List.Perm.swap c b [b])
    rw [congrFun (homogeneous_perm hp) r]
    exact four_repeat r b a c hc (hroot _) (hroot _) (hroot _) hab.symm hbc hac
  have hC : homogeneous [a,b,c,c] r = 1/((c-a)*(c-b)) :=
    four_repeat r c a b hc (hroot _) (hroot _) (hroot _) hac.symm hbc.symm hab
  let S : Finset ℕ := {r-1,r,r+1}
  have hsub : S ⊆ Finset.range (2*r+1) := by
    intro i hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi
    apply Finset.mem_range.mpr
    omega
  have hzero (i : ℕ) (hi : i∈Finset.range (2*r+1)) (hnot : i∉S) :
      A i*homogeneous [a,b,c,w^i] r = 0 := by
    have hsmall := Finset.mem_range.mp hi
    have hne {j : ℕ} (hj : j∈S) (hl : r-1≤j) (hu : j<r+2) : w^j≠w^i := by
      intro hj'
      have he := unique_tail_index w r hr ho hsmall hl hu hj'.symm
      exact hnot (he.symm ▸ hj)
    have hai : a≠w^i := hne (by simp [S]) (by omega) (by omega)
    have hbi : b≠w^i := hne (by simp [S]) (by omega) (by omega)
    have hci : c≠w^i := hne (by simp [S]) (by omega) (by omega)
    rw [four_distinct r a b c (w^i) (hroot _) (hroot _) (hroot _) (hroot _)
      hab hac hai hbc hbi hci,mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  have hidx : r-1≠r := by omega
  have hidx' : r-1≠r+1 := by omega
  have hidx'' : r≠r+1 := by omega
  change (∑ i ∈ ({r-1,r,r+1}:Finset ℕ), A i*homogeneous [a,b,c,w^i] r) = _
  rw [Finset.sum_insert (show r-1 ∉ ({r,r+1}:Finset ℕ) by simp [hidx,hidx']),
    Finset.sum_insert (show r ∉ ({r+1}:Finset ℕ) by simp [hidx'']),Finset.sum_singleton]
  change A (r-1)*homogeneous [a,b,c,a] r + (A r*homogeneous [a,b,c,b] r +
    A (r+1)*homogeneous [a,b,c,c] r) = _
  rw [hA,hB,hC]
  ring

end W91.HermiteTail
