import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

/-- All incidences between columns of U and still-unused rows. -/
private theorem remaining_incidences {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (U : Finset X) (T : Finset Y) (N : X → Finset Y) :
    (∑ y ∈ (univ \ T), (U.filter (fun x => y ∈ N x)).card) =
      ∑ x ∈ U, ((N x) \ T).card := by
  classical
  have row (y : Y) : (U.filter (fun x => y∈N x)).card =
      ∑ x ∈ U, if y∈N x then 1 else 0 := by simp [Finset.sum_boole]
  have col (x : X) : (∑ y ∈ (univ \ T), if y∈N x then 1 else 0) =
      ((N x) \ T).card := by
    have e : ((univ \ T).filter (fun y => y∈N x)) = N x \ T := by
      ext y
      simp [and_comm]
    calc
      _ = ((univ \ T).filter (fun y => y∈N x)).card := by rw [Finset.sum_boole]
      _ = _ := congrArg Finset.card e
  simp_rw [row]
  rw [sum_comm]
  simp_rw [col]

/-- Exactly r distinct rows retain a common set of columns. If every
initial column has at least s neighbors, the loss is at most the ratio
of falling factorials (N)_r/(s)_r. This estimate has no repeated rows,
and holds through the full range r ≤ s ≤ N. -/
theorem many_distinct_common_sections {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (H : Finset X) (N : X → Finset Y) (s : ℕ) (cap : s ≤ Fintype.card Y)
    (degree : ∀ x∈H, s≤(N x).card) (r : ℕ) (hr : r≤ s) :
    ∃ (T : Finset Y) (U : Finset X), T.card=r ∧ U⊆H ∧
      H.card * s.descFactorial r ≤ U.card * (Fintype.card Y).descFactorial r ∧
      ∀ x∈U, T⊆N x := by
  classical
  induction r with
  | zero => exact ⟨∅,H,by simp,Subset.rfl,by simp,fun _ _ => empty_subset _⟩
  | succ j ih =>
    obtain ⟨T,U,card,sub,loss,inside⟩ := ih (by omega)
    let unused := (univ : Finset Y) \ T
    have uc : unused.card=Fintype.card Y-j := by
      simpa only [unused,card_univ,card] using card_sdiff_of_subset (subset_univ T)
    have upos : 0<unused.card := by rw [uc]; omega
    let row (y : Y) := U.filter (fun x => y∈N x)
    obtain ⟨y,hy,best⟩ := exists_max_image unused (fun y => (row y).card) (card_pos.mp upos)
    have degree' (x : X) (hx : x∈U) : s-j ≤ (N x \ T).card := by
      rw [card_sdiff_of_subset (inside x hx),card]
      exact Nat.sub_le_sub_right (degree x (sub hx)) _
    have total : U.card*(s-j) ≤ ∑ y∈unused, (row y).card := by
      have le := sum_le_sum (s:=U) (fun x hx => degree' x hx)
      simpa only [row,unused,remaining_incidences,sum_const,nsmul_eq_mul,Nat.cast_id] using le
    have bestTotal : (∑ z∈unused, (row z).card) ≤ unused.card*(row y).card := by
      have le := sum_le_sum (s:=unused) (fun z hz => best z hz)
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using le
    have one := total.trans bestTotal
    rw [uc] at one
    have fresh : y∉T := (mem_sdiff.mp hy).2
    refine ⟨insert y T,row y,?_,?_,?_,?_⟩
    · simp [fresh,card]
    · exact fun x hx => sub (mem_filter.mp hx).1
    · simp only [Nat.descFactorial_succ]
      calc
        H.card * ((s-j) * s.descFactorial j) = (H.card*s.descFactorial j)*(s-j) := by ac_rfl
        _ ≤ (U.card*(Fintype.card Y).descFactorial j)*(s-j) := Nat.mul_le_mul_right _ loss
        _ = (U.card*(s-j))*(Fintype.card Y).descFactorial j := by ac_rfl
        _ ≤ ((Fintype.card Y-j)*(row y).card)*(Fintype.card Y).descFactorial j := Nat.mul_le_mul_right _ one
        _ = (row y).card*((Fintype.card Y-j)*(Fintype.card Y).descFactorial j) := by ac_rfl
    · intro x hx z hz
      rcases mem_insert.mp hz with eq|old
      · subst z
        exact (mem_filter.mp hx).2
      · exact inside x (mem_filter.mp hx).1 old

end E138Regularity.Higher
