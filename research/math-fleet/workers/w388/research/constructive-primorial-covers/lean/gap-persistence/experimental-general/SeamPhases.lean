prelude
import SeamGap

namespace W388GapPersistence

private theorem same_hit_le {m q t u : Nat} (cop : m.Coprime q) (ord : t ≤ u) (bound : u < q)
    (ta : q ∣ t*m+1) (ua : q ∣ u*m+1) : t = u := by
  have divides := Nat.dvd_sub ua ta
  have eq : u*m+1-(t*m+1)=(u-t)*m := by rw [Nat.sub_mul]; omega
  have small := cop.symm.dvd_of_dvd_mul_right (eq ▸ divides : q ∣ (u-t)*m)
  apply Classical.byContradiction
  intro diff
  have := Nat.le_of_dvd (by omega : 0 < u-t) small
  omega

private theorem same_hit {m q t u : Nat} (cop : m.Coprime q)
    (tb : t < q) (ub : u < q) (ta : q ∣ t*m+1) (ua : q ∣ u*m+1) : t = u := by
  rcases Nat.le_total t u with le | le
  · exact same_hit_le cop le ub ta ua
  · exact (same_hit_le cop le tb ua ta).symm

private theorem mirror_hit {m q t : Nat} (mp : 0 < m) (tp : 0 < t) (bound : t < q) :
    q ∣ t*m-1 ↔ q ∣ (q-t)*m+1 := by
  have pos := Nat.mul_pos tp mp
  have le := Nat.mul_le_mul_right m (Nat.le_of_lt bound)
  have eq : (q-t)*m+1 = q*m-(t*m-1) := by rw [Nat.sub_mul]; omega
  rw [eq]
  exact (Nat.dvd_sub_iff_right (by omega : t*m-1 ≤ q*m) (Nat.dvd_mul_right q m)).symm

/-- Classification by the first nontrivial old unit for any new odd prime. -/
theorem classify_seams_first_unit {m q R s : Nat} (three : 3 ≤ q) (s2 : 2 ≤ s) (sq : s ≤ q) (room : s < m) (cop : m.Coprime q)
    (unit : ∀ x, (¬q ∣ x) → q.Coprime x)
    (su : m.Coprime s) (first : ∀ j, 2 ≤ j → j < s → ¬m.Coprime j)
    (rt : R < q) (chosen : q ∣ R*m+1) :
    0 < R ∧ 0 < q-R ∧ q-R < q ∧ R ≠ q-R ∧
    ∀ t, 0 < t → t < q →
      (t = R → IsGap (m*q) (t*m-1) (t*m+s)) ∧
      (t = q-R → IsGap (m*q) (t*m-s) (t*m+1)) ∧
      (t ≠ R → t ≠ q-R → IsGap (m*q) (t*m-1) (t*m+1)) := by
  have rp : 0 < R := by
    apply Classical.byContradiction
    intro hz
    have eq : R=0 := by omega
    have one : q ∣ 1 := by simpa only [eq,Nat.zero_mul,Nat.zero_add] using chosen
    have := Nat.eq_one_of_dvd_one one
    omega
  have disjoint : R ≠ q-R := by
    intro e
    have negHit := (mirror_hit (m:=m) (by omega) rp rt).mpr (e ▸ chosen)
    have large := Nat.mul_pos rp (by omega : 0 < m)
    have eq : R*m+1-(R*m-1)=2 := by omega
    have := Nat.le_of_dvd (by decide : 0 < 2) (eq ▸ Nat.dvd_sub chosen negHit : q ∣ 2)
    omega
  refine ⟨rp,by omega,by omega,disjoint,?_⟩
  intro t tp tb
  have minK := Nat.mul_le_mul_right m (show 1 ≤ t by omega)
  rw [Nat.one_mul] at minK
  have bound := Nat.mul_le_mul_right m (show t+1 ≤ q by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q m] at bound
  have st : s < t*m := by omega
  have sp : t*m+s < m*q := by omega
  have period : m ∣ t*m := Nat.dvd_mul_left _ _
  have plus : q ∣ t*m+1 ↔ t=R :=
    ⟨fun h => same_hit cop tb rt h chosen,fun h => h.symm ▸ chosen⟩
  have minus : q ∣ t*m-1 ↔ t=q-R := by
    rw [mirror_hit (by omega : 0 < m) tp tb]
    constructor
    · intro h
      have := same_hit cop (by omega : q-t < q) rt h chosen
      omega
    · intro e
      have eq : q-t=R := by omega
      exact eq.symm ▸ chosen
  refine ⟨fun eq => seam_deleted_right_first_unit (by omega) three s2 sq st sp period (plus.mpr eq) su unit first,
    fun eq => seam_deleted_left_first_unit (by omega) three s2 sq st sp period (minus.mpr eq) su unit first,?_⟩
  intro np nm
  exact seam_both_survive (by omega) (by omega) (by omega) period
    (fun h => nm (minus.mp h)) (fun h => np (plus.mp h)) unit

/-- Out of the q-1 internal seams, exactly the two reflected phases
    indexed by R and q-R give a gap of width q+1. Every remaining seam
    has the ordinary gap of width 2. The theorem records the endpoints
    in the first product period. -/
theorem classify_all_seams {m q R : Nat} (three : 3 ≤ q) (room : q < m) (cop : m.Coprime q)
    (unit : ∀ x, (¬q ∣ x) → q.Coprime x)
    (first : ∀ s, 2 ≤ s → s < q → ¬m.Coprime s)
    (rt : R < q) (chosen : q ∣ R*m+1) :
    0 < R ∧ 0 < q-R ∧ q-R < q ∧ R ≠ q-R ∧
    ∀ t, 0 < t → t < q →
      (t = R → IsGap (m*q) (t*m-1) (t*m+q)) ∧
      (t = q-R → IsGap (m*q) (t*m-q) (t*m+1)) ∧
      (t ≠ R → t ≠ q-R → IsGap (m*q) (t*m-1) (t*m+1)) :=
  classify_seams_first_unit three (by omega) (Nat.le_refl _) room cop unit cop first rt chosen

#print axioms classify_seams_first_unit
#print axioms classify_all_seams

end W388GapPersistence
