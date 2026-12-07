import UpstreamMelchiorR22H1

/-! Wall chambers and vertex crossings for the affine arrangement used in
the accepted R22.H1 proof. The comparison receipt identifies that source. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.WallCuts
open OMA.P_Erdos101_erdos_101_R22_H1
noncomputable section
open scoped Classical Finset

def positiveOthers (A : Finset Line) (l : Line) (x : ℝ × ℝ) : Finset Line :=
  (A.erase l).filter (fun h => 0 < evalL h x)

def pattern (A : Finset Line) (l : Line) (x : ℝ × ℝ) (side : Bool) : Finset Line :=
  if side then insert l (positiveOthers A l x) else positiveOthers A l x

theorem mem_other {A : Finset Line} {l h : Line} (hh : h ∈ A.erase l)
    (x : ℝ × ℝ) (side : Bool) : h ∈ pattern A l x side ↔ 0 < evalL h x := by
  have hne := Finset.ne_of_mem_erase hh
  cases side <;> simp [pattern,positiveOthers,hh,hne]

theorem flip_pattern (A : Finset Line) (l : Line) (x : ℝ × ℝ) (side : Bool) :
    flipC (pattern A l x side) l = pattern A l x (!side) := by
  have hn : l ∉ positiveOthers A l x := by simp [positiveOthers]
  cases side <;> simp [pattern,flipC,hn]

/-- Both choices of side at any nonvertex point of the supporting line
are actual chambers, witnessed by a sufficiently short normal displacement. -/
theorem realized {A : Finset Line} {l : Line} (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (x : ℝ × ℝ) (onLine : evalL l x = 0)
    (regular : ∀ h ∈ A.erase l, evalL h x ≠ 0) (side : Bool) :
    pattern A l x side ∈ chambers A := by
  let C := pattern A l x side
  let q := sgnC C l
  let v : ℝ × ℝ := (q*l.1,q*l.2.1)
  have sub : C ⊆ A := by
    have base : positiveOthers A l x ⊆ A :=
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    cases side
    · exact base
    · exact Finset.insert_subset hl base
  have square : q*q = 1 := by
    by_cases hc : l ∈ C <;> simp [q,sgnC,hc]
  have normal : 0 < q * evalLin l v := by
    have hnorm := norm_sq_pos hn
    calc
      0 < l.1^2+l.2.1^2 := hnorm
      _ = q * evalLin l v := by
        change _ = q * (l.1*(q*l.1)+l.2.1*(q*l.2.1))
        calc
          _ = (q*q)*(l.1^2+l.2.1^2) := by rw [square,one_mul]
          _ = _ := by ring
  have off (h : Line) (hh : h ∈ A.erase l) : 0 < sgnC C h * evalL h x := by
    by_cases hp : 0 < evalL h x
    · have hm : h ∈ C := (mem_other hh x side).2 hp
      simpa [sgnC_mem hm] using hp
    · have hm : h ∉ C := fun hm => hp ((mem_other hh x side).1 hm)
      rw [sgnC_notMem hm]
      rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (regular h hh))
  obtain ⟨e,he,perturb⟩ := exists_pos_perturb (A.erase l)
    (fun h => sgnC C h * evalL h x) (fun h => sgnC C h * evalLin h v) off
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
    (x.1+e*v.1,x.2+e*v.2),?_⟩
  intro h hh
  rw [evalL_add_smul]
  by_cases eq : h=l
  · subst h
    change 0 < q * (evalL l x + e*evalLin l v)
    rw [onLine,zero_add]
    nlinarith [mul_pos he normal]
  · have hp := perturb h (Finset.mem_erase.mpr ⟨eq,hh⟩)
    change 0 < sgnC C h * (evalL h x + e*evalLin h v)
    linarith only [hp]

theorem is_wall {A : Finset Line} {l : Line} (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (x : ℝ × ℝ) (onLine : evalL l x=0)
    (regular : ∀ h ∈ A.erase l, evalL h x ≠ 0) (side : Bool) :
    l ∈ walls A (pattern A l x side) := by
  apply Finset.mem_filter.mpr
  exact ⟨hl, by rw [flip_pattern]; exact realized hl hn x onLine regular (!side)⟩

/-- Between two regular parameters the label of a different line changes
exactly when its intersection with the support is crossed. -/
theorem crosses_iff {A : Finset Line} {l h : Line} (hh : h ∈ A.erase l)
    (hc : crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : a ≠ interParam l h) (hb : b ≠ interParam l h) (side : Bool) :
    (h ∈ pattern A l (linePt l a) side ↔ h ∉ pattern A l (linePt l b) side) ↔
      a < interParam l h ∧ interParam l h < b := by
  simp only [mem_other hh, evalL_linePt_eq_mul_sub hc, mul_pos_iff]
  rcases lt_or_gt_of_ne hc with hneg | hpos <;> grind

/-- At one vertex all and only the other incident line labels change. -/
theorem changes_at_vertex {A : Finset Line} {l : Line} {a b v : ℝ}
    (hab : a < b)
    (transverse : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (regular : ∀ h ∈ A.erase l, a ≠ interParam l h ∧ b ≠ interParam l h)
    (onlyVertex : ∀ h ∈ A.erase l,
      (a < interParam l h ∧ interParam l h < b) ↔ interParam l h = v)
    (side : Bool) (h : Line) (hh : h ∈ A.erase l) :
    (h ∈ pattern A l (linePt l a) side ↔ h ∉ pattern A l (linePt l b) side) ↔
      evalL h (linePt l v) = 0 := by
  rw [crosses_iff hh (transverse h hh) hab (regular h hh).1 (regular h hh).2,
    onlyVertex h hh, evalL_linePt_eq_mul_sub (transverse h hh)]
  simp only [mul_eq_zero,transverse h hh,or_false,sub_eq_zero]
  exact eq_comm

end
end OMA.P_Erdos101_erdos_101_R22_H1.WallCuts
