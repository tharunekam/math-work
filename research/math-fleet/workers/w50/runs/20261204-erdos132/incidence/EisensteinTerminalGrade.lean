import EisensteinGradePartners

namespace Erdos132.EisensteinTerminalGrade

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners

theorem same_word_grade (w : List Bool) (s t : Tip) (st : s≠t) :
    grade (normSq (encode w s) (encode w t))=w.length := by
  induction w with
  | nil =>
    have nz : normSq (encode [] s) (encode [] t)≠0 := by
      cases s <;> cases t <;> first | decide | contradiction
    apply (grade_iff 0 _ _ nz).mpr
    refine ⟨rfl,?_⟩
    cases s <;> cases t <;> first | decide | contradiction
  | cons b w ih =>
    have diff : encode w s≠encode w t := fun e => st ((encode_unique w w s t rfl e).2)
    have pos := norm_positive _ _ diff
    have g := (graded_same b (encode w s) (encode w t) (by omega)).2
    change grade (normSq (prepend b (encode w s)) (prepend b (encode w t)))=w.length+1
    rw [g,ih]

/-- A nonzero distance can reach the final ternary grade only within one indexed triangle. -/
theorem same_word_of_deep (w v : List Bool) (s t : Tip) (len : w.length=v.length)
    (nz : normSq (encode w s) (encode v t)≠0)
    (deep : w.length≤grade (normSq (encode w s) (encode v t))) : w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v => simp at len
  | cons b w ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      have bc : b=c := by
        apply Classical.byContradiction
        intro ne
        have e := (graded_opposite ne (encode w s) (encode v t)).2
        change w.length+1≤grade (normSq (prepend b (encode w s)) (prepend c (encode v t))) at deep
        omega
      subst c
      have nt : normSq (encode w s) (encode v t)≠0 := by
        intro z
        apply nz
        simp [encode,prepend_norm,z]
      have g := (graded_same b (encode w s) (encode v t) nt).2
      change w.length+1≤grade (normSq (prepend b (encode w s)) (prepend b (encode v t))) at deep
      have sub := ih v (by simpa using len) nt (by omega)
      rw [sub]

theorem final_grade_iff (w v : List Bool) (s t : Tip) (len : w.length=v.length)
    (nz : normSq (encode w s) (encode v t)≠0) :
    grade (normSq (encode w s) (encode v t))=w.length ↔ w=v := by
  constructor
  · intro g
    exact same_word_of_deep w v s t len nz (by omega)
  · rintro rfl
    apply same_word_grade
    rintro rfl
    apply nz
    simp [normSq]

end Erdos132.EisensteinTerminalGrade

#print axioms Erdos132.EisensteinTerminalGrade.final_grade_iff
