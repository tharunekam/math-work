import CircleChordProgressions

namespace Erdos132.PuncturedWalk
open Erdos132.CircleChordProgressions (sq sq_pos consecutive segment)

private theorem sq_neg (b : ℂ) : sq (-b)=sq b := by
  simp [sq]

/-- The first three lag lengths already determine the separation of any
two step vectors whose indices differ by two. -/
theorem third_lag (a b c : ℂ) :
    sq (a+b+c)+sq (a-c)=sq (a+b)+sq (b+c)+sq a+sq c-sq b := by
  simp only [sq,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

/-- A plane walk with three constant lag lengths has either alternating
step vectors or a geometric progression of step vectors. -/
theorem shift_dichotomy (u : Nat → ℂ) (top : Nat) (L H J : ℝ) (positive : 0<L)
    (first : ∀ i, i≤top → sq (u i)=L)
    (second : ∀ i, i+1≤top → sq (u i+u (i+1))=H)
    (third : ∀ i, i+2≤top → sq (u i+u (i+1)+u (i+2))=J) :
    (∀ i, i+2≤top → u (i+2)=u i) ∨
    (∀ i, i≤top → u i=u 0*(u 1/u 0)^i) := by
  have diff (i : Nat) (hi : i+2≤top) : sq (u i-u (i+2))=2*H+L-J := by
    have eq := third_lag (u i) (u (i+1)) (u (i+2))
    rw [third i hi,second i (by omega),second (i+1) hi,
      first i (by omega),first (i+2) hi,first (i+1) (by omega)] at eq
    linarith
  have ne (i : Nat) (hi : i≤top) : u i ≠ 0 := by
    intro z
    have h := first i hi
    simp [z,sq] at h
    linarith
  by_cases zero : 2*H+L-J=0
  · left
    intro i hi
    by_contra bad
    have bounded := sq_pos (sub_ne_zero.mpr (Ne.symm bad))
    rw [diff i hi,zero] at bounded
    exact (lt_irrefl _ bounded)
  · right
    apply segment u top ne
    intro i hi
    have distinct : u i ≠ u (i+2) := by
      intro same
      have h := diff i hi
      rw [same,sub_self] at h
      have vac : sq (0:ℂ)=0 := by norm_num [sq]
      exact zero (h.symm.trans vac)
    have radial : sq (-(u (i+1)))=L := (sq_neg _).trans (first (i+1) (by omega))
    have chords : sq (u i- -(u (i+1)))=sq (u (i+2)- -(u (i+1))) := by
      rw [sub_neg_eq_add,sub_neg_eq_add,add_comm (u (i+2)) (u (i+1))]
      exact (second i (by omega)).trans (second (i+1) hi).symm
    have relation := consecutive (b:= -(u (i+1))) (neg_ne_zero.mpr (ne (i+1) (by omega)))
      distinct ((first i (by omega)).trans radial.symm) ((first (i+2) hi).trans radial.symm) chords
    simpa only [neg_sq] using relation

/-- An alternating pair of nonopposite steps cannot satisfy both long-chord
identities of the twelve-point punctured regular-thirteen word. -/
theorem no_alternating_metric {a b : ℂ} (same : sq a=sq b) (different : a+b≠0)
    (ten_three : sq (5*(a+b))=sq (2*a+b))
    (eight_five : sq (4*(a+b))=sq (3*a+2*b)) : False := by
  have pos := sq_pos different
  have zero : sq (a+b)=0 := by
    norm_num [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at same ten_three eight_five ⊢
    linear_combination (1/13:ℝ)*ten_three - (1/13:ℝ)*eight_five - (1/13:ℝ)*same
  linarith

end Erdos132.PuncturedWalk
#print axioms Erdos132.PuncturedWalk.third_lag
#print axioms Erdos132.PuncturedWalk.shift_dichotomy
#print axioms Erdos132.PuncturedWalk.no_alternating_metric
