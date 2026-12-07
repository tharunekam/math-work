import RamseyRowBallMinority
import RamseyRowBallSharp
import RamseyGridBinomial

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V]

theorem near_eq_redPart (G : SimpleGraph V) (v : V) (D : ℕ) :
    nearNeighbors G v D=redPart G v D := by
  classical
  ext x
  by_cases same : x=v
  · subst x
    simp [nearNeighbors,redPart,puncturedBall]
  · simp_all [nearNeighbors,redPart,puncturedBall,and_comm]

theorem near_compl_eq_bluePart (G : SimpleGraph V) (v : V) (D : ℕ) :
    nearNeighbors Gᶜ v D=bluePart G v D := by
  classical
  ext x
  by_cases same : x=v
  · subst x
    simp [nearNeighbors,bluePart,puncturedBall]
  · have back := Ne.symm same
    simp_all [nearNeighbors,bluePart,puncturedBall,externalDistance_compl,SimpleGraph.compl_adj,and_comm]

/-- Equality in the universal cap forces all close vertices to have
exactly the same color toward the center. -/
theorem pure_of_punctured_equality (G : SimpleGraph V) (v : V) (D : ℕ) {m : ℕ}
    (large : 2<m) (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (tight : (puncturedBall G v D).card=m*(D+1)) :
    (nearNeighbors G v D).card=0 ∨ (nearNeighbors Gᶜ v D).card=0 := by
  have cert := actual_profile_data G v D (a:=m) (b:=m) (by simpa only [max_self] using (show 0<m by omega)) red blue
  rw [max_self] at cert
  rw [near_eq_redPart,near_compl_eq_bluePart]
  exact cert.pure_of_tight large ((part_card_add G v D).trans tight)

private theorem one_side_cap (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (D : ℕ) {m : ℕ}
    (large : 2<m) (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2)) :
    (nearNeighbors G v D).card ≤ (m-1)*(D+1)+(m+1) := by
  have two : SimpleGraph.classicalRamsey 2 (m+2) ≤ m+2 := by
    have e := Erdos77Rules.classicalRamsey_choose 1 (m+1)
    simpa only [Nat.choose_one_right,show 1+(m+1)=m+2 by omega] using e
  rcases near_degree_dichotomy G v (D:=D) (s:=m-2) (by omega) red blue with low|degree
  · exact low.trans ((Nat.mul_le_mul_right _ (show m-2≤m-1 by omega)).trans (Nat.le_add_right _ _))
  · rw [show m-2+1=m-1 by omega,show m+2-(m-2+2)=2 by omega] at degree
    have sub : nearNeighbors G v D⊆G.neighborFinset v :=
      fun x h => (G.mem_neighborFinset v x).mpr ((nearNeighbors_mem G v x D).mp h).1
    have card := Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree] at card
    omega

/-- For m≥3 the balanced multipartite examples cover all possible equality
radii: no actual (m+2,m+2) avoider has a sharp radius-D ball when D>m. -/
theorem radius_le_of_punctured_equality (G : SimpleGraph V) (v : V) (D : ℕ) {m : ℕ}
    (large : 2<m) (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (tight : (puncturedBall G v D).card=m*(D+1)) : D≤m := by
  classical
  have partition := (punctured_ball_partition G v D).trans tight
  have cp : m*(D+1)≤(m-1)*(D+1)+(m+1) := by
    rcases pure_of_punctured_equality G v D large red blue tight with noRed|noBlue
    · have b := one_side_cap Gᶜ v D large blue (by simpa only [compl_compl] using red)
      omega
    · have r := one_side_cap G v D large red blue
      omega
  have sum : m*(D+1)=(m-1)*(D+1)+(D+1) := by
    rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  omega

/-- The sharp ball is a genuine maximum precisely at these radii, as soon as
m≥3. Every quantified source graph is a native Mathlib simple graph. -/
theorem exact_equality_radii {m D : ℕ} (large : 2<m) :
    (∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V) (v : V),
      G.CliqueFree (m+2) ∧ Gᶜ.CliqueFree (m+2) ∧
        (@puncturedBall V inst G v D).card=m*(D+1)) ↔ D≤m := by
  constructor
  · rintro ⟨V,inst,G,v,r,b,tight⟩
    let _ := inst
    exact radius_le_of_punctured_equality G v D large r b tight
  · intro fit
    exact ⟨Sharp.Vertex m D,inferInstance,Sharp.graph m D,none,Sharp.sharp_punctured_ball m D fit⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.near_eq_redPart
#print axioms Erdos77RowBalls.near_compl_eq_bluePart
#print axioms Erdos77RowBalls.pure_of_punctured_equality
#print axioms Erdos77RowBalls.radius_le_of_punctured_equality
#print axioms Erdos77RowBalls.exact_equality_radii
