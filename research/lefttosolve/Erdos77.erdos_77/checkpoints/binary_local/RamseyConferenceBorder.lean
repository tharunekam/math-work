import RamseyRowGramGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric

namespace Erdos77RowBalls

open Erdos77Conference

variable {V : Type*} [Fintype V] [DecidableEq V]

def centeredGram (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ :=
  ∑x : V,edgeSign G u x*edgeSign G v x

theorem centeredGram_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    centeredGram G u u=(Fintype.card V:ℤ)-1 := by
  have cell (x : V) : edgeSign G u x*edgeSign G u x=1-(if x=u then 1 else 0) := by
    by_cases eqn : x=u
    · subst x
      simp [edgeSign]
    · by_cases e : G.Adj u x <;> simp [edgeSign,eqn,eqn.symm,e]
  unfold centeredGram
  simp_rw [cell]
  simp [Finset.sum_sub_distrib]

/-- Removing the diagonal -1 from open neighborhood rows changes only
two endpoints for a pair of distinct rows. -/
theorem centeredGram_eq_open (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (ne : u≠v) :
    centeredGram G u v=openGram G u v+2*edgeSign G u v := by
  have term (x : V) : edgeSign G u x*edgeSign G v x=fullSign G u x*fullSign G v x+
      (if x=u then edgeSign G u v else 0)+(if x=v then edgeSign G u v else 0) := by
    by_cases xu : x=u
    · subst x
      by_cases e : G.Adj u v
      · have b:=e.symm
        simp_all [edgeSign,fullSign,ne_comm]
      · have b : ¬G.Adj v u:=fun h=>e h.symm
        simp_all [edgeSign,fullSign,ne_comm]
    by_cases xv : x=v
    · subst x
      by_cases e : G.Adj u v <;> simp_all [edgeSign,fullSign,ne_comm]
    · by_cases ux : G.Adj u x <;> by_cases vx : G.Adj v x <;>
        simp_all [edgeSign,fullSign,ne_comm]
  have a (j : V) : (∑x : V,if x=j then edgeSign G u v else 0)=edgeSign G u v:=by simp
  unfold centeredGram openGram
  simp_rw [term,Finset.sum_add_distrib,a]
  ring

/-- Exact punctured Gram entries in a graph attaining the conference
Ramsey bound. Their value is independent of the pair's color. -/
theorem centeredGram_at_conference (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1)
    {u v : V} (ne : u≠v) : centeredGram G u v = -1 := by
  obtain ⟨rows,complete⟩:=saturation_at_equality G hk bp cap order red blue
  have zero : edgeDeficit G B u v=0 := by
    rw [edgeDeficit,edgeBudget,if_neg ne,complete u v ne]
    omega
  have cast : (Fintype.card V:ℤ)=4*(B:ℤ)+1:=by exact_mod_cast order
  have gap : 4*(B:ℤ)+1-(Fintype.card V:ℤ)=0 := by omega
  rw [centeredGram_eq_open G ne,openGram_deficit_formula G B ne]
  dsimp only
  rw [rows,rows,zero,gap]
  by_cases e : G.Adj u v <;> simp [e,edgeSign,ne]

/-- Adjoin one row and one column of +1 signs to the zero-diagonal signed
adjacency table. This is the classical bordered Seidel construction. -/
def borderedConference (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix (Option V) (Option V) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some u, some v => edgeSign G u v

theorem borderedConference_symmetric (G : SimpleGraph V) [DecidableRel G.Adj] :
    (borderedConference G).IsSymm := by
  ext i j
  cases i with
  | none => cases j <;> rfl
  | some u =>
    cases j with
    | none => rfl
    | some v =>
      change edgeSign G v u=edgeSign G u v
      simp [edgeSign,eq_comm,G.adj_comm u v]

/-- Every Ramsey avoider at exact conference order gives a genuine integral
matrix of order 4B+2 whose rows are orthogonal and have norm squared 4B+1. -/
theorem borderedConference_gram (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1) :
    borderedConference G*(borderedConference G).transpose=(Fintype.card V:ℤ) • 1 := by
  obtain ⟨rows,_⟩:=saturation_at_equality G hk bp cap order red blue
  ext i j
  change (∑x : Option V,borderedConference G i x*borderedConference G j x)=
    (Fintype.card V:ℤ)*(1 : Matrix (Option V) (Option V) ℤ) i j
  rw [Fintype.sum_option,Matrix.one_apply]
  cases i with
  | none => cases j <;> simp [borderedConference,rows]
  | some u =>
    cases j with
    | none => simp [borderedConference,rows]
    | some v =>
      change 1*1+centeredGram G u v=(Fintype.card V:ℤ)*(if some u=some v then 1 else 0)
      by_cases eqn : u=v
      · subst v
        rw [centeredGram_diagonal]
        simp
      · have gram:=centeredGram_at_conference G hk bp cap red blue order eqn
        simp [eqn,gram]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.centeredGram_diagonal
#print axioms Erdos77RowBalls.centeredGram_eq_open
#print axioms Erdos77RowBalls.centeredGram_at_conference
#print axioms Erdos77RowBalls.borderedConference_symmetric
#print axioms Erdos77RowBalls.borderedConference_gram
