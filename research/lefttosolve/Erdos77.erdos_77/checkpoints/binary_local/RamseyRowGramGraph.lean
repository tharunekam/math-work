import ConferenceSaturation

namespace Erdos77RowBalls

open Erdos77Moments Erdos77Conference

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary open neighborhood sign, including the negative diagonal. -/
def fullSign (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) : ℤ :=
  if G.Adj u x then 1 else -1

def openGram (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℤ :=
  ∑x : V,fullSign G u x*fullSign G v x

theorem openGram_from_common (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    openGram G u v=(Fintype.card V:ℤ)-2*G.degree u-2*G.degree v+
      4*(commonFinset G {u,v}).card := by
  have adg (w : V) : (∑x : V,if G.Adj w x then (1:ℤ) else 0)=(G.degree w:ℤ) := by
    rw [Finset.sum_boole,←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
  have sc : Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x)=commonFinset G {u,v} := by
    ext x
    simp
  have common : (∑x : V,if G.Adj u x ∧ G.Adj v x then (1:ℤ) else 0)=
      ((commonFinset G {u,v}).card:ℤ) := by rw [Finset.sum_boole,sc]
  have term (x : V) : fullSign G u x*fullSign G v x=
      1-2*(if G.Adj u x then (1:ℤ) else 0)-2*(if G.Adj v x then 1 else 0)+
        4*(if G.Adj u x ∧ G.Adj v x then 1 else 0) := by
    by_cases ux : G.Adj u x <;> by_cases vx : G.Adj v x <;> simp [fullSign,ux,vx]
  unfold openGram
  simp_rw [term]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,adg,common,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

/-- Changing colors adds four to the Gram entry of a blue pair when passing
from blue open rows back to red. The two outside endpoints each contribute two. -/
theorem openGram_of_blue (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (ne : u≠v) (blue : ¬G.Adj u v) :
    openGram G u v=openGram Gᶜ u v+4 := by
  have vu : v≠u := Ne.symm ne
  have flipped : ¬G.Adj v u:=fun e=>blue e.symm
  have term (x : V) : fullSign G u x*fullSign G v x=
      fullSign Gᶜ u x*fullSign Gᶜ v x+(if x=u then 2 else 0)+(if x=v then 2 else 0) := by
    by_cases xu : x=u
    · subst x
      simp_all [fullSign,SimpleGraph.compl_adj]
    by_cases xv : x=v
    · subst x
      simp_all [fullSign,SimpleGraph.compl_adj]
    have uxne : u≠x := Ne.symm xu
    have vxne : v≠x := Ne.symm xv
    by_cases ux : G.Adj u x <;> by_cases vx : G.Adj v x <;>
      simp_all [fullSign,SimpleGraph.compl_adj]
  unfold openGram
  simp_rw [term]
  have au : (∑x : V,if x=u then (2:ℤ) else 0)=2:=by simp
  have av : (∑x : V,if x=v then (2:ℤ) else 0)=2:=by simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,au,av]
  ring

/-- The signed correlation is an exact function of the two local degree
imbalances, the color of the pair and its same-color common-neighbor deficit. -/
theorem openGram_deficit_formula (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ℕ) {u v : V} (ne : u≠v) :
    let s:=(4*(B:ℤ)+1-(Fintype.card V:ℤ))
    let a:=(∑w : V,edgeSign G u w)+(∑w : V,edgeSign G v w)
    openGram G u v=(if G.Adj u v then s-3-a else s+1+a)-4*edgeDeficit G B u v := by
  dsimp only
  rw [signed_degree,signed_degree]
  by_cases e : G.Adj u v
  · rw [if_pos e,openGram_from_common,edgeDeficit,edgeBudget,if_neg ne,completions,if_pos e]
    ring
  · have comp : Gᶜ.Adj u v:=⟨ne,e⟩
    rw [if_neg e,openGram_of_blue G ne e,openGram_from_common,edgeDeficit,edgeBudget,
      if_neg ne,completions,if_neg e,if_pos comp]
    have du:=G.degree_compl u
    have dv:=G.degree_compl v
    have hu:=G.degree_lt_card_verts u
    have hv:=G.degree_lt_card_verts v
    omega

omit [DecidableEq V] in
theorem openGram_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    openGram G u u=(Fintype.card V:ℤ) := by
  have term (x : V) : fullSign G u x*fullSign G u x=1 := by
    by_cases h : G.Adj u x <;> simp [fullSign,h]
  simp [openGram,term]

/-- Exact first moment, including the negative diagonal in the open
neighborhood rows. Symmetry allows counting the squared column sums. -/
theorem openGram_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑u : V,∑v : V,openGram G u v)=∑x : V,((∑u : V,edgeSign G x u)-1)^2 := by
  have symm (u v : V) : fullSign G u v=fullSign G v u := by
    simp only [fullSign,G.adj_comm u v]
  have row (x : V) : (∑u : V,fullSign G x u)=(∑u : V,edgeSign G x u)-1 := by
    have cell (u : V) : fullSign G x u=edgeSign G x u-(if u=x then 1 else 0) := by
      by_cases e : u=x
      · subst u
        simp [fullSign,edgeSign]
      · by_cases h : G.Adj x u <;> simp [fullSign,edgeSign,e,Ne.symm e,h]
    simp_rw [cell]
    simp [Finset.sum_sub_distrib]
  calc
    _ = ∑u : V,∑x : V,∑v : V,fullSign G u x*fullSign G v x := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑x : V,∑u : V,∑v : V,fullSign G u x*fullSign G v x := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [←Finset.mul_sum,←Finset.sum_mul]
      rw [←pow_two]
      have cols : (∑u : V,fullSign G u x)=∑u : V,fullSign G x u :=
        Finset.sum_congr rfl (fun u _=>symm u x)
      rw [cols,row]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.openGram_from_common
#print axioms Erdos77RowBalls.openGram_of_blue
#print axioms Erdos77RowBalls.openGram_deficit_formula
#print axioms Erdos77RowBalls.openGram_diagonal
#print axioms Erdos77RowBalls.openGram_sum
