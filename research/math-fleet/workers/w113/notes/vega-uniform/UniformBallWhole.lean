import BallRealBounds
import BallTransport
import TransferPolytope
import GraphBilinearTransfer
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
namespace VegaFourBall

noncomputable def uniform (_ : V) : ℝ := 1/13
private theorem uniform_mass : (∑ i : V, uniform i) = 1 := by norm_num [uniform]

private theorem generator_atom (a : Atom) (k : V) :
    capReal a k = VegaTransfers.transferAtom uniform (1/26) a.1 a.2 k := by
  by_cases h : k=a.1 <;> by_cases h' : k=a.2 <;>
    simp [capReal,generator,hit,VegaTransfers.transferAtom,VegaTransfers.unitCoord,
      uniform,h,h',eq_comm] <;> norm_num
  all_goals by_cases equal : a.1 = a.2 <;> simp [equal, eq_comm] <;> norm_num <;> ring

theorem inner_uniform_ball (w : V → ℝ) (hw : ∑ i,w i = 1)
    (hd : (∑ i, |w i-uniform i|) ≤ 1/13) :
    ∃ s : V → ℝ, (∀ i, 0≤s i ∧ s i≤w i) ∧ (∑ i,s i)=1/2 ∧
      VegaTransport.form adj s s ≤ 1/26 := by
  have h2 : (∑ i, |w i-uniform i|) ≤ 2*(1/26 : ℝ) := by linarith
  obtain ⟨x,y,_,_,_,_,hpos,htotal,hmix⟩ :=
    VegaTransfers.l1_transfer_convex_combination (by decide : 0<13)
      uniform w (1/26) (by norm_num) uniform_mass hw h2
  let p (a : Atom) := x a.1 * y a.2
  have p0 (a : Atom) : 0 ≤ p a := hpos _ _
  have p1 : (∑ a : Atom,p a)=1 := by simpa only [p,Fintype.sum_prod_type] using htotal
  have pm (i : V) : VegaMixture.mix p capReal i = w i := by
    simpa only [VegaMixture.mix_apply,p,Fintype.sum_prod_type,generator_atom] using hmix i
  obtain ⟨s,hs,hm,he⟩ := VegaMixture.exists_half_of_ordered_pairs adj p p0 p1
    capReal rowReal (104/676) row_feasible row_mass real_mixed_bound
  refine ⟨s,fun i => ⟨(hs i).1, (hs i).2.trans_eq (pm i)⟩,hm,?_⟩
  calc
    _ ≤ (104/676 : ℝ) / (Fintype.card R : ℝ) := he
    _ = 1/26 := by norm_num [R]

theorem outer_uniform_ball (w : V → ℝ) (hw0 : ∀ i,0≤w i) (hw : ∑ i,w i=1)
    (hd : (∑ i, |w i-uniform i|) ≤ 2/25) :
    ∃ s : V → ℝ, (∀ i, 0≤s i ∧ s i≤w i) ∧ (∑ i,s i)=1/2 ∧
      VegaTransport.form adj s s ≤ 1/25 :=
  extend_inner_ball adj uniform w (fun _ => by norm_num [uniform]) hw0 uniform_mass hw hd
    (fun v _ hv hin => inner_uniform_ball v hv hin)

end VegaFourBall
#print axioms VegaFourBall.inner_uniform_ball
#print axioms VegaFourBall.outer_uniform_ball
