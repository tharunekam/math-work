import RamseyGridBinomial
import Support

namespace Erdos77PascalDeficit

open Finset SimpleGraph

private theorem positive (a b : ℕ) (ha : 0<a) (hb : 0<b) : 0<classicalRamsey a b := by
  by_contra! zero
  have hit := Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card (⊥ : SimpleGraph Unit)
    a b (∅ : Finset Unit) (by simpa only [Finset.card_empty] using zero)
  rcases hit with ⟨C,sub,cl⟩ | ⟨C,sub,cl⟩
  · have ch := Finset.card_le_card sub
    rw [cl.card_eq,Finset.card_empty] at ch
    omega
  · have ch := Finset.card_le_card sub
    rw [cl.card_eq,Finset.card_empty] at ch
    omega

/-- The two-color Pascal recurrence for the exact pinned Ramsey definition. -/
theorem ramsey_pascal (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    classicalRamsey (a+1) (b+1)≤classicalRamsey a (b+1)+classicalRamsey (a+1) b := by
  classical
  let n := classicalRamsey a (b+1)+classicalRamsey (a+1) b
  by_contra! counter
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt counter
  have nonzero := positive a (b+1) ha (by omega)
  let v : Fin n := ⟨0,by dsimp [n]; omega⟩
  let A := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have deg := G.degree_lt_card_verts v
  have sum : A.card+B.card=n-1 := by
    change (G.neighborFinset v).card+(Gᶜ.neighborFinset v).card=n-1
    rw [SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.degree_compl,Fintype.card_fin]
    rw [Fintype.card_fin] at deg
    omega
  by_cases enough : classicalRamsey a (b+1)≤A.card
  · rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G a (b+1) A enough with
      ⟨C,sub,cl⟩ | ⟨C,_,cl⟩
    · exact red _ (cl.insert (fun x hx => SimpleGraph.mem_neighborFinset.mp (sub hx)))
    · exact blue _ cl
  · have other : classicalRamsey (a+1) b≤B.card := by dsimp [n] at sum; omega
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (a+1) b B other with
      ⟨C,_,cl⟩ | ⟨C,sub,cl⟩
    · exact red _ cl
    · exact blue _ (cl.insert (fun x hx => SimpleGraph.mem_neighborFinset.mp (sub hx)))

/-- Every unit saved at (4,4) is multiplied by its full Pascal
coefficient. The upper bound holds simultaneously off the diagonal. -/
theorem propagate (s : ℕ) (seed : classicalRamsey 4 4+s≤20) (i j : ℕ) :
    classicalRamsey (4+i) (4+j)+s*(i+j).choose i≤(6+i+j).choose (3+i) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simpa using seed
    | succ j ih =>
      have step := ramsey_pascal 3 (3+(j+1)) (by omega) (by omega)
      have other := Erdos77Rules.classicalRamsey_choose 2 (3+(j+1))
      rw [show 3+(j+1)=4+j by omega] at step other
      change classicalRamsey 4 (4+j+1)+s*(0+(j+1)).choose 0≤(6+0+(j+1)).choose (3+0)
      rw [Nat.choose_zero_right,Nat.mul_one]
      have old : classicalRamsey 4 (4+j)+s≤(6+j).choose 3 := by simpa using ih
      have side : classicalRamsey 3 (4+j+1)≤(6+j).choose 2 := by
        simpa only [show 2+(4+j)=6+j by omega] using other
      rw [show 6+0+(j+1)=6+j+1 by omega,Nat.choose_succ_succ' (6+j) 2]
      omega
  | succ i ih =>
    induction j with
    | zero =>
      have step := ramsey_pascal (4+i) 3 (by omega) (by omega)
      have side := Erdos77Rules.classicalRamsey_choose (4+i) 2
      have old := ih 0
      simp only [Nat.add_zero,Nat.choose_self,Nat.mul_one] at old ⊢
      rw [show 6+(i+1)=6+i+1 by omega,show 3+(i+1)=3+i+1 by omega,
        Nat.choose_succ_succ']
      have small : classicalRamsey (4+i+1) 3≤(6+i).choose (4+i) := by
        simpa only [show 4+i+2=6+i by omega] using side
      omega
    | succ j localStep =>
      have step := ramsey_pascal (4+i) (4+j) (by omega) (by omega)
      have first := ih (j+1)
      have second := localStep
      rw [show i+1+(j+1)=(i+j+1)+1 by omega,Nat.choose_succ_succ',Nat.mul_add,
        show 6+(i+1)+(j+1)=(6+i+j+1)+1 by omega,
        show 3+(i+1)=(3+i)+1 by omega,Nat.choose_succ_succ']
      rw [show i+(j+1)=i+j+1 by omega,show 6+i+(j+1)=6+i+j+1 by omega] at first
      rw [show i+1+j=i+j+1 by omega,show 6+(i+1)+j=6+i+j+1 by omega] at second
      omega

end Erdos77PascalDeficit

#print axioms Erdos77PascalDeficit.ramsey_pascal
#print axioms Erdos77PascalDeficit.propagate
