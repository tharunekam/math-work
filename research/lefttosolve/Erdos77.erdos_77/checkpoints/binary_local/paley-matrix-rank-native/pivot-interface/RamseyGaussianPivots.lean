module
prelude
public import Init.Data.List.Sublist
public import Init.ByCases
public import Init.Grind.Ring.Field
public import Init.Grind
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Classical
public import Init.Omega

@[expose] public section

namespace Erdos77GaussianPivots

open Lean.Grind

/-- Recursively indexed length-r coordinate vectors. -/
def Vec (K : Type) : Nat → Type
  | 0 => Unit
  | r+1 => K × Vec K r

def dot {K : Type} [Field K] : (r : Nat) → Vec K r → Vec K r → K
  | 0,_,_ => 0
  | r+1,x,y => x.1*y.1+dot r x.2 y.2

def subtractScaled {K : Type} [Field K] : (r : Nat) → Vec K r → K → Vec K r → Vec K r
  | 0,_,_,_ => ()
  | r+1,v,c,w => (v.1-c*w.1,subtractScaled r v.2 c w.2)

theorem dot_subtractScaled {K : Type} [Field K] (r : Nat) (x v : Vec K r)
    (c : K) (w : Vec K r) :
    dot r x (subtractScaled r v c w)=dot r x v-c*dot r x w := by
  induction r with
  | zero => simp only [dot]; grind
  | succ n ih =>
    simp only [subtractScaled,dot,ih x.2 v.2 w.2]
    grind

/-- On an arbitrary finite list of columns, at most r actual columns
determine all scalar products with vectors of length r. -/
theorem determining_coordinates {K W : Type} [Field K] (r : Nat) (col : W → Vec K r)
    (S : List W) : ∃ P : List W, P⊆S ∧ P.length≤r ∧
    ∀ x y : Vec K r, (∀ p∈P,dot r x (col p)=dot r y (col p)) →
      ∀ z∈S,dot r x (col z)=dot r y (col z) := by
  classical
  induction r with
  | zero => exact ⟨[],by simp,by simp,fun _ _ _ _ _ => rfl⟩
  | succ r ih =>
    by_cases pivot : ∃ p∈S,(col p).1≠0
    · obtain ⟨p,hp,nonzero⟩ := pivot
      let ratio := fun j => (col j).1/(col p).1
      let residual := fun j => subtractScaled r (col j).2 (ratio j) (col p).2
      have coef (j) : ratio j*(col p).1=(col j).1 := by
        simp only [ratio,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel nonzero,Semiring.mul_one]
      have expand (x : Vec K (r+1)) (j) :
          dot (r+1) x (col j) = dot r x.2 (residual j)+ratio j*dot (r+1) x (col p) := by
        simp only [dot,residual,dot_subtractScaled]
        calc
          _ = x.1*(ratio j*(col p).1)+dot r x.2 (col j).2 := by rw [coef]
          _ = _ := by grind
      obtain ⟨Q,qs,sz,recover⟩ := ih residual
      refine ⟨p::Q,List.cons_subset.mpr ⟨hp,qs⟩,by simp; omega,?_⟩
      intro x y same z hz
      have atp := same p (List.mem_cons_self ..)
      have atq (q) (hq : q∈Q) : dot r x.2 (residual q)=dot r y.2 (residual q) := by
        have equality := same q (List.mem_cons_of_mem _ hq)
        rw [expand x q,expand y q,atp] at equality
        grind
      rw [expand x z,expand y z,atp,recover x.2 y.2 atq z hz]
    · let lower := fun j => (col j).2
      obtain ⟨P,ps,sz,recover⟩ := ih lower
      have zero (j) (hj : j∈S) : (col j).1=0 := Classical.byContradiction (fun h => pivot ⟨j,hj,h⟩)
      have reduce (x : Vec K (r+1)) (j) (hj : j∈S) : dot (r+1) x (col j)=dot r x.2 (lower j) := by
        simp only [dot,zero j hj,Semiring.mul_zero,lower]
        grind
      refine ⟨P,ps,by omega,?_⟩
      intro x y same z hz
      rw [reduce x z hz,reduce y z hz]
      apply recover x.2 y.2 _ z hz
      intro p hp
      simpa only [reduce x p (ps hp),reduce y p (ps hp)] using same p hp

end Erdos77GaussianPivots

#print axioms Erdos77GaussianPivots.dot_subtractScaled
#print axioms Erdos77GaussianPivots.determining_coordinates
