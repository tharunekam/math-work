module

public import ExteriorWeightProfile

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

def classNeighbors (F : Family p s q) (a : Nat) (x : Fin s) :=
  exteriorApply F (weightGroup F a) x

private theorem monotone {n : Nat} {f g : Fin n → Nat} (h : ∀ i,f i≤g i) : finiteSum f≤finiteSum g := by
  have aux (l : List (Fin n)) : onList f l≤onList g l := by
    induction l with
    | nil => simp [onList]
    | cons a l ih => exact Nat.add_le_add (h a) ih
  exact aux _

private theorem unique_mid (F : Family p s q) {x y z : Fin s} (diff : x≠y)
    (xz : F.adjacent (.inr x) (.inr z)=true) (yz : F.adjacent (.inr y) (.inr z)=true) (v : Fin s) :
    exteriorAdj F x v*exteriorAdj F v y=if v=z then 1 else 0 := by
  by_cases e : v=z
  · subst v; simp [exteriorAdj,xz,F.symmetric (.inr z) (.inr y),yz]
  · by_cases h : F.adjacent (.inr x) (.inr v)=true
    · have other : F.adjacent (.inr v) (.inr y)=false := by
        apply Bool.eq_false_iff.mpr
        intro k
        have ne : (Sum.inr x : Vertex p s)≠.inr y := fun eq => diff (Sum.inr.inj eq)
        exact e (Sum.inr.inj (F.squareFree _ _ _ _ ne h ((F.symmetric _ _).trans k) xz yz))
      simp [exteriorAdj,other,e]
    · simp [exteriorAdj,Bool.eq_false_iff.mpr h,e]

private theorem outer_codegree (F : Family p s q) {x y : Fin s} (diff : x≠y) :
    finiteSum (fun v => exteriorAdj F x v*exteriorAdj F v y)≤1 := by
  by_cases common : ∃ z : Fin s,F.adjacent (.inr x) (.inr z)=true ∧ F.adjacent (.inr y) (.inr z)=true
  · obtain ⟨z,one,two⟩ := common
    rw [sum_congr (unique_mid F diff one two),sum_delta]
    omega
  · have zero (v : Fin s) : exteriorAdj F x v*exteriorAdj F v y=0 := by
      by_cases edge : F.adjacent (.inr x) (.inr v)=true
      · have ne : F.adjacent (.inr v) (.inr y)=false :=
          Bool.eq_false_iff.mpr (fun e => common ⟨v,edge,(F.symmetric _ _).trans e⟩)
        simp [exteriorAdj,ne]
      · simp [exteriorAdj,Bool.eq_false_iff.mpr edge]
    rw [sum_congr zero,sum_const,Nat.mul_zero]
    omega

/-- Counting two-step walks in the exterior through the two designated
classes bounds their non-returning endpoints in the source class. Vertices
of other classes are permitted with arbitrary adjacency. -/
theorem class_wedge_bound (F : Family p s q) {a b α β γ : Nat} (different : a≠b)
    (x : Fin s) (inClass : coreNeighbors F x=a)
    (lowLow : ∀ v,coreNeighbors F v=a → classNeighbors F a v=α)
    (lowHigh : classNeighbors F b x=β)
    (highLow : ∀ v,coreNeighbors F v=b → classNeighbors F a v=γ) :
    α*α+β*γ+1≤weightCount F a+α+β := by
  let g := weightGroup F a
  let h := weightGroup F b
  let E := exteriorAdj F
  let walk (v y : Fin s) := (E x v*(g v+h v))*(E v y*g y)
  have ga (v) : g v=if coreNeighbors F v=a then 1 else 0 := rfl
  have hb (v) : h v=if coreNeighbors F v=b then 1 else 0 := rfl
  have amount (v) : (g v+h v)*classNeighbors F a v = g v*α+h v*γ := by
    by_cases l : coreNeighbors F v=a
    · simp [ga,hb,l,different,lowLow v l]
    · by_cases r : coreNeighbors F v=b
      · simp [ga,hb,r,Ne.symm different,highLow v r]
      · simp [ga,hb,l,r]
  have step (v) : finiteSum (walk v) = α*(E x v*g v)+γ*(E x v*h v) := by
    rw [show finiteSum (walk v)=(E x v*(g v+h v))*classNeighbors F a v from sum_scale _ _,
      Nat.mul_assoc,amount]
    grind only
  have total : finiteSum (fun v => finiteSum (walk v))=α*α+β*γ := by
    rw [sum_congr step,sum_add,sum_scale,sum_scale]
    change α*classNeighbors F a x+γ*classNeighbors F b x=_
    rw [lowLow x inClass,lowHigh,Nat.mul_comm γ β]
  have diag : finiteSum (fun v => walk v x)=α+β := by
    have term (v) : walk v x=E x v*g v+E x v*h v := by
      have sym : E v x=E x v := congrArg Bool.toNat (F.symmetric _ _)
      have active : g x=1 := if_pos inClass
      simp only [walk,sym,active,Nat.mul_one]
      change (F.adjacent (.inr x) (.inr v)).toNat*_* (F.adjacent (.inr x) (.inr v)).toNat=_
      cases e : F.adjacent (.inr x) (.inr v) <;> simp [E,exteriorAdj,e]
    rw [sum_congr term,sum_add]
    change classNeighbors F a x+classNeighbors F b x=α+β
    rw [lowLow x inClass,lowHigh]
  have column (y : Fin s) :
      finiteSum (fun v => walk v y)+(if y=x then 1 else 0)≤g y+(α+β)*(if y=x then 1 else 0) := by
    by_cases eq : y=x
    · subst y; simp [diag,ga,inClass]; omega
    · have bound (v : Fin s) : walk v y≤E x v*E v y := by
        have bits : g v+h v≤1 := by
          by_cases l : coreNeighbors F v=a
          · have r : coreNeighbors F v≠b := fun e => different (l.symm.trans e)
            simp [ga,hb,l,different]
          · by_cases r : coreNeighbors F v=b <;> simp [ga,hb,l,r,Ne.symm different]
        have single : g y≤1 := by rw [ga]; split <;> decide
        have reordered : walk v y=(E x v*E v y)*((g v+h v)*g y) := by unfold walk; ac_rfl
        rw [reordered]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul bits single)) (Nat.le_of_eq (Nat.mul_one _))
      have lim := Nat.le_trans (monotone bound) (outer_codegree F (Ne.symm eq))
      by_cases l : coreNeighbors F y=a
      · simpa [eq,ga,l] using lim
      · have zero (v : Fin s) : walk v y=0 := by simp [walk,ga,l]
        simp [sum_congr zero,sum_const,eq,ga,l]
  have bound := monotone column
  rw [sum_add,sum_delta,sum_add,sum_scale,sum_delta,Nat.mul_one,←sum_swap walk,total] at bound
  simpa only [weightCount,Nat.add_assoc] using bound

private theorem wedge_sub {α β γ m : Nat} (bound : α*α+β*γ+1≤m+α+β)
    (γpos : β=0 ∨ 0<γ) (mpos : 0<m) : α*(α-1)+β*(γ-1)≤m-1 := by
  have left : α*(α-1)+α=α*α := by
    cases α with
    | zero => decide
    | succ a => simp; grind only
  have right : β*(γ-1)+β=β*γ := by
    rcases γpos with rfl|p
    · simp
    · obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : γ≠0)
      simp [Nat.mul_succ]
  omega

/-- The subtraction form counts nonreturning wedges of each middle class. -/
theorem class_nonreturning_wedges (F : Family p s q) {a b α β γ : Nat} (different : a≠b)
    (x : Fin s) (hx : coreNeighbors F x=a)
    (aa : ∀ v,coreNeighbors F v=a → classNeighbors F a v=α)
    (ab : classNeighbors F b x=β)
    (ba : ∀ v,coreNeighbors F v=b → classNeighbors F a v=γ)
    (pos : β=0 ∨ 0<γ) (size : 0<weightCount F a) :
    α*(α-1)+β*(γ-1)≤weightCount F a-1 :=
  wedge_sub (class_wedge_bound F different x hx aa ab ba) pos size

#print axioms class_wedge_bound
#print axioms class_nonreturning_wedges

end Erdos552.ExteriorGraph
