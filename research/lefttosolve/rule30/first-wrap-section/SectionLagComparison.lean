prelude
import SectionTruthTable
import SectionUniform

namespace Rule30SectionLagComparison
open Rule30DiagonalReturn (Profile run step newOdd newEven)
open Rule30SectionDegree (A B profile)
open Rule30SectionUniform (cubeSum pairSum depends)
open Rule30SectionTruthTable (bitWeight)
open Rule30BooleanCube (Bits)

private theorem plus (p : Profile) (t k : Nat) : run k (run t p)=run (t+k) p := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Rule30DiagonalOrigin.advance,ih,Nat.add_succ,Rule30DiagonalOrigin.advance]

private theorem cone (k l : Nat) (p q : Profile)
    (h : ∀i,i≤k→p.1 (l+i)=q.1 (l+i) ∧ p.2 (l+i)=q.2 (l+i)) :
    (run k p).1 (l+k)=(run k q).1 (l+k) ∧ (run k p).2 (l+k)=(run k q).2 (l+k) := by
  induction k generalizing l p q with
  | zero=>exact h 0 (Nat.le_refl _)
  | succ k ih=>
    change (run k (step p)).1 _=(run k (step q)).1 _ ∧ (run k (step p)).2 _=(run k (step q)).2 _
    rw [show l+(k+1)=l+1+k by omega]
    apply ih
    intro i hi
    have old:=h (i+1) (by omega)
    have west:=h i (by omega)
    rw [show l+(i+1)=l+i+1 by omega] at old
    rw [show l+1+i=l+i+1 by omega]
    simp only [step,newOdd,newEven,west.1,west.2,old.1,old.2,and_self]

def patch (f : Nat→Nat) (l : Nat) : Nat→Nat
  | 0=>0
  | k+1=>patch f l k+f (l+k)

private theorem term (f : Nat→Nat) (l k j : Nat) (h:j<k) : f (l+j)≤patch f l k := by
  induction k with
  | zero=>omega
  | succ k ih=>
    rw [patch]
    by_cases eq:j=k
    · subst j;omega
    · have a:=ih (by omega);omega

/-- Resetting the first track can change the k-lag target only if at least
one site in its k+1-site input cone was black. -/
theorem reset (t k l : Nat) (v : Bits) :
    bitWeight (A k (l+k) (fun i=>B t i v)) ≤ bitWeight (A (t+k) (l+k) v)+
      patch (fun i=>bitWeight (A t i v)) l (k+1) := by
  by_cases quiet:∀i,i≤k→A t (l+i) v=false
  · have eq:=cone k l (profile (fun i=>B t i v)) (run t (profile v)) (by
      intro i hi;exact ⟨(quiet i hi).symm,rfl⟩)
    rw [plus] at eq
    unfold A
    exact Nat.le_trans (Nat.le_of_eq (congrArg bitWeight eq.1)) (Nat.le_add_right _ _)
  · have hit:∃j,j≤k ∧ A t (l+j) v=true:=by
      apply Classical.byContradiction;intro no;apply quiet
      intro i hi;cases e:A t (l+i) v
      · rfl
      · exact False.elim (no ⟨i,hi,e⟩)
    obtain ⟨i,hi,black⟩:=hit
    have cost:=term (fun j=>bitWeight (A t j v)) l (k+1) i (by omega)
    rw [black] at cost
    change 1≤_ at cost
    have slim:bitWeight (A k (l+k) (fun i=>B t i v))≤1:=by
      cases A k (l+k) (fun i=>B t i v) <;> decide
    exact Nat.le_trans slim (Nat.le_trans cost (Nat.le_add_left _ _))

private theorem cube_mono (w : Nat) (f g : Bits→Nat) (h:∀v,f v≤g v) (v:Bits) :
    cubeSum w f v ≤ cubeSum w g v := by
  induction w generalizing f g with
  | zero=>exact h v
  | succ w ih=>exact ih _ _ (fun z=>Nat.add_le_add (h z) (h _))

theorem cube_add (w : Nat) (f g : Bits→Nat) (v:Bits) :
    cubeSum w (fun z=>f z+g z) v=cubeSum w f v+cubeSum w g v := by
  induction w generalizing f g with
  | zero=>rfl
  | succ w ih=>
    rw [cubeSum,cubeSum,cubeSum]
    have id:pairSum w (fun z=>f z+g z)=(fun z=>pairSum w f z+pairSum w g z):=by
      funext z;unfold pairSum;dsimp only;omega
    rw [id,ih]

/-- Exact unnormalized average over every width-w input assignment. At sites
at least t steps from the boundary the k+1 first-time summands have identical
bulk means by translation of the input cone. -/
theorem average (t k l w : Nat) (wide : l+k<w) (v:Bits) :
    cubeSum w (fun z=>bitWeight (A k (l+k) z)) v ≤
      cubeSum w (fun z=>bitWeight (A (t+k) (l+k) z)) v+
      cubeSum w (fun z=>patch (fun i=>bitWeight (A t i z)) l (k+1)) v := by
  let f:=fun z=>bitWeight (A k (l+k) z)
  have loc:depends w f:=by
    intro a b eq
    have h:=Rule30DiagonalReturn.locality (l+k) k (profile a) (profile b)
      (fun i hi=>⟨rfl,eq i (by omega)⟩)
    exact congrArg bitWeight ((h _ (Nat.le_refl _)).1)
  have fair:=Rule30SectionUniform.second_fair Rule30SectionDegree.law t w f loc v
  have summed:=cube_mono w _ _ (reset t k l) v
  change cubeSum w (fun z=>f (fun i=>B t i z)) v ≤ _ at summed
  rw [fair,cube_add] at summed
  exact summed

end Rule30SectionLagComparison
#print axioms Rule30SectionLagComparison.reset
#print axioms Rule30SectionLagComparison.average
