prelude
import FarGap

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)
open Rule30WhiteWall (arrival)
open Rule30WindowSum (total)

def sumAt (q : Int→Nat) (c : Int) (n : Nat) := total (fun i=>q (c+(i:Int))) n

noncomputable def yes (P : Prop) : Bool := @decide P (Classical.propDecidable P)

theorem yes_iff (P : Prop) : yes P=true ↔ P := by classical simp [yes]

def Fresh (x : Nat→Int→Bool) (a h : Nat) (z : Int) := arrival x a h z
def Early (x : Nat→Int→Bool) (a h s : Nat) (z : Int) :=
  Fresh x a h z ∧ ∃m:Nat, 0<m ∧ m≤h-radius s ∧ x a (z+(m:Int))=true ∧
    ∀i,i<m→x a (z+(i:Int))=false

noncomputable def fCount (x : Nat→Int→Bool) (a h : Nat) :=
  sumAt (fun z=>bit (yes (Fresh x a h z)))

noncomputable def eCount (x : Nat→Int→Bool) (a h s : Nat) :=
  sumAt (fun z=>bit (yes (Early x a h s z)))

def bCount (x : Nat→Int→Bool) (t : Nat) := sumAt (fun z=>bit (x t z))

theorem sumAt_append (q : Int→Nat) (c : Int) (m n : Nat) :
    sumAt q c (m+n)=sumAt q c m+sumAt q (c+(m:Int)) n := by
  induction n with
  | zero => simp [sumAt,total]
  | succ n ih =>
    change sumAt q c (m+n)+q (c+((m+n:Nat):Int))=
      sumAt q c m+(sumAt q (c+(m:Int)) n+q (c+(m:Int)+(n:Int)))
    rw [ih,show c+((m+n:Nat):Int)=c+(m:Int)+(n:Int) by omega,Nat.add_assoc]

theorem inside (q : Int→Nat) (c : Int) (n start width : Nat) (ok:start+width≤n) :
    sumAt q (c+(start:Int)) width≤sumAt q c n := by
  have split:=sumAt_append q c start width
  have mono:=Rule30NearSum.prefix_le (fun i:Nat=>q (c+(i:Int))) (start+width) n ok
  change sumAt q c (start+width)≤sumAt q c n at mono
  omega

theorem scale (s h : Nat) (large : 90≤s) (old : threshold s≤h) :
    0<radius s ∧ radius s≤h ∧ 12*(radius s/9)≤h ∧ reach s≤h ∧ 2*radius s≤h := by
  have pp : 0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<(2:Nat))
  have hz:=Nat.mul_le_mul_left (reach s+2) (show 1≤4*2^s by omega)
  rw [Nat.mul_one] at hz
  change (reach s+2)*(4*2^s)≤h at old
  have l:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
  rw [Nat.mul_one] at l
  have sr : s≤reach s := by dsimp [reach]; omega
  dsimp [radius]
  omega

theorem near_actual (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*eCount x a h s c n≤48*bCount x (a+h) (c+1) (n+2*(radius s/9)) := by
  let m:=radius s/9
  let P:=fun i:Nat=>yes (Early x a h s (c+(i:Int)))
  have bounds:=scale s h large old
  have spec (i : Nat) (_:i<n) (hit:P i=true) : arrival x a h (c+(i:Int)) ∧
      ∀j,j≤m→x (a+h) (c+1+((i+2*j:Nat):Int))=true := by
    obtain ⟨fresh,k,kpos,soon,on,blank⟩:=(yes_iff _).mp hit
    refine ⟨fresh,?_⟩
    intro j hj
    have step:=Rule30NearArrivals.charge x law a h k j (c+(i:Int)) kpos
      (by dsimp [m] at hj;omega) (by omega) fresh.1 blank on
    rwa [show c+(i:Int)+1+((2*j:Nat):Int)=c+1+((i+2*j:Nat):Int) by omega] at step
  have cnt:=Rule30NearSum.near_sum x law a h m n c P bounds.2.2.1 spec
  change (m+1)*eCount x a h s c n ≤ 2*bCount x (a+h) (c+1) (n+2*m) at cnt
  have factor : s≤24*(m+1) := by dsimp [m,radius];omega
  have gt:=Nat.mul_le_mul_right (eCount x a h s c n) factor
  rw [Nat.mul_assoc] at gt
  change s*eCount x a h s c n≤48*bCount x (a+h) (c+1) (n+2*m)
  omega

theorem short_gap (x : Nat→Int→Bool) (law : RuleLaw x) (a h s g : Nat) (c : Int)
    (large : 90≤s) (old : threshold s≤h) (short : g<2*(h-radius s+1))
    (left : x a c=true) (right : x a (c+(g:Int))=true)
    (blank : ∀w:Int,c<w→w<c+(g:Int)→x a w=false) :
    fCount x a h c g≤eCount x a h s c g := by
  have bounds:=scale s h large old
  change total _ g≤total _ g
  apply Rule30NearSum.monotone
  intro i ig
  change bit (yes (Fresh x a h (c+(i:Int))))≤bit (yes (Early x a h s (c+(i:Int))))
  by_cases p : Fresh x a h (c+(i:Int))
  · have tr:=Rule30FirstArrival.gap_trichotomy x law a h i (g-i) (c+(i:Int))
      (by simpa only [show c+(i:Int)-(i:Int)=c by omega] using left)
      (by simpa only [show c+(i:Int)+((g-i:Nat):Int)=c+(g:Int) by omega] using right)
      (fun w lo hi=>blank w (by omega) (by omega)) p.1 p.2
    have early : Early x a h s (c+(i:Int)) := by
      refine ⟨p,g-i,by omega,by omega,?_,?_⟩
      · rwa [show c+(i:Int)+((g-i:Nat):Int)=c+(g:Int) by omega]
      · intro j jg
        apply blank _ _ (by omega)
        by_cases zero : i=0
        · subst i
          have hh:=p.1 0 (by omega)
          simp at hh
          exact False.elim (Bool.noConfusion (left.symm.trans hh))
        · omega
    rw [(yes_iff _).mpr p,(yes_iff _).mpr early]
    exact Nat.le_refl _
  · have off : yes (Fresh x a h (c+(i:Int)))=false := by
      cases q : yes (Fresh x a h (c+(i:Int))) with
      | false => rfl
      | true => exact False.elim (p ((yes_iff _).mp q))
    rw [off]
    exact Nat.zero_le _

end Rule30GapBudget
#print axioms Rule30GapBudget.sumAt_append
#print axioms Rule30GapBudget.inside
#print axioms Rule30GapBudget.scale
#print axioms Rule30GapBudget.near_actual
#print axioms Rule30GapBudget.short_gap
