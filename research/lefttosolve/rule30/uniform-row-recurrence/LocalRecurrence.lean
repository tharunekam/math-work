prelude
import UniformRowReturns

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw light_cone)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private def generated (f : Int→Bool) : Nat→Int→Bool
  | 0=>f
  | t+1=>fun z=>generated f t (z-1) ^^ (generated f t z || generated f t (z+1))

private theorem congr_sum (f g : Nat→Nat) (n:Nat) (same : ∀i,i<n→f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi=>same i (by omega)),same n (by omega)]

private theorem pop_le (x : Nat→Int→Bool) (t : Nat) (w : Int) (n : Nat) :
    bCount x t w n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change bCount x t w n+bit (x t (w+(n:Int)))≤n+1
    cases b : x t (w+(n:Int)) <;> simp [bit] <;> omega

/-- A spatial interval in an arbitrary full-line orbit, with no assumption
on either end of the initial row. The additive loss depends only on the
retrospective time horizon. -/
theorem interval (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n ≤ 60*(bCount x (a+h) w n+(4*h+2)) := by
  let c:=w-(h:Int)-1
  let d:=w+(n:Int)+(h:Int)
  let L:=n+2*h+1
  let q:=fun z:Int=>if z=c ∨ z=d then true else if c<z ∧ z<d then x a z else false
  let y:=generated q
  have ly : RuleLaw y := fun _ _=>rfl
  have cd : c+(L:Int)=d := by dsimp [c,d,L];omega
  have low : y 0 c=true := by change q c=true;simp [q]
  have high : y 0 (c+(L:Int))=true := by rw [cd];change q d=true;simp [q]
  have west (z:Int) (zc:z<c) : y 0 z=false := by
    change q z=false
    have notd : z≠d := by dsimp [c,d] at *;omega
    simp [q,notd,show z≠c by omega,show ¬c<z by omega]
  have east (z:Int) (dz:c+(L:Int)<z) : y 0 z=false := by
    rw [cd] at dz
    change q z=false
    have notc : z≠c := by dsimp [c,d] at *;omega
    simp [q,notc,show z≠d by omega,show ¬z<d by omega]
  have same (i k : Nat) (inside:i<n) (past:k≤h) :
      x (a+k) (w+(i:Int))=y k (w+(i:Int)) := by
    apply light_cone x y law ly a (c+1) (d-1) _ k _ (by dsimp [c];omega) (by dsimp [d];omega)
    intro z lo hi
    change x a z=q z
    simp [q,show z≠c by omega,show z≠d by omega,show c<z by omega,show z<d by omega]
  have F : fCount x a h w n=fCount y 0 h w n := by
    apply congr_sum
    intro i iN
    have eq : Fresh x a h (w+(i:Int)) ↔ Fresh y 0 h (w+(i:Int)) := by
      change ((∀k<h,x (a+k) (w+(i:Int))=false) ∧ x (a+h) (w+(i:Int))=true) ↔
        (∀k<h,y (0+k) (w+(i:Int))=false) ∧ y (0+h) (w+(i:Int))=true
      simp only [Nat.zero_add,same i h iN (Nat.le_refl _)]
      constructor
      · intro ⟨prev,now⟩
        exact ⟨fun k kh=>(same i k iN (by omega)).symm.trans (prev k kh),now⟩
      · intro ⟨prev,now⟩
        exact ⟨fun k kh=>(same i k iN (by omega)).trans (prev k kh),now⟩
    change bit (yes (Fresh x a h (w+(i:Int))))=bit (yes (Fresh y 0 h (w+(i:Int))))
    rw [propext eq]
  have B : bCount x (a+h) w n=bCount y h w n := by
    apply congr_sum
    intro i iN
    exact congrArg bit (same i h iN (Nat.le_refl _))
  have full:=finite_row y ly 0 h s L c large old low high west east
  rw [Nat.zero_add] at full
  let qh:=2*h+1
  have shift : c-(h:Int)+(qh:Int)=w := by dsimp [c,qh];omega
  have insideF:=inside (fun z=>bit (yes (Fresh y 0 h z))) (c-(h:Int)) (h+L+h+1) qh n
    (by dsimp [L,qh];omega)
  change fCount y 0 h (c-(h:Int)+(qh:Int)) n≤fCount y 0 h (c-(h:Int)) (h+L+h+1) at insideF
  rw [shift,←F] at insideF
  have first:=b_append y h (c-(h:Int)) qh n
  have last:=b_append y h (c-(h:Int)) (qh+n) qh
  rw [shift,←B] at first
  rw [first,show qh+n+qh=h+L+h+1 by dsimp [L,qh];omega] at last
  have leftCap:=pop_le y h (c-(h:Int)) qh
  have rightCap:=pop_le y h (c-(h:Int)+((qh+n:Nat):Int)) qh
  have fsub:=Nat.mul_le_mul_left s insideF
  dsimp [qh] at leftCap rightCap last
  omega

end Rule30GapBudget
#print axioms Rule30GapBudget.interval
