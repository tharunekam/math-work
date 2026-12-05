import PrimePivot

/-! On p coordinates in characteristic p, an involution with trace zero and
column sums one is the identity. This is the rank step for prime-order roots. -/
namespace Ramsey552.PrimeInvolution
open Lean.Grind PivotTrace PrimePivot
variable {F I : Type} [CommRing F] [DecidableEq I]

def delta (i j : I) : F := if i=j then 1 else 0

theorem diag_left (t : List I) (nd:t.Nodup) (full:∀i,i∈t) (B : Matrix I F) (i j : I) :
    mul t delta B i j=B i j := by
  have pt (u:I) : delta i u*B u j=if u=i then B i j else 0 := by
    by_cases eq:u=i
    · subst u;simp [delta];grind +ring
    · simp [delta,eq,Ne.symm eq];grind +ring
  unfold mul;rw [congr t pt,marker t i _ nd (full i)]

theorem diag_right (t : List I) (nd:t.Nodup) (full:∀i,i∈t) (B : Matrix I F) (i j : I) :
    mul t B delta i j=B i j := by
  have pt (u:I) : B i u*delta u j=if u=j then B i j else 0 := by
    by_cases eq:u=j
    · subst u;simp [delta];grind +ring
    · simp [delta,eq];grind +ring
  unfold mul;rw [congr t pt,marker t j _ nd (full j)]

theorem rigidity (unit : ∀x:F,x≠0→∃y,x*y=1) (t : List I) (nd:t.Nodup) (full:∀i,i∈t)
    (x:I) (ch : ∀m:Nat,0<m→m<t.length→(OfNat.ofNat m : F)≠0)
    (p0 : (OfNat.ofNat t.length : F)=0) (invTwo : F) (two : 2*invTwo=1)
    (Y : Matrix I F) (square : ∀i j,mul t Y Y i j=delta i j)
    (columns : ∀j,total t (fun i=>Y i j)=1) (zeroTrace:trace t Y=0) :
    ∀i j,Y i j=delta i j := by
  let E : Matrix I F:=fun i j=>invTwo*(delta i j-Y i j)
  have diagTrace (l : List I) : total l (fun i=>delta (F:=F) i i)=OfNat.ofNat l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change delta a a+total l (fun i=>delta i i)=OfNat.ofNat (l.length+1)
      rw [ih,Semiring.ofNat_succ l.length]
      simp only [delta,if_true];grind +ring
  have idem (i j:I) : mul t E E i j=E i j := by
    have pt (u:I) : E i u*E u j=
        (invTwo*invTwo)*(delta i u*delta u j)+(-(invTwo*invTwo))*(delta i u*Y u j)+
        (-(invTwo*invTwo))*(Y i u*delta u j)+(invTwo*invTwo)*(Y i u*Y u j) := by
      dsimp only [E];grind +ring
    unfold mul;rw [congr t pt,linear]
    change _*mul t delta delta i j+_*mul t delta Y i j+_*mul t Y delta i j+_*mul t Y Y i j=_
    rw [diag_left t nd full,diag_left t nd full,diag_right t nd full,square]
    dsimp only [E];grind +ring
  have col (j:I) : total t (fun i=>E i j)=0 := by
    have pt (i:I) : E i j=invTwo*delta i j+(-invTwo)*Y i j+0*(0:F)+0*0 := by
      dsimp [E];grind +ring
    rw [congr t pt,linear,columns]
    have dj : total t (fun i=>delta (F:=F) i j)=1 := marker t j 1 nd (full j)
    rw [dj];grind +ring
  have trE:trace t E=0 := by
    have pt (i:I) : E i i=invTwo*delta i i+(-invTwo)*Y i i+0*(0:F)+0*0 := by
      dsimp [E];grind +ring
    unfold trace;rw [congr t pt,linear,diagTrace,p0]
    change invTwo*0+(-invTwo)*trace t Y+_+_=0
    rw [zeroTrace];grind +ring
  have vanish:=zero_projection unit t nd full x ch E idem col trE
  intro i j
  have h:=vanish i j
  change invTwo*(delta i j-Y i j)=0 at h
  grind +ring

#print axioms rigidity
end Ramsey552.PrimeInvolution
