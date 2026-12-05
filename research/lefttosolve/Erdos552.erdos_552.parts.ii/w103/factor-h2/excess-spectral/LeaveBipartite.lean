import LeaveCutEnergy

/-! Bipartite zero-codegree leaves have an integral signed degree. -/
namespace Ramsey552.LeaveBipartite
open EdgePentagons RegularOrders HostDeletion LeaveMatrix LeaveAction LeaveCutEnergy

private theorem term_le {n} (f : Fin n→Int) (nf : ∀i,0≤f i) (j : Fin n) : f j≤sumF f := by
  let mark (i : Fin n) := if i=j then f j else 0
  have nt (i : Fin n) : 0≤f i-mark i := by
    by_cases ij:i=j
    · subst i;simp [mark]
    · simp [mark,ij,nf]
  have ineq:=nonnegative _ nt
  rw [sum_sub] at ineq
  have tt : sumF mark=f j:=marker j (f j)
  omega

private theorem degree {n k} (G : Graph (Fin n)) (reg : Degree G k) (x : Fin n) :
    sumF (entry G x)=(n:Int)-(k:Int)*k+k-1 := by
  have e:=LeaveDegree.leave_total G reg x;omega

private theorem harmonic {n k} (G : Graph (Fin n)) (reg : Degree G k) (above:k*k<n)
    (H : Fin n→Int)
    (law : ∀i,act (entry G) H i=((n:Int)-(k:Int)*k+k-1)*H i) (x y : Fin n) : H x=H y := by
  classical
  have best (l : List (Fin n)) : ∃ m,∀i∈l,H i≤H m := by
    induction l with
    | nil => exact ⟨x,by simp⟩
    | cons a t ih =>
      obtain ⟨m,max⟩:=ih
      by_cases cmp:H a≤H m
      · exact ⟨m,by intro i hi;rcases List.mem_cons.mp hi with rfl|hi;exact cmp;exact max _ hi⟩
      · exact ⟨a,by intro i hi;rcases List.mem_cons.mp hi with rfl|hi;omega;have:=max _ hi;omega⟩
  obtain ⟨m,upper⟩:=best (List.finRange n)
  have hi (i : Fin n) : H i≤H m:=upper i (List.mem_finRange i)
  have propagate (v w : Fin n) (atM : H v=H m) (vw : Leave G v w) : H w=H m := by
    let f (i : Fin n):=entry G v i*(H m-H i)
    have nf (i : Fin n) : 0≤f i := by
      by_cases edge:Leave G v i <;> simp [f,entry,edge,hi]
    have pt (i : Fin n) : f i=H m*entry G v i-entry G v i*H i := by dsimp [f];grind +ring
    have small:=term_le f nf w
    rw [congrArg sumF (funext pt),sum_sub,sum_left_mul,degree G reg v] at small
    change f w≤H m*((n:Int)-(k:Int)*k+k-1)-act (entry G) H v at small
    rw [law,atM] at small
    have atW : f w=H m-H w := by simp [f,entry,vw]
    rw [atW] at small
    have bound:=hi w
    grind +ring
  have flat (z : Fin n) : H z=H m := by
    have walk:=connected G reg above m z
    induction walk with
    | refl => rfl
    | step _ edge ih => exact propagate _ _ ih edge
  exact (flat x).trans (flat y).symm

def sign (s : Bool) : Int := 2*bit s-1

/-- Coloring every leave edge oppositely forces the original adjacency to preserve
the resulting signed line, and fixes the squared signed degree. -/
theorem square {n k} (G : Graph (Fin n)) (reg : Degree G k) (positive : 0<k)
    (above:k*k<n) (side : Fin n→Bool) (bip : ∀i j,Leave G i j→side i≠side j) :
    ∃ a : Int, (∀i,act (inc G) (fun j=>sign (side j)) i=a*sign (side i)) ∧
      a*a=(n:Int)-(k:Int)*k+2*k-2 ∧ a%2=(k:Int)%2 ∧ sumF (fun j=>sign (side j))=0 := by
  classical
  let f:=fun i=>sign (side i)
  let L:=entry G
  let A:=inc G
  let d:=(n:Int)-(k:Int)*k+k-1
  have dpos:0<d := by
    have b:((k*k:Nat):Int)<(n:Int):=by omega
    rw [Int.natCast_mul] at b
    dsimp [d];omega
  have bits (i : Fin n) : f i=1∨f i= -1 := by cases h:side i <;> simp [f,h,sign,bit]
  have flip (g : Fin n→Int) (i : Fin n) :
      act L (fun j=>f j*g j) i= -f i*act L g i := by
    unfold act
    rw [←sum_left_mul]
    apply congrArg sumF;funext j
    by_cases edge:Leave G i j
    · have neq:=bip i j edge
      have opp : f j= -f i := by
        cases eqi:side i <;> cases eqj:side j <;> simp [f,sign,bit,eqi,eqj] at neq ⊢
      change L i j*(f j*g j)=_
      rw [opp];grind +ring
    · simp [L,entry,edge]
  have one (i : Fin n) : act L (fun _=>1) i=d := by
    unfold act;simp only [Int.mul_one];exact degree G reg i
  have anti (i : Fin n) : act L f i= -d*f i := by
    have h:=flip (fun _=>1) i
    simp only [Int.mul_one,one] at h;grind +ring
  have sym (i j : Fin n) : L i j=L j i := by
    unfold L entry
    rw [leave_sym G i j]
  have t:=adjoint L sym (fun _=>1) f
  simp only [dot,Int.one_mul,anti,one,sum_left_mul] at t
  have m0 : sumF f=0 := by
    have zero : (2*d)*sumF f=0 := by grind +ring
    rcases Int.mul_eq_zero.mp zero with a|b <;> omega
  let h:=act A f
  have anti_h (i : Fin n) : act L h i= -d*h i := by
    have eq:=commute_vector G reg f i
    rw [show act L f=(fun j=> -d*f j) from funext anti] at eq
    rw [scale] at eq
    exact eq
  let H:=fun i=>f i*h i
  have law (i : Fin n) : act L H i=d*H i := by
    change act L (fun j=>f j*h j) i=d*(f i*h i)
    rw [flip,anti_h];grind +ring
  let x : Fin n:=⟨0,by omega⟩
  let a:=H x
  have flat (i : Fin n) : H i=a:=harmonic G reg above H law i x
  have eig (i : Fin n) : h i=a*f i := by
    have eq:=flat i
    change f i*h i=a at eq
    rcases bits i with bit|bit <;> rw [bit] at eq ⊢ <;> omega
  refine ⟨a,eig,?_,?_,m0⟩
  · have eq:=identity_vector G reg f x
    change act A h x+act L f x=sumF f+((k:Int)-1)*f x at eq
    rw [show h=(fun i=>a*f i) from funext eig,scale,anti,m0] at eq
    change a*h x+ -d*f x=0+((k:Int)-1)*f x at eq
    rw [eig] at eq
    rcases bits x with bit|bit <;> rw [bit] at eq <;> dsimp [d] at eq <;> grind +ring
  · let u:=fun i=>bit (side i)
    have express (i : Fin n) : A x i*f i=2*(A x i*u i)-A x i := by
      dsimp [f,u,sign];grind +ring
    have hh : h x=2*act A u x-(k:Int) := by
      change sumF (fun j=>A x j*f j)=_
      rw [congrArg sumF (funext express),sum_sub,sum_left_mul]
      rw [show sumF (A x)=(k:Int) from HostDegrees.degree_fin G reg x];rfl
    have special:=eig x
    rcases bits x with bit|bit <;> rw [bit] at special <;> omega

#print axioms square
end Ramsey552.LeaveBipartite
