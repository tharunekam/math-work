prelude
import Init.Omega

namespace Rule30BooleanCube
abbrev Bits := Nat→Bool
abbrev Obs := Bits→Bool

def flip (v : Bits) (j : Nat) : Bits := fun i=>if i=j then !v i else v i

theorem commute (v : Bits) (j k : Nat) : flip (flip v j) k=flip (flip v k) j := by
  by_cases eq:j=k
  · subst k;rfl
  · funext i
    by_cases a:i=j
    · subst i;simp [flip,eq]
    · by_cases b:i=k
      · subst i;simp [flip,Ne.symm eq]
      · simp [flip,a,b]

def diff (F : Obs) (j : Nat) : Obs := fun v=>F v ^^ F (flip v j)

def cube (j : Nat) : Nat→Obs→Obs
  | 0,F=>F
  | n+1,F=>cube j n (diff F (j+n))

private theorem rearrange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem linear (j n : Nat) (F G : Obs) :
    cube j n (fun v=>F v ^^ G v)=(fun v=>cube j n F v ^^ cube j n G v) := by
  induction n generalizing F G with
  | zero=>rfl
  | succ n ih=>
    rw [cube]
    have h:diff (fun v=>F v ^^ G v) (j+n)=
      (fun v=>diff F (j+n) v ^^ diff G (j+n) v):=by
      funext v;exact rearrange _ _ _ _
    rw [h,ih]
    rfl

theorem unused_first (j n : Nat) (F : Obs) (skip : ∀v,F (flip v j)=F v) :
    cube j (n+1) F=(fun _=>false) := by
  induction n generalizing F with
  | zero=>
    funext v
    change (F v ^^ F (flip v j))=false
    rw [skip];cases F v <;> rfl
  | succ n ih=>
    apply ih (diff F (j+(n+1)))
    intro v;unfold diff
    rw [commute,skip,skip]

theorem complement (j n : Nat) (F : Obs) : cube j (n+1) (fun v=> !F v)=cube j (n+1) F := by
  have eq:(fun v=> !F v)=(fun v=>true ^^ F v):=by funext v;cases F v <;> rfl
  rw [eq,linear j _ (fun _=>true) F,unused_first j n (fun _=>true) (fun _=>rfl)]
  funext v;cases cube j (n+1) F v <;> rfl

end Rule30BooleanCube
#print axioms Rule30BooleanCube.linear
#print axioms Rule30BooleanCube.unused_first
#print axioms Rule30BooleanCube.complement
