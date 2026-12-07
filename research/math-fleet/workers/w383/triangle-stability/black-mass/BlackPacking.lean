prelude
import BlackWitness
import Init.Data.Int.Pow

namespace Rule30BlackPacking
open Rule30BlackWitness (Orbit Law)

structure Site where
  time : Nat
  pos : Int

def Box (p : Site) (r : Nat) (q : Site) : Prop :=
  p.time≤q.time+r ∧ q.time≤p.time+r ∧ p.pos-(r:Int)≤q.pos ∧ q.pos≤p.pos+(r:Int)

inductive Tag | center | past | west | east

private def pick (i : Nat) : Tag :=
  match i%4 with | 0=>.center | 1=>.past | 2=>.west | _=>.east

private def value : Tag → Nat
  | .center=>0 | .past=>1 | .west=>2 | .east=>3

private theorem value_pick (i : Nat) : value (pick i)=i%4 := by
  have h : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases h with h|h|h|h <;> simp only [pick,h,value]

private theorem nest {p q u : Site} {r : Nat}
    (a : Box p (2*r+2) q) (b : Box q r u) : Box p (3*r+2) u := by
  rcases a with ⟨a0,a1,a2,a3⟩
  rcases b with ⟨b0,b1,b2,b3⟩
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem four_children (x : Orbit) (law : Law x) (p : Site) (R : Nat)
    (old : 3*R+2≤p.time) (hit : x p.time p.pos=true) :
    ∃g : Tag→Site,
      (∀a, x (g a).time (g a).pos=true ∧ Box p (2*R+2) (g a) ∧ R≤(g a).time) ∧
      ∀a b, a≠b → ∀q, Box (g a) R q → Box (g b) R q → False := by
  let r:=2*R+1
  have hr : r=2*R+1:=rfl
  have back : p.time-r+r=p.time:=by omega
  obtain ⟨w,w0,w1,wh⟩:=Rule30BlackWitness.past x law (p.time-r) r p.pos (by rwa [back])
  obtain ⟨l,l0,l1,hl⟩:=Rule30BlackWitness.west x law p.time r p.pos hit
  obtain ⟨j,j0,j1,hj⟩ : ∃j : Int,p.pos-(r:Int)-1≤j ∧ j≤p.pos-(r:Int) ∧ x l j=true := by
    rcases hl with h|h
    · exact ⟨_,by omega,Int.le_refl _,h⟩
    · exact ⟨_,Int.le_refl _,by omega,h⟩
  obtain ⟨u,u0,u1,hu⟩:=Rule30BlackWitness.east x law p.time r p.pos hit
  obtain ⟨v,v0,v1,hv⟩ : ∃v : Int,p.pos+(r:Int)≤v ∧ v≤p.pos+(r:Int)+1 ∧ x u v=true := by
    rcases hu with h|h
    · exact ⟨_,Int.le_refl _,by omega,h⟩
    · exact ⟨_,by omega,Int.le_refl _,h⟩
  let g : Tag → Site
    | .center => p
    | .past => ⟨p.time-r,w⟩
    | .west => ⟨l,j⟩
    | .east => ⟨u,v⟩
  refine ⟨g,?_,?_⟩
  · intro a
    cases a <;> simp only [g,Box] <;>
      exact ⟨by assumption,⟨by omega,by omega,by omega,by omega⟩,by omega⟩
  · intro a b ne q qa qb
    rcases qa with ⟨a0,a1,a2,a3⟩
    rcases qb with ⟨b0,b1,b2,b3⟩
    cases a <;> cases b <;> first
      | exact ne rfl
      | (simp only [g] at a0 a1 a2 a3 b0 b1 b2 b3; omega)

def radius : Nat → Nat
  | 0 => 0
  | n+1 => 3*radius n+2

theorem radius_succ_eq_pow (n : Nat) : radius n+1=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [radius,Nat.pow_succ,←ih]
    omega

def Occupancies (x : Orbit) (p : Site) (r m : Nat) : Prop :=
  ∃f : Nat→Site,
    (∀i,i<m → x (f i).time (f i).pos=true ∧ Box p r (f i)) ∧
    (∀i,i<m → ∀j,j<m → f i=f j → i=j)

/-- The witness is an injection of the first 4^n integers into black sites. -/
theorem black_square (x : Orbit) (law : Law x) (n : Nat) (p : Site)
    (old : radius n≤p.time) (hit : x p.time p.pos=true) :
    Occupancies x p (radius n) (4^n) := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _=>p,?_,?_⟩
    · intro _ _
      refine ⟨hit,?_⟩
      change Box p 0 p
      exact ⟨by omega,by omega,by omega,by omega⟩
    · intro i hi j hj _
      change i<1 at hi
      change j<1 at hj
      omega
  | succ n ih =>
    let R:=radius n
    have old':3*R+2≤p.time:=old
    obtain ⟨g,hg,dis⟩:=four_children x law p R old' hit
    have pieces (a : Tag) : Occupancies x (g a) R (4^n):=ih (g a) (hg a).2.2 (hg a).1
    let f (a : Tag) : Nat→Site:=Classical.choose (pieces a)
    have props (a : Tag) :
        (∀i,i<4^n → x (f a i).time (f a i).pos=true ∧ Box (g a) R (f a i)) ∧
        (∀i,i<4^n → ∀j,j<4^n → f a i=f a j → i=j) :=Classical.choose_spec (pieces a)
    have small (i : Nat) (h:i<4^(n+1)) : i/4<4^n := by
      rw [Nat.pow_succ] at h
      omega
    refine ⟨fun i=>f (pick i) (i/4),?_,?_⟩
    · intro i hi
      have inside:=(props (pick i)).1 (i/4) (small i hi)
      exact ⟨inside.1,nest (hg (pick i)).2.1 inside.2⟩
    · intro i hi j hj eq
      change f (pick i) (i/4)=f (pick j) (j/4) at eq
      have same : pick i=pick j := by
        apply Classical.byContradiction
        intro ne
        have ai:=((props (pick i)).1 (i/4) (small i hi)).2
        have aj:=((props (pick j)).1 (j/4) (small j hj)).2
        rw [eq] at ai
        exact dis _ _ ne _ ai aj
      have quot:=(props (pick j)).2 (i/4) (small i hi) (j/4) (small j hj) (by rwa [same] at eq)
      have rem:=congrArg value same
      rw [value_pick,value_pick] at rem
      omega

end Rule30BlackPacking
#print axioms Rule30BlackPacking.four_children
#print axioms Rule30BlackPacking.radius_succ_eq_pow
#print axioms Rule30BlackPacking.black_square
