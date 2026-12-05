prelude
import RamseyAnchorCylinder

namespace Erdos77Face

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_scale)
open Erdos77Harris (population)
open Erdos77ExtensionRows (Mask size wordRow)
open Erdos77CubeWalk (distance family_bound)

/-- The fiber obtained by prescribing color c at the coordinates of s. -/
def fixedCell : (n : Nat) → Mask → Bool → Cube n → Bool
  | 0,_,_,_ => true
  | n+1,s,c,(z,x) => (!s n || (z==c)) && fixedCell n s c x

inductive Face (s : Mask) : Nat → Nat → Type where
  | base : Face s 0 0
  | fixed {n d} (on : s n=true) (tail : Face s n d) : Face s (n+1) d
  | free {n d} (off : s n=false) (tail : Face s n d) : Face s (n+1) (d+1)

def embed {s : Mask} (c : Bool) : {n d : Nat} → Face s n d → Cube d → Cube n
  | _,_,.base,_ => ()
  | _,_,.fixed _ tail,x => (c,embed c tail x)
  | _,_,.free _ tail,(z,x) => (z,embed c tail x)

theorem has_face (n : Nat) (s : Mask) : ∃d,Nonempty (Face s n d) ∧ d+size n s=n := by
  induction n with
  | zero => exact ⟨0,⟨.base⟩,rfl⟩
  | succ n ih =>
    obtain ⟨d,⟨face⟩,len⟩:=ih
    cases h : s n with
    | false => exact ⟨d+1,⟨.free h face⟩,by simp [size,h]; omega⟩
    | true => exact ⟨d,⟨.fixed h face⟩,by simp [size,h]; omega⟩

theorem fixedCell_of (n : Nat) (s : Mask) (c : Bool) (x : Cube n)
    (h : ∀i,i<n → s i=true → wordRow n x i=c) : fixedCell n s c x=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨z,x⟩
    have old:=ih x (fun i hi si => by simpa [wordRow,Nat.ne_of_lt hi] using h i (by omega) si)
    have here (yes : s n=true) : z=c := by simpa [wordRow] using h n (by omega) yes
    cases on : s n with
    | false => simpa [fixedCell,on] using old
    | true => simpa [fixedCell,on,here on] using old

theorem embed_distance {s : Mask} (c : Bool) {n d : Nat} (face : Face s n d) (x y : Cube d) :
    distance n (embed c face x) (embed c face y)=distance d x y := by
  induction face with
  | base => rfl
  | fixed on tail ih => simp [embed,distance,ih]
  | free off tail ih =>
    rcases x with ⟨u,x⟩; rcases y with ⟨v,y⟩
    simp only [embed,distance,ih]

private theorem no_words (d : Nat) : population d (fun _ => false)=0 := by
  have h:=sum_scale d 0 (fun _ => 1)
  change total d (fun _ => 0)=0
  simpa using h

theorem fiber_population {s : Mask} (c : Bool) {n d : Nat} (face : Face s n d) (F : Cube n → Bool) :
    population n (fun x => fixedCell n s c x && F x)=population d (fun v => F (embed c face v)) := by
  induction face with
  | base => rfl
  | @fixed n d on tail ih =>
    change population n (fun x => ((!s n || (false==c)) && fixedCell n s c x) && F (false,x))+
      population n (fun x => ((!s n || (true==c)) && fixedCell n s c x) && F (true,x))=_
    cases c
    · simp only [on,Bool.not_true,Bool.false_or,Bool.false_beq,Bool.true_beq,Bool.not_false,
        Bool.true_and,Bool.false_and,no_words,Int.add_zero]
      exact ih (fun x => F (false,x))
    · simp only [on,Bool.not_true,Bool.false_or,Bool.false_beq,Bool.true_beq,Bool.not_true,
        Bool.true_and,Bool.false_and,no_words,Int.zero_add]
      exact ih (fun x => F (true,x))
  | @free n d off tail ih =>
    change population n (fun x => ((!s n || (false==c)) && fixedCell n s c x) && F (false,x))+
      population n (fun x => ((!s n || (true==c)) && fixedCell n s c x) && F (true,x))=
      population d (fun x => F (false,embed c tail x))+population d (fun x => F (true,embed c tail x))
    simp only [off,Bool.not_false,Bool.true_or,Bool.true_and]
    rw [ih (fun x => F (false,x)),ih (fun x => F (true,x))]

/-- On a codimension-r face, the old diameter bound n-r-b leaves a
residual diameter deficit b in dimension n-r. -/
theorem sliced_density (n r b : Nat) (s : Mask) (c : Bool) (F : Cube n → Bool)
    (sz : size n s=r) (bp : 0<b) (fits : r+b≤n+1)
    (diam : ∀x y,F x=true → F y=true → distance n x y+r+b≤n) :
    (((n-r)+(n-r):Nat):Int)*population n (fun x => fixedCell n s c x && F x)≤
      (((n-r:Nat):Int)+1-b)*(2:Int)^(n-r) := by
  obtain ⟨d,⟨face⟩,len⟩:=has_face n s
  have eq : n-r=d := by omega
  rw [eq,fiber_population c face]
  apply family_bound d b bp (by omega)
  intro x y gx gy
  have h:=diam _ _ gx gy
  rw [embed_distance] at h
  omega

end Erdos77Face

#print axioms Erdos77Face.embed_distance
#print axioms Erdos77Face.fiber_population
#print axioms Erdos77Face.sliced_density
