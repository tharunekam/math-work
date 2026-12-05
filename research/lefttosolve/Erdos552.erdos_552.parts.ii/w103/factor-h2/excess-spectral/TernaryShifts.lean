import Std

/-! Cubing a cyclic convolution mask modulo three triples each of its steps.
Commutation with a mask therefore transfers to its triple dilation. -/
namespace Ramsey552.TernaryShifts

def act : List Int → (Int→Int) → Int → Int
  | [], _, _ => 0
  | a::s,f,x => f (x+a)+act s f x

private theorem plus (s : List Int) (f g : Int→Int) (x : Int) :
    act s (fun y=>f y+g y) x=act s f x+act s g x := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => simp only [act,ih];omega

private theorem shifted (s : List Int) (f : Int→Int) (a x : Int) :
    act s (fun z=>f (z+a)) x=act s f (x+a) := by
  induction s generalizing x with
  | nil => rfl
  | cons q s ih =>
    simp only [act,ih]
    rw [show x+q+a=x+a+q by omega]

private theorem splitCube (a : Int) (s : List Int) (f : Int→Int) (x : Int) :
    act (a::s) (act (a::s) (act (a::s) f)) x=
      f (x+3*a)+3*(act s f (x+a+a)+act s (act s f) (x+a))+
      act s (act s (act s f)) x := by
  simp only [act,plus,shifted]
  have twice := shifted s f (a+a) x
  simp only [←Int.add_assoc] at twice
  rw [show x+a+a+a=x+3*a by omega]
  omega

theorem cube (s : List Int) (f : Int→Int) (x : Int) :
    act s (act s (act s f)) x%3=act (s.map (3*·)) f x%3 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [splitCube]
    simp only [List.map_cons,act]
    omega

abbrev Table := Int→Int→Int
def left (s : List Int) (B : Table) : Table := fun x y=>act s (fun i=>B i y) x
def right (s : List Int) (B : Table) : Table := fun x y=>act s (B x) y
def Eq3 (B D : Table) : Prop := ∀x y,B x y%3=D x y%3
def commutes (s : List Int) (B : Table) := Eq3 (left s B) (right s B)

private theorem trans {B D F : Table} (e : Eq3 B D) (h : Eq3 D F) : Eq3 B F :=
  fun x y=>(e x y).trans (h x y)

private theorem preserves (s : List Int) (f g : Int→Int) (e : ∀x,f x%3=g x%3) (x : Int) :
    act s f x%3=act s g x%3 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [act]
    rw [Int.add_emod,Int.add_emod (g _),e,ih]

private theorem liftL (s : List Int) {B D : Table} (e : Eq3 B D) : Eq3 (left s B) (left s D) :=
  fun x y=>preserves s _ _ (fun i=>e i y) x

private theorem liftR (s : List Int) {B D : Table} (e : Eq3 B D) : Eq3 (right s B) (right s D) :=
  fun x y=>preserves s _ _ (e x) y

private theorem zero (s : List Int) (x : Int) : act s (fun _=>0) x=0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [act,ih]

private theorem swap (s t : List Int) (B : Table) : left s (right t B)=right t (left s B) := by
  induction s with
  | nil => funext x y;exact (zero t y).symm
  | cons a s ih =>
    funext x y
    have e := congrFun (congrFun ih x) y
    change act t (B (x+a)) y+left s (right t B) x y=
      act t (fun j=>B (x+a) j+left s B x j) y
    rw [plus,e]
    rfl

/-- Commuting modulo three with a sum of symmetric shifts forces commutation
with the steps multiplied by three. Symmetry is not required for the lemma. -/
theorem dilate {B : Table} (s : List Int) (h : commutes s B) : commutes (s.map (3*·)) B := by
  have h1 := liftL s (liftL s h)
  have h2 := liftL s (liftR s h)
  have h3 := liftR s (liftR s h)
  simp only [swap] at h1 h2
  have e := trans (trans h1 h2) h3
  intro x y
  have eq := e x y
  change act s (act s (act s (fun i=>B i y))) x%3=act s (act s (act s (B x))) y%3 at eq
  simpa only [left,right,cube] using eq

#print axioms cube
#print axioms dilate
end Ramsey552.TernaryShifts
