import TernaryShifts
import Mask101

/-! Compose ternary mask dilation and cancellation on a table periodic
with period 101 in each coordinate. -/
namespace Ramsey552.MaskOperators
open TernaryShifts

private def pair (x y : Int) : List Int → List Int
  | [] => [x,y]
  | z::zs => if z=x then zs else x::y::z::zs

def insert3 (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x<y then x::y::ys else if x=y then pair x y ys else y::insert3 x ys

private theorem insertion (x : Int) (s : List Int) (f : Int→Int) (v : Int) :
    act (insert3 x s) f v%3=(f (v+x)+act s f v)%3 := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    rw [insert3]
    split
    · rfl
    · split
      · subst y
        cases ys with
        | nil => rfl
        | cons z zs =>
          rw [pair]
          split
          · rename_i e;subst z;simp only [act];omega
          · rfl
      · simp only [act]
        rw [Int.add_emod,ih]
        omega

def merge (s initial : List Int) := s.foldr insert3 initial

private theorem act_merge (s initial : List Int) (f : Int→Int) (v : Int) :
    act (merge s initial) f v%3=(act s f v+act initial f v)%3 := by
  induction s with
  | nil => simp [merge,act]
  | cons a s ih =>
    change act (insert3 a (merge s initial)) f v%3=_
    rw [insertion,Int.add_emod,ih]
    simp only [act];omega

private theorem merge_comm {B : Table} {s t : List Int} (sok : commutes s B) (tok : commutes t B) :
    commutes (merge s t) B := by
  intro x y
  have a := sok x y
  have b := tok x y
  simp only [left,right] at a b ⊢
  rw [act_merge,act_merge,Int.add_emod,Int.add_emod (act s (B x) y),a,b]

def Period (B : Table) : Prop :=
  ∀x y z, B (x+z%101) y=B (x+z) y ∧ B x (y+z%101)=B x (y+z)

private theorem cap (s : List Int) (f : Int→Int) (per : ∀x z,f (x+z%101)=f (x+z)) (v : Int) :
    act (s.map (·%101)) f v=act s f v := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons,act,per,ih]

def scale (s : List Int) := s.map (fun x=>3*x%101)

private theorem scale_comm {B : Table} (per : Period B) (s : List Int) (h : commutes s B) :
    commutes (scale s) B := by
  have next := dilate s h
  intro x y
  have eq := next x y
  have shape : scale s=(s.map (3*·)).map (·%101) := by simp [scale,List.map_map,Function.comp_def]
  simp only [left,right,shape] at eq ⊢
  rw [cap _ _ (fun p z=>(per p y z).1),cap _ _ (fun p z=>(per x p z).2)]
  exact eq

def addMask (c : Nat) (s old : List Int) : List Int :=
  if c=0 then old else if c=1 then merge s old else merge s (merge s old)

def mix : List Nat → List Int → List Int → List Int
  | [],_,old => old
  | c::cs,s,old => mix cs (scale s) (addMask c s old)

theorem mix_comm {B : Table} (per : Period B) (cs : List Nat) (s old : List Int)
    (hs : commutes s B) (ho : commutes old B) : commutes (mix cs s old) B := by
  induction cs generalizing s old with
  | nil => exact ho
  | cons c cs ih =>
    apply ih _ _ (scale_comm per s hs)
    unfold addMask
    split
    · exact ho
    · split
      · exact merge_comm hs ho
      · exact merge_comm hs (merge_comm hs ho)

def initial : List Int := ((List.range 22).map (fun i : Nat=>(i:Int)+1))++
  ((List.range 22).map (fun i : Nat=>(i:Int)+79))

#print axioms mix_comm
end Ramsey552.MaskOperators
