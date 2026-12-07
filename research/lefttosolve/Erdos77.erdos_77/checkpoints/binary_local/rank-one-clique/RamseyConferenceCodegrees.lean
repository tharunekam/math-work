prelude
import RamseyConferenceEditBound

namespace Erdos77ConferenceEdits

open Erdos77SignedPairs Erdos77TripleEnergy

def columnDegree (n : Nat) (G : Nat → Nat → Bool) (x : Nat) : Int :=
  total n (fun h => flag (G h x))

def commonCount (n : Nat) (G : Nat → Nat → Bool) (x y : Nat) : Int :=
  total n (fun h => flag (G h x && G h y))

private theorem single_rev (n x : Nat) (hx : x<n) (v : Int) :
    total n (fun h => if h=x then v else 0)=v := by
  calc
    _ = total n (fun h => if x=h then v else 0) := by
      apply total_congr
      intro h _
      by_cases e : h=x
      · subst h; rfl
      · rw [if_neg e,if_neg (Ne.symm e)]
    _ = v := by rw [total_single,if_pos hx]

theorem row_degree {n : Nat} (G : Nat → Nat → Bool) (sym : ∀ i j,G i j=G j i)
    (loopless : ∀ i,G i i=false) (x : Nat) (hx : x<n) :
    total n (seidel G x)=2*columnDegree n G x-(n:Int)+1 := by
  have point : total n (fun h => seidel G x h+1) =
      total n (fun h => 2*flag (G h x)+(if h=x then (1:Int) else 0)) := by
    apply total_congr
    intro h _
    by_cases eq : h=x
    · subst h; simp [seidel,flag,loopless]
    · cases a : G h x <;> simp [seidel,flag,eq,Ne.symm eq,sym x h,a]
  rw [total_add,total_constant,total_add,total_scale,single_rev n x hx] at point
  unfold columnDegree
  omega

theorem diagonal_gram (n : Nat) (G : Nat → Nat → Bool) (x : Nat) (hx : x<n) :
    total n (fun h => seidel G h x*seidel G h x)=(n:Int)-1 := by
  have p : total n (fun h => seidel G h x*seidel G h x+(if h=x then 1 else 0))=total n (fun _ => (1:Int)) := by
    apply total_congr
    intro h _
    by_cases e : h=x
    · simp [seidel,e]
    · cases a : G h x <;> simp [seidel,e,a]
  rw [total_add,single_rev n x hx,total_constant] at p
  omega

theorem distinct_gram {n : Nat} (G : Nat → Nat → Bool) (sym : ∀ i j,G i j=G j i)
    (loopless : ∀ i,G i i=false) (x : Nat) (hx : x<n) (y : Nat) (hy : y<n) (ne : x≠y) :
    total n (fun h => seidel G h x*seidel G h y)=
      4*commonCount n G x y-2*columnDegree n G x-2*columnDegree n G y+(n:Int)-2+4*flag (G x y) := by
  have p : total n (fun h => (seidel G h x*seidel G h y+2*flag (G h x))+2*flag (G h y)) =
    total n (fun h => ((4*flag (G h x && G h y)+1)+(if h=x then 2*flag (G x y)-1 else 0))+
      (if h=y then 2*flag (G y x)-1 else 0)) := by
    apply total_congr
    intro h _
    by_cases ex : h=x
    · subst h
      cases a : G x y <;> simp [seidel,flag,loopless,ne,a]
    · by_cases ey : h=y
      · subst h
        cases a : G y x <;> simp [seidel,flag,loopless,Ne.symm ne,a]
      · cases a : G h x <;> cases b : G h y <;> simp [seidel,flag,ex,ey,a,b]
  simp only [total_add,total_scale,total_constant,single_rev n x hx,single_rev n y hy,Int.mul_one] at p
  rw [sym y x] at p
  unfold commonCount columnDegree
  omega

end Erdos77ConferenceEdits

#print axioms Erdos77ConferenceEdits.row_degree
#print axioms Erdos77ConferenceEdits.diagonal_gram
#print axioms Erdos77ConferenceEdits.distinct_gram
