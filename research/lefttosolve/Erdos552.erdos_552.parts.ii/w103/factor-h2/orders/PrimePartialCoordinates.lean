import PrimeFiberOrders
import PrimePartialLabels

/-! Coordinates for the matching between two inverse classes over a reflected partial fiber. -/
namespace Ramsey552.PrimePartialCoordinates

def fullClass {k t : Nat} (room : k<t) (i : Fin k) : Fin t :=
  ⟨i.val,Nat.lt_trans i.isLt room⟩

def flip {k : Nat} (even : k%2=0) (i : Fin k) : Fin k :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1,by have := i.isLt;split <;> omega⟩

theorem flip_twice {k : Nat} (even : k%2=0) (i : Fin k) : flip even (flip even i)=i := by
  apply Fin.ext
  dsimp only [flip];split <;> split <;> omega

theorem flip_step {k : Nat} (even : k%2=0) (i : Fin k) :
    i.val+1=(flip even i).val ∨ (flip even i).val+1=i.val := by
  dsimp only [flip];split <;> omega

def Pairs {k t p : Nat} (room : k<t) (label : Fin t→Fin p) : Prop :=
  ∀ a : Fin (k/2), (p : Int) ∣
    ((label ⟨2*a.val,by have := a.isLt;omega⟩).val : Int) *
     (label ⟨2*a.val+1,by have := a.isLt;omega⟩).val - 1

theorem paired_product {k t p : Nat} (even : k%2=0) (room : k<t)
    (label : Fin t → Fin p) (pairs : Pairs room label) (i : Fin k) :
    (p : Int) ∣ ((label (fullClass room i)).val : Int)*(label (fullClass room (flip even i))).val - 1 := by
  have ilt := i.isLt
  let a : Fin (k/2) := ⟨i.val/2,by omega⟩
  let l : Fin t := ⟨2*a.val,by dsimp [a];omega⟩
  let r : Fin t := ⟨2*a.val+1,by dsimp [a];omega⟩
  have edge : (p : Int) ∣ ((label l).val : Int)*(label r).val-1 := pairs a
  by_cases parity : i.val%2=0
  · have ei : fullClass room i=l := by apply Fin.ext;dsimp [fullClass,l,a];omega
    have ef : fullClass room (flip even i)=r := by apply Fin.ext;simp [fullClass,flip,parity,r,a];omega
    rwa [ei,ef]
  · have ei : fullClass room i=r := by apply Fin.ext;dsimp [fullClass,r,a];omega
    have ef : fullClass room (flip even i)=l := by apply Fin.ext;simp [fullClass,flip,parity,l,a];omega
    rwa [ei,ef,Int.mul_comm]

def negative {p : Nat} (x : Fin p) : Fin p :=
  ⟨if x.val=0 then 0 else p-x.val,by have := x.isLt;split <;> omega⟩

theorem neg_twice {p : Nat} (x : Fin p) : negative (negative x)=x := by
  apply Fin.ext
  have h := x.isLt
  dsimp only [negative];split <;> split <;> omega

theorem neg_injective {p : Nat} {x y : Fin p} (eq : negative x=negative y) : x=y :=
  (neg_twice x).symm.trans ((congrArg negative eq).trans (neg_twice y))

theorem neg_sum {p : Nat} (x : Fin p) : (p : Int) ∣ (x.val : Int)+(negative x).val := by
  have h := x.isLt
  by_cases z : x.val=0
  · exact ⟨0,by simp [negative,z]⟩
  · exact ⟨1,by simp only [negative,if_neg z,Int.mul_one];omega⟩

theorem matched_block {p : Nat} (a b s t : Fin p)
    (ab : (p : Int) ∣ (a.val : Int)*b.val-1)
    (reflection : s.val+t.val+1=p) :
    PrimeFiber.Block (t:=p) (a,negative s) (b,negative t) := by
  obtain ⟨u,hu⟩ := neg_sum s
  obtain ⟨v,hv⟩ := neg_sum t
  obtain ⟨w,hw⟩ := ab
  refine ⟨u+v-1-w,?_⟩
  change ((negative s).val : Int)+(negative t).val-(a.val : Int)*b.val=(p : Int)*(u+v-1-w)
  rw [Int.mul_sub,Int.mul_sub,Int.mul_add,Int.mul_one]
  omega

#print axioms paired_product
#print axioms matched_block
end Ramsey552.PrimePartialCoordinates
