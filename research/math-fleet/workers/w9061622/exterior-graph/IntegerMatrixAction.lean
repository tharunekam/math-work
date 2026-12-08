module

public import FiniteMatrixProduct

@[expose] public section

namespace Erdos552.ExteriorGraph

def ionList {A : Type} (f : A → Int) : List A → Int
  | [] => 0
  | x::xs => f x + ionList f xs

def isum {n : Nat} (f : Fin n → Int) := ionList f (List.finRange n)

private theorem ilist_congr {A : Type} (xs : List A) {f g : A → Int} (h : ∀ x,f x=g x) :
    ionList f xs=ionList g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ionList,h,ih]

theorem isum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ x,f x=g x) : isum f=isum g :=
  ilist_congr _ h

private theorem ilist_add {A : Type} (xs : List A) (f g : A → Int) :
    ionList (fun x => f x+g x) xs=ionList f xs+ionList g xs := by
  induction xs with
  | nil => simp [ionList]
  | cons x xs ih => simp only [ionList,ih]; omega

theorem isum_add {n : Nat} (f g : Fin n → Int) :
    isum (fun x => f x+g x)=isum f+isum g := ilist_add _ _ _

private theorem ilist_scale {A : Type} (xs : List A) (a : Int) (f : A → Int) :
    ionList (fun x => a*f x) xs=a*ionList f xs := by
  induction xs with
  | nil => simp [ionList]
  | cons x xs ih => simp [ionList,ih,Int.mul_add]

theorem isum_scale {n : Nat} (a : Int) (f : Fin n → Int) :
    isum (fun x => a*f x)=a*isum f := ilist_scale _ _ _

private theorem ilist_zero {A : Type} (xs : List A) : ionList (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ionList,ih]

private theorem ilist_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    ionList (fun x => ionList (f x) ys) xs = ionList (fun y => ionList (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [ionList,ilist_zero]
  | cons x xs ih => simp only [ionList,ih,ilist_add]

theorem isum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    isum (fun x => isum (f x))=isum (fun y => isum (fun x => f x y)) := ilist_swap _ _ _

private theorem ilist_cast {A : Type} (xs : List A) (f : A → Nat) :
    (onList f xs : Int)=ionList (fun i => (f i : Int)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [onList,ionList,ih]

theorem isum_cast {n : Nat} (f : Fin n → Nat) : (finiteSum f : Int)=isum (fun i => (f i : Int)) :=
  ilist_cast _ _

theorem isum_delta {n : Nat} (i : Fin n) (c : Int) : isum (fun j => if j=i then c else 0)=c := by
  calc _ = isum (fun j => c*((if j=i then 1 else 0 : Nat) : Int)) := by
             apply isum_congr
             intro j
             split <;> simp_all
       _ = _ := by rw [isum_scale,←isum_cast,sum_delta]; simp

def action {m n : Nat} (A : NatMatrix m n) (x : Fin n → Int) : Fin m → Int :=
  fun i => isum (fun j => (A i j : Int)*x j)

def inner {n : Nat} (x y : Fin n → Int) := isum (fun i => x i*y i)

theorem action_product {m n k : Nat} (A : NatMatrix m n) (B : NatMatrix n k) (x : Fin k → Int) :
    action (product A B) x = action A (action B x) := by
  funext i
  unfold action product
  calc _ = isum (fun j => isum (fun z => (A i z : Int)*(B z j : Int)*x j)) := by
             apply isum_congr
             intro j
             rw [isum_cast,Int.mul_comm,←isum_scale]
             apply isum_congr
             intro z
             rw [Int.natCast_mul]
             grind only
       _ = isum (fun z => isum (fun j => (A i z : Int)*(B z j : Int)*x j)) := isum_swap _
       _ = _ := by
             apply isum_congr
             intro z
             rw [←isum_scale]
             apply isum_congr
             intro j
             exact Int.mul_assoc _ _ _

theorem action_scale {m n : Nat} (A : NatMatrix m n) (a : Int) (x : Fin n → Int) :
    action A (fun i => a*x i)=fun i => a*action A x i := by
  funext i
  unfold action
  rw [←isum_scale]
  apply isum_congr
  intro j
  grind only

theorem action_add {m n : Nat} (A : NatMatrix m n) (x y : Fin n → Int) :
    action A (fun i => x i+y i)=fun i => action A x i + action A y i := by
  funext i
  unfold action
  rw [←isum_add]
  exact isum_congr (fun j => Int.mul_add _ _ _)

theorem action_sub {m n : Nat} (A : NatMatrix m n) (x y : Fin n → Int) :
    action A (fun i => x i-y i)=fun i => action A x i-action A y i := by
  have eq : (fun i => x i-y i)=(fun i => x i+(-1)*y i) := by funext i; omega
  rw [eq,action_add,action_scale]
  funext i
  change action A x i + (-1)*action A y i = action A x i - action A y i
  omega

theorem adjoint_action {m n : Nat} (A : NatMatrix m n) (x : Fin n → Int) (y : Fin m → Int) :
    inner (action A x) y=inner x (action (transposed A) y) := by
  unfold inner action transposed
  calc _ = isum (fun i => isum (fun j => (A i j : Int)*x j*y i)) := by
             apply isum_congr
             intro i
             rw [Int.mul_comm,←isum_scale]
             apply isum_congr
             intro j
             grind only
       _ = isum (fun j => isum (fun i => (A i j : Int)*x j*y i)) := isum_swap _
       _ = _ := by
             apply isum_congr
             intro j
             rw [←isum_scale]
             apply isum_congr
             intro i
             grind only

theorem inner_scale_left {n : Nat} (a : Int) (x y : Fin n → Int) :
    inner (fun i => a*x i) y=a*inner x y := by
  unfold inner
  rw [←isum_scale]
  exact isum_congr (fun i => Int.mul_assoc _ _ _)

theorem inner_scale_right {n : Nat} (a : Int) (x y : Fin n → Int) :
    inner x (fun i => a*y i)=a*inner x y := by
  unfold inner
  rw [←isum_scale]
  apply isum_congr
  intro i
  grind only

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.action_product
#print axioms Erdos552.ExteriorGraph.adjoint_action
