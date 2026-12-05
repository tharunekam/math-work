import Std

/-! A union bound with the pairwise intersections explicitly counted.
The finite universe and the family may be given as arbitrary lists. -/
namespace Ramsey552.FamilyUnion

def sum (xs:List A) (f:A→Nat):Nat:=(xs.map f).sum

@[simp] private theorem snil (f:A→Nat):sum [] f=0:=rfl
@[simp] private theorem scons (x:A) (xs:List A) (f:A→Nat):sum (x::xs) f=f x+sum xs f:=rfl

theorem sum_le (xs:List A) {f g:A→Nat} (le:∀x,x∈xs→f x≤g x):sum xs f≤sum xs g:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>exact Nat.add_le_add (le _ (by simp)) (ih (fun x hx=>le x (by simp [hx])))

theorem constant (xs:List A) (b:Nat):sum xs (fun _=>b)=xs.length*b:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp only [scons,List.length_cons,Nat.succ_mul,ih];omega

theorem add (xs:List A) (f g:A→Nat):sum xs (fun x=>f x+g x)=sum xs f+sum xs g:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp only [scons,ih];omega

theorem commute (xs:List A) (ys:List B) (f:A→B→Nat):
    sum xs (fun x=>sum ys (f x))=sum ys (fun y=>sum xs (fun x=>f x y)):=by
  induction xs with
  | nil=>simp only [snil,constant,Nat.mul_zero]
  | cons x xs ih=>simp only [scons,add,ih]

def val (b:Bool):Nat:=if b then 1 else 0

theorem count (xs:List A) (f:A→Bool):xs.countP f=sum xs (fun x=>val (f x)):=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>cases e:f a <;> simp [e,val,ih] <;> omega

def pairs (xs:List A) (f:A→Bool):Nat:=
  match xs with
  | []=>0
  | a::as=>(if f a then as.countP f else 0)+pairs as f

private theorem cover (xs:List A) (f:A→Bool):xs.countP f≤1+pairs xs f:=by
  induction xs with
  | nil=>simp [pairs]
  | cons a xs ih=>cases h:f a <;> simp [pairs,h] <;> omega

private theorem common (xs:List A) (ys:List B) (E:A→B→Bool) (a:A):
    sum ys (fun y=>if E a y then xs.countP (fun x=>E x y) else 0)=
      sum xs (fun x=>ys.countP (fun y=>E a y && E x y)):=by
  have each (y:B):(if E a y then xs.countP (fun x=>E x y) else 0)=
      sum xs (fun x=>val (E a y && E x y)):=by
    cases h:E a y with
    | false => simp [val,constant]
    | true => simpa only [Bool.true_and,if_true] using count xs (fun x=>E x y)
  simp only [each,commute ys xs]
  simp only [count]

private theorem intersection_bound (xs:List A) (ys:List B) (E:A→B→Bool) (bound:Nat)
    (nd:xs.Nodup) (pair:∀x,x∈xs→∀z,z∈xs→x≠z→ys.countP (fun y=>E x y && E z y)≤bound):
    sum ys (fun y=>pairs xs (fun x=>E x y))≤xs.length*xs.length*bound:=by
  induction xs with
  | nil=>simp only [pairs,constant,Nat.mul_zero,List.length_nil,Nat.zero_mul,Nat.le_refl]
  | cons x xs ih=>
    have both:=List.nodup_cons.mp nd
    have tail:=ih both.2 (fun a ha b hb=>pair a (by simp [ha]) b (by simp [hb]))
    have p:=sum_le xs (g:=fun _=>bound) (fun v hv=>pair x (by simp) v (by simp [hv]) (fun eq=>both.1 (eq ▸ hv)))
    rw [constant] at p
    simp only [pairs,add,common,List.length_cons]
    have id:(xs.length+1)*(xs.length+1)*bound=
      xs.length*xs.length*bound+xs.length*bound+xs.length*bound+bound:=by grind
    omega

theorem degree_bound (xs:List A) (ys:List B) (E:A→B→Bool) (d b:Nat) (nd:xs.Nodup)
    (degree:∀x,x∈xs→d≤ys.countP (E x))
    (pair:∀x,x∈xs→∀z,z∈xs→x≠z→ys.countP (fun y=>E x y && E z y)≤b):
    xs.length*d≤ys.length+xs.length*xs.length*b:=by
  have low:=sum_le xs degree
  rw [constant] at low
  have total:sum xs (fun x=>ys.countP (E x))=sum ys (fun y=>xs.countP (fun x=>E x y)):=by
    simp only [count,commute xs ys]
  rw [total] at low
  have high:=sum_le ys (fun y _=>cover xs (fun x=>E x y))
  rw [add,constant,Nat.mul_one] at high
  have tail:=intersection_bound xs ys E b nd pair
  omega

#print axioms degree_bound
end Ramsey552.FamilyUnion
