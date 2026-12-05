import Std

/-! Every subset of 23 of the 51 cyclic directions at order 103 has trivial
translation stabilizer. The conclusion in fact holds for all integral weights
of total sum 23. -/
namespace Ramsey552.Stabilizer103

def total : Nat → (Nat→Int) → Int
  | 0,_ => 0
  | n+1,f => total n f+f n

def Period (f : Nat→Int) (p : Nat) := ∀x,f (x+p)=f x

private theorem multiples {f : Nat→Int} {p : Nat} (hp : Period f p) (q x : Nat) :
    f (x+p*q)=f x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,←Nat.add_assoc,hp,ih]

private theorem splitSum (u v : Nat) (f : Nat→Int) :
    total (u+v) f=total u f+total v (fun x=>f (u+x)) := by
  induction v with
  | zero => simp [total]
  | succ v ih => rw [Nat.add_succ,total,ih,total];omega

private theorem weight {f : Nat→Int} {p : Nat} (hp : Period f p) (q : Nat) :
    total (p*q) f=q*total p f := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    have shift : (fun x=>f (p*q+x))=f := by
      funext x;rw [Nat.add_comm];apply multiples hp
    rw [Nat.mul_succ,splitSum,shift,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

private theorem descent {f : Nat→Int} {d q : Nat} (base : Period f 51) (sym : Period f d) :
    Period f (d*q%51) := by
  intro x
  have a := multiples sym q x
  have b := multiples base (d*q/51) (x+d*q%51)
  have eq := Nat.mod_add_div (d*q) 51
  have e : x+d*q%51+51*(d*q/51)=x+d*q := by omega
  rw [e] at b;omega

private theorem checked : (List.range 50).all (fun i=>(List.range 51).any (fun q=>
    (i+1)*q%51==3 || (i+1)*q%51==17))=true := by decide

theorem trivial (f : Nat→Int) (base : Period f 51) (sum23 : total 51 f=23)
    (d : Nat) (positive : 0<d) (small : d<51) : ¬Period f d := by
  intro sym
  have test := List.all_eq_true.mp checked (d-1) (List.mem_range.mpr (by omega))
  obtain ⟨q,_,r⟩ := List.any_eq_true.mp test
  simp only [Bool.or_eq_true,beq_iff_eq] at r
  have eq : d-1+1=d := by omega
  rw [eq] at r
  have reduced := descent (q:=q) base sym
  rcases r with three|seventeen
  · rw [three] at reduced
    have wt := weight reduced 17
    change total 51 f=17*total 3 f at wt
    omega
  · rw [seventeen] at reduced
    have wt := weight reduced 3
    change total 51 f=3*total 17 f at wt
    omega

#print axioms trivial
end Ramsey552.Stabilizer103
