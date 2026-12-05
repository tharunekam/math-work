module
prelude
public import MarkedSignedRepresentations
public import PrefixOffsetBudget

@[expose] public section
namespace Erdos41.PrefixMarkedOffset
open RationalPowerOrder PrefixOffsetBudget

def offsets (a r : Nat) (previous : Nat → Nat) (xs : List Nat) : Nat :=
  (xs.map (fun z => if z=a then r else previous z)).sum

def score (L : Int) (a r : Nat) (previous : Nat → Nat) (xs ys : List Nat) : Int :=
  L*((xs.sum:Int)-(ys.sum:Int))+(offsets a r previous xs:Int)-(offsets a r previous ys:Int)

private theorem bounded (R a r : Nat) (prev : Nat → Nat) (hr : r≤R) (all : ∀z,prev z≤R)
    (xs : List Nat) : offsets a r prev xs≤xs.length*R := by
  induction xs with
  | nil => simp [offsets]
  | cons z zs ih =>
    change (if z=a then r else prev z)+offsets a r prev zs≤(zs.length+1)*R
    have one : (if z=a then r else prev z)≤R := by split <;> first | exact hr | exact all z
    rw [Nat.succ_mul]
    omega

private theorem linear (a r : Nat) (prev : Nat → Nat) (xs : List Nat) :
    offsets a r prev xs=r*xs.count a+offsets a 0 prev xs := by
  induction xs with
  | nil => simp [offsets]
  | cons z zs ih =>
    by_cases eq : z=a
    · subst z
      simp only [offsets,List.map_cons,List.sum_cons,if_true,List.count_cons_self,Nat.mul_add,
        Nat.mul_one] at ih ⊢
      omega
    · have cnt : (z::zs).count a=zs.count a := by simp [List.count_cons,eq,Ne.symm eq]
      change (if z=a then r else prev z)+offsets a r prev zs=
        r*(z::zs).count a+((if z=a then 0 else prev z)+offsets a 0 prev zs)
      rw [if_neg eq,if_neg eq,cnt,ih]
      omega

private theorem perm_offsets (a r : Nat) (prev : Nat → Nat) {u v : List Nat} (p : u.Perm v) :
    offsets a r prev u=offsets a r prev v := (p.map _).sum_nat

private theorem narrow (L C : Int) (R a r : Nat) (prev : Nat → Nat) (xs ys : List Nat)
    (hr : r≤R) (all : ∀z,prev z≤R) (lx : xs.length≤3) (ly : ys.length≤3)
    (same : score L a r prev xs ys=C) :
    C-3*(R:Int)≤L*((xs.sum:Int)-(ys.sum:Int)) ∧
      L*((xs.sum:Int)-(ys.sum:Int))≤C+3*(R:Int) := by
  have left:=Nat.le_trans (bounded R a r prev hr all xs) (Nat.mul_le_mul_right R lx)
  have right:=Nat.le_trans (bounded R a r prev hr all ys) (Nat.mul_le_mul_right R ly)
  simp only [score] at same
  omega

/-- A fixed old context, cancellation count and sign of the last index
can forbid at most one trial offset. The signed records at the two
trials need not be supplied as the same lists or in the same order. -/
theorem unique_choice (P : Nat → Prop) (h : BH 3 P) (a r s R : Nat) (L C : Int)
    (prev : Nat → Nat) (all : ∀z,prev z≤R) (rr : r≤R) (sr : s≤R)
    (pos : 0<L) (wide : 6*(R:Int)<L) (x y u v : List Nat)
    (px : ∀z∈x,P z) (py : ∀z∈y,P z) (pu : ∀z∈u,P z) (pv : ∀z∈v,P z)
    (dx : ∀z∈x,z∉y) (du : ∀z∈u,z∉v) (lx : x.length=u.length) (ly : y.length=v.length)
    (bx : x.length≤3) (by_ : y.length≤3) (arity : x.length+y.length≤4)
    (mark : (a∈x ∧ a∈u) ∨ (a∈y ∧ a∈v))
    (hitR : score L a r prev x y=C) (hitS : score L a s prev u v=C) : r=s := by
  have nr:=narrow L C R a r prev x y rr all bx by_ hitR
  have ns:=narrow L C R a s prev u v sr all (lx ▸ bx) (ly ▸ by_) hitS
  have same:=unique_raw L (3*(R:Int)) C _ _ pos (by omega) nr.1 nr.2 ns.1 ns.2
  have perms:=MarkedSignedRepresentations.unique P h x y u v px py pu pv dx du lx ly arity
    (by omega) a mark
  have xs:=perms.1.sum_nat
  have ys:=perms.2.sum_nat
  have su:=perm_offsets a s prev perms.1
  have sv:=perm_offsets a s prev perms.2
  simp only [score] at hitR hitS
  rw [←xs,←ys,←su,←sv] at hitS
  rw [linear a r prev x,linear a r prev y] at hitR
  rw [linear a s prev x,linear a s prev y] at hitS
  have coeff : (x.count a:Int)-(y.count a:Int)≠0 := by
    rcases mark with ⟨ax,_⟩|⟨ay,_⟩
    · have z:=List.count_eq_zero.mpr (dx a ax)
      have p:=List.count_pos_iff.mpr ax
      omega
    · have z:=List.count_eq_zero.mpr (fun ax=>dx a ax ay)
      have p:=List.count_pos_iff.mpr ay
      omega
  have eq : ((x.count a:Int)-(y.count a:Int))*(r:Int)=
      ((x.count a:Int)-(y.count a:Int))*(s:Int) := by
    simp only [Int.natCast_add,Int.natCast_mul] at hitR hitS
    rw [Int.sub_mul,Int.sub_mul,Int.mul_comm (x.count a:Int) (r:Int),Int.mul_comm (y.count a:Int) (r:Int),
      Int.mul_comm (x.count a:Int) (s:Int),Int.mul_comm (y.count a:Int) (s:Int)]
    omega
  have ints:=unique_offset _ _ (r:Int) (s:Int) coeff eq rfl
  omega

end Erdos41.PrefixMarkedOffset
#print axioms Erdos41.PrefixMarkedOffset.unique_choice
