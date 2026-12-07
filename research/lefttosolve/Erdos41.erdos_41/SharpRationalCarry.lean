module
prelude
public import SharpRoundedSums

@[expose] public section
namespace Erdos41.SharpRationalCarry
open SharpRoundedSums

private theorem translated (u l : Nat) (xs : List Nat) :
    (xs.map (fun k => u*(k+l))).sum=u*xs.sum+xs.length*(u*l) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [ih,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
    omega

/-- A reduced rational slope below the exact carry threshold admits
two h-lists of naturals with old discrepancy one and equal rounded sums.
The modular unit is given in nonnegative Bézout coordinates. -/
theorem witness (p q b h u v : Nat) (qpos : 0<q) (hpos : 0<h)
    (unit : p*u=q*v+1) (small : p≤h*(q-1)) :
    ∃xs ys : List Nat,xs.length=h ∧ ys.length=h ∧ xs.sum=ys.sum+1 ∧
      (xs.map (image p q b)).sum=(ys.map (image p q b)).sum := by
  let l := q*b-b
  have mul : b≤q*b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b qpos
  have lb : l+b=q*b := by dsimp only [l]; omega
  let x := fun k => u*(k+l)
  have rem (k : Nat) (kq : k<q) : remainder p q b (x k)=k := by
    have eqn : p*(u*(k+l))+b=q*(v*(k+l)+b)+k := calc
      _ = (p*u)*(k+l)+b := by rw [Nat.mul_assoc]
      _ = (q*v+1)*(k+l)+b := by rw [unit]
      _ = (q*v)*(k+l)+k+(l+b) := by grind
      _ = _ := by rw [lb]; grind
    unfold remainder
    change (p*(u*(k+l))+b)%q=k
    rw [eqn,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt kq]
  have remshift : remainder p q b (x 0+q*v)=0 := by
    have eqn : p*(x 0+q*v)+b=q*(p*v)+(p*x 0+b) := by grind
    unfold remainder
    rw [eqn,Nat.mul_add_mod_self_left]
    exact rem 0 qpos
  obtain ⟨digits,len,ss,cap⟩ := digit_capacity q h p small
  let xs := digits.map x
  let ys := (x 0+q*v)::List.replicate (h-1) (x 0)
  have lx : xs.length=h := by simp [xs,len]
  have ly : ys.length=h := by simp [ys]; omega
  have ry : (ys.map (remainder p q b)).sum=0 := by
    simp [ys,remshift,List.map_replicate,rem 0 qpos,List.sum_replicate_nat]
  have mapped : xs.map (remainder p q b)=digits := by
    dsimp only [xs]
    rw [List.map_map]
    apply (List.map_congr_left (fun k hk => ?_)).trans (List.map_id _)
    exact rem k (by have h := cap k hk; omega)
  have rx : (xs.map (remainder p q b)).sum=p := by rw [mapped,ss]
  have source : xs.sum=ys.sum+1 := by
    have tx : xs.sum=u*p+h*(u*l) := by
      dsimp only [xs,x]; rw [translated,len,ss]
    have z : x 0=u*l := by simp [x]
    have split : h=(h-1)+1 := by omega
    have hh : h*(u*l)=(h-1)*(u*l)+u*l := by
      conv => lhs; rw [split,Nat.succ_mul]
    simp only [ys,List.sum_cons,List.sum_replicate_nat,z,tx,hh,Nat.mul_comm u p,unit]
    omega
  refine ⟨xs,ys,lx,ly,source,(collision_iff p q b qpos xs ys (lx.trans ly.symm) source).2 ?_⟩
  omega

end Erdos41.SharpRationalCarry
#print axioms Erdos41.SharpRationalCarry.witness
