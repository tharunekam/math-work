module
prelude
public import SingleGapSixTags

@[expose] public section
namespace Erdos41.SingleGapSixLift
open SingleGapSixTags

def site (T : Nat) (low : Fin 6 → Nat) (i : Fin 6) := T*code i+low i

theorem split3 {α : Type} (xs : List α) (h : xs.length=3) : ∃x y z,xs=[x,y,z] := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => simp at h
      | cons z zs =>
        cases zs with
        | nil => exact ⟨x,y,z,rfl⟩
        | cons w ws => simp at h; omega

private theorem digits (T a b c e : Nat) (tp : 0<T) (ct : c<T) (et : e<T)
    (same : T*a+c=T*b+e) : a=b ∧ c=e := by
  have rem := congrArg (·%T) same
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ct,Nat.mod_eq_of_lt et] at rem
  constructor
  · apply Nat.eq_of_mul_eq_mul_left tp
    omega
  · exact rem

theorem unique (T U : Nat) (low : Fin 6 → Nat) (room : 3*U<T)
    (inside : ∀i,low i≤U)
    (different : (positive.map low).sum≠(negative.map low).sum) :
    ListTripleBridge.Unique (fun x => ∃i,site T low i=x) := by
  intro xs ys hx hy lx ly eq
  obtain ⟨x,y,z,rfl⟩ := split3 xs lx
  obtain ⟨u,v,w,rfl⟩ := split3 ys ly
  obtain ⟨i,rfl⟩ := hx x (.head _)
  obtain ⟨j,rfl⟩ := hx y (.tail _ (.head _))
  obtain ⟨k,rfl⟩ := hx z (.tail _ (.tail _ (.head _)))
  obtain ⟨a,rfl⟩ := hy u (.head _)
  obtain ⟨b,rfl⟩ := hy v (.tail _ (.head _))
  obtain ⟨c,rfl⟩ := hy w (.tail _ (.tail _ (.head _)))
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,site] at eq
  have align (i j k : Fin 6) :
      T*(code i+code j+code k)+(low i+low j+low k)=
      T*code i+low i+(T*code j+low j+(T*code k+low k)) := by grind
  rw [←align,←align] at eq
  have small (i j k : Fin 6) : low i+low j+low k<T := by
    have hi := inside i; have hj := inside j; have hk := inside k; omega
  obtain ⟨hi,lo⟩ := digits T _ _ _ _ (by omega) (small i j k) (small a b c) eq
  have loweq : ([i,j,k].map low).sum=([a,b,c].map low).sum := by
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc] using lo
  rcases classify i j k a b c hi with perm|⟨left,right⟩|⟨left,right⟩
  · exact perm.map (site T low)
  · exact False.elim (different (((left.map low).sum_nat).symm.trans (loweq.trans (right.map low).sum_nat)))
  · exact False.elim (different (((right.map low).sum_nat).symm.trans (loweq.symm.trans (left.map low).sum_nat)))

end Erdos41.SingleGapSixLift
#print axioms Erdos41.SingleGapSixLift.unique
