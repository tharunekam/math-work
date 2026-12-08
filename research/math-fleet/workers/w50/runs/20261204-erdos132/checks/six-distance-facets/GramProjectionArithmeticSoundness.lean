import GramProjectionCore
import RoundedIntervalSquareRoot
import ActualLengthProjection

namespace Erdos132.GramProjection
open Erdos132.RoundedInterval

def radiiOf (P : Packet) (selected : List Nat) : List Box :=
  one P.den :: selected.map fun j =>
    let b:=P.bays.getD j ⟨0,0,[]⟩
    whole b.lower b.upper

theorem pivot_lt (h : Nat → Box) : pivot h<7 := by
  have fold (ls : List Nat) (a : Nat) (inside : ∀ i∈ls,i<7) (ha : a<7) :
      ls.foldl (fun j i=>if lower (h j)<lower (h i) then i else j) a < 7 := by
    induction ls generalizing a with
    | nil => exact ha
    | cons b bs ih =>
      apply ih
      · intro j hj
        exact inside j (.tail _ hj)
      · split
        · exact inside b (.head _)
        · exact ha
  exact fold _ 0 (by intro i hi; exact List.mem_range.mp hi) (by decide)

theorem first_contains {D : Int} {d : Nat → Nat → Box} {R : Nat → Nat → ℝ} {i : Nat}
    (r0 : Rep D (d 0 i) (R 0 i)) (r1 : Rep D (d 1 i) (R 1 i))
    (ok : (firstCoord D d i).ok=true) :
    Rep D (firstCoord D d i) ((1+R 0 i-R 1 i)/2) :=
  half_rep (sub_rep (add_rep (one_rep D) r0) r1) ok

theorem height_contains {D : Int} {d : Nat → Nat → Box} {R : Nat → Nat → ℝ} {X Y : Nat → ℝ}
    {i : Nat} (hd : 0<D) (r0 : Rep D (d 0 i) (R 0 i))
    (r1 : Rep D (d 1 i) (R 1 i)) (ok : (height D d i).ok=true)
    (eqx : X i=(1+R 0 i-R 1 i)/2) (eqh : (Y i)^2=R 0 i-(X i)^2) :
    Rep D (firstCoord D d i) (X i) ∧ Rep D (height D d i) ((Y i)^2) := by
  have sqok : (RoundedInterval.sq D (firstCoord D d i)).ok=true := (Bool.and_eq_true_iff.mp ok).2
  have xok : (firstCoord D d i).ok=true := (Bool.and_eq_true_iff.mp sqok).1
  have xr : Rep D (firstCoord D d i) (X i) := by
    rw [eqx]
    exact first_contains r0 r1 xok
  refine ⟨xr,?_⟩
  rw [eqh]
  exact sub_rep r0 (sq_rep hd xr sqok)

theorem second_contains {D : Int} {d : Nat → Nat → Box} {R : Nat → Nat → ℝ}
    {X Y : Nat → ℝ} {i p : Nat} (hd : 0<D)
    (ri : Rep D (d 0 i) (R 0 i)) (rp : Rep D (d 0 p) (R 0 p))
    (re : Rep D (d i p) (R i p))
    (xi : Rep D (firstCoord D d i) (X i)) (xp : Rep D (firstCoord D d p) (X p))
    (hi : Rep D (height D d i) ((Y i)^2)) (hp : Rep D (height D d p) ((Y p)^2))
    (ok : (secondCoord D d (firstCoord D d) (height D d) p i).ok=true)
    (reconstruct : 0<(Y p)^2 → Y i=((R 0 i+R 0 p-R i p)/2-X i*X p)/Real.sqrt ((Y p)^2)) :
    Rep D (secondCoord D d (firstCoord D d) (height D d) p i) (Y i) := by
  by_cases pos : 0<lower (height D d p)
  · simp only [secondCoord,if_pos pos] at ok ⊢
    obtain ⟨numer,rootok⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨halfok,mulok⟩ := Bool.and_eq_true_iff.mp numer
    have ph : (0:ℝ)<D*(Y p)^2 := lt_of_lt_of_le (by exact_mod_cast pos) hp.1
    have dp : (0:ℝ)<D := by exact_mod_cast hd
    have nonzero := (mul_pos_iff_of_pos_left dp).mp ph
    rw [reconstruct nonzero]
    exact divPos_rep hd (sub_rep (half_rep (sub_rep (add_rep ri rp) re) halfok)
      (mul_rep hd xi xp mulok)) (root_rep hd hp (sq_nonneg _) rootok) ok
  · simp only [secondCoord,if_neg pos] at ok ⊢
    exact symmetricRoot_rep hd hi ok

theorem restored_contains {D : Int} {x y : Nat → Box} {X Y : Nat → ℝ} {i j : Nat}
    (hd : 0<D) (xi : Rep D (x i) (X i)) (yi : Rep D (y i) (Y i))
    (xj : Rep D (x j) (X j)) (yj : Rep D (y j) (Y j)) (ok : (restored D x y i j).ok=true) :
    Rep D (restored D x y i j) ((X i-X j)^2+(Y i-Y j)^2) := by
  obtain ⟨hx,hy⟩:=Bool.and_eq_true_iff.mp ok
  exact add_rep (sq_rep hd (sub_rep xi xj) hx) (sq_rep hd (sub_rep yi yj) hy)

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.height_contains
#print axioms Erdos132.GramProjection.second_contains
#print axioms Erdos132.GramProjection.restored_contains
