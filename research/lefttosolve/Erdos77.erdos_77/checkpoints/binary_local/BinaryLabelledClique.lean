prelude
import BinaryArbitraryClique
import BinaryAntipodalCliques

namespace Erdos77Antipodal
open Erdos77Binary

private theorem mass_false (n : Nat) : mass n (fun _ => False)=0 := by
  induction n with
  | zero => exact if_neg id
  | succ n ih =>
    change mass n (fun _ => False)+mass n (fun _ => False)=0
    rw [ih]; rfl

/-- Counting the image of a finite injective labeling with the binary-cube measure. -/
theorem mass_labelled_range (n k : Nat) (f : Fin k → Cube n)
    (inj : ∀ {i j}, f i=f j → i=j) : mass n (fun x => ∃ i, f i=x)=(k:Int) := by
  induction k with
  | zero =>
    have emp : (fun x => ∃ i, f i=x)=(fun _ => False) := by
      funext x; exact propext ⟨fun ⟨i,_⟩ => Nat.not_lt_zero _ i.isLt,False.elim⟩
    rw [emp,mass_false]; rfl
  | succ k ih =>
    let g (i : Fin k) := f i.succ
    have ginj : ∀ {i j}, g i=g j → i=j := by
      intro i j h
      have eq : i.succ=j.succ := inj h
      have val : i.val=j.val := Nat.succ.inj (congrArg Fin.val eq)
      cases i; cases j; cases val; rfl
    have hdel := mass_delete_member n (fun x => ∃ i, f i=x) (f 0) ⟨0,rfl⟩
    have rem : (fun x => (∃ i, f i=x) ∧ x≠f 0) = (fun x => ∃ i, g i=x) := by
      funext x; apply propext
      constructor
      · rintro ⟨⟨i,rfl⟩,hne⟩
        obtain ⟨v,hv⟩ := i
        cases v with
        | zero => exact False.elim (hne rfl)
        | succ t => exact ⟨⟨t,Nat.lt_of_succ_lt_succ hv⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        refine ⟨⟨i.succ,rfl⟩,?_⟩
        intro eq
        have same : i.succ=(0:Fin (k+1)) := inj eq
        exact Nat.succ_ne_zero _ (congrArg Fin.val same)
    rw [rem,ih g ginj] at hdel
    exact hdel

/-- The integer size of every labelled clique obeys the same spectral bound. -/
theorem labelled_clique_bound {n k : Nat} {c : Bool} (h : HasClique n k c) (hk : 3≤k) :
    ((k:Int)-2)*((k:Int)-2)≤(2:Int)^n := by
  obtain ⟨f,inj,_,edges⟩ := h
  let P (x : Cube (n+1)) := ∃ i, f i=x
  have sz : mass (n+1) P=(k:Int) := mass_labelled_range _ _ f inj
  have pair : ∀ x y, P x → P y → x≠y → Edge n c x y := by
    rintro x y ⟨i,rfl⟩ ⟨j,rfl⟩ ne
    exact edges i j (fun eq => ne (congrArg f eq))
  have res := arbitrary_clique_bound P c pair (by omega)
  rwa [sz] at res

/-- Each color has a clique of exponential size in the dimension, while every color clique
of size at least three obeys the universal Walsh upper bound. -/
theorem two_sided_clique_scale (n : Nat) (hn : 1≤n) (c : Bool) :
    HasClique n (2^((n-1)/2)) c ∧
    ∀ k, 3≤k → HasClique n k c → ((k:Int)-2)*((k:Int)-2)≤(2:Int)^n :=
  ⟨every_dimension_color_clique n hn c, fun _ hk h => labelled_clique_bound h hk⟩

end Erdos77Antipodal

#print axioms Erdos77Antipodal.mass_labelled_range
#print axioms Erdos77Antipodal.labelled_clique_bound
#print axioms Erdos77Antipodal.two_sided_clique_scale
