import OddDiameterPhysical
import DiameterCycleOrbit
import Mathlib.Order.Preorder.Finite

namespace Erdos132.DiameterFrame
open Erdos132.CircleChordProgressions renaming sq → chordNormSq

private theorem wrap_add_turn (n : Nat) (pn : 0<n) (i : Nat) :
    wrap n pn (i+n)=wrap n pn i := by
  apply Fin.ext
  simp [wrap]

private theorem exhaust {k : Nat} (f : Fin k → Fin k)
    (rise : ∀ i j : Fin k, i.val+1=j.val → f i<f j) : f=id := by
  cases k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k =>
    exact (Fin.strictMono_iff_lt_succ.mpr (fun i => rise i.castSucc i.succ rfl)).eq_id

/-- A full odd diameter cycle with only k distances is regular. Unlike the
eleven-point specialization this works uniformly at every odd order 2k+1. -/
theorem odd_regular_from_half {k : Nat} (three : 3≤k) (p : Fin (2*k+1) → ℂ)
    (inj : Function.Injective p) (D : ℝ) (bound : ∀ i j,chordNormSq (p i-p j)≤D)
    (orient : ∀ i j l,cyclic i j l → Endpoint p D i → Endpoint p D j → Endpoint p D l →
      0<det (p j-p i) (p l-p i)) (half : HitsAnyHalf p D)
    (v : Fin k → ℝ) (sorted : StrictMono v) (palette : ∀i j,i≠j → ∃t,chordNormSq (p i-p j)=v t) :
    ∃ C W q : ℂ,W≠0 ∧ q^(2*k+1)=1 ∧ q≠1 ∧
      ∀i,i≤2*k+1 → p (wrap _ (by omega) i)=C+W*q^i := by
  let N:=2*k+1
  have pn : 0<N := by dsimp [N];omega
  let P:=fun i : Nat => p (wrap N pn i)
  have full (x y : Nat) (yform : y=x+k ∨ y=x+k+1) : chordNormSq (P x-P y)=D :=
    (odd_cycle_from_half p inj D bound orient half (show x<y by rcases yform with h|h <;> omega)
      (show y<x+(2*k+1) by rcases yform with h|h <;> omega)).mpr yform
  have allEndpoints (x : Nat) : Endpoint p D (wrap N pn x) :=
    ⟨wrap N pn (x+k),full x (x+k) (Or.inl rfl)⟩
  have triangle (x y z : Nat) (xy : x<y) (yz : y<z) (width : z<x+N) :
      0<det (P y-P x) (P z-P x) :=
    orient _ _ _ (consecutive_cyclic pn xy yz width) (allEndpoints x) (allEndpoints y) (allEndpoints z)
  have period (x : Nat) : P (x+N)=P x := congrArg p (wrap_add_turn N pn x)
  have chain (i s : Nat) (pos : 0<s) (small : s<k) :
      chordNormSq (P (i+s)-P i)<chordNormSq (P (i+(s+1))-P i) := by
    let a:=i+s
    let b:=i+(s+1)
    let o:=i+s+k+1
    have ao : chordNormSq (P a-P o)=D := full a o (Or.inr rfl)
    have bo : chordNormSq (P b-P o)=D := full b o (Or.inl (by dsimp [b,o];omega))
    have ab := triangle o (a+N) (b+N) (by dsimp [a,o,N];omega)
      (by dsimp [a,b];omega) (by dsimp [b,o];omega)
    have ia := triangle o (i+N) (a+N) (by dsimp [o,N];omega)
      (by dsimp [a];omega) (by dsimp [a,o];omega)
    have ib := triangle o (i+N) (b+N) (by dsimp [o,N];omega)
      (by dsimp [b];omega) (by dsimp [b,o];omega)
    rw [period,period] at ab ia ib
    have h:=Erdos132.DiameterCycleOrbit.closer (ao.trans bo.symm) ab ia ib
    have left : (P a-P o)-(P i-P o)=P a-P i := by ring
    have right : (P b-P o)-(P i-P o)=P b-P i := by ring
    rw [left,right] at h
    exact h
  have uniform (i : Nat) (t : Fin k) : chordNormSq (P (i+(t.val+1))-P i)=v t := by
    have chosen (j : Fin k) : ∃r,chordNormSq (P (i+(j.val+1))-P i)=v r := by
      apply palette
      exact (consecutive_different pn (show i<i+(j.val+1) by omega) (by dsimp [N];omega)).symm
    choose f eq using chosen
    have inc (a b : Fin k) (h : a.val+1=b.val) : f a<f b := by
      apply sorted.lt_iff_lt.mp
      rw [←eq a,←eq b]
      simpa only [h] using chain i (a.val+1) (by omega) (by omega)
    have all:=exhaust f inc
    simpa only [all,id_eq] using eq t
  let h0 : Fin k := ⟨0,by omega⟩
  let h1 : Fin k := ⟨1,by omega⟩
  let h2 : Fin k := ⟨2,by omega⟩
  have different : P 1≠P 0 :=
    inj.ne (consecutive_different pn (show (0:Nat)<1 by decide) (by dsimp [N];omega)).symm
  have closed : P (2*k+1)=P 0 := by simpa only [Nat.zero_add] using period 0
  apply Erdos132.OddClosedWalk.from_positions P (t:=k) (by omega) (L:=v h0) (H:=v h1) (J:=v h2) different closed
  · intro i _
    exact uniform i h0
  · intro i _
    exact uniform i h1
  · intro i _
    exact uniform i h2

end Erdos132.DiameterFrame
#print axioms Erdos132.DiameterFrame.odd_regular_from_half
