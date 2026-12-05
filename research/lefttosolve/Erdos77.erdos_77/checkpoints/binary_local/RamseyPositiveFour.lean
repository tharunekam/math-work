prelude
import RamseyOneSidedBound
import RamseyWelchFour

namespace Erdos77OneSided

open Erdos77Welch (dot four)
open Erdos77TripleEnergy (total total_congr)

private theorem left_cancels {n : Nat} (a : Nat → Nat → Int) (u v w : Nat)
    (sg : ∀x, x<n → a u x=1 ∨ a u x= -1) : four n a u v u w=dot n (a v) (a w) := by
  apply total_congr; intro x hx
  rcases sg x hx with h|h
  · simp [h]
  · simp [h,Int.neg_mul_neg]

private theorem right_cancels {n : Nat} (a : Nat → Nat → Int) (u v w : Nat)
    (sg : ∀x, x<n → a v x=1 ∨ a v x= -1) : four n a u v w v=dot n (a u) (a w) := by
  apply total_congr; intro x hx
  rcases sg x hx with h|h
  · simp [h]
  · simp [h,Int.neg_mul_neg]

/-- Pairing every row in a block of size s with every row of a disjoint block
of size s forces a positive correlation of four actually different rows. -/
theorem positive_four {s n : Nat} (hs : 0<s) (a : Nat → Nat → Int) (C D : Int)
    (d0 : 0≤D) (sep : D+D≤C)
    (sg : ∀i, i<2*s → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (pair : ∀i, i<2*s → ∀j, j<2*s → i≠j → dot n (a i) (a j)≤D)
    (gap : (s*s:Nat)*poly C D (n:Int)+(s*s:Nat)*((s*s:Nat)*(D*C*C))<
      (C+C-D)*((n:Int)*((s*s:Nat)*(s*s:Nat)))) :
    ∃u, u<s ∧ ∃v, v<s ∧ ∃w, w<s ∧ ∃z, z<s ∧ u≠w ∧ v≠z ∧ D<four n a u (s+v) w (s+z) := by
  let p (e : Nat) := e/s
  let q (e : Nat) := e%s
  let b (e x : Nat) := a (p e) x*a (s+q e) x
  have hp (e : Nat) (he : e<s*s) : p e<s := (Nat.div_lt_iff_lt_mul hs).2 he
  have hq (e : Nat) : q e<s := Nat.mod_lt _ hs
  have sb (e : Nat) (he : e<s*s) (x : Nat) (hx : x<n) : b e x=1 ∨ b e x= -1 := by
    have g:=hp e he
    have f:=hq e
    rcases sg (p e) (by omega) x hx with h|h <;>
      rcases sg (s+q e) (by omega) x hx with t|t <;> unfold b <;> rw [h,t] <;> decide
  have inj (e f : Nat) (pu : p e=p f) (qu : q e=q f) : e=f := by
    have he : s*p e+q e=e := Nat.div_add_mod e s
    have hf : s*p f+q f=f := Nat.div_add_mod f s
    rw [pu,qu] at he
    omega
  obtain ⟨e,he,f,hf,ne,big⟩:=positive_correlation (m:=s*s) (n:=n) b C D d0 sep sb gap
  change D<four n a (p e) (s+q e) (p f) (s+q f) at big
  have e1:=hp e he
  have f1:=hp f hf
  have e2:=hq e
  have f2:=hq f
  have pp : p e≠p f := by
    intro h
    have qq : s+q e≠s+q f := by intro t; exact ne (inj e f h (by omega))
    rw [←h,left_cancels a (p e) (s+q e) (s+q f) (sg _ (by omega))] at big
    have cap:=pair (s+q e) (by omega) (s+q f) (by omega) qq
    omega
  have qq : q e≠q f := by
    intro h
    rw [←h,right_cancels a (p e) (s+q e) (p f) (sg _ (by omega))] at big
    have cap:=pair (p e) (by omega) (p f) (by omega) pp
    omega
  exact ⟨p e,e1,q e,e2,p f,f1,q f,f2,pp,qq,big⟩

end Erdos77OneSided

#print axioms Erdos77OneSided.positive_four
