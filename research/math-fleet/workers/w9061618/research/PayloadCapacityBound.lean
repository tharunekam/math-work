import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! A finite lower bound for any scalar encoding which distinguishes every
coordinatewise pair sum. The hypothesis ranges over the entire digit box. -/

namespace DenseSidon.MixedRadix.PayloadBound

open Finset

theorem range_cost {k C : ℕ} (q : Fin k → ℕ) (hq : ∀ i, 0<q i)
    (f : ((i : Fin k) → Fin (q i)) → ℕ) (size : ∀ a, f a<C)
    (reflects : ∀ a b c d, f a+f b=f c+f d →
      ∀ i, (a i:ℕ)+(b i:ℕ)=(c i:ℕ)+(d i:ℕ)) :
    (∏ i, (2*q i-1)) ≤ 2*C-1 := by
  let A := (i : Fin k) → Fin (2*q i-1)
  let left (v : A) (i : Fin k) : Fin (q i) :=
    ⟨min (v i).val (q i-1),by have h:=hq i; have l:=Nat.min_le_right (v i).val (q i-1); omega⟩
  let right (v : A) (i : Fin k) : Fin (q i) :=
    ⟨(v i).val-(left v i).val,by
      change (v i).val-min (v i).val (q i-1)<q i
      have z:=(v i).isLt
      have p:=hq i
      by_cases c : (v i).val≤q i-1
      · rw [Nat.min_eq_left c]; omega
      · rw [Nat.min_eq_right (by omega)]; omega⟩
  have restores (v : A) (i : Fin k) : (left v i).val+(right v i).val=(v i).val := by
    change min (v i).val (q i-1)+((v i).val-min (v i).val (q i-1))=(v i).val
    have t:=Nat.min_le_left (v i).val (q i-1); omega
  let encode (v : A) : Fin (2*C-1) := ⟨f (left v)+f (right v),by
    have a:=size (left v); have b:=size (right v); omega⟩
  have inj : Function.Injective encode := by
    intro v w h
    have e : f (left v)+f (right v)=f (left w)+f (right w) := congrArg Fin.val h
    funext i
    apply Fin.ext
    have hcol:=reflects _ _ _ _ e i
    simpa only [restores] using hcol
  simpa only [A,Fintype.card_pi,Fintype.card_fin] using Fintype.card_le_of_injective encode inj

def product (f : ℕ → ℕ) (k : ℕ) : ℕ := ∏ j ∈ range k, f j

/-- The loss from replacing each 2q by 2q−1 is uniformly bounded for the
prime sizes used in the Sidon construction. All inequalities are integral. -/
theorem product_retention (q : ℕ → ℕ) (grow : ∀ j, 2*4^j≤q j) (k : ℕ) :
    (2*4^k+1)*product (fun j => 2*q j) k ≤
      3*4^k*product (fun j => 2*q j-1) k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have g := grow k
    have pp : 0<(4:ℕ)^k := by positivity
    have diff : 2*q k-1+1=2*q k := by omega
    have step : (8*4^k+1)*(2*q k) ≤ 4*(2*4^k+1)*(2*q k-1) := by
      nlinarith only [g,pp,congrArg (fun t : ℕ => (4^k)*t) diff,diff]
    have lhs := Nat.mul_le_mul_right (product (fun j => 2*q j) k) step
    have rhs := Nat.mul_le_mul_right (4*(2*q k-1)) ih
    simp only [product,prod_range_succ,Nat.pow_succ] at *
    nlinarith only [lhs,rhs]

theorem total_cost (q : ℕ → ℕ) (grow : ∀ j, 2*4^j≤q j) {k C : ℕ}
    (bound : product (fun j => 2*q j-1) k ≤ 2*C-1) :
    product (fun j => 2*q j) k≤3*C := by
  have ret:=product_retention q grow k
  have pos : 0<(4:ℕ)^k := by positivity
  have right := Nat.mul_le_mul_left (3*4^k) (bound.trans (Nat.sub_le _ _))
  let v:=product (fun j => 2*q j) k
  by_contra! bad
  have contra := Nat.mul_le_mul_left (2*4^k) (show 3*C+1 ≤ v by dsimp [v]; omega)
  dsimp [v] at contra
  nlinarith only [ret,right,contra,pos,Nat.zero_le (product (fun j => 2*q j) k)]

end DenseSidon.MixedRadix.PayloadBound

#print axioms DenseSidon.MixedRadix.PayloadBound.range_cost
#print axioms DenseSidon.MixedRadix.PayloadBound.total_cost
