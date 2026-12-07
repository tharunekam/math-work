prelude
import RamseyTensorSums
import Init.Data.AC

namespace Erdos77WitnessProduct

open Erdos77PaleyTensor

def contract (F : Nat → List Nat) (i : Nat) (f : List Nat → Nat) (t : List Nat) :=
  total (F i) (fun x => f (x::t))

def Capped (T : List Nat) (F : Nat → List Nat) : Nat → Nat → (List Nat → Nat) → Prop
  | 0, K, f => f [] ≤ K
  | s+1, K, f => ∀ i, i ∈ T → Capped T F s K (contract F i f)

theorem capped_mono {T F s K J f} (h : Capped T F s K f) (le : K≤J) :
    Capped T F s J f := by
  induction s generalizing f with
  | zero => exact Nat.le_trans h le
  | succ s ih => exact fun i hi => ih (h i hi)

theorem cover_upper (O E T : List Nat) (F : Nat → List Nat)
    (valid : ∀ i, i ∈ E → i ∈ T)
    (cover : ∀ p : Nat → Nat, total O p ≤ total E (fun i => total (F i) p))
    (s K : Nat) (f : List Nat → Nat) (cap : Capped T F s K f) :
    wordSum O s f ≤ E.length^s*K := by
  induction s generalizing f with
  | zero => simpa [Capped,wordSum] using cap
  | succ s ih =>
    calc
      _ ≤ wordSum O s (fun t => total E (fun i => contract F i f t)) :=
        word_mono O s _ _ (fun t => cover (fun x => f (x::t)))
      _ = _ := word_comm O E s (fun i => contract F i f)
      _ ≤ total E (fun _ => E.length^s*K) :=
        total_mono E _ _ (fun i hi => ih _ (cap i (valid i hi)))
      _ = _ := by rw [total_const,Nat.pow_succ]; ac_rfl

def weight (p : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x::xs => p x*weight p xs

private theorem scale_right (A : List Nat) (p : Nat → Nat) (q : Nat) :
    total A (fun x => p x*q) = total A p*q := by
  rw [show (fun x => p x*q) = (fun x => q*p x) from funext (fun x => Nat.mul_comm _ _),
    total_scale, Nat.mul_comm]

theorem product_mass (O : List Nat) (p : Nat → Nat) (s : Nat) :
    wordSum O s (weight p) = (total O p)^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    calc
      _ = wordSum O s (fun t => total O p*weight p t) :=
        congrArg (wordSum O s) (funext (fun t => scale_right O p (weight p t)))
      _ = total O p * wordSum O s (weight p) := word_scale O s _ _
      _ = _ := by rw [ih,Nat.pow_succ,Nat.mul_comm]

theorem cap_scaled_product (T : List Nat) (F : Nat → List Nat) (p : Nat → Nat)
    (small : ∀ i, i∈T → total (F i) p≤1) (s K : Nat) :
    Capped T F s K (fun t => K*weight p t) := by
  induction s generalizing K with
  | zero => simp [Capped,weight]
  | succ s ih =>
    intro i hi
    have budget : K*total (F i) p ≤ K := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (small i hi)
    have eq : contract F i (fun t => K*weight p t) =
        (fun t => (K*total (F i) p)*weight p t) := by
      funext t
      change total (F i) (fun x => K*(p x*weight p t)) = _
      rw [total_scale,scale_right,Nat.mul_assoc]
    rw [eq]
    exact capped_mono (ih _) budget

theorem weight_indicator (p : Nat → Nat) (h : ∀ x, p x=0 ∨ p x=1) (t : List Nat) :
    weight p t=0 ∨ weight p t=1 := by
  induction t with
  | nil => exact Or.inr rfl
  | cons x t ih =>
    rcases h x with hx|hx
    · exact Or.inl (by simp [weight,hx])
    · simpa [weight,hx] using ih

end Erdos77WitnessProduct
#print axioms Erdos77WitnessProduct.cover_upper
#print axioms Erdos77WitnessProduct.product_mass
#print axioms Erdos77WitnessProduct.cap_scaled_product
#print axioms Erdos77WitnessProduct.weight_indicator
