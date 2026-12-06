module

prelude
public import CoreResidueCover
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Nat.Range
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open Nat A154258.ResidueCertificate

/-- An executable finite characterization of prime moduli without an external primality algorithm. -/
abbrev UnitMod (q : Nat) :=
  1 < q ∧ (List.range q).all (fun i => decide (i = 0 ∨ Coprime i q)) = true

def selectedProduct (h : Nat) : List Condition → Nat
  | [] => 2
  | x :: rest => if h % x.modulus = x.residue then x.modulus * selectedProduct h rest
    else selectedProduct h rest

private theorem coprime_modulus {x q : Nat} (unit : UnitMod q) (nonzero : x % q ≠ 0) :
    Coprime x q := by
  have inside : x % q ∈ List.range q := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have choice := of_decide_eq_true (List.all_eq_true.mp unit.2 _ inside)
  have h := choice.resolve_left nonzero
  exact (Nat.gcd_comm x q).trans ((Nat.gcd_rec q x).trans h.gcd_eq_one)

private theorem coprime_product {n h : Nat} (small : h ≤ n) (odd : (n-h)%2 = 1)
    (conditions : List Condition) (units : ∀ c ∈ conditions, UnitMod c.modulus)
    (clear : ∀ c ∈ conditions, ¬holds n c) : Coprime (n-h) (selectedProduct h conditions) := by
  induction conditions with
  | nil =>
    change Coprime (n-h) 2
    apply coprime_modulus (by decide : UnitMod 2)
    rw [odd]
    decide
  | cons c tail ih =>
    have remaining := ih (fun x mem => units x (List.mem_cons_of_mem _ mem))
      (fun x mem => clear x (List.mem_cons_of_mem _ mem))
    rcases Classical.em (h % c.modulus = c.residue) with eq | ne
    · rw [selectedProduct, if_pos eq]
      apply Nat.Coprime.mul_right _ remaining
      apply coprime_modulus (units c List.mem_cons_self)
      intro zero
      apply clear c List.mem_cons_self
      change n % c.modulus = c.residue
      calc
        n % c.modulus = (h + (n-h)) % c.modulus := congrArg (fun a => a % c.modulus) (by omega)
        _ = c.residue := by rw [Nat.add_mod,zero,Nat.add_zero,Nat.mod_mod,eq]
    · simpa only [selectedProduct, if_neg ne] using remaining

theorem coprime_translated {n h k exponent : Nat} (order : h ≤ k) (small : k ≤ n)
    (odd : (n-h)%2=1) (bad : List Condition) (units : ∀ c∈bad, UnitMod c.modulus)
    (bound : k-h ∣ (selectedProduct h bad)^exponent) (clear : ∀ c∈bad, ¬holds n c) :
    Coprime (n-h) (n-k) := by
  have product := coprime_product (Nat.le_trans order small) odd bad units clear
  have gap := Nat.Coprime.coprime_dvd_right bound (product.pow_right exponent)
  let g := Nat.gcd (n-h) (n-k)
  have a : g ∣ n-h := Nat.gcd_dvd_left _ _
  have b : g ∣ n-k := Nat.gcd_dvd_right _ _
  have sub := Nat.dvd_sub a b
  rw [show n-h-(n-k)=k-h by omega] at sub
  have divisor := Nat.dvd_gcd a sub
  rw [gap.gcd_eq_one] at divisor
  exact Nat.eq_one_of_dvd_one divisor

#print axioms coprime_translated
end A154258.ResidueCertificate.Core
