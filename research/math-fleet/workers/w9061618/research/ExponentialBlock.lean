import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Affine images of exponential CRT labels have unique unordered pair sums.
The final specialization certifies the upper template in the six-checkpoint witness.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace DenseSidon.ExponentialBlock

/-- The sum and product of two field elements determine their unordered pair. -/
theorem unordered_of_sum_product {F : Type*} [Field F] {a b c d : F}
    (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have zero : (a - c) * (a - d) = 0 := calc
    _ = a * (a + b) - a * (c + d) - a*b + c*d := by ring
    _ = 0 := by rw [hs, hp]; ring
  rcases mul_eq_zero.mp zero with left | right
  · have e := sub_eq_zero.mp left
    exact Or.inl ⟨e, add_left_cancel (by simpa only [e] using hs : c + b = c + d)⟩
  · have e := sub_eq_zero.mp right
    have h : a + b = d + c := hs.trans (add_comm c d)
    exact Or.inr ⟨e, add_left_cancel (by simpa only [e] using h : d + b = d + c)⟩

/-- Affine relabelling by a unit modulo L preserves the modular sum information
even after taking least representatives and translating the whole interval. -/
theorem recover_modular_sum {L f t B a b c d : ℕ} (unit : Nat.gcd L f = 1)
    (eq : (B + (f*a+t)%L) + (B + (f*b+t)%L) =
          (B + (f*c+t)%L) + (B + (f*d+t)%L)) :
    Nat.ModEq L (a+b) (c+d) := by
  have cut : (f*a+t)%L + (f*b+t)%L = (f*c+t)%L + (f*d+t)%L := by omega
  have left := (Nat.mod_modEq (f*a+t) L).add (Nat.mod_modEq (f*b+t) L)
  have right := (Nat.mod_modEq (f*c+t) L).add (Nat.mod_modEq (f*d+t) L)
  rw [cut] at left
  have whole : Nat.ModEq L (f*(a+b)+(t+t)) (f*(c+d)+(t+t)) := by
    simpa only [Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using left.symm.trans right
  exact Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_right_cancel' (t+t) whole)

/-- CRT exponential labels for any field element of order q. Their affine
images are Sidon, and the same theorem covers an arbitrary mask of indices. -/
theorem affine_crt_sidon {p q f t B : ℕ} [Fact p.Prime] (g : ZMod p)
    (order : orderOf g = q) (coprime : q.Coprime p) (unit : Nat.gcd (p*q) f = 1)
    (keep : ℕ → Prop) :
    let raw := fun i : ℕ => (Nat.chineseRemainder coprime i (g^i).val).val
    let out := fun i : ℕ => B + (f*raw i+t)%(p*q)
    IsSidon {x : ℕ | ∃ i < q, keep i ∧ x = out i} := by
  let raw := fun i : ℕ => (Nat.chineseRemainder coprime i (g^i).val).val
  let out := fun i : ℕ => B + (f*raw i+t)%(p*q)
  change IsSidon {x : ℕ | ∃ i < q, keep i ∧ x = out i}
  have idx (i : ℕ) : Nat.ModEq q (raw i) i :=
    (Nat.chineseRemainder coprime i (g^i).val).property.1
  have fld (i : ℕ) : (raw i : ZMod p) = g^i := by
    have h := (Nat.chineseRemainder coprime i (g^i).val).property.2
    exact ((ZMod.natCast_eq_natCast_iff (raw i) (g^i).val p).2 h).trans (ZMod.natCast_zmod_val _)
  have inj {i j : ℕ} (hi : i<q) (hj : j<q) (e : g^i=g^j) : i=j :=
    pow_injOn_Iio_orderOf (show i < orderOf g by simpa only [order] using hi)
      (show j < orderOf g by simpa only [order] using hj) e
  rintro _ ⟨a,ha,_,rfl⟩ _ ⟨c,hc,_,rfl⟩ _ ⟨b,hb,_,rfl⟩ _ ⟨d,hd,_,rfl⟩ eq
  have modsum : Nat.ModEq (p*q) (raw a+raw b) (raw c+raw d) :=
    recover_modular_sum unit eq
  have em : Nat.ModEq q (a+b) (c+d) := ((idx a).add (idx b)).symm.trans
    ((modsum.of_dvd (show q ∣ p*q from ⟨p,Nat.mul_comm _ _⟩)).trans ((idx c).add (idx d)))
  have cm := modsum.of_dvd (show p ∣ p*q from ⟨q,rfl⟩)
  have hs : g^a+g^b = g^c+g^d := by
    simpa only [Nat.cast_add,fld] using (ZMod.natCast_eq_natCast_iff _ _ p).2 cm
  have hp : g^a*g^b = g^c*g^d := by
    rw [← pow_add, ← pow_add]
    calc
      g^(a+b) = g^((a+b)%q) := by rw [← order]; exact (pow_mod_orderOf g _).symm
      _ = g^((c+d)%q) := congrArg (fun n : ℕ => g^n) em
      _ = g^(c+d) := by rw [← order]; exact pow_mod_orderOf g _
  rcases unordered_of_sum_product hs hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨congrArg out (inj ha hc h1),congrArg out (inj hb hd h2)⟩
  · exact Or.inr ⟨congrArg out (inj ha hd h1),congrArg out (inj hb hc h2)⟩

private instance : Fact (Nat.Prime 185309) := ⟨by decide⟩

/-- The primitive root for the six-horizon data, certified by the two prime
divisors of 185308 = 2² · 46327. -/
theorem order_two_185309 : orderOf (2 : ZMod 185309) = 185308 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide
  intro l hl divides
  have factor : l ∣ 2 * (2 * 46327) := divides
  rcases hl.dvd_mul.mp factor with two | rest
  · have eq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp two
    subst l
    decide
  · rcases hl.dvd_mul.mp rest with two | large
    · have eq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp two
      subst l
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 46327)).mp large
      subst l
      decide

def upperPoint (i : ℕ) : ℕ :=
  let g : ZMod 185309 := 2
  let raw := (Nat.chineseRemainder (by decide : Nat.Coprime 185308 185309) i (g^i).val).val
  34380236565 + (3*raw+7919)%(185309*185308)

/-- Every subset of the 185,308 candidate upper points is Sidon. -/
theorem six_upper_sidon (keep : ℕ → Prop) :
    IsSidon {x : ℕ | ∃ i < 185308, keep i ∧ x = upperPoint i} :=
  affine_crt_sidon (p:=185309) (q:=185308) (f:=3) (t:=7919) (B:=34380236565) 2
    order_two_185309 (by decide) (by decide) keep

end DenseSidon.ExponentialBlock
#print axioms DenseSidon.ExponentialBlock.unordered_of_sum_product
#print axioms DenseSidon.ExponentialBlock.recover_modular_sum
#print axioms DenseSidon.ExponentialBlock.affine_crt_sidon
#print axioms DenseSidon.ExponentialBlock.order_two_185309
#print axioms DenseSidon.ExponentialBlock.six_upper_sidon
