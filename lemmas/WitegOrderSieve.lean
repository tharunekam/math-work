module
public import WitegOneShot
@[expose] public section
namespace WitegOrderSieve
open WitegDonorFilter
structure Rule where
  q : Nat
  base : Nat
  period : Nat

def valid (r : Rule) :=
  decide (r.base ∈ [2,3,5,7,11] ∧ 1 < r.q ∧ 0 < r.period) &&
  (powMod r.base r.period r.q == 1) &&
  (List.range r.period).all fun j => j==0 || powMod r.base j r.q != 1

def test (r : Rule) (p : Nat) := !(p%r.q == 0) || (p-1)%r.period == 0

theorem reduce_period {a q d : Nat} (hq : 1 < q) (loop : a^d % q = 1) (n : Nat) :
    a^n % q = a^(n%d) % q := by
  have k := Nat.mod_add_div n d
  calc
    a^n % q = a^(n%d + d*(n/d)) % q := by rw [k]
    _ = (a^(n%d) * (a^d)^(n/d)) % q := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (a^d) (n/d) q,loop,Nat.one_pow,Nat.mod_eq_of_lt hq,Nat.mul_one,Nat.mod_mod]

theorem necessary {r : Rule} (hr : valid r = true) {w p : Nat} (hp : permitted w p = true) :
    test r p = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hr
  obtain ⟨⟨⟨hb,hq,hd⟩,period⟩,orders⟩ := hr
  simp only [permitted,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hp
  have exp := hp.2 r.base hb
  rw [WitegSmallSieve.powMod_spec] at period exp
  unfold test
  by_cases h : p%r.q = 0
  · have divs : r.q ∣ p := Nat.dvd_of_mod_eq_zero h
    have one : r.base^(p-1)%r.q = 1 := by
      rw [← Nat.mod_mod_of_dvd _ divs,exp,Nat.mod_eq_of_lt hq]
    rw [reduce_period hq period] at one
    have small := orders ((p-1)%r.period) (List.mem_range.mpr (Nat.mod_lt _ hd))
    rw [WitegSmallSieve.powMod_spec,one] at small
    simpa [h] using small
  · simp [h]

def permitted (rules : List Rule) (w p : Nat) :=
  if rules.all (fun r => test r p) then WitegPrimitive.permit w p else false

theorem permitted_eq (rules : List Rule) (correct : rules.all valid = true) (w : Nat) :
    permitted rules w = WitegDonorFilter.permitted w := by
  funext p
  unfold permitted
  rw [WitegPrimitive.permit_eq]
  split
  · rfl
  · rename_i fails
    cases h : WitegDonorFilter.permitted w p with
    | false => rfl
    | true =>
      exact False.elim (fails (List.all_eq_true.mpr (fun r hr =>
        necessary (List.all_eq_true.mp correct r hr) h)))

#print axioms permitted_eq
end WitegOrderSieve
