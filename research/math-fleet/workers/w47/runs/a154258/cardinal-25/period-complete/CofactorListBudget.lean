module

prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.List.Lemmas
import Init.RCases

public section

namespace A154258.CofactorLists

/-- A new factor coprime to every member is coprime to their product. -/
theorem coprime_product (p : Nat) (P : List Nat) :
    (∀ q ∈ P, p.Coprime q) → p.Coprime P.prod := by
  induction P with
  | nil => intro _; simp [Nat.Coprime]
  | cons q qs ih =>
    intro hall
    exact (hall q (by simp)).mul_right (ih fun a ha => hall a (List.mem_cons_of_mem q ha))

/-- Distinct primes meet the pairwise-coprimality hypothesis, but the claim
also works for pairwise-coprime composite factors. -/
theorem product_dvd (P : List Nat) (R : Nat) :
    P.Pairwise Nat.Coprime → (∀ p ∈ P, p ∣ R) → P.prod ∣ R := by
  induction P with
  | nil => intro _ _; simp
  | cons p qs ih =>
    intro hpair hall
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hpair
    obtain ⟨m,hm⟩ := ih tail (fun q hq => hall q (List.mem_cons_of_mem p hq))
    have hp := hall p (by simp)
    rw [hm] at hp
    obtain ⟨u,hu⟩ := (coprime_product p qs head).dvd_of_dvd_mul_left hp
    exact ⟨u,by simp [hm,hu,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]⟩

theorem power_le_product (P : List Nat) (B : Nat) :
    (∀ p ∈ P, B ≤ p) → B^P.length ≤ P.prod := by
  induction P with
  | nil => intro _; simp
  | cons p qs ih =>
    intro hall
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih fun q hq => hall q (List.mem_cons_of_mem p hq)) (hall p (by simp))

/-- A strict integer power bound limits the number of large cofactor divisors. -/
theorem component_budget (P : List Nat) {R B h : Nat} (hR : 0 < R) (hB : 0 < B)
    (hpair : P.Pairwise Nat.Coprime) (hdiv : ∀ p ∈ P, p ∣ R)
    (hmin : ∀ p ∈ P, B ≤ p) (hmax : R < B^(h+1)) : P.length ≤ h := by
  have hbound : B^P.length ≤ R := Nat.le_trans (power_le_product P B hmin)
    (Nat.le_of_dvd hR (product_dvd P R hpair hdiv))
  exact Nat.le_of_not_gt fun hm =>
    Nat.not_le_of_gt hmax (Nat.le_trans (Nat.pow_le_pow_right hB hm) hbound)

/-- Component budgets can be added, including when their divisor lists overlap. -/
theorem grouped_budget (groups : List (List Nat × Nat)) :
    (∀ g ∈ groups, g.1.length ≤ g.2) →
    (groups.map Prod.fst).flatten.length ≤ (groups.map Prod.snd).sum := by
  induction groups with
  | nil => simp
  | cons g gs ih =>
    intro hall
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    exact Nat.add_le_add (hall g (by simp)) (ih fun x hx => hall x (List.mem_cons_of_mem g hx))

end A154258.CofactorLists

#print axioms A154258.CofactorLists.coprime_product
#print axioms A154258.CofactorLists.product_dvd
#print axioms A154258.CofactorLists.power_le_product
#print axioms A154258.CofactorLists.component_budget
#print axioms A154258.CofactorLists.grouped_budget
