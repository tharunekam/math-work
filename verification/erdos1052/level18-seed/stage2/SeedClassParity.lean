import SeedChildResidues

namespace SeedClassParity

def count52 : List Nat → Nat
  | [] => 0
  | q :: xs => if q%53=52 then count52 xs+1 else count52 xs

private def weight (q : Nat) := if q%53=52 then 26 else if q%53=50 then 27 else 0

private theorem weights (xs : List Nat) : (xs.map weight).sum =
    26*count52 xs + 27*SeedChildResidues.count50 xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons, weight, count52, SeedChildResidues.count50]
    by_cases a : q%53=52 <;> by_cases b : q%53=50 <;> simp [a,b,ih] <;> omega

private theorem weighted_product (xs : List Nat)
    (classes : ∀ q ∈ xs, q%53=1 ∨ q%53=52 ∨ q%53=50) :
    xs.prod%53 = 3^(xs.map weight).sum%53 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have tail := ih (fun x hx => classes x (List.mem_cons_of_mem _ hx))
    have hd : q%53=3^weight q%53 := by
      rcases classes q (List.mem_cons_self ..) with a | a | a <;>
        simp only [weight] <;> rw [a] <;> decide +kernel
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Nat.pow_add]
    rw [Nat.mul_mod q, Nat.mul_mod (3^weight q), ← tail, ← hd]

private theorem period (k : Nat) : 3^k%53 = 3^(k%52)%53 := by
  calc
    3^k%53 = 3^(k%52+52*(k/52))%53 :=
      congrArg (fun n : Nat => 3^n%53) (Nat.mod_add_div k 52).symm
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3^52),
        (show (3:Nat)^52%53=1 by decide +kernel), Nat.one_pow]
      simp

private theorem exponent_table : ∀ n : Fin 52, 3^n.val%53=27 → n.val=3 := by decide +kernel
private theorem invert : ∀ u : Fin 2, ∀ h : Fin 52,
    (26*u.val+27*h.val)%52=3 → h.val=if u.val=0 then 29 else 3 := by decide +kernel

/-- When each seed is 1, -1 or -3, the parity of the number in class -1
decides both possible residues of the number in class -3 modulo 52. -/
theorem parity {xs : List Nat} {m : Nat} (positive : 0<m)
    (factorization : 53^m+1=2*xs.prod)
    (classes : ∀ q ∈ xs, q%53=1 ∨ q%53=52 ∨ q%53=50) :
    SeedChildResidues.count50 xs%52 = if count52 xs%2=0 then 29 else 3 := by
  have prod := weighted_product xs classes
  rw [SeedProductResidue.residue positive factorization, period, weights] at prod
  let u := count52 xs
  let h := SeedChildResidues.count50 xs
  have a := exponent_table ⟨(26*u+27*h)%52, Nat.mod_lt _ (by decide)⟩ prod.symm
  change (26*u+27*h)%52=3 at a
  have b : (26*(u%2)+27*(h%52))%52=3 := by omega
  exact invert ⟨u%2,Nat.mod_lt _ (by decide)⟩ ⟨h%52,Nat.mod_lt _ (by decide)⟩ b

/-- With only sign-class children, fewer than 29 class -3 rows force exactly
three such rows and an odd number of seeds in the donor class -1. -/
theorem few_rows {rows : List (Nat × Nat)} {m : Nat} (positive : 0 < m)
    (factorization : 53^m+1=2*(rows.map Prod.fst).prod)
    (children : Nat × Nat → List Nat)
    (form : ∀ v ∈ rows, v.1+1=2*(children v).prod*53^v.2)
    (signs : ∀ v ∈ rows, ∀ r ∈ children v, r%53=1 ∨ r%53=52)
    (few : SeedChildResidues.count50 (rows.map Prod.fst)<29) :
    SeedChildResidues.count50 (rows.map Prod.fst)=3 ∧ count52 (rows.map Prod.fst)%2=1 := by
  have h := parity positive factorization (by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact SeedChildResidues.seed_class (form v hv) (signs v hv))
  split at h <;> omega

end SeedClassParity
