prelude
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Init.Data.List.Pairwise

namespace A154258.CofactorResidues

/-- A unit difference modulo the cofactor separates residues at every
nontrivial divisor of that cofactor, prime or composite. -/
theorem separated {p X a b : Nat} (hp : 1 < p) (hd : p ∣ X)
    (hu : Nat.gcd X (b-a) = 1) : a%p ≠ b%p := by
  intro same
  have hsub : p ∣ b-a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm)
  have hon := Nat.dvd_gcd hd hsub
  rw [hu] at hon
  exact (Nat.ne_of_gt hp) (Nat.eq_one_of_dvd_one hon)

private theorem uniform_length (p r : Nat) :
    ∀ xs : List Nat, xs.Pairwise (fun a b => a%p ≠ b%p) →
      (∀ x ∈ xs, x%p=r) → xs.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | x::y::ys, pair, inClass => by
      have different : x%p ≠ y%p := (List.pairwise_cons.mp pair).1 y List.mem_cons_self
      exact False.elim (different ((inClass x List.mem_cons_self).trans
        (inClass y (List.mem_cons_of_mem _ List.mem_cons_self)).symm))

theorem class_size {p X r : Nat} (hp : 1 < p) (hd : p ∣ X)
    (values : List Nat) (h : values.Pairwise (fun a b => Nat.gcd X (b-a) = 1)) :
    (values.filter (fun v => v%p == r)).length ≤ 1 := by
  let filtered := values.filter (fun v => v%p == r)
  have pair : filtered.Pairwise (fun a b => a%p ≠ b%p) :=
    (h.imp (fun hu => separated hp hd hu)).filter _
  have inClass : ∀ x ∈ filtered, x%p=r := by
    intro x hx
    exact beq_iff_eq.mp (List.mem_filter.mp hx).2
  exact uniform_length p r filtered pair inClass

#print axioms separated
#print axioms class_size

end A154258.CofactorResidues
