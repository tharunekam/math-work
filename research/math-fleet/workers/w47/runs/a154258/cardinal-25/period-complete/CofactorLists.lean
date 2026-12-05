module

prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Dvd
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Omega
import Init.RCases

public section

namespace A154258.CofactorLists

theorem divides_difference {p x y : Nat} (h : x % p = y % p) : p ∣ y-x := by
  have hx := Nat.mod_add_div x p
  have hy := Nat.mod_add_div y p
  rw [show y-x = p*(y/p)-p*(x/p) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-- The residue map is injective on a list whose distinct differences are
coprime to a cofactor. The divisor can be any integer larger than one. -/
theorem isolated {X : List Nat} {R p x y : Nat}
    (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → R.gcd (b-a) = 1)
    (hp : 1 < p) (hd : p ∣ R) (hx : x ∈ X) (hy : y ∈ X)
    (h : x % p = y % p) : x = y := by
  have strict : ∀ a ∈ X, ∀ b ∈ X, a < b → a%p = b%p → False := by
    intro a ha b hb hab he
    have d := Nat.dvd_gcd hd (divides_difference he)
    rw [hgap a ha b hb hab] at d
    exact Nat.not_le_of_gt hp (Nat.le_of_dvd (by decide) d)
  exact if hxy : x < y then False.elim (strict x hx y hy hxy h)
    else if hyx : y < x then False.elim (strict y hy x hx hyx h.symm)
    else by omega

/-- A prime assignment covering distinct shifts with isolated divisors must
use at least as many available divisors as there are shifts. -/
theorem list_cover_bound (X P : List Nat) (R : Nat) (r hit : Nat → Nat)
    (hX : X.Nodup) (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → R.gcd (b-a) = 1)
    (hP : ∀ p ∈ P, 1 < p ∧ p ∣ R)
    (hhit : ∀ x ∈ X, hit x ∈ P ∧ x % hit x = r (hit x)) :
    X.length ≤ P.length := by
  have inj : ∀ x ∈ X, ∀ y ∈ X, hit x = hit y → x = y := by
    intro x hx y hy eqh
    have h1 := hhit x hx
    have h2 := hhit y hy
    rw [← eqh] at h2
    exact isolated hgap (hP _ h1.1).1 (hP _ h1.1).2 hx hy (h1.2.trans h2.2.symm)
  have distinct : (X.map hit).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hx hy ne eqh => ne (inj _ hx _ hy eqh)) hX
  have contained : X.map hit ⊆ P := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hhit x hx).1
  simpa using distinct.length_le_of_subset contained

end A154258.CofactorLists

#print axioms A154258.CofactorLists.divides_difference
#print axioms A154258.CofactorLists.isolated
#print axioms A154258.CofactorLists.list_cover_bound
