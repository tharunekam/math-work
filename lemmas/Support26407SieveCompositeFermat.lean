import Repeated41TailRows
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Gcd
import Init.Data.List.Perm
import Init.Data.List.Nat.Range

namespace Support26407SieveCompositeFermat

open Repeated41TailRows (PrimeDivisors)

private theorem prime_gcd {p a : Nat} (prime : PrimeDivisors p) (ha : 0<a) (hlt : a<p) :
    Nat.gcd p a = 1 := by
  rcases prime.2 _ (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · have dv := Nat.gcd_dvd_right p a
    rw [h] at dv
    exact False.elim (Nat.not_le_of_gt hlt (Nat.le_of_dvd ha dv))

private theorem sub_dvd {x y p : Nat} (h : x%p=y%p) : p ∣ y-x := by
  have hx := Nat.mod_le x p
  have hy := Nat.mod_le y p
  have d := Nat.dvd_sub (Nat.dvd_sub_mod (n:=p) y) (Nat.dvd_sub_mod (n:=p) x)
  have e : (y-y%p)-(x-x%p) = y-x := by omega
  rwa [e] at d

private theorem cancel_ordered {a p x y : Nat} (cop : Nat.gcd p a = 1)
    (le : x ≤ y) (e : (a*x)%p = (a*y)%p) : x%p=y%p := by
  have d := sub_dvd e
  rw [← Nat.mul_sub] at d
  have div := Nat.dvd_gcd_mul_iff_dvd_mul.mpr d
  rw [cop,Nat.one_mul] at div
  obtain ⟨k,hk⟩ := div
  have form : y=x + p*k := by omega
  rw [form]
  simp

private theorem cancel {a p x y : Nat} (cop : Nat.gcd p a = 1)
    (e : (a*x)%p = (a*y)%p) : x%p=y%p := by
  rcases Nat.le_total x y with h | h
  · exact cancel_ordered cop h e
  · exact (cancel_ordered cop h e.symm).symm

private theorem perm_of_closed {α : Type} (xs : List α) (f : α → α) (nd : xs.Nodup)
    (closed : ∀ x ∈ xs, f x ∈ xs)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y) : (xs.map f).Perm xs := by
  have md : (xs.map f).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    exact ne (inj x hx y hy eq)))
  have sub : xs.map f ⊆ xs := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact closed x hx
  apply (List.perm_ext_iff_of_nodup md nd).mpr
  intro z
  refine ⟨fun h => sub h, ?_⟩
  intro hz
  apply Classical.byContradiction
  intro absent
  have longer : (z :: xs.map f).Nodup := List.nodup_cons.mpr ⟨absent,md⟩
  have len := longer.length_le_of_subset (l₂:=xs) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact hz
    · exact sub hm)
  simp at len
  omega

private theorem prod_scaled (p a : Nat) (xs : List Nat) :
    ((xs.map (fun x => (a*x)%p)).prod)%p = (a^xs.length * xs.prod)%p := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mod_mul_mod, ← Nat.mul_mod_mod (a*x) _ p, ih, Nat.mul_mod_mod]
    congr 1
    ac_rfl

private theorem cop_prod (p : Nat) (xs : List Nat) (h : ∀ x ∈ xs, Nat.gcd p x=1) :
    Nat.gcd p xs.prod=1 := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    rw [List.prod_cons, Nat.gcd_mul_right_right_of_gcd_eq_one (h x (List.mem_cons_self ..))]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- Multiplication by a nonzero residue permutes the nonzero residues modulo
a prime. Cancelling their product proves Fermat's little theorem. -/
theorem fermat {p a : Nat} (prime : PrimeDivisors p) (ha : 0<a) (hlt : a<p) :
    a^(p-1)%p = 1 := by
  have hp := prime.1
  have cop := prime_gcd prime ha hlt
  let xs := List.range' 1 (p-1)
  have mem (x : Nat) : x ∈ xs ↔ 0<x ∧ x<p := by
    change x ∈ List.range' 1 (p-1) ↔ _
    rw [List.mem_range'_1]
    omega
  have perm := perm_of_closed xs (fun x => (a*x)%p) List.nodup_range' (by
    intro x hx
    obtain ⟨xl,xh⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨?_,Nat.mod_lt _ (by omega)⟩
    apply Classical.byContradiction
    intro h
    have z : (a*x)%p = (a*0)%p := by simp; omega
    have zz := cancel cop z
    rw [Nat.mod_eq_of_lt xh] at zz
    simp at zz
    omega) (by
    intro x hx y hy e
    have h := cancel cop e
    simpa only [Nat.mod_eq_of_lt ((mem x).mp hx).2,Nat.mod_eq_of_lt ((mem y).mp hy).2] using h)
  have eq := (prod_scaled p a xs).symm.trans (congrArg (·%p) perm.prod_nat)
  have len : xs.length=p-1 := List.length_range'
  rw [len,Nat.mul_comm (a^(p-1))] at eq
  have modEq : (xs.prod*a^(p-1))%p = (xs.prod*1)%p := by simpa using eq
  have gc := cop_prod p xs (fun x hx => prime_gcd prime ((mem x).mp hx).1 ((mem x).mp hx).2)
  simpa only [Nat.mod_eq_of_lt (show 1<p by omega)] using cancel gc modEq

#print axioms fermat
end Support26407SieveCompositeFermat
