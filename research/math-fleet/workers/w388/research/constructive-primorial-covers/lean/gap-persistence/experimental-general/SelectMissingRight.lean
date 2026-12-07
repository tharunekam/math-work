prelude
import Init.Classical
import Init.Omega
import Init.Data.Nat.Coprime

namespace W388GapPersistence

private def compress (missing value : Nat) : Nat :=
  if value < missing then value else value-1

private theorem compress_bound {n missing value : Nat} (h : value ≤ n)
    (hm : missing ≤ n) (hne : value ≠ missing) : compress missing value < n := by
  unfold compress
  split <;> omega

private theorem compress_cancel {missing u v : Nat} (hu : u ≠ missing) (hv : v ≠ missing)
    (h : compress missing u = compress missing v) : u=v := by
  unfold compress at h
  split at h <;> split at h <;> omega

/-- Removing the last source point and its image gives the finite permutation principle,
    stated solely for bounded natural numbers. -/
private theorem bounded_surjective (n : Nat) (f : Nat → Nat)
    (into : ∀ x, x < n → f x < n)
    (inj : ∀ x y, x < n → y < n → f x = f y → x=y)
    (z : Nat) (hz : z < n) : ∃ x, x < n ∧ f x = z := by
  induction n generalizing f z with
  | zero => omega
  | succ n ih =>
    let c := f n
    have hc : c ≤ n := Nat.le_of_lt_succ (into n (Nat.lt_succ_self n))
    cases Classical.em (z=c) with
    | inl equal => exact ⟨n,by omega,equal.symm⟩
    | inr diff =>
      have om (i : Nat) (hi : i<n) : f i ≠ c := by
        intro hit
        have := inj i n (by omega) (by omega) hit
        omega
      let g := fun i => compress c (f i)
      have into' (x : Nat) (hx : x < n) : g x < n :=
        compress_bound (Nat.le_of_lt_succ (into x (by omega))) hc (om x hx)
      have inj' (x y : Nat) (hx : x<n) (hy : y<n) (eq : g x=g y) : x=y :=
        inj _ _ (by omega) (by omega) (compress_cancel (om x hx) (om y hy) eq)
      obtain ⟨x,hx,eq⟩ := ih g into' inj' (compress c z)
        (compress_bound (by omega) hc diff)
      exact ⟨x,by omega,compress_cancel (om x hx) diff eq⟩

private theorem mul_mod_cancel_le {q m t u : Nat} (cop : m.Coprime q)
    (tu : t ≤ u) (uq : u < q) (eq : (t*m)%q = (u*m)%q) : t=u := by
  have texp := Nat.mod_add_div (t*m) q
  have uexp := Nat.mod_add_div (u*m) q
  have dt : q ∣ q*((t*m)/q) := Nat.dvd_mul_right _ _
  have du : q ∣ q*((u*m)/q) := Nat.dvd_mul_right _ _
  have deq : q*((u*m)/q) - q*((t*m)/q) = (u-t)*m := by
    rw [Nat.sub_mul]
    omega
  have divides : q ∣ (u-t)*m := deq ▸ Nat.dvd_sub du dt
  have small := cop.symm.dvd_of_dvd_mul_right divides
  cases Nat.eq_or_lt_of_le tu with
  | inl h => exact h
  | inr h =>
    have := Nat.le_of_dvd (by omega : 0 < u-t) small
    omega

/-- Every right endpoint residue is deleted in one copy. Taking its residue to be one
    selects the exceptional internal seam without needing an external CRT witness. -/
theorem select_missing_right {m q : Nat} (positive : 0 < q) (cop : m.Coprime q) :
    ∃ t, t < q ∧ q ∣ t*m+1 := by
  let f := fun t => (t*m)%q
  have into (t : Nat) (_ : t<q) : f t < q := Nat.mod_lt _ positive
  have inj (t u : Nat) (ht : t<q) (hu : u<q) (eq : f t=f u) : t=u := by
    cases Nat.le_total t u with
    | inl h => exact mul_mod_cancel_le cop h hu eq
    | inr h => exact (mul_mod_cancel_le cop h ht eq.symm).symm
  obtain ⟨t,ht,h⟩ := bounded_surjective q f into inj (q-1) (by omega)
  have h' : (t*m)%q = q-1 := h
  have hx := Nat.mod_add_div (t*m) q
  refine ⟨t,ht,((t*m)/q)+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms select_missing_right

end W388GapPersistence
