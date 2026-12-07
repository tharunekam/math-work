module

prelude
public import CoreFibModOccupancy
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

/-- An endpoint-inclusive interval costs at most one additional integer. -/
theorem closed_interval (k a len : Nat) (hk : 0<k) (short : len≤fib (6*k))
    (xs : List Nat) (hd : xs.Nodup)
    (inside : ∀ x∈xs, a≤x ∧ x≤a+len ∧ Eligible x) :
    xs.length≤24*k*k-13*k+1 := by
  let ys:=xs.filter (fun x=>decide (x<a+len))
  have hy : ∀ x∈ys, a≤x ∧ x<a+len ∧ Eligible x := by
    intro x hx
    obtain ⟨mem,low⟩:=List.mem_filter.mp hx
    exact ⟨(inside x mem).1,of_decide_eq_true low,(inside x mem).2.2⟩
  have hi:=uniform_occupancy k a len hk short ys (hd.filter _) hy
  have sub : xs ⊆ (a+len)::ys := by
    intro x hx
    cases Nat.decLt x (a+len) with
    | isTrue h => exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
    | isFalse h =>
      have bound:=(inside x hx).2.1
      exact List.mem_cons.mpr (Or.inl (by omega))
  have h:=hd.length_le_of_subset sub
  simp only [List.length_cons] at h
  omega

/-- A fixed prime p can represent only this many distinct inputs in any short
interval. The stronger statement holds for every additive translate p. -/
theorem fixed_prime_occupancy (k p a len : Nat) (hk : 0<k) (short : len≤fib (6*k))
    (xs : List Nat) (hd : xs.Nodup)
    (inside : ∀ x∈xs, a≤x ∧ x<a+len ∧ p≤x ∧ Eligible (x-p)) :
    xs.length≤24*k*k-13*k := by
  let ys:=xs.map (fun x=>x-p)
  have nd : ys.Nodup := by
    change List.Pairwise (·≠·) (xs.map (fun x=>x-p))
    apply List.pairwise_map.2
    apply hd.imp_of_mem
    intro x y hx hy ne eqr
    have px:=(inside x hx).2.2.1
    have py:=(inside y hy).2.2.1
    exact ne (by omega)
  have inside' : ∀ y∈ys, a-p≤y ∧ y<a-p+len ∧ Eligible y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    obtain ⟨a1,a2,px,el⟩:=inside x hx
    exact ⟨by omega,by omega,el⟩
  have bound:=uniform_occupancy k (a-p) len hk short ys nd inside'
  simpa only [ys,List.length_map] using bound

#print axioms closed_interval
#print axioms fixed_prime_occupancy
end A154258.ResidueCertificate.Core.FibModPeriod
