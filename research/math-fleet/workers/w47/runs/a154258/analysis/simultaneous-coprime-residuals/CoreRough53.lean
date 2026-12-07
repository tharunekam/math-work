module

prelude
public import CoreLeastDivisors
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem leastDivisor_sq_le {r : Nat} (hr : 1 < r) (comp : ¬HasOnlyTrivialDivisors r) :
    leastDivisor r ^ 2 ≤ r := by
  obtain ⟨⟨positive,⟨v,eq⟩⟩,least⟩ := leastDivisor_spec hr
  have neq : leastDivisor r ≠ r := fun same => comp (same ▸ leastDivisor_prime hr)
  have vbig : 1 < v := by
    cases v with
    | zero => simp at eq; omega
    | succ v =>
      cases v with
      | zero => simp at eq; omega
      | succ v => omega
  have dvd : v ∣ r := ⟨leastDivisor r,by rw [Nat.mul_comm]; exact eq⟩
  have low := least v vbig dvd
  have sq := Nat.mul_le_mul_left (leastDivisor r) low
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,←eq] using sq

private def oddPrimes (i : Fin 14) : Nat := #[3,5,7,11,13,17,19,23,29,31,37,41,43,47][i.val]!
private theorem oddPrimes_big : ∀ i : Fin 14, 1 < oddPrimes i := by decide +kernel
private theorem small_primes : ∀ p : Fin 53, 1 < p.val → p.val≠2 →
    (∀ d : Fin 53, d.val ∣ p.val → d.val=1 ∨ d.val=p.val) →
    ∃ i : Fin 14, oddPrimes i=p.val := by decide +kernel

theorem rough_residual {n B : Nat} (a : AvoidsWithin 14 n B) :
    ∃ h, AllowedIn n B h ∧ 53 ≤ leastDivisor (n-h) := by
  obtain ⟨h,allowed,free⟩ := a oddPrimes oddPrimes_big
  refine ⟨h,allowed,?_⟩
  have size := allowed.2.2.1
  have odd := allowed.2.2.2
  have ⟨⟨big,dvd⟩,_⟩ := leastDivisor_spec (show 1<n-h by omega)
  have prime := leastDivisor_prime (show 1<n-h by omega)
  have ne : leastDivisor (n-h) ≠ 2 := by
    intro same
    rw [same] at dvd
    obtain ⟨u,eq⟩ := dvd
    omega
  rcases Classical.em (leastDivisor (n-h) < 53) with early | late
  · obtain ⟨i,e⟩ := small_primes ⟨_,early⟩ big ne (fun d fac => prime.2 d.val fac)
    apply False.elim
    apply free i
    change oddPrimes i = leastDivisor (n-h) at e
    rw [e]
    exact dvd
  · omega

theorem rough_composite_residual {n B : Nat} (a : AvoidsWithin 14 n B)
    (comp : ∀ h, AllowedIn n B h → ¬HasOnlyTrivialDivisors (n-h)) :
    ∃ h, AllowedIn n B h ∧ 53 ≤ leastDivisor (n-h) ∧ (leastDivisor (n-h))^2 ≤ n-h := by
  obtain ⟨h,good,rough⟩ := rough_residual a
  have size := good.2.2.1
  exact ⟨h,good,rough,leastDivisor_sq_le (by omega) (comp _ good)⟩

#print axioms leastDivisor_sq_le
#print axioms rough_composite_residual
end A154258.ResidueCertificate.Core
