module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

public section
namespace A154258.Isolated

/-- Every reduced residue class contains arbitrarily large primes with a prescribed
prime-free interval on both sides. -/
theorem isolated_primes_in_residue (D B M a : ℕ) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Odd p ∧ p ≡ a [MOD M] ∧
      ∀ q : ℕ, q.Prime → q ≤ p+D → p ≤ q+D → q=p := by
  obtain ⟨b,hbBig,hb,hba⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (M+D+3) hM.ne' ha
  let S := (Finset.Icc (b-D) (b+D)).erase b
  let T := ∏ x ∈ S, x
  have bounds {x : ℕ} (hx : x ∈ S) : b-D ≤ x ∧ x ≤ b+D ∧ x ≠ b := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hx
    exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,hne⟩
  have hT : 0 < T := Finset.prod_pos fun x hx => by
    have h := bounds hx
    omega
  have hbM : b.Coprime M := hb.coprime_iff_not_dvd.mpr fun hd => by
    have h := Nat.le_of_dvd hM hd
    omega
  have hbT : b.Coprime T := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    obtain ⟨hlo,hhi,hne⟩ := bounds hx
    apply hb.coprime_iff_not_dvd.mpr
    rintro ⟨k,hk⟩
    have h0 : k ≠ 0 := by
      intro h
      rw [h,Nat.mul_zero] at hk
      omega
    have h1 : k ≠ 1 := by
      intro h
      rw [h,Nat.mul_one] at hk
      exact hne hk
    have hh := Nat.mul_le_mul_left b (by omega : 2 ≤ k)
    omega
  obtain ⟨p,hpBig,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (B+b+D+3)
    (Nat.mul_ne_zero hM.ne' hT.ne') (Nat.coprime_mul_iff_right.mpr ⟨hbM,hbT⟩)
  have dvd : M*T ∣ p-b := (Nat.modEq_iff_dvd' (by omega)).mp hr.symm
  have hpa : p ≡ a [MOD M] := (hr.of_dvd (dvd_mul_right M T)).trans hba
  refine ⟨p,by omega,hp,hp.odd_of_ne_two (by omega),hpa,?_⟩
  intro q hq hhi hlo
  by_contra hne
  let x := q+b-p
  have xlo : b-D ≤ x := by dsimp [x]; omega
  have xhi : x ≤ b+D := by dsimp [x]; omega
  have xne : x ≠ b := by dsimp [x]; omega
  have hx : x ∈ S := Finset.mem_erase.mpr ⟨xne,Finset.mem_Icc.mpr ⟨xlo,xhi⟩⟩
  have hxT : x ∣ T := Finset.dvd_prod_of_mem (fun y : ℕ => y) hx
  have hxq : x ∣ q := by
    rw [show q=(p-b)+x by dsimp [x]; omega]
    exact Nat.dvd_add (hxT.trans ((dvd_mul_left T M).trans dvd)) (dvd_refl _)
  have hlt : x < q := by dsimp [x]; omega
  rcases (Nat.dvd_prime hq).mp hxq with hh | hh <;> omega

/-- In every congruence class supporting a prescribed Fibonacci pair through a
reduced prime residue, that very pair gives arbitrarily large H2 inputs and
attains the exact least possible prime shift. -/
theorem least_h2_shift_in_residue (M a r s t B : ℕ)
    (hM : 0 < M) (ha : a.Coprime M) (hs : 1 < s) (ht : 1 < t)
    (hodd : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hr : a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) :
    ∃ n > max B 300, n ≡ r [MOD M] ∧
      (∃ p u v : ℕ, p.Prime ∧ Odd p ∧ 1 < u ∧ 1 < v ∧
        (Odd (Nat.fib u) ∨ Odd (Nat.fib v)) ∧ p + Nat.fib u + Nat.fib v ^ 2 = n) ∧
      (∃ p : ℕ, p.Prime ∧ Odd p ∧ p + Nat.fib s + Nat.fib t ^ 2 = n) ∧
      ∀ q c : ℕ, q.Prime → q+c=n → Nat.fib s + Nat.fib t ^ 2 ≤ c := by
  let d := Nat.fib s + Nat.fib t ^ 2
  obtain ⟨p,hpB,hp,ho,hpa,isol⟩ := isolated_primes_in_residue d (max B 300) M a hM ha
  have add : p + Nat.fib s + Nat.fib t ^ 2 = p+d := by dsimp [d]; omega
  have hmod : p+d ≡ r [MOD M] := by
    rw [← add]
    exact ((hpa.add_right _).add_right _).trans hr
  refine ⟨p+d,by omega,hmod,⟨p,s,t,hp,ho,hs,ht,hodd,add⟩,⟨p,hp,ho,add⟩,?_⟩
  intro q c hq heq
  change d ≤ c
  by_contra! h
  have hfix := isol q hq (by omega) (by omega)
  omega

end A154258.Isolated

#print axioms A154258.Isolated.isolated_primes_in_residue
#print axioms A154258.Isolated.least_h2_shift_in_residue
