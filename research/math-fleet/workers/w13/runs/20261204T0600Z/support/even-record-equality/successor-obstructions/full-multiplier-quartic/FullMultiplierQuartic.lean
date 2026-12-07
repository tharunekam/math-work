import Mathlib

/-! Delegated research draft: the new divisor doubling core does not require
coprimality of the original multiplier. Not a canonical root proof. -/
namespace W13FullMultiplierQuartic

theorem double_of_not_dvd {E U : ℕ} (hE : 0 < E) (hU : 0 < U)
    (hn : ¬ U ∣ E) : 2*E.divisors.card ≤ (E*U).divisors.card := by
  classical
  let B := E.divisors.image (U*·)
  have dis : Disjoint E.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hb
    exact hn ((show U ∣ x from ⟨y,he.symm⟩).trans (Nat.dvd_of_mem_divisors hx))
  have h0 : E*U ≠ 0 := Nat.mul_ne_zero hE.ne' hU.ne'
  have hsub : E.divisors ∪ B ⊆ (E*U).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,h0⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors hx).mul_right U
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Nat.mul_comm E U] using Nat.mul_dvd_mul_left U (Nat.dvd_of_mem_divisors hy)
  have bc : B.card = E.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hU h)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hh
  omega

theorem fourfold_of_coprime_nondivisors {E U V : ℕ}
    (hE : 0 < E) (hU : 0 < U) (hV : 0 < V) (hc : U.Coprime V)
    (hu : ¬ U ∣ E) (hv : ¬ V ∣ E) : 4*E.divisors.card ≤ (E*U*V).divisors.card := by
  have hv' : ¬ V ∣ E*U := fun h => hv (hc.symm.dvd_of_dvd_mul_right h)
  have h1 := double_of_not_dvd hE hU hu
  have h2 := double_of_not_dvd (Nat.mul_pos hE hU) hV hv'
  omega

theorem normalized_quartic (u v : ℤ) :
    4*u^4+v^4 = (u^2+(u-v)^2)*(u^2+(u+v)^2) := by ring

/-- Arithmetic transfer from the coprime factors; neither U nor V is
assumed coprime to E. The dyadic cardinality is supplied separately. -/
theorem full_weighted_lower {k E U V m : ℕ}
    (hE : 0 < E) (hU : 0 < U) (hV : 0 < V) (hc : U.Coprime V)
    (hu : ¬ U ∣ E) (hv : ¬ V ∣ E)
    (h2 : (2^k).Coprime (E*U*V))
    (hcard : (2^k : ℕ).divisors.card = k+1)
    (hd : 2^k*(E*U*V) ∣ m) (hm : m ≠ 0) :
    4*(k+1)*E.divisors.card ≤ m.divisors.card := by
  have h := Nat.mul_le_mul_left (k+1) (fourfold_of_coprime_nondivisors hE hU hV hc hu hv)
  calc
    4*(k+1)*E.divisors.card ≤ (2^k*(E*U*V)).divisors.card := by
      rw [h2.card_divisors_mul,hcard]
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    _ ≤ m.divisors.card := Finset.card_le_card (Nat.divisors_subset_of_dvd hm hd)

theorem successorViolation (n j m lower : ℕ) (hj : 0 < j)
    (hm : m+j=n) (hl : lower ≤ m.divisors.card) (hb : j+2 < lower) :
    m<n ∧ n+2<m+m.divisors.card := by omega

theorem seed_arithmetic :
    (18*(4*24285327350669+1) : ℕ) = 1748543569248184+2 ∧
    (164*1807^4+20 : ℕ) = 1748543569248184 ∧
    (779 : ℕ) % 41 = 0 ∧ (779 : ℕ) % 1681 ≠ 0 ∧ 20+2 < 36 := by norm_num

#print axioms double_of_not_dvd
#print axioms fourfold_of_coprime_nondivisors
#print axioms normalized_quartic
#print axioms full_weighted_lower
#print axioms successorViolation
#print axioms seed_arithmetic
end W13FullMultiplierQuartic
