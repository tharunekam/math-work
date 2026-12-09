prelude
import MixedRadixRigidity

namespace DenseSidon.MixedRadix

/-- The moduli in [s,s+n), in reverse order for induction on the length. -/
def moduli (q : Nat → Nat) (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => q (s+n) :: moduli q s n

theorem index_of_member (q : Nat → Nat) (s n : Nat) {r : Nat} (hr : r∈moduli q s n) :
    ∃ j, s≤j ∧ j<s+n ∧ r=q j := by
  induction n with
  | zero => cases hr
  | succ n ih =>
    rcases List.mem_cons.mp hr with now | earlier
    · exact ⟨s+n,by omega,by omega,now⟩
    · obtain ⟨j,hj,hk,e⟩ := ih earlier
      exact ⟨j,hj,by omega,e⟩

private theorem coprime_product {r : Nat} (xs : List Nat)
    (all : ∀ q, q∈xs → Nat.Coprime r q) : Nat.Coprime r xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons q xs ih =>
    exact (all q (List.mem_cons_self ..)).mul_right (ih (fun p hp => all p (List.mem_cons_of_mem q hp)))

theorem coprime_moduli (q : Nat → Nat) (disjoint : ∀ i j, j<i → Nat.Coprime (q i) (q j))
    (s n : Nat) : coprimeChain (moduli q s n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨coprime_product _ ?_,ih⟩
    intro r hr
    obtain ⟨j,_,hj,rfl⟩ := index_of_member q s n hr
    exact disjoint _ _ hj

private theorem squares (s n : Nat) :
    (s+(n+1))*(s+(n+1))-s*s = (2*(s+n)+1)+((s+n)*(s+n)-s*s) := by
  have monot := Nat.mul_le_mul (show s≤s+n by omega) (show s≤s+n by omega)
  simp only [Nat.add_assoc,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
  omega

theorem modulus_growth (q : Nat → Nat) (grow : ∀ j, 2^(2*j+1) < q j)
    (s n : Nat) : 2^((s+n)*(s+n)-s*s) ≤ (moduli q s n).prod ∧
    (0<n → 2^((s+n)*(s+n)-s*s) < (moduli q s n).prod) := by
  induction n with
  | zero => simp [moduli]
  | succ n ih =>
    rw [squares,Nat.pow_add]
    have step := Nat.mul_lt_mul_of_pos_right (grow (s+n))
      (Nat.pow_pos (by decide : 0<2) : 0 < 2^((s+n)*(s+n)-s*s))
    have second := Nat.mul_le_mul_left (q (s+n)) ih.1
    have h := Nat.lt_of_lt_of_le step second
    exact ⟨Nat.le_of_lt h, fun _ => h⟩

/-- Products of different labels at the same digit height cannot share the
residues when each label is within the 8/21 size cap. -/
theorem same_block_product (qs : List Nat) (chain : coprimeChain qs) (X a b c d : Nat)
    (lg : 2^X < qs.prod)
    (ha : a^21 ≤ 2^(8*X)) (hb : b^21 ≤ 2^(8*X))
    (hc : c^21 ≤ 2^(8*X)) (hd : d^21 ≤ 2^(8*X))
    (eq : ∀ q, q∈qs → (a*b)%q = (c*d)%q) : a*b=c*d := by
  by_cases e : a*b=c*d
  · exact e
  have low := Nat.lt_of_lt_of_le lg (residue_product_bound qs chain eq e)
  have hmax : (max (a*b) (c*d))^21 ≤ 2^(8*X+8*X) := by
    rw [Nat.pow_add]
    by_cases le : a*b≤c*d
    · rw [Nat.max_eq_right le,Nat.mul_pow]; exact Nat.mul_le_mul hc hd
    · rw [Nat.max_eq_left (by omega),Nat.mul_pow]; exact Nat.mul_le_mul ha hb
  have h := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left low (by decide : 21 ≠ 0)) hmax
  rw [← Nat.pow_mul] at h
  have rev := Nat.pow_le_pow_right (by decide : 0<2) (show 8*X+8*X ≤ X*21 by omega)
  exact False.elim ((Nat.not_lt_of_ge rev) h)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.modulus_growth
#print axioms DenseSidon.MixedRadix.same_block_product
