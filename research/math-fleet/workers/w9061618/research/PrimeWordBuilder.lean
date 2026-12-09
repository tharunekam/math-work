prelude
import CodeCounting
import DyadicPrimeSupply

namespace DenseSidon.MixedRadix

/-- Build the numerical code from generators of the nonzero residue groups. -/
noncomputable def realize (q g : Nat → Nat) (P : Nat → Prop)
    (lower : ∀ j, 2^(2*j+1) < q j)
    (cop : ∀ i j, j<i → Nat.Coprime (q i) (q j))
    (readable : ∀ p, P p → ∀ j, j<primeHeight p →
      ∃ e, q j<e ∧ e<2*q j ∧ p%q j=g j^e%q j)
    (unique : ∀ a b c d, P a → P b → P c → P d →
      a*b=c*d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) : Code := by
  classical
  let d (p j : Nat) : Nat := if h : P p ∧ j<primeHeight p then
    Classical.choose (readable p h.1 j h.2) else 0
  refine { q := q, generator := g, height := primeHeight, digit := d, allowed := P,
           grows := lower, coprime := cop, positive_height := fun p _ => primeHeight_pos p,
           size := fun p _ => primeHeight_covers p, unique_products := unique,
           active := ?_, reads := ?_ }
  · intro p hp
    constructor
    · intro j hj
      have spec := Classical.choose_spec (readable p hp j hj)
      simpa [d,hp,hj] using And.intro spec.1 spec.2.1
    · intro j hj
      simp [d,show ¬j<primeHeight p by omega]
  · intro p hp j hj
    simpa [d,hp,hj] using (Classical.choose_spec (readable p hp j hj)).2.2

theorem Code.word_pos (C : Code) {p : Nat} (hp : C.allowed p) : 0 < C.word p := by
  have hi := C.positive_height p hp
  have digit := ((C.active p hp).1 0 hi).1
  unfold Code.word
  cases h : C.height p with
  | zero => omega
  | succ n => simp only [encode]; omega

theorem Code.word_lt_stage (C : Code) (upper : ∀ j, C.q j ≤ 2^(2*j+2))
    {p k : Nat} (hp : C.allowed p) (hh : C.height p ≤ k) : C.word p < stageCutoff k := by
  have s := C.word_size upper p hp
  have square := Nat.mul_le_mul hh hh
  exact Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega))

/-- A density bound of exponent 3/8 supplies each integer parameter through eight. -/
theorem density_through_eight {N M k : Nat} (hN : 0<N) (hk : 2<k) (h8 : k≤8)
    (density : N^3 ≤ M^8) : N^(k-2) ≤ M^(2*k) := by
  have hM : 0<M := by
    have hp : 0<N^3 := Nat.pow_pos hN
    cases M with
    | zero => simp at density; omega
    | succ m => omega
  have raised := Nat.pow_le_pow_left density (k-2)
  rw [←Nat.pow_mul,←Nat.pow_mul] at raised
  have exp : 8*(k-2) ≤ (2*k)*3 := by omega
  have final := Nat.le_trans raised (Nat.pow_le_pow_right hM exp)
  by_cases wrong : M^(2*k) < N^(k-2)
  · have bottom := Nat.pow_lt_pow_left wrong (by decide : 3≠0)
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (k-2) 3] at bottom
    omega
  · omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.realize
#print axioms DenseSidon.MixedRadix.Code.word_lt_stage
#print axioms DenseSidon.MixedRadix.density_through_eight
