module
prelude
public import PrimeSquareGap

@[expose] public section
namespace SunA154258.PrimeSquareGap

/-- A whole reduced subprogression enforces the two-sided window inside any chosen reduced
root progression. The chosen residue is itself a prime in the original progression. -/
theorem residue_gap (ap : ∀ (q a L : Nat), q≠0 → a.Coprime q →
    ∃ p, L<p ∧ Prime p ∧ p%q=a%q) (B M r : Nat) (hM : 0<M) (hr : r.Coprime M) :
    ∃ Q a, 0<Q ∧ M∣Q ∧ a.Coprime Q ∧ a%M=r%M ∧
      ∀ m, a<m → m%Q=a%Q →
        m%M=r%M ∧ ∀ n, m*m-B≤n → n≤m*m+B → ¬Prime n := by
  obtain ⟨a,large,prime,cong⟩ := ap M r (B+M+2) (by omega) hr
  have small : B+2<a := by omega
  obtain ⟨pos,co,_⟩ := modulus_spec a B prime small
  have cop : a.Coprime M := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d da dm
    rcases prime.2 d da with one | same
    · exact one
    · have bd:=Nat.le_of_dvd hM dm
      omega
  let Q := M*modulus a B
  have left : M ∣ Q := Nat.dvd_mul_right _ _
  have right : modulus a B ∣ Q := Nat.dvd_mul_left _ _
  refine ⟨Q,a,Nat.mul_pos hM pos,left,cop.mul_right co,cong,?_⟩
  intro m high eq
  have descend (d : Nat) (hd : d∣Q) : m%d=a%d := by
    rw [← Nat.mod_mod_of_dvd m hd, ← Nat.mod_mod_of_dvd a hd, eq]
  exact ⟨(descend M left).trans cong, progression_gap a B m prime small high (descend _ right)⟩

#print axioms residue_gap
end SunA154258.PrimeSquareGap
