prelude
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Classical

namespace DenseSidon.Blocks

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

private theorem fact_pos (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem dvd_fact {d n : Nat} (pos : 0<d) (le : d≤n) : d∣factorial n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases eq : d=k+1
    · rw [eq,factorial]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem irreducible_factor (n : Nat) (hn : 1<n) :
    ∃ p, 1<p ∧ p∣n ∧ ∀ d, d∣p → d=1 ∨ d=p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases atom : ∀ d, d∣n → d=1 ∨ d=n
    · exact ⟨n,hn,Nat.dvd_refl _,atom⟩
    obtain ⟨d,hd⟩ := Classical.not_forall.mp atom
    have dv : d∣n := Classical.byContradiction (fun no => hd (fun h => False.elim (no h)))
    have nz : d≠0 := by rintro rfl; simp at dv; omega
    have nd := fun h => hd (fun _ => h)
    have dsmall := Nat.le_of_dvd (by omega) dv
    have neq : d≠n := fun e => nd (Or.inr e)
    have none : d≠1 := fun e => nd (Or.inl e)
    obtain ⟨p,hp,pd,irr⟩ := ih d (by omega) (by omega)
    exact ⟨p,hp,Nat.dvd_trans pd dv,irr⟩

/-- Euclid's construction gives arbitrarily large moduli satisfying the precise
product-divisor law used by the finite parabola argument. -/
theorem unbounded_block_primes (B : Nat) :
    ∃ p, B<p ∧ 2<p ∧ ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y := by
  let n := B+2
  have fp := fact_pos n
  obtain ⟨p,hp,divides,irr⟩ := irreducible_factor (factorial n+1) (by omega)
  have beyond : n<p := by
    by_cases small : p≤n
    · have one := (Nat.dvd_add_iff_right (dvd_fact (by omega) small)).mpr divides
      have := Nat.le_of_dvd (by decide : 0<1) one
      omega
    · omega
  refine ⟨p,by dsimp [n] at *; omega,by dsimp [n] at *; omega,?_⟩
  intro x y prod
  rcases irr (p.gcd x) (Nat.gcd_dvd_left p x) with co | same
  · exact Or.inr ((show Nat.Coprime p x from co).dvd_of_dvd_mul_left prod)
  · exact Or.inl (same ▸ Nat.gcd_dvd_right p x)

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.unbounded_block_primes
