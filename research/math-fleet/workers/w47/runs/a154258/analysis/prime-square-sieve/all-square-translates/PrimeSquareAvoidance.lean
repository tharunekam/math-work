import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SunA154258.PrimeSquareAvoidance

def Safe (D : Finset ℕ) (q x : ℕ) : Prop := ∀ d∈D, x^2%q ≠ d%q

private theorem safe_of_cong {D : Finset ℕ} {q a b : ℕ}
    (cong : b≡a [MOD q]) (h : Safe D q a) : Safe D q b := by
  intro d hd
  have eq := cong.pow 2
  exact fun bad => h d hd (eq.symm.trans bad)

/-- Among K+1 distinct small squares one avoids a set of at most K residues. -/
theorem local_class (D : Finset ℕ) (G q : ℕ) (bound : (D.card+1)^2≤G)
    (divisible : ∀ d∈D, ∀ p, p.Prime → p≤G → p∣d) (pq : q.Prime) :
    ∃ x, x.Coprime q ∧ Safe D q x := by
  classical
  by_cases small : q≤G
  · refine ⟨1,Nat.coprime_one_left _,?_⟩
    intro d hd same
    have zero := Nat.mod_eq_zero_of_dvd (divisible d hd q pq small)
    have one : 1%q=1 := Nat.mod_eq_of_lt pq.one_lt
    simp only [one_pow,one,zero] at same
  · let sq : ℕ → ℕ := fun n => (n+1)^2
    have inj : Function.Injective sq := by
      intro i j h
      have eq : (i+1)^2=(j+1)^2 := h
      rcases lt_trichotomy i j with lt | same | gt
      · have bad := Nat.mul_self_lt_mul_self (Nat.succ_lt_succ lt)
        simp only [pow_two] at eq
        omega
      · exact same
      · have bad := Nat.mul_self_lt_mul_self (Nat.succ_lt_succ gt)
        simp only [pow_two] at eq
        omega
    let squares := (Finset.range (D.card+1)).image sq
    let residues := D.image (fun d => d%q)
    have sc : squares.card=D.card+1 := by
      simp only [squares,Finset.card_image_of_injective _ inj,Finset.card_range]
    have rc : residues.card≤D.card := Finset.card_image_le
    have missing : ∃ v∈squares, v∉residues := by
      by_contra! no
      have sub : squares⊆residues := no
      have le := Finset.card_le_card sub
      omega
    obtain ⟨v,vs,absent⟩ := missing
    obtain ⟨n,range,rfl⟩ := Finset.mem_image.mp vs
    have nle := Finset.mem_range.mp range
    have smax : (n+1)^2 ≤ (D.card+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have sqlo : n+1≤(n+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have unit : (n+1).Coprime q := by
      apply (pq.coprime_iff_not_dvd.mpr _).symm
      intro dvd
      have high := Nat.le_of_dvd (Nat.succ_pos n) dvd
      omega
    refine ⟨n+1,unit,?_⟩
    intro d hd equal
    rw [Nat.mod_eq_of_lt (show (n+1)^2<q by omega)] at equal
    apply absent
    exact Finset.mem_image.mpr ⟨d,hd,equal.symm⟩

private theorem install (D S : Finset ℕ) (M r : ℕ) (mpos : 0<M) (unit : r.Coprime M)
    (localRoot : ∀ q, q.Prime → ∃ x, x.Coprime q ∧ Safe D q x)
    (allowed : ∀ q∈S, q.Prime ∧ ¬q∣M) :
    ∃ Q b, 0<Q ∧ b.Coprime Q ∧ M∣Q ∧ b≡r [MOD M] ∧
      (∀ p, p.Prime → p∣Q → p∣M ∨ p∈S) ∧ (∀ q∈S, q∣Q ∧ Safe D q b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨M,r,mpos,unit,dvd_refl _,Nat.ModEq.rfl,fun _ _ d => Or.inl d,by simp⟩
  | @insert p S fresh ih =>
    obtain ⟨Q,b,qpos,bu,mq,br,support,old⟩ := ih (fun q h => allowed q (Finset.mem_insert_of_mem h))
    obtain ⟨prime,outside⟩ := allowed p (Finset.mem_insert_self ..)
    have miss : ¬p∣Q := fun dv => (support p prime dv).elim outside fresh
    have cop : Q.Coprime p := (prime.coprime_iff_not_dvd.mpr miss).symm
    obtain ⟨x,xu,safe⟩ := localRoot p prime
    obtain ⟨c,cb,cx⟩ := Nat.chineseRemainder cop b x
    have qprod : Q∣Q*p := Nat.dvd_mul_right _ _
    have uc : c.Coprime (Q*p) := Nat.coprime_mul_iff_right.mpr
      ⟨by simpa only [Nat.Coprime,cb.gcd_eq] using bu,
       by simpa only [Nat.Coprime,cx.gcd_eq] using xu⟩
    refine ⟨Q*p,c,Nat.mul_pos qpos prime.pos,uc,mq.trans qprod,(cb.of_dvd mq).trans br,?_,?_⟩
    · intro t pt dv
      rcases pt.dvd_mul.mp dv with oldprime | newprime
      · exact (support t pt oldprime).imp id (fun h => Finset.mem_insert_of_mem h)
      · rcases prime.eq_one_or_self_of_dvd t newprime with one | same
        · exact False.elim (pt.ne_one one)
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl same))
    · intro t mem
      rcases Finset.mem_insert.mp mem with eq | prior
      · subst t
        exact ⟨Nat.dvd_mul_left _ _,safe_of_cong cx safe⟩
      · obtain ⟨dv,good⟩ := old t prior
        exact ⟨dv.trans qprod,safe_of_cong (cb.of_dvd dv) good⟩

/-- One reduced subclass excludes every prime up to T from every quadratic
residual, while preserving the caller's root residue modulo M. -/
theorem finite_sieve (D : Finset ℕ) (G T M r : ℕ) (mpos : 0<M) (unit : r.Coprime M)
    (mb : M≤G) (bound : (D.card+1)^2≤G)
    (divisible : ∀ d∈D, ∀ p, p.Prime → p≤G → p∣d) :
    ∃ Q b, 0<Q ∧ b.Coprime Q ∧ M∣Q ∧ b≡r [MOD M] ∧
      ∀ m, m≡b [MOD Q] → ∀ q, q.Prime → q≤T → Safe D q m := by
  classical
  let S := (Finset.range (T+1)).filter (fun q => q.Prime ∧ ¬q∣M)
  have allowed : ∀ q∈S, q.Prime ∧ ¬q∣M := fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨Q,b,qpos,bu,mq,br,_,all⟩ := install D S M r mpos unit (fun q pq => local_class D G q bound divisible pq) allowed
  refine ⟨Q,b,qpos,bu,mq,br,?_⟩
  intro m root q prime small
  by_cases div : q∣M
  · have qle := Nat.le_of_dvd mpos div
    have no : ¬q∣r := fun qr => prime.ne_one (Nat.gcd_eq_one_iff.mp unit q qr div)
    have safe : Safe D q r := by
      intro d hd eq
      have zero := Nat.mod_eq_zero_of_dvd (divisible d hd q prime (by omega))
      rw [zero] at eq
      have dv := Nat.dvd_of_mod_eq_zero eq
      rw [pow_two] at dv
      exact (prime.dvd_mul.mp dv).elim no no
    exact safe_of_cong (((root.of_dvd mq).trans br).of_dvd div) safe
  · have mem : q∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime,div⟩
    obtain ⟨dvd,safe⟩ := all q mem
    exact safe_of_cong (root.of_dvd dvd) safe

#print axioms local_class
#print axioms finite_sieve
end SunA154258.PrimeSquareAvoidance
