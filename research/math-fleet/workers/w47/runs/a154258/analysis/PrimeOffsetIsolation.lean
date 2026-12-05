import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A154258.PrimeOffsets

/-- A refinement keeps each selected offset a unit and assigns a prime divisor to each excluded offset. -/
def Isolated (M a : Nat) (keep drop : List Nat) : Prop :=
  ∃ G b : Nat, 0 < G ∧ M ∣ G ∧ b ≡ a [MOD M] ∧
    (∀ h ∈ keep, (b+h).Coprime G) ∧
    ∀ e ∈ drop, ∃ p : Nat, p.Prime ∧ p ∣ G ∧ p ∣ b+e

theorem isolate (M a H : Nat) (hM : 0 < M) (keep : List Nat)
    (bounds : ∀ h ∈ keep, h ≤ H) (units : ∀ h ∈ keep, (a+h).Coprime M)
    (drop : List Nat) :
    (∀ e ∈ drop, e ≤ H ∧ e ∉ keep) → Isolated M a keep drop := by
  induction drop with
  | nil =>
    intro _
    exact ⟨M,a,hM,dvd_refl _,Nat.ModEq.rfl,units,by simp⟩
  | cons e es ih =>
    intro good
    have he := good e (by simp)
    obtain ⟨G,b,hG,old,base,usable,ruled⟩ :=
      ih (fun z hz => good z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (G+H+1)
    have hcop : G.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
      intro h
      have := Nat.le_of_dvd hG h
      omega)).symm
    obtain ⟨c,hc,hpmod⟩ := Nat.chineseRemainder hcop b (p-e)
    have block : c+e ≡ 0 [MOD p] := calc
      c+e ≡ (p-e)+e [MOD p] := hpmod.add_right e
      _ = p := by omega
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have gf : G ∣ G*p := dvd_mul_right _ _
    have pf : p ∣ G*p := dvd_mul_left _ _
    refine ⟨G*p,c,Nat.mul_pos hG hp.pos,dvd_trans old gf,(hc.of_dvd old).trans base,?_,?_⟩
    · intro h mem
      have u : (c+h).Coprime G := ((hc.add_right h).gcd_eq).trans (usable h mem)
      apply u.mul_right
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro divides
      have same := Nat.ModEq.add_left_cancel' c ((Nat.modEq_zero_iff_dvd.mpr divides).trans block.symm)
      change h%p=e%p at same
      have bound := bounds h mem
      rw [Nat.mod_eq_of_lt (show h<p by omega), Nat.mod_eq_of_lt (show e<p by omega)] at same
      exact he.2 (same ▸ mem)
    · intro d hd
      rcases List.mem_cons.mp hd with eqn | member
      · subst d
        exact ⟨p,hp,pf,Nat.modEq_zero_iff_dvd.mp block⟩
      · obtain ⟨q,prime,qG,qb⟩ := ruled d member
        exact ⟨q,prime,dvd_trans qG gf,((hc.add_right d).dvd_iff qG).mpr qb⟩

/-- Every kept offset individually occurs as prime arbitrarily far in the same refined class.
All dropped offsets are composite at each of the resulting inputs. -/
theorem retained_prime {G b : Nat} (pos : 0 < G) {h : Nat}
    (unit : (b+h).Coprime G) (drop : List Nat)
    (ruled : ∀ e ∈ drop, ∃ q : Nat, q.Prime ∧ q ∣ G ∧ q ∣ b+e) (B : Nat) :
    ∃ n > B, n ≡ b [MOD G] ∧ (n+h).Prime ∧ Odd (n+h) ∧
      ∀ e ∈ drop, ¬(n+e).Prime := by
  obtain ⟨p,big,hp,cp⟩ := Nat.forall_exists_prime_gt_and_modEq (B+G+h+2) pos.ne' unit
  have eqn : p-h+h=p := by omega
  have st : p-h ≡ b [MOD G] := Nat.ModEq.add_right_cancel' h (by rw [eqn]; exact cp)
  refine ⟨p-h,by omega,st,eqn.symm ▸ hp,?_,?_⟩
  · rw [eqn]
    exact hp.odd_of_ne_two (by omega)
  · intro e mem prime
    obtain ⟨q,hq,qG,div⟩ := ruled e mem
    have dq := ((st.add_right e).dvd_iff qG).mpr div
    have le := Nat.le_of_dvd pos qG
    have same := (prime.eq_one_or_self_of_dvd q dq).resolve_left hq.ne_one
    omega

end A154258.PrimeOffsets

#print axioms A154258.PrimeOffsets.isolate
#print axioms A154258.PrimeOffsets.retained_prime
