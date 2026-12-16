/-
The cyclotomic-root argument specializes Riccardo Brasca's Mathlib proof in
Mathlib.NumberTheory.PrimesCongruentOne (Apache License 2.0, copyright 2020).
It retains the explicit upper bound given by the order of the selected base.
-/
import Mathlib.NumberTheory.Chebyshev
import SierpinskiFamilyObstruction

namespace SierpinskiQuantitativeEscape

open Polynomial

/-- A prime with multiplicative order M is available below M^M. -/
theorem small_prime_congruent_one {M : Nat} (size : 1<M) :
    ∃ p : Nat, p.Prime ∧ M<p ∧ p≤M^M ∧ Nat.ModEq M p 1 := by
  let value := (eval (M : ℤ) (cyclotomic M ℤ)).natAbs
  have value_large : 1<value := by
    have h := sub_one_lt_natAbs_cyclotomic_eval size (show M≠1 by omega)
    change 1 < (eval (M : ℤ) (cyclotomic M ℤ)).natAbs
    omega
  let p := value.minFac
  have prime : Fact p.Prime := ⟨Nat.minFac_prime value_large.ne'⟩
  have root : IsRoot (cyclotomic M (ZMod p)) (Nat.castRingHom (ZMod p) M) := by
    have compat : ((M : ℤ) : ZMod p) = ↑(Int.castRingHom (ZMod p) M) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int M (ZMod p), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, compat, eval₂_hom, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact mod_cast Nat.minFac_dvd value
  have not_dvd : ¬p ∣ M :=
    prime.out.coprime_iff_not_dvd.1 (coprime_of_root_cyclotomic (by omega : 0<M) root).symm
  letI : NeZero (M : ZMod p) := NeZero.of_not_dvd (ZMod p) not_dvd
  have order : M=orderOf (M : ZMod p) := (isRoot_cyclotomic_iff.mp root).eq_orderOf
  have ord_dvd := ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff (ZMod p) p M).1 not_dvd)
  rw [←order] at ord_dvd
  have p_large : M<p := by
    have ptwo := prime.out.two_le
    have h := Nat.le_of_dvd (by omega : 0<p-1) ord_dvd
    omega
  have power : (M : ZMod p)^M=1 := by
    simpa only [←order] using pow_orderOf_eq_one (M : ZMod p)
  have remainder : Nat.ModEq p (M^M) 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using power)
  have grow : M≤M^M := Nat.le_self_pow (by omega) M
  have cap := Nat.le_of_dvd (by omega : 0<M^M-1) remainder.symm.dvd'
  exact ⟨p,prime.out,p_large,by omega,((Nat.modEq_iff_dvd' prime.out.pos).mpr ord_dvd).symm⟩

private theorem modulus_contains {B n : Nat} (hn : 0<n) (small : n≤B) : n ∣ Nat.lcmUpto B := by
  change n ∣ (Finset.Icc 1 B).lcm id
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn,small⟩)

/-- Uniform upper bound on the prime size, expressed with the second Chebyshev function. -/
theorem loglog_cap {B p : Nat} (hB : 1<B) (hp : 1<p)
    (bound : p≤(Nat.lcmUpto B)^Nat.lcmUpto B) :
    Real.log (Real.log p) ≤ Chebyshev.psi B + Real.log (Chebyshev.psi B) := by
  let M := Nat.lcmUpto B
  have hM : 1<M := lt_of_lt_of_le hB
    (Nat.le_of_dvd (Nat.lcmUpto_pos B) (modulus_contains (n:=B) (by omega) (le_refl B)))
  have m : (1 : ℝ)<M := by exact_mod_cast hM
  have prime_large : (1 : ℝ)<p := by exact_mod_cast hp
  have castBound : (p : ℝ) ≤ (M:ℝ)^M := by exact_mod_cast bound
  have lg : Real.log p ≤ (M:ℝ)*Real.log M := by
    calc
      Real.log p ≤ Real.log ((M:ℝ)^M) := Real.log_le_log (by positivity) castBound
      _ = _ := Real.log_pow _ _
  have ll := Real.log_le_log (Real.log_pos prime_large) lg
  rw [Real.log_mul (by positivity : (M:ℝ)≠0) (Real.log_pos m).ne'] at ll
  simpa only [Chebyshev.psi_eq_log_lcmUpto,M] using ll

/-- Every bounded-width scheme misses a masked prime with a controlled double logarithm. -/
theorem size_controlled_escape (B : Nat) (large : 278460≤B) :
    ∃ p : Nat, p.Prime ∧ B<p ∧ p≤(Nat.lcmUpto B)^Nat.lcmUpto B ∧ p%278460=1 ∧
      SierpinskiFamilyObstruction.masks.all (fun t => t.2.testBit (p%t.1))=true ∧
      Real.log (Real.log p) ≤ Chebyshev.psi B + Real.log (Chebyshev.psi B) ∧
      ∀ a d f : Nat, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f → B<5*a*d := by
  have high : B ≤ Nat.lcmUpto B :=
    Nat.le_of_dvd (Nat.lcmUpto_pos B) (modulus_contains (by omega) (le_refl B))
  obtain ⟨p,prime,big,cap,res⟩ := small_prime_congruent_one (by omega : 1<Nat.lcmUpto B)
  have localEq (n : Nat) (pos : 0<n) (small : n≤B) : Nat.ModEq n p 1 :=
    res.of_dvd (modulus_contains pos small)
  have rest (n : Nat) (pos : 1<n) (small : n≤B) : p%n=1 := by
    have h : p%n=1%n := localEq n (by omega) small
    rwa [Nat.mod_eq_of_lt pos] at h
  refine ⟨p,prime,by omega,cap,rest _ (by decide) large,?_,loglog_cap (by omega) prime.one_lt cap,?_⟩
  · have mark : SierpinskiFamilyObstruction.masks.all
        (fun t => decide (1<t.1 ∧ t.1≤127) && t.2.testBit 1)=true := by decide +kernel
    apply List.all_eq_true.mpr
    intro t member
    obtain ⟨bits,atOne⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp mark t member)
    obtain ⟨positive,bounded⟩ := of_decide_eq_true bits
    rwa [rest t.1 positive (by omega)]
  · intro a d f ha hd factor hit
    by_contra! narrow
    have cong := localEq (5*a*d) (by positivity) narrow
    exact SierpinskiFamilyObstruction.unit_obstruction ha hd factor
      (((cong.add_right f).dvd_iff (dvd_refl _)).mp hit)

/-- Along arbitrarily large registered-mask primes, every fitting width dominates
the indicated explicit multiple of the double logarithm. -/
theorem infinitely_often_loglog_width (threshold : Nat) :
    ∃ p : Nat, p.Prime ∧ threshold<p ∧ p%278460=1 ∧
      SierpinskiFamilyObstruction.masks.all (fun t => t.2.testBit (p%t.1))=true ∧
      ∀ a d f : Nat, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f →
        Real.log (Real.log p) < 2*(Real.log 4+4)*(5*a*d : Nat) := by
  let B := max 278460 threshold
  obtain ⟨p,hp,above,_,base,masks,logarithm,escape⟩ := size_controlled_escape B (le_max_left _ _)
  have hB : threshold≤B := le_max_right _ _
  refine ⟨p,hp,by omega,base,masks,?_⟩
  intro a d f ha hd factor hit
  have width : (B:ℝ)<(5*a*d : Nat) := by exact_mod_cast escape a d f ha hd factor hit
  have cheb := Chebyshev.psi_le_const_mul_self (by positivity : 0≤(B:ℝ))
  have two : 1<B := by
    have atLeast : 278460≤B := le_max_left _ _
    omega
  have lm : 1<Nat.lcmUpto B := lt_of_lt_of_le two
    (Nat.le_of_dvd (Nat.lcmUpto_pos B) (modulus_contains (n:=B) (by omega) (le_refl B)))
  have psiPos : 0<Chebyshev.psi B := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    exact Real.log_pos (by exact_mod_cast lm)
  have lg := Real.log_le_sub_one_of_pos psiPos
  have cpos : 0<2*(Real.log 4+4) := by positivity
  have bigger := mul_lt_mul_of_pos_left width cpos
  nlinarith only [cheb,lg,logarithm,bigger]

#print axioms small_prime_congruent_one
#print axioms loglog_cap
#print axioms size_controlled_escape
#print axioms infinitely_often_loglog_width
end SierpinskiQuantitativeEscape
