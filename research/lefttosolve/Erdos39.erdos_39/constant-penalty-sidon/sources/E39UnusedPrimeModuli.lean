import OctaveVolume
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace DenseSidon.MixedRadix.UnusedPrimeModuli
open Finset

noncomputable def coordinate (j : ℕ) : Nat.Primes := ⟨OctaveVolume.modulus j,(OctaveVolume.modulus_spec j).1⟩

private theorem coordinate_injective : Function.Injective coordinate := by
  have mono : StrictMono OctaveVolume.modulus := by
    intro i j lt
    exact (OctaveVolume.modulus_spec i).2.2.trans_lt
      ((Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j+1 by omega)).trans_lt
        (OctaveVolume.modulus_spec j).2.1)
  exact fun i j eq => mono.injective (congrArg Subtype.val eq)

abbrev Unused := (Set.range coordinate)ᶜ

private theorem coordinate_reciprocals : Summable (fun j : ℕ => 1/(OctaveVolume.modulus j:ℝ)) := by
  apply summable_geometric_two.of_nonneg_of_le (fun j => by positivity)
  intro j
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have bound : (2:ℕ)^j≤OctaveVolume.modulus j :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show j≤j+1 by omega)).trans
      (OctaveVolume.modulus_spec j).2.1.le
  exact_mod_cast bound

/-- The coordinate primes have geometrically summable reciprocals. The
remaining primes still have divergent reciprocal sum. -/
theorem unused_reciprocals :
    ¬Summable (fun p : Unused => 1/(p.1.val:ℝ)) := by
  intro outside
  let e := Equiv.ofInjective coordinate coordinate_injective
  let f : Nat.Primes → ℝ := fun p => 1/(p.val:ℝ)
  have inside : Summable (f ∘ ((↑) : Set.range coordinate → Nat.Primes)) :=
    (e.summable_iff).mp coordinate_reciprocals
  exact Nat.Primes.not_summable_one_div (inside.add_compl outside)

private def v (p : Unused) : ℕ := p.1.val
private def modulusOf (S : Finset Unused) : ℕ := ∏ p∈S,v p

private theorem mod_pos (S : Finset Unused) : 0<modulusOf S :=
  Finset.prod_pos fun p _ => p.1.2.pos

private theorem coprime_coordinates (S : Finset Unused) (j : ℕ) :
    Nat.Coprime (modulusOf S) (OctaveVolume.modulus j) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p _
  apply (Nat.coprime_primes p.1.2 (OctaveVolume.modulus_spec j).1).mpr
  intro e
  exact p.2 ⟨j,Subtype.ext e.symm⟩

private theorem totient_product (S : Finset Unused) :
    (modulusOf S).totient=∏ p∈S,(v p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | @insert p S hp ih =>
    have cop : Nat.Coprime (v p) (modulusOf S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply (Nat.coprime_primes p.1.2 r.1.2).mpr
      intro eq
      have same : p=r := Subtype.ext (Subtype.ext eq)
      exact hp (by simpa only [same] using hr)
    have ins : modulusOf (insert p S)=v p*modulusOf S := by simp [modulusOf,hp]
    have tp : (v p).totient = v p - 1 := Nat.totient_prime p.1.2
    rw [ins,Nat.totient_mul cop,tp,ih,Finset.prod_insert hp]

private theorem ratio_lower (S : Finset Unused) :
    1+∑ p∈S,(1/(v p:ℝ)) ≤ ∏ p∈S,((v p:ℝ)/((v p-1:ℕ):ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have two : 2≤v p := p.1.2.two_le
    have above : (1:ℝ)<(v p:ℝ) := by exact_mod_cast (show 1<v p by omega)
    have dpos : 0<(v p:ℝ)-1 := by linarith
    have cast : ((v p-1:ℕ):ℝ)=(v p:ℝ)-1 := by
      simp only [Nat.cast_sub (show 1≤v p by omega),Nat.cast_one]
    have factor : 1+1/(v p:ℝ)≤(v p:ℝ)/((v p-1:ℕ):ℝ) := by
      rw [cast]
      calc
        _ ≤ 1+1/((v p:ℝ)-1) := by
          linarith [one_div_le_one_div_of_le dpos (by linarith : (v p:ℝ)-1 ≤ (v p:ℝ))]
        _ = _ := by field_simp [ne_of_gt dpos] <;> ring
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    have s : 0≤∑ r∈S,(1/(v r:ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ (1+1/(v p:ℝ))*(1+∑ r∈S,(1/(v r:ℝ))) := by
        nlinarith [mul_nonneg (show 0≤1/(v p:ℝ) by positivity) s]
      _ ≤ _ := mul_le_mul factor ih (by linarith) (by positivity)

/-- There are moduli avoiding every coordinate prime with arbitrarily large
modulus-to-totient ratio. Both the modulus and its avoidance are uniform over
all later heights. -/
theorem arbitrary_unit_gain (K : ℝ) :
    ∃ M : ℕ, 0<M ∧ (∀ j, Nat.Coprime M (OctaveVolume.modulus j)) ∧ K*(M.totient:ℝ)<M := by
  classical
  have large : ∃ S : Finset Unused, K<∑ p∈S,(1/(v p:ℝ)) := by
    by_contra! h
    exact unused_reciprocals (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨S,large⟩ := large
  have ratio : (modulusOf S:ℝ)/((modulusOf S).totient:ℝ)=
      ∏ p∈S,((v p:ℝ)/((v p-1:ℕ):ℝ)) := by
    rw [totient_product,modulusOf]
    simp only [Nat.cast_prod,Finset.prod_div_distrib]
  have pos : (0:ℝ)<((modulusOf S).totient:ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (mod_pos S))
  refine ⟨modulusOf S,mod_pos S,coprime_coordinates S, (lt_div_iff₀ pos).mp ?_⟩
  rw [ratio]
  exact (show K<1+∑ p∈S,(1/(v p:ℝ)) by linarith).trans_le (ratio_lower S)

/-- For a cohort coprime to M, one residue retains at least its cardinality
divided by phi(M), using the same residue for all selected labels. -/
theorem heavy_unit_residue (S : Finset ℕ) {M : ℕ} (pos : 0<M)
    (unit : ∀ p∈S, Nat.Coprime M p) :
    ∃ t<M, Nat.Coprime M t ∧ S.card≤M.totient*(S.filter fun p => p%M=t).card := by
  classical
  let T := (Finset.range M).filter (Nat.Coprime M)
  have card : T.card=M.totient := rfl
  have ne : T.Nonempty := Finset.card_pos.mp (by rw [card]; exact Nat.totient_pos.mpr pos)
  let w (t : ℕ) := (S.filter fun p => p%M=t).card
  obtain ⟨t,ht,heaviest⟩ := Finset.exists_max_image T w ne
  have image : ∀ p∈S,p%M∈T := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    change Nat.gcd M (p%M)=1
    rw [Nat.gcd_comm M (p%M),←Nat.gcd_rec M p]
    exact unit p hp
  have total : S.card=∑ t∈T,w t := Finset.card_eq_sum_card_fiberwise (f:=fun p => p%M) image
  obtain ⟨before,co⟩ := Finset.mem_filter.mp ht
  refine ⟨t,Finset.mem_range.mp before,co,?_⟩
  calc
    _ = ∑ r∈T,w r := total
    _ ≤ ∑ _r∈T,w t := Finset.sum_le_sum heaviest
    _ = M.totient*w t := by simp [card]

end DenseSidon.MixedRadix.UnusedPrimeModuli
#print axioms DenseSidon.MixedRadix.UnusedPrimeModuli.unused_reciprocals
#print axioms DenseSidon.MixedRadix.UnusedPrimeModuli.arbitrary_unit_gain
#print axioms DenseSidon.MixedRadix.UnusedPrimeModuli.heavy_unit_residue
