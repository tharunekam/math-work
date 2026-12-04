import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem finite_field_exact_root_count {K : Type*} [Field K] [Fintype K] (B : K[X]) :
    Set.ncard {x : K | B.eval x=0} =
      (EuclideanDomain.gcd (X^(Fintype.card K)-X) B).natDegree := by
  classical
  let A : K[X]:=X^(Fintype.card K)-X
  let G:=EuclideanDomain.gcd A B
  have ha : A≠0:=FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hdiv : G ∣ A:=EuclideanDomain.gcd_dvd_left A B
  have hg : G≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hdiv))
  have hs : A.Splits:=by
    change (X^(Fintype.card K)-X : K[X]).Splits
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,←Finset.card_def,
      Finset.card_univ,FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have hle:=Polynomial.roots.le_of_dvd ha hdiv
  change G.roots ≤ (X^(Fintype.card K)-X : K[X]).roots at hle
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  let S : Finset K:=⟨G.roots,Multiset.nodup_of_le hle Finset.univ.nodup⟩
  have eqs : {x : K | B.eval x=0}=(S:Set K) := by
    ext x
    change B.eval x=0 ↔ x∈G.roots
    rw [mem_roots hg]
    change B.eval x=0 ↔ G.eval x=0
    have ea : A.eval x=0:=by simp [A,FiniteField.pow_card]
    constructor
    · intro e
      dsimp [G]
      rw [EuclideanDomain.gcd_eq_gcd_ab,eval_add,eval_mul,eval_mul,ea,e,zero_mul,zero_mul,zero_add]
    · intro e
      obtain ⟨u,hu⟩:=EuclideanDomain.gcd_dvd_right A B
      change B=G*u at hu
      rw [hu,eval_mul,e,zero_mul]
  rw [eqs,Set.ncard_coe_finset]
  change G.roots.card=G.natDegree
  exact splits_iff_card_roots.mp (hs.of_dvd ha hdiv)

theorem finite_subfield_is_frobenius_fixed {u n : ℕ} (hu : 0 < u)
    (f : GaloisField 2 u →+* GaloisField 2 n) :
    Set.range f={x : GaloisField 2 n | x^(2^u)=x} := by
  classical
  let K:=GaloisField 2 u
  let L:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite _
  let _ : Fintype L:=Fintype.ofFinite _
  have hcard : Fintype.card K=2^u := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 u hu.ne'
  have hsub : Set.range f ⊆ {x:L | x^(2^u)=x} := by
    rintro _ ⟨x,rfl⟩
    change (f x)^(2^u)=f x
    rw [←map_pow,←hcard,FiniteField.pow_card]
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [Set.ncard_range_of_injective f.injective,GaloisField.card 2 u hu.ne']
  let P : L[X]:=X^(2^u)-X
  have hdeg : P.natDegree=2^u := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X,natDegree_X_pow];exact Nat.one_lt_two_pow hu.ne'),natDegree_X_pow]
  have hp : P≠0:=by intro e;rw [e,natDegree_zero] at hdeg;have := Nat.two_pow_pos u;omega
  have hset : {x:L | x^(2^u)=x}={x:L | P.eval x=0} := by ext x;simp [P]
  rw [hset,finite_field_exact_root_count]
  exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right (X^(Fintype.card L)-X) P) hp).trans_eq hdeg

theorem fiber_one_subfield_descent {u n d : ℕ} (hu : 0 < u)
    (f : GaloisField 2 u →+* GaloisField 2 n)
    (hh : ∀ x∈differenceFiber d (1:GaloisField 2 n) 1, x^(2^u)=x) :
    (differenceFiber d (1:GaloisField 2 n) 1).ncard =
      (differenceFiber d (1:GaloisField 2 u) 1).ncard := by
  have him : f '' differenceFiber d (1:GaloisField 2 u) 1=differenceFiber d 1 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (f y+1)^d+(f y)^d=1
      simpa only [map_add,map_pow,map_one] using congrArg f (show (y+1)^d+y^d=1 from hy)
    · intro h
      have hfix:=hh x h
      have hr : x∈Set.range f:=by rw [finite_subfield_is_frobenius_fixed hu f];exact hfix
      obtain ⟨y,rfl⟩:=hr
      refine ⟨y,?_,rfl⟩
      apply f.injective
      simpa only [map_add,map_pow,map_one] using (show (f y+1)^d+(f y)^d=1 from h)
  rw [←him,Set.ncard_image_of_injective _ f.injective]

end

section

open OMA.S_oeis_a401119

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

section



theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

end

end MathFleet.W23.A401119
