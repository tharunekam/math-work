import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OppositeFiniteBase
import FleetResearch.W23.A401119.OppositeTraceAlgebra
import FleetResearch.W23.A401119.OppositeProjectiveFiber
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_trace_fiber_le_diffUnif {m : ℕ} (hm : 0 < m) (k : ℕ)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] (b : GaloisField 2 m) :
    (Finset.univ.filter (fun T : GaloisField 2 m =>
      oppositeTraceMap (iterateFrobenius (GaloisField 2 m) 2 k) T=b)).card ≤ diffUnif (2*m) (2^m+2^k+1) := by
  classical
  rw [two_mul]
  let K := GaloisField 2 m
  let E := GaloisField 2 (m+m)
  let _ : Fintype E := Fintype.ofFinite _
  let q := 2^m
  let e := 2^m+2^k+1
  let F := iterateFrobenius E 2 k
  let Q := iterateFrobenius E 2 m
  let F0 := iterateFrobenius K 2 k
  obtain ⟨z,hz⟩ := norm_eight_exists_trace_one hm
  obtain ⟨ι⟩ := galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  let S := Finset.univ.filter (fun T : K => oppositeTraceMap F0 T=b)
  let X := fun p : K×K => ι p.1*z+ι p.2
  let A := (S×ˢ (Finset.univ : Finset K)).image X
  let B := Finset.univ.filter (fun y : E => y+Q y=ι b)
  let D := oppositeDerivative F Q
  have hcard : Fintype.card K=q := by simpa only [K,q,Nat.card_eq_fintype_card] using GaloisField.card 2 m hm.ne'
  have fix (t : K) : Q (ι t)=ι t := by
    change (ι t : E)^q=ι t
    rw [←map_pow,←hcard,FiniteField.pow_card]
  have ht (p : K×K) : X p+Q (X p)=ι p.1 := by
    dsimp only [X]
    rw [map_add,map_mul,fix,fix,show Q z=z+1 from hz]
    linear_combination CharTwo.add_self_eq_zero (ι p.1*z+ι p.2)
  have hi : Function.Injective X := by
    intro p v h
    have hT : p.1=v.1 := ι.injective ((ht p).symm.trans ((congrArg (fun x => x+Q x) h).trans (ht v)))
    apply Prod.ext hT
    apply ι.injective
    change ι p.1*z+ι p.2=ι v.1*z+ι v.2 at h
    rw [hT] at h
    exact add_left_cancel h
  have hA : A.card=S.card*q := by rw [Finset.card_image_of_injective _ hi,Finset.card_product,Finset.card_univ,hcard]
  have hB : B.card ≤ q := opposite_trace_output_card q (Nat.one_lt_two_pow hm.ne') (ι b)
  have hh (x : E) : Q (Q x)=x := by
    change (x^(2^m))^(2^m)=x
    rw [←pow_mul,←pow_add,←GaloisField.card 2 (m+m) (by omega),Nat.card_eq_fintype_card,FiniteField.pow_card]
  have hcomm (x : E) : Q (F x)=F (Q x) := by
    change (x^(2^k))^(2^m)=(x^(2^m))^(2^k)
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hmap : ∀ x ∈ A,D x ∈ B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change oppositeDerivative F Q (X p)+Q (oppositeDerivative F Q (X p))=ι b
    rw [opposite_derivative_trace F Q _ (hh _) (hcomm _),ht]
    have h := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    change oppositeTraceMap F0 p.1=b at h
    change (ι p.1+1)*(ι p.1)^(2^k)=ι b
    simpa only [oppositeTraceMap,iterateFrobenius_def,map_mul,map_pow,map_add,map_one] using congrArg ι h
  have hf (y : E) : (A.filter (fun x => D x=y)).card ≤ diffUnif (m+m) e := by
    let W := A.filter (fun x => D x=y)
    have sub : (W:Set E) ⊆ differenceFiber e (1:E) y := by
      intro x hx
      have hw := (Finset.mem_filter.mp (show x ∈ W from hx)).2
      change (x+1)^e+x^e=y
      rw [←opposite_actual_derivative k m]
      exact hw
    calc
      _=(W:Set E).ncard := (Set.ncard_coe_finset W).symm
      _≤_ := (Set.ncard_le_ncard sub).trans (ncard_differenceFiber_le_diffUnif (m+m) e 1 y one_ne_zero)
  have hbnd : S.card*q ≤ diffUnif (m+m) e*q := calc
    _=A.card := hA.symm
    _=∑ y ∈ B,(A.filter (fun x => D x=y)).card := Finset.card_eq_sum_card_fiberwise hmap
    _≤∑ _y ∈ B,diffUnif (m+m) e := Finset.sum_le_sum (fun y _ => hf y)
    _=B.card*diffUnif (m+m) e := by simp
    _≤_ := by rw [Nat.mul_comm (diffUnif (m+m) e) q]; exact Nat.mul_le_mul_right _ hB
  exact (Nat.le_of_mul_le_mul_right hbnd (Nat.two_pow_pos _))

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_cubic_uniformity_lower {m k g : ℕ} (hm : 0 < m) (hg : 0 < g)
    (hgm : g∣m) (hgk : g∣k) (hn : ¬m ∣ k+k) :
    2^g+1 ≤ diffUnif (2*m) (2^m+2^k+1) := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  obtain ⟨b,hb⟩ := opposite_large_trace_fiber hm hg hgm hgk hn
  exact hb.trans (opposite_trace_fiber_le_diffUnif hm k b)

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_cubic_excluded {m k g : ℕ} (hm : 0 < m) (hg : 2 ≤ g)
    (hgm : g∣m) (hgk : g∣k) (hn : ¬m ∣ k+k) :
    4 < diffUnif (2*m) (2^m+2^k+1) := by
  have h := opposite_cubic_uniformity_lower hm (by omega) hgm hgk hn
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hg
  omega

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_cubic_gcd_exclusion {m k : ℕ} (hm : 0 < m) (hg : 2 ≤ Nat.gcd m k)
    (hr : 2 < m / Nat.gcd m k) :
    2^(Nat.gcd m k)+1 ≤ diffUnif (2*m) (2^m+2^k+1) ∧
      4 < diffUnif (2*m) (2^m+2^k+1) := by
  have hn := opposite_not_dvd_twice_of_quotient hm hr
  exact ⟨opposite_cubic_uniformity_lower hm (by omega) (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k) hn,
    opposite_cubic_excluded hm hg (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k) hn⟩

end

end MathFleet.W23.A401119
