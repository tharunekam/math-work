/- SPDX-License-Identifier: Apache-2.0
Exact ordinal parameters for the three successive physical alphabets
above a nonempty residual prefix. The inequalities allow equal
consecutive CNF terms; the capacity estimate holds through the top rank.
-/
import W19RelativeThreshold
import W19TransfiniteLayers
namespace W19FourBlockParameters
open Ordinal Cardinal Order W19FreedomBounds
universe u

noncomputable abbrev A (p : Ordinal.{u}) : Ordinal.{u} := (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ p)
noncomputable abbrev cap (t : Ordinal.{u}) : Ordinal.{u} := A t
noncomputable abbrev betaExp (d : Ordinal.{u}) (K : ℕ) : Ordinal.{u} := (ω ^ d) * (K : Ordinal.{u})

theorem block_pos (t : Ordinal.{u}) : 0 < (ω : Ordinal.{u}) ^ t :=
  Ordinal.opow_pos t Ordinal.omega0_pos

theorem bigA (p : Ordinal.{u}) : 1 < A p :=
  Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,(block_pos p).ne'⟩

theorem omega_le_A (p : Ordinal.{u}) : ω ≤ A p := by
  have h : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) ≤ A p :=
    (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr (one_le_iff_pos.mpr (block_pos p))
  simpa only [Ordinal.opow_one] using h

theorem A_countable {p : Ordinal.{u}} (hp : p.card≤ℵ₀) : (A p).card≤ℵ₀ :=
  (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hp)

theorem cap_countable {t : Ordinal.{u}} (ht : t.card≤ℵ₀) : (cap t).card≤ℵ₀ := A_countable ht

theorem extend_countable {p t : Ordinal.{u}} (hp : p.card≤ℵ₀) (ht : t.card≤ℵ₀) :
    (p + ω^t).card≤ℵ₀ :=
  W19TransfiniteLayers.countable_add hp ((W19OrdinalFrontier.countable_omega_power_iff _).mpr ht)

theorem cap_limit (t : Ordinal.{u}) : IsSuccLimit (cap t) :=
  Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (block_pos t).ne'

theorem finite_lt_cap (t : Ordinal.{u}) (K : ℕ) : (K : Ordinal.{u})<cap t :=
  (Ordinal.natCast_lt_omega0 K).trans_le (omega_le_A t)

theorem finite_power_lt (p t : Ordinal.{u}) (K : ℕ) : (A p)^K < (A p)^(cap t) := by
  rw [← Ordinal.opow_natCast]
  exact (Ordinal.opow_lt_opow_iff_right (bigA p)).mpr (finite_lt_cap t K)

theorem output_eq (p t : Ordinal.{u}) : (A p)^(cap t)=A (p+ω^t) := by
  change ((ω : Ordinal.{u})^(ω^p))^(ω^(ω^t))=ω^(ω^(p+ω^t))
  rw [← Ordinal.opow_mul,← Ordinal.opow_add]

theorem threshold_eq (d : Ordinal.{u}) (K : ℕ) : (ω : Ordinal.{u})^(betaExp d K)=(A d)^K :=
  (omegaPower_natPow (ω^d) K).symm

structure Step (p t b : Ordinal.{u}) : Prop where
  big : 1<A p
  omega_lt : ω<(ω : Ordinal.{u})^b
  threshold_lt : (ω : Ordinal.{u})^b<A p
  principal : IsPrincipal (·*·) (A p)
  capacity : ∀ r≤cap t, ((ω : Ordinal.{u})^b)^(2*r)≤A p
  output : (A p)^(cap t)=A (p+ω^t)

/-- One preceding general block suffices if it can absorb the current
block after the lower prefix d. At equality the rank-bound capacity can
equal the alphabet, but the finite threshold itself is strictly smaller. -/
theorem generalStep (d p t : Ordinal.{u}) (K : ℕ) (hk : 2≤K) (fit : d+ω^t≤p) :
    Step p t (betaExp d K) := by
  have block_one : 1≤(ω : Ordinal.{u})^t := one_le_iff_pos.mpr (block_pos t)
  have before : d+1≤p := (add_le_add_right block_one d).trans fit
  have finite_width : betaExp d K < (ω : Ordinal.{u})^p := by
    calc
      betaExp d K < (ω : Ordinal.{u})^d*ω :=
        mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 K) (block_pos d)
      _ = (ω : Ordinal.{u})^(d+1) := by rw [Ordinal.opow_add,Ordinal.opow_one]
      _ ≤ (ω : Ordinal.{u})^p := (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr before
  have grow : (A d)^1<(A d)^K := natPow_lt_natPow (bigA d) (by omega)
  refine ⟨bigA p,?_,(Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr finite_width,
    Ordinal.isPrincipal_mul_omega0_opow_opow p,?_,output_eq p t⟩
  · rw [threshold_eq]
    exact (omega_le_A d).trans_lt (by simpa only [pow_one] using grow)
  · intro r hr
    rw [threshold_eq]
    exact W19RelativeThreshold.bounded d (ω^t) p r K (by omega) (block_pos t) hr fit

theorem firstStep (p a : Ordinal.{u}) (K : ℕ) (hk : 2≤K) (ha : ω^a≤p) :
    Step p a (K : Ordinal.{u}) := by
  simpa only [betaExp,Ordinal.opow_zero,one_mul] using
    generalStep 0 p a K hk (by simpa only [zero_add] using ha)

theorem secondStep (p a b : Ordinal.{u}) (K : ℕ) (hk : 2≤K) (hba : b≤a) :
    Step (p+ω^a) b (betaExp p K) :=
  generalStep p _ b K hk (add_le_add_right
    ((Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).mpr hba) p)

theorem thirdStep (p a b c : Ordinal.{u}) (K : ℕ) (hk : 2≤K) (hcb : c≤b) :
    Step ((p+ω^a)+ω^b) c (betaExp (p+ω^a) K) := secondStep (p+ω^a) b c K hk hcb

theorem chain10 (p a b c : Ordinal.{u}) (ha : ω^a≤p) (hba : b≤a) (hcb : c≤b) :
    Step p a 10 ∧ Step (p+ω^a) b (betaExp p 10) ∧
      Step ((p+ω^a)+ω^b) c (betaExp (p+ω^a) 10) :=
  ⟨firstStep p a 10 (by decide) ha,secondStep p a b 10 (by decide) hba,
    thirdStep p a b c 10 (by decide) hcb⟩

end W19FourBlockParameters
