/- SPDX-License-Identifier: Apache-2.0
Four arbitrary sorted Cantor normal form blocks force an edge in every
full subset of the canonical ordinal, in a single triangle-free graph.
-/
import W19ChainStage
import W19RelativeTop
import W19FourSummands
import W19CountableDownlift
namespace W19FourBlockNegative
open Ordinal Cardinal W19FourBlockParameters W19RelativeTree W19RelativeLayer
open W19FourLevelExtraction W19OrdinalFrontier
universe u

theorem negative_lift (p a b c : Ordinal.{0}) (hp : p.card≤ℵ₀) (ha : a.card≤ℵ₀)
    (hb : b.card≤ℵ₀) (hc : c.card≤ℵ₀) (hba : b≤a) (hcb : c≤b) (hap : ω^a≤p) :
    ¬ Ramsey ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (p+ω^a+ω^b+ω^c)) := by
  obtain ⟨P,Q,R⟩ := chain10 _ _ _ _ hap hba hcb
  obtain ⟨e,he⟩ := initial p hp
  have h0 : typeLT (W19SuffixBudget.Input p)=A p := by simp [A,W19SuffixBudget.rank,W19SuffixBudget.expn]
  have he0 : budget m1 e ((ω : Ordinal.{0})^(10 : Ordinal.{0})) := by
    have eq : ((10 : ℕ) : Ordinal.{0})=10 := by norm_num
    simpa only [←Ordinal.opow_natCast,eq] using he
  obtain ⟨t1,h1,B1⟩ := W19ChainStage.stage _ _ _ P ha h0 m1 e he0
  rw [←threshold_eq] at B1
  obtain ⟨t2,h2,B2⟩ := W19ChainStage.stage _ _ _ Q hb h1 m2 (encode e t1) B1
  rw [←threshold_eq] at B2
  obtain ⟨f,h3,small,B3⟩ := W19ChainStage.top _ _ _ R hc h2 m3 (encode (encode e t1) t2) B2
  let q := p+ω^a+ω^b
  have lp : 0<(A q)^(10 : ℕ) := pow_pos (zero_lt_one.trans (bigA q)) _
  have lh : (A q)^(10 : ℕ) < A (q+ω^c) := (finite_power_lt q c 10).trans_eq (output_eq q c)
  have pp : IsPrincipal (·+·) ((A q)^(10 : ℕ)) := by
    rw [←threshold_eq]; exact Ordinal.isPrincipal_add_omega0_opow _
  exact W19RelativeTop.negative _ h3 _ _ lp lh pp B3 small

theorem negative (p a b c : Ordinal.{u}) (hp : p.card≤ℵ₀) (ha : a.card≤ℵ₀)
    (hb : b.card≤ℵ₀) (hc : c.card≤ℵ₀) (hba : b≤a) (hcb : c≤b) (hap : ω^a≤p) :
    ¬ Ramsey ((ω : Ordinal.{u}) ^ (p+ω^a+ω^b+ω^c)) := by
  obtain ⟨p,smallp,rfl⟩ := W19CountableDownlift.exists_small p hp
  obtain ⟨a,smalla,rfl⟩ := W19CountableDownlift.exists_small a ha
  obtain ⟨b,smallb,rfl⟩ := W19CountableDownlift.exists_small b hb
  obtain ⟨c,smallc,rfl⟩ := W19CountableDownlift.exists_small c hc
  have h₁ : b≤a := Ordinal.lift_le.mp hba
  have h₂ : c≤b := Ordinal.lift_le.mp hcb
  have h₃ : ω^a≤p := Ordinal.lift_le.mp (by rwa [W19CountableLevelInterface.lift_omega_opow])
  simpa only [Ordinal.lift_add,W19CountableLevelInterface.lift_omega_opow] using
    negative_lift.{u} p a b c smallp smalla smallb smallc h₁ h₂ h₃

theorem countable_ClassE_negative (β : Ordinal.{u}) (hb : β.card≤ℵ₀) (hE : ClassE β) : ¬ Ramsey β :=
  W19FourSummands.classE_of_four_blocks negative β hb hE
end W19FourBlockNegative
