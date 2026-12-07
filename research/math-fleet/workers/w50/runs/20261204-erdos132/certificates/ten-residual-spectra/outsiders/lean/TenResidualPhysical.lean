import DecodeResidual004
import DecodeResidual008
import DecodeResidual014
import DecodeResidual019
import DecodeResidual020
import DecodeResidual025
import DecodeResidual037
import DecodeResidual060
import DecodeResidual062
import DecodeResidual063
import DecodeResidual066
import DecodeResidual068
import DecodeResidual076
import DecodeResidual095
import DecodeResidual123
import DecodeResidual139
import DecodeResidual153
import DecodeResidual174
import DecodeResidual219
import DecodeResidual226
import OddRareMass

namespace Erdos132.TenMeasuredCarriers
open Erdos132.PlanarGram (Plane)
open Erdos132.CollinearPalette (lengths)
open Erdos132.TenUnivariate (Packet residual)
open Erdos132.PhysicalPrimaryCatalogue (Measured)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

theorem all_word_decoders {e : ℕ × Packet} (inside : e∈residual) :
    (e.2.base.palette=5 ∨ e.2.base.palette=6) ∧ Decodes e.2 := by
  simp only [residual,List.mem_cons,List.mem_singleton] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,decode004⟩
  · exact ⟨by decide,decode008⟩
  · exact ⟨by decide,decode014⟩
  · exact ⟨by decide,decode019⟩
  · exact ⟨by decide,decode020⟩
  · exact ⟨by decide,decode025⟩
  · exact ⟨by decide,decode037⟩
  · exact ⟨by decide,decode060⟩
  · exact ⟨by decide,decode062⟩
  · exact ⟨by decide,decode063⟩
  · exact ⟨by decide,decode066⟩
  · exact ⟨by decide,decode068⟩
  · exact ⟨by decide,decode076⟩
  · exact ⟨by decide,decode095⟩
  · exact ⟨by decide,decode123⟩
  · exact ⟨by decide,decode139⟩
  · exact ⟨by decide,decode153⟩
  · exact ⟨by decide,decode174⟩
  · exact ⟨by decide,decode219⟩
  · exact ⟨by decide,decode226⟩

/-- The 45 observed squared-distance equalities determine the relevant field and
chart. The ambient configuration is otherwise arbitrary. -/
theorem physical_word {original : ℕ} {s : Packet} (entry : (original,s)∈residual)
    (A B : Finset Plane) (sub : B⊆A) (large : 10<A.card) (few : (lengths A).card≤7)
    (q : Fin 10 ≃ B) (shape : @Measured 10 s.base.palette ⟨s.palette_pos.ne'⟩ B q s.base.word) :
    A.card≤14 ∧ 5≤(rareDistances A).card :=
  from_word entry (all_word_decoders entry).2 (all_word_decoders entry).1 A B sub large few q shape

theorem many_labels (A : Finset Plane) (lo : 11≤A.card) (hi : A.card≤15)
    (many : 8≤(lengths A).card) :
    (A.card≤12 → 4≤(rareDistances A).card) ∧
    (A.card≤14 → 3≤(rareDistances A).card) ∧ 2≤(rareDistances A).card := by
  classical
  let n:=A.card
  let D:=lengths A
  let R:=rareDistances A
  have incl : R⊆D := Finset.filter_subset _ _
  have partition := Finset.card_sdiff_add_card_eq_card incl
  let mass:=∑ d∈R,pairMultiplicity A d
  have paid : R.card≤mass := by
    calc
      R.card=∑ _d∈R,1 := by simp
      _ ≤ mass := Finset.sum_le_sum (fun d hd=>(Finset.mem_filter.mp hd).2.1)
  have budget:=Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(n+1)*(D \ R).card+2*mass≤n*(n-1) at budget
  change 8≤D.card at many
  change (n≤12→4≤R.card) ∧ (n≤14→3≤R.card) ∧ 2≤R.card
  have casesN : n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 := by dsimp [n]; omega
  rcases casesN with h|h|h|h|h <;> rw [h] at budget ⊢ <;> norm_num at budget ⊢ <;> omega

/-- These small-size conclusions carry no assumption on the number of distances
in the ambient plane configuration. -/
theorem no_palette_limit {original : ℕ} {s : Packet} (entry : (original,s)∈residual)
    (A B : Finset Plane) (sub : B⊆A) (lo : 11≤A.card) (hi : A.card≤15)
    (q : Fin 10 ≃ B) (shape : @Measured 10 s.base.palette ⟨s.palette_pos.ne'⟩ B q s.base.word) :
    (A.card≤12 → 4≤(rareDistances A).card) ∧
    (A.card≤14 → 3≤(rareDistances A).card) ∧ 2≤(rareDistances A).card := by
  by_cases width : (lengths A).card≤7
  · have rare := (physical_word entry A B sub (by omega) width q shape).2
    omega
  · exact many_labels A lo hi (by omega)

#print axioms all_word_decoders
#print axioms physical_word
#print axioms no_palette_limit
end Erdos132.TenMeasuredCarriers
