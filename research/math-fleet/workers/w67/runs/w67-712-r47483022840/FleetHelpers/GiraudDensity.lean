import FleetHelpers.GiraudLabels
import FleetHelpers.ColourAveraging
import FleetHelpers.BlowupCount
import FleetHelpers.Density

/-! Giraud's 11/16 construction for forbidden five-vertex cliques in a 4-graph. -/

namespace FleetHelpers.GiraudDensity

open Finset Filter FleetHelpers.GiraudLocal FleetHelpers.GiraudLabels FleetHelpers.Erdos712

def skip (t : Fin 5) (i : Fin 4) : Fin 5 :=
  ⟨if i.val < t.val then i.val else i.val+1,by split <;> omega⟩

theorem skip_injective : ∀ t : Fin 5, Function.Injective (skip t) := by decide

def omitVertex (t : Fin 5) : Fin 4 ↪ Fin 5 := ⟨skip t,skip_injective t⟩

theorem cover {V : Type*} [DecidableEq V] (φ : Label V → Bool) (S : Finset V) (sz : S.card = 5) :
    ∃ E ∈ S.powersetCard 4, Bad φ E := by
  obtain ⟨f,hf⟩ := enumerate S sz
  let g (t : Fin 5) := (omitVertex t).trans f
  let c (i : Fin 5) := φ (.inl (f i))
  let z (i j : Fin 5) := φ (.inr {f i,f j})
  obtain ⟨t,yes⟩ : ∃ t : Fin 5, value φ (g t) = true := by
    have h := cover5 (c 0) (c 1) (c 2) (c 3) (c 4)
      (z 0 1) (z 0 2) (z 0 3) (z 0 4) (z 1 2) (z 1 3) (z 1 4) (z 2 3) (z 2 4) (z 3 4)
    rcases h with h|h|h|h|h
    · exact ⟨4,h⟩
    · exact ⟨3,h⟩
    · exact ⟨2,h⟩
    · exact ⟨1,h⟩
    · exact ⟨0,h⟩
  refine ⟨univ.map (g t),mem_powersetCard.mpr ⟨?_,by simp⟩,⟨g t,rfl,yes⟩⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  rw [← hf]
  exact mem_map.mpr ⟨omitVertex t i,mem_univ _,rfl⟩

theorem columns {n : ℕ} (E : Finset (Fin n)) (sz : E.card = 4) :
    16*(@Finset.filter _ (fun φ : Label (Fin n) → Bool => Bad φ E)
      (fun _ => Classical.propDecidable _) univ).card ≤ 5*Fintype.card (Label (Fin n) → Bool) := by
  classical
  obtain ⟨f,rfl⟩ := enumerate E sz
  have eq : (univ.filter (fun φ : Label (Fin n) → Bool => Bad φ (univ.map f))) =
      univ.filter (fun φ : Label (Fin n) → Bool => local4 (fun i => φ (coordinates f i)) = true) := by
    ext φ
    simp only [mem_filter,mem_univ,true_and,bad_iff,value_restriction]
  rw [eq]
  have h := FleetHelpers.RandomRestriction.restriction_count (coordinates f) (fun u => local4 u = true)
  have cards : Fintype.card (Fin 10 → Bool) = 1024 := by simp
  rw [missing_count,cards] at h
  omega

theorem finite (n : ℕ) :
    11*n.choose 4 ≤ 16*Hypergraph.cliqueExtremalNumber n 4 5 := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard 4
  have rows (φ : Label (Fin n) → Bool) :
      (T.filter fun e => ¬ Bad φ e).card ≤ Hypergraph.cliqueExtremalNumber n 4 5 := by
    let H := T.filter fun e => ¬ Bad φ e
    have hu : H.IsUniform 4 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
    have hf : ¬ H.ContainsCompleteHypergraph 4 5 := by
      rintro ⟨S,hs,full⟩
      obtain ⟨E,he,absent⟩ := cover φ S hs
      exact (mem_filter.mp (full he)).2 absent
    exact FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) H hu hf
  have h := FleetHelpers.ColourAveraging.packing_bound T Bad 16 5 _ rows
    (fun E he => columns E (mem_powersetCard.mp he).2)
  simp only [T,card_powersetCard,card_univ,Fintype.card_fin] at h
  omega

theorem giraud {d : ℝ} (hd : HasDensity 5 4 d) : 11/16 ≤ d := by
  apply le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have h : 11*(n.choose 4 : ℝ) ≤ 16*(Hypergraph.cliqueExtremalNumber n 4 5 : ℝ) := by
    exact_mod_cast finite n
  linarith

end FleetHelpers.GiraudDensity
