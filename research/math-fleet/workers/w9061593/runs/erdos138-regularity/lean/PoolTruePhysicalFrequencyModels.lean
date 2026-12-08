import TranslateTrueGeneratorModels
import TruePhysicalChartPackage

open scoped BigOperators
open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

noncomputable def physicalFrequencyModel {n p : ℕ} [Fact p.Prime]
    (o : Fin (n+1) → ZMod p)
    (s : Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)) :
    Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → ZMod p) :=
  (s.1.image (fun h => o+h),fun x => AddChar.zmodAddEquiv.symm (s.2 (x-o)))

noncomputable def pooledPhysicalFrequencyModels {n p pOut : ℕ} {I : Type*} [Fact p.Prime]
    (packages : List (TruePhysicalChartPackage n p I pOut)) :=
  packages.flatMap fun c => c.models.map (physicalFrequencyModel c.origin)

/-- Pool every earlier package on the same physical horizontal ambient
space. Every actual frequency of every original retained site occurs in a
single finite list of genuine separately Freiman functions. -/
theorem pool_true_physical_frequency_models {I : Type*} {n p pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin (n+1))))
    (oriented : ∀ i : Fin (n+1), Equiv.swap 0 i ∈ axes) (v : ℕ) (r : ℝ)
    (packages : List (TruePhysicalChartPackage n p I pOut)) (trueModels : ∀ c ∈ packages, c.genuine A F axes v r) :
    let P := pooledPhysicalFrequencyModels packages
    (P.length:ℝ)*v*r^2 ≤ 1024*(Fintype.card (Fin (n+1) → ZMod p):ℝ)*packages.length ∧
    (∀ s ∈ P, v ≤ s.1.card ∧ ∀ i w, IsAddFreimanHom 6 {t | Function.update w i t ∈ s.1}
      Set.univ (fun t => s.2 (Function.update w i t))) ∧
    ∀ c ∈ packages, ∀ x z, (x,z) ∈ c.sites → ∀ χ ∈ c.generators (x-c.origin),
      ∃ s ∈ P, x ∈ s.1 ∧ s.2 x=AddChar.zmodAddEquiv.symm χ := by
  classical
  intro P
  have budget (L : List (TruePhysicalChartPackage n p I pOut)) (ok : ∀ c ∈ L, c.genuine A F axes v r) :
      ((pooledPhysicalFrequencyModels L).length:ℝ)*v*r^2 ≤
        1024*(Fintype.card (Fin (n+1) → ZMod p):ℝ)*L.length := by
    induction L with
    | nil => simp [pooledPhysicalFrequencyModels]
    | cons c L ih =>
      have before := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
      have current := (ok c List.mem_cons_self).1
      change (((c.models.map (physicalFrequencyModel c.origin) ++ pooledPhysicalFrequencyModels L).length):ℝ)*v*r^2 ≤ _
      simp only [List.length_append,List.length_map,List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [current,before]
  refine ⟨budget packages trueModels,?_,?_⟩
  · intro s hs
    obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mass,laws⟩ := (trueModels c hc).2.1 u hu
    have changed := translate_true_generator_model u.2 u.1 c.origin (fun i => laws _ (oriented i))
    exact ⟨changed.1.symm ▸ mass,changed.2.2⟩
  · intro c hc x z xz χ hχ
    have ok := trueModels c hc
    have coords := (original_anchored_physical_sites c.origin c.directions c.heights A ok.2.2.2.1).2.2 x z
    have dir := (coords.mp xz).1
    obtain ⟨s,hs,hit,same⟩ := (ok.2.2.1 _ dir).2.2.2 χ hχ
    refine ⟨physicalFrequencyModel c.origin s,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,?_,?_⟩
    · exact mem_image.mpr ⟨x-c.origin,hit,by abel⟩
    · exact congrArg AddChar.zmodAddEquiv.symm same.symm

end E138Regularity.PhysicalProbeSampling
