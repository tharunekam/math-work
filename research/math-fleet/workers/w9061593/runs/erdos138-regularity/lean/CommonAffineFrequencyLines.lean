import CommonFrequencyDomain

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- Assemble arbitrarily many Freiman maps on one domain into one
vector-valued Freiman map. There is no cardinality factor for the index. -/
theorem freiman_coordinate_vector {G H I : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {A : Set G} {m : ℕ} (φ : I → G → H) (law : ∀ i, IsAddFreimanHom m A Set.univ (φ i)) :
    IsAddFreimanHom m A Set.univ (fun x i => φ i x) where
  mapsTo := fun _ _ => Set.mem_univ _
  map_sum_eq_map_sum s t xs yt ls lt balance := by
    funext i
    simpa only [Pi.multiset_sum_apply,Multiset.map_map,Function.comp_def] using
      (show (s.map (φ i)).sum=(t.map (φ i)).sum from
        (law i).map_sum_eq_map_sum xs yt ls lt balance)

/-- All the named sections, potentially an infinite family, have the same
nonzero progression direction and the same translate on a common dense
fiber. The Bohr rank depends on the density of their common domain only. -/
theorem simultaneous_affine_frequency_lines {p n : ℕ} [Fact p.Prime] {I : Type*}
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (e : Equiv.Perm (Fin (n+1))) (B : Finset (Fin (n+1) → ZMod p))
    (lines : FrequencyLines ξ e B) (tail : I → Fin n → ZMod p) (A : Finset (ZMod p))
    (nonempty : A.Nonempty) (sub : ∀ i, A ⊆ frequencyFiber (frequencyCoordinate e) B (tail i))
    (r : ℕ) (rpos : 1≤r) (dyad : 1 ≤ density A*(4:ℝ)^r) :
    ∃ Λ : Finset (AddChar (ZMod p) ℂ),
      Λ.card ≤ ⌈128*(Real.log 2+((4096*r^2*(r+2)^2:ℕ):ℝ)*Real.log (1/density A))⌉₊ ∧
      ∀ m L : ℕ, 0 < m → L ≤ p → (m+1)^(2*Λ.card) < p →
        2*(L:ℝ)*(4/(m:ℝ)) ≤ density A/(8*max 1 (Λ.card:ℝ)) →
        ∃ (q a : ZMod p) (slope intercept : I → ZMod p), q≠0 ∧
          (shortMultiples q L).card=L ∧
          L*A.card ≤ p*((range L).filter (fun j => a+j • q ∈ A)).card ∧
          ∀ j < L, a+j • q ∈ A → ∀ i,
            AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (tail i,a+j • q))) =
              intercept i+j • slope i := by
  classical
  let φ (i : I) (h : ZMod p) := AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (tail i,h)))
  have laws (i : I) : IsAddFreimanHom 6 (A : Set (ZMod p)) Set.univ (φ i) :=
    IsAddFreimanHom.subset (sub i) (lines (tail i)) (fun _ _ => Set.mem_univ _)
  obtain ⟨Λ,rank,rectangle⟩ := freiman_dyadic_affine_slice A nonempty (fun h i => φ i h)
    (freiman_coordinate_vector φ laws) r rpos dyad
  refine ⟨Λ,rank,?_⟩
  intro m L hm hp size scale
  obtain ⟨q,a,slope,intercept,nz,len,amount,aff⟩ := rectangle m L hm hp size scale
  refine ⟨q,a,slope,intercept,nz,len,amount,?_⟩
  intro j hj hA i
  exact congrFun (aff j hj hA) i

end E138Regularity.Higher
