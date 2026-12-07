import AnchoredFreimanLines

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- The common side domain of any family of anchored sections. Every
nonempty such intersection contains zero by closure under dropping sides. -/
noncomputable def anchoredCommonSection {I : Type*} {p m : ℕ} [NeZero p]
    (B : Finset (Fin m → ZMod p)) (s : Fin m → ZMod p) (h : I → Fin m → ZMod p)
    (i : Fin m) : Finset (ZMod p) := by
  classical exact univ.filter (fun a => ∀ j, CompleteFrequencyCube (fun w => w∈B) s (Function.update (h j) i a))

theorem common_anchor_zero {I : Type*} {p m : ℕ} [NeZero p]
    (B : Finset (Fin m → ZMod p)) (s : Fin m → ZMod p) (h : I → Fin m → ZMod p)
    (i : Fin m) (hit : (anchoredCommonSection B s h i).Nonempty) :
    0 ∈ anchoredCommonSection B s h i := by
  obtain ⟨a,ha⟩ := hit
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j
  apply anchored_cube_domain_downward m (fun w => w∈B) s (Function.update (h j) i a)
    (Function.update (h j) i 0) ((mem_filter.mp ha).2 j)
  intro l
  by_cases eq : l=i
  · subst l
    exact Or.inl (by simp)
  · exact Or.inr (by simp [eq])

/-- The actual separately additive predictor, on an arbitrary family of
parallel sections, agrees exactly with one vector-valued locally additive
extension on their common domain. The Bohr rank and radius are controlled
by the common density, independently of the number of sections. -/
theorem shared_anchored_bohr_extension {I : Type*} {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (B : Finset (Fin (n+1) → ZMod p))
    (laws : ∀ i, FrequencyLines ξ (Equiv.swap 0 i) B)
    (s : Fin (n+1) → ZMod p) (h : I → Fin (n+1) → ZMod p) (i : Fin (n+1)) :
    let C := anchoredCommonSection B s h i
    let F := fun w => AddChar.zmodAddEquiv.symm (ξ w)
    let ψ := frequencyCubeValue (n+1) F s
    ∀ r : ℕ, 1≤r → C.Nonempty → 1 ≤ density C*(4:ℝ)^r →
      ∃ (Λ : Finset (AddChar (ZMod p) ℂ)) (L : ZMod p → I → ZMod p),
        Λ.card ≤ ⌈128*(Real.log 2+((4096*r^2*(r+2)^2:ℕ):ℝ)*Real.log (1/density C))⌉₊ ∧
        L 0=0 ∧
        (∀ x ∈ complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))),
          ∀ y ∈ complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))),
            x+y∈complexBohr Λ (density C/(8*max 1 (Λ.card:ℝ))) → L (x+y)=L x+L y) ∧
        ∀ a∈C, ∀ j:I, L a j=ψ (Function.update (h j) i a) := by
  classical
  intro C F ψ r hr nonempty mass
  let D (j : I) := {a | CompleteFrequencyCube (fun w => w∈B) s (Function.update (h j) i a)}
  let φ (j : I) (a : ZMod p) := ψ (Function.update (h j) i a)
  have alone (j : I) : IsAddFreimanHom 6 (D j) Set.univ (φ j) :=
    anchored_frequency_freiman_lines ξ B laws s (h j) i
  have cut (j : I) : IsAddFreimanHom 6 (C : Set (ZMod p)) Set.univ (φ j) :=
    IsAddFreimanHom.subset (fun a ha => (mem_filter.mp ha).2 j) (alone j) (fun _ _ => Set.mem_univ _)
  obtain ⟨Λ,L,rank,zero,add,agree⟩ := freiman_dyadic_bohr_extension C nonempty
    (fun a j => φ j a) (freiman_coordinate_vector φ cut) r hr mass
  refine ⟨Λ,L,rank,zero,add,?_⟩
  have present : (0:ZMod p) ∈ C := common_anchor_zero B s h i nonempty
  have atZero (j : I) : φ j 0=0 :=
    frequency_zero_side (n+1) F s (Function.update (h j) i 0) i (by simp)
  intro a ha j
  have eq := congrFun (agree a ha 0 present) j
  change L (a-0) j=φ j a-φ j 0 at eq
  rw [sub_zero,atZero,sub_zero] at eq
  exact eq

end E138Regularity.Higher
