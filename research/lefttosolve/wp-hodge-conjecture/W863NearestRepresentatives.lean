import W863ClosestTube
import W863CertifiedSupports
import W863FiniteNet
import W863OrdinaryRounding
import W863SmallChains
import W863SubdivisionInvariance
import W863ProjectiveCompact

/-! Representative simplices characterized by polynomial minimization.
One finite set of centers and one real polynomial system work in every
degree. Only words surviving subdivision and vertex rounding are used:
every query on each such affine word lies in the uniqueness tube. -/
namespace W863NearestRepresentatives

open OMA.S_wp_hodge_conjecture W863ClosestTube W863ProjectiveEuclidean W863ProjectiveNearest
open W863FiniteNet W863VertexRounding W863SmallRepresentatives W863PrismCoordinates
open W863RegisteredSubdivision W863SupportClasses

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Over every point of the simplex the value is the unique minimizing
solution of the same finite matrix equations for an affine query. -/
def IsNearestWord {j : ℕ} (P : Finset (MvPolynomial (Index n) ℝ))
    (vertices : Fin (j+1) → HSpace n) (s : Simplex j (HSpace n)) : Prop :=
  ∀ t B, B = s t ↔ B ∈ equationLocus P ∧ ∀ C ∈ equationLocus P,
    squaredDistance (affineSimplex vertices t) B ≤ squaredDistance (affineSimplex vertices t) C

/-- Pairwise Euclidean control of the unique nearest values by their affine queries. -/
def TwoPointControl {j : ℕ} (v : Fin (j+1) → HSpace n)
    (s : Simplex j (HSpace n)) : Prop :=
  ∀ t u, dist (e n (s t)) (e n (s u)) ≤
    2 * dist (e n (affineSimplex v t)) (e n (affineSimplex v u))

theorem finite_words_controlled (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ centers : Finset (HSpace n),
      X = equationLocus P ∧ (centers : Set (HSpace n)) ⊆ X ∧
      ∀ j (c : Chain j (HSpace n)), ChainIn X c → IsCycle c →
        ∃ z : Chain j (HSpace n), ChainIn X z ∧ IsCycle z ∧
          (∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-z) ∧
          ∀ s ∈ z.support, ∃ v : Fin (j+1) → ↥centers,
            IsNearestWord P (fun i => (v i).val) s ∧ TwoPointControl (fun i => (v i).val) s := by
  classical
  obtain ⟨P,R,δ,hδ,locus,fixed,minimizes,lip⟩ := W863ClosestTube.exists_retraction_controlled hX
  obtain ⟨net⟩ := exists_net (W863ProjectiveCompact.smoothProj_compact hX) hδ
  obtain ⟨Q,near⟩ := W863FiniteNet.quantizer net hX.2.1.nonempty
  let center : ↥net.centers → HSpace n := fun v => v.val
  have tube (x : HSpace n) (hx : x ∈ X) (y : HSpace n) (hy : dist y x < δ)
      (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : R (blend t x y) ∈ X :=
    (minimizes x hx _ ((dist_blend ht x y).trans_lt hy)).1
  refine ⟨P,net.centers,locus,net.inside,?_⟩
  intro j c hc hz
  obtain ⟨N,hN⟩ := W863SmallChains.eventually_diameter c (half_pos hδ)
  let a := ((subdivision j)^[N]) c
  obtain ⟨ha, hza, b, hb, eqb⟩ := iterate_representative N c hc hz
  have small := hN N le_rfl
  let z := rounded center Q R j a
  obtain ⟨hzX,hzc,b',hb',eqb'⟩ := rounded_filling center Q R fixed near tube a ha hza small
  refine ⟨z,hzX,hzc,⟨b+b',?_,?_⟩,?_⟩
  · exact (mem_supportedChains X _).mp ((supportedChains (j+1) X).add_mem
      ((mem_supportedChains X _).mpr hb) ((mem_supportedChains X _).mpr hb'))
  · change boundary j b = c-a at eqb
    change boundary j b' = a-z at eqb'
    rw [map_add, eqb, eqb']
    abel
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := rounded_preimage center Q R a s hs
    have inside : ∀ x, v x ∈ X := ha v (Finsupp.mem_support_iff.mp hv)
    have protectedQuery := close center Q near v inside (small v hv)
    refine ⟨labels Q v, ?_, ?_⟩
    · intro t B
      exact (minimizes (v t) (inside t) ((transform center Q).obj v t) (protectedQuery t)).2 B
    · intro t u
      exact lip ((transform center Q).obj v t) ((transform center Q).obj v u)
        ⟨v t, inside t, protectedQuery t⟩ ⟨v u, inside u, protectedQuery u⟩

theorem finite_words (hX : SmoothProj n d X) :
    ∃ P : Finset (MvPolynomial (Index n) ℝ), ∃ centers : Finset (HSpace n),
      X = equationLocus P ∧ (centers : Set (HSpace n)) ⊆ X ∧
      ∀ j (c : Chain j (HSpace n)), ChainIn X c → IsCycle c →
        ∃ z : Chain j (HSpace n), ChainIn X z ∧ IsCycle z ∧
          (∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-z) ∧
          ∀ s ∈ z.support, ∃ v : Fin (j+1) → ↥centers, IsNearestWord P (fun i => (v i).val) s := by
  obtain ⟨P, centers, locus, inside, representatives⟩ := finite_words_controlled hX
  refine ⟨P, centers, locus, inside, ?_⟩
  intro j c hc hz
  obtain ⟨z, hXz, cycle, filling, words⟩ := representatives j c hc hz
  refine ⟨z, hXz, cycle, filling, ?_⟩
  intro s hs
  obtain ⟨v, word, _⟩ := words s hs
  exact ⟨v, word⟩

theorem unique_word {j : ℕ} {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s t : Simplex j (HSpace n)}
    (hs : IsNearestWord P v s) (ht : IsNearestWord P v t) : s = t := by
  apply ContinuousMap.ext
  intro x
  exact (ht x (s x)).mpr ((hs x (s x)).mp rfl)

/-- A complex algebraic support bound for each minimizing word gives one
support for all cycles in the same degree, chosen before the input cycle.
The hypothesis concerns scalar-parameterized simplices and ordinary
algebraic dimension. No chain or homology occurs in that hypothesis. -/
theorem uniform_support_of_controlled_word_bounds (hX : SmoothProj n d X) (j : ℕ)
    (cover : ∀ (P : Finset (MvPolynomial (Index n) ℝ)), X = equationLocus P →
      ∀ (v : Fin (j+1) → HSpace n), (∀ i, v i ∈ X) → ∀ s : Simplex j (HSpace n),
        IsNearestWord P v s → TwoPointControl v s → ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range s ⊆ Y) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  classical
  obtain ⟨P,centers,locus,inside,reps⟩ := finite_words_controlled hX
  let V := Fin (j+1) → ↥centers
  let points (v : V) : Fin (j+1) → HSpace n := fun i => (v i).val
  let T := (Finset.univ : Finset V).filter fun v =>
    ∃ s, IsNearestWord P (points v) s ∧ TwoPointControl (points v) s
  have realize (w : ↥T) : ∃ s, IsNearestWord P (points w.val) s ∧ TwoPointControl (points w.val) s :=
    (Finset.mem_filter.mp w.property).2
  let simplex (w : ↥T) := Classical.choose (realize w)
  have realizes (w : ↥T) : IsNearestWord P (points w.val) (simplex w) ∧
      TwoPointControl (points w.val) (simplex w) := Classical.choose_spec (realize w)
  have one (w : ↥T) := cover P locus (points w.val)
    (fun i => inside (w.val i).property) (simplex w) (realizes w).1 (realizes w).2
  choose Y contained bounded carries using one
  let Z := ⋃ w ∈ (Finset.univ : Finset ↥T), Y w
  refine ⟨Z, ?_, W863CertifiedSupports.smallSupport_finset Finset.univ Y (fun w _ => bounded w), ?_⟩
  · intro x hx
    obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp hx
    exact contained w hw
  · intro c hc hz
    obtain ⟨z,_,cycle,fills,words⟩ := reps j c hc hz
    refine ⟨z,?_,cycle,fills⟩
    intro s hs x
    obtain ⟨v,word,control⟩ := words s (Finsupp.mem_support_iff.mpr hs)
    let w : ↥T := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,word,control⟩⟩
    have same : s = simplex w := unique_word word (realizes w).1
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_univ _, carries w
      (Set.mem_range.mpr ⟨x, congrArg (fun t : Simplex j (HSpace n) => t x) same.symm⟩)⟩

theorem uniform_support_of_word_bounds (hX : SmoothProj n d X) (j : ℕ)
    (cover : ∀ (P : Finset (MvPolynomial (Index n) ℝ)), X = equationLocus P →
      ∀ (v : Fin (j+1) → HSpace n), (∀ i, v i ∈ X) → ∀ s : Simplex j (HSpace n),
        IsNearestWord P v s → ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range s ⊆ Y) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  apply uniform_support_of_controlled_word_bounds hX j
  exact fun P locus v inside s word _ => cover P locus v inside s word

end W863NearestRepresentatives
