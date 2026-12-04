import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Coordinate faces characterize four-cycles in cube subgraphs

This research helper supplies the converse to the canonical reduction's
`no_square_of_c4_free`. It uses only the already proved flip interface, and
does not use the remaining Erdős 86 reduction hypotheses.
-/

open SimpleGraph

namespace MathFleet.W33.CubeBridge

abbrev flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

lemma cube_common_neighbor {n : ℕ} (v w : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (hw : w ≠ v)
    (hi : (hypercube n).Adj (flip v i) w)
    (hj : (hypercube n).Adj (flip v j) w) :
    w = flip (flip v i) j := by
  obtain ⟨k, hk⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hi
  obtain ⟨l, hl⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hj
  change w = flip (flip v i) k at hk
  change w = flip (flip v j) l at hl
  have hlj : l ≠ j := by
    intro h
    subst l
    apply hw
    simpa only [flip, OMA.R_Erdos86_erdos_86_R2.flip_invol] using hl
  have hkj : k = j := by
    by_contra hkj
    have hjk : j ≠ k := fun h => hkj h.symm
    have h := congrFun (hk.symm.trans hl) j
    simp [flip, Function.update_of_ne hij.symm,
      Function.update_of_ne hjk, Function.update_of_ne hlj.symm] at h
  simpa only [hkj] using hk

lemma c4_free_of_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      ¬ (H.Adj v (flip v i) ∧
        H.Adj (flip v i) (flip (flip v i) j) ∧
        H.Adj (flip (flip v i) j) (flip v j) ∧
        H.Adj (flip v j) v)) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
  have e12 : H.Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
  have e23 : H.Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
  have e30 : H.Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
  obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e01)
  obtain ⟨j, hj⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e30.symm)
  change f 1 = flip (f 0) i at hi
  change f 3 = flip (f 0) j at hj
  have hij : i ≠ j := by
    intro h
    have h13 : f (1 : Fin 4) = f 3 := by simpa only [hi, hj, h]
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)
  have h20 : f (2 : Fin 4) ≠ f 0 := by
    intro h
    exact (by decide : (2 : Fin 4) ≠ 0) (f.injective h)
  have h2 : f 2 = flip (flip (f 0) i) j :=
    cube_common_neighbor (f 0) (f 2) hij h20
      (by simpa only [hi] using hH e12)
      (by simpa only [hj] using hH e23.symm)
  apply hface (f 0) i j hij
  exact ⟨by simpa only [hi] using e01,
    by simpa only [hi, h2] using e12,
    by simpa only [h2, hj] using e23,
    by simpa only [hj] using e30⟩

lemma c4_free_iff_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) :
    (¬ cycleGraph 4 ⊑ H) ↔
      ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
        ¬ (H.Adj v (flip v i) ∧
          H.Adj (flip v i) (flip (flip v i) j) ∧
          H.Adj (flip (flip v i) j) (flip v j) ∧
          H.Adj (flip v j) v) := by
  constructor
  · intro hfree v i j hij
    exact OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  · exact c4_free_of_no_square H hH

end MathFleet.W33.CubeBridge


/-
# Exact criterion for replacing one vertex star in a C4-free graph

The only possible new four-cycles after replacing the edges at `v` consist
of two selected neighbors and a common neighbor away from `v`. The theorem
below is stated for arbitrary simple graphs. It can support a finite local
optimality certificate without asserting global extremality.
-/

open SimpleGraph

namespace MathFleet.W33.StarReplacement

variable {V : Type*} [DecidableEq V]

def replaceStar (G : SimpleGraph V) (v : V) (S : Set V) (hv : v ∉ S) :
    SimpleGraph V where
  Adj x y := if x = v then y ∈ S else if y = v then x ∈ S else G.Adj x y
  symm.symm x y h := by
    by_cases hx : x = v
    · by_cases hy : y = v <;> simpa [hx, hy] using h
    · by_cases hy : y = v
      · simpa [hx, hy] using h
      · have hxy : G.Adj x y := by simpa [hx, hy] using h
        simpa [hx, hy] using hxy.symm
  loopless.irrefl x := by
    by_cases hx : x = v
    · simpa [hx] using hv
    · simpa [hx] using (G.irrefl : ¬ G.Adj x x)

@[simp]
lemma replaceStar_adj_center (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (x : V) : (replaceStar G v S hv).Adj v x ↔ x ∈ S := by
  simp [replaceStar]

@[simp]
lemma replaceStar_adj_of_ne (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (replaceStar G v S hv).Adj x y ↔ G.Adj x y := by
  simp [replaceStar, hx, hy]

lemma replaceStar_le_of (G K : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (hGK : G ≤ K) (hS : ∀ x ∈ S, K.Adj v x) :
    replaceStar G v S hv ≤ K := by
  intro x y h
  by_cases hx : x = v
  · subst x
    exact hS y ((replaceStar_adj_center G v S hv y).mp h)
  by_cases hy : y = v
  · subst y
    exact (hS x ((replaceStar_adj_center G v S hv x).mp h.symm)).symm
  exact hGK ((replaceStar_adj_of_ne G v S hv hx hy).mp h)

theorem replaceStar_c4_free_iff (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (hG : ¬ cycleGraph 4 ⊑ G) :
    (¬ cycleGraph 4 ⊑ replaceStar G v S hv) ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∀ z, z ≠ v → ¬ (G.Adj x z ∧ G.Adj y z) := by
  let R := replaceStar G v S hv
  have hne (x : V) (hx : x ∈ S) : x ≠ v := by
    intro heq
    subst x
    exact hv hx
  have hcenter (x : V) : R.Adj v x ↔ x ∈ S :=
    replaceStar_adj_center G v S hv x
  have haway {x y : V} (hx : x ≠ v) (hy : y ≠ v) : R.Adj x y ↔ G.Adj x y :=
    replaceStar_adj_of_ne G v S hv hx hy
  constructor
  · intro hfree x hx y hy hxy z hz
    rintro ⟨hxz, hyz⟩
    exact hfree (OMA.R_Erdos86_erdos_86_R2.four_cycle R
      ((hcenter x).mpr hx)
      ((haway (hne x hx) hz).mpr hxz)
      ((haway hz (hne y hy)).mpr hyz.symm)
      ((hcenter y).mpr hy).symm (Ne.symm hz) hxy)
  · intro hcriterion
    have hcenter_forbidden {a b c d : V}
        (ab : R.Adj a b) (bc : R.Adj b c) (cd : R.Adj c d) (da : R.Adj d a)
        (hac : a ≠ c) (hbd : b ≠ d) (ha : a = v) : False := by
      subst a
      have hb : b ∈ S := (hcenter b).mp ab
      have hd : d ∈ S := (hcenter d).mp da.symm
      exact hcriterion b hb d hd hbd c (Ne.symm hac)
        ⟨(haway (hne b hb) (Ne.symm hac)).mp bc,
          (haway (hne d hd) (Ne.symm hac)).mp cd.symm⟩
    rintro ⟨f⟩
    have e01 : R.Adj (f 0) (f 1) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
    have e12 : R.Adj (f 1) (f 2) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
    have e23 : R.Adj (f 2) (f 3) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
    have e30 : R.Adj (f 3) (f 0) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
    have h02 : f (0 : Fin 4) ≠ f 2 := by
      intro h
      exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
    have h13 : f (1 : Fin 4) ≠ f 3 := by
      intro h
      exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)
    by_cases h0 : f 0 = v
    · exact hcenter_forbidden e01 e12 e23 e30 h02 h13 h0
    by_cases h1 : f 1 = v
    · exact hcenter_forbidden e12 e23 e30 e01 h13 (Ne.symm h02) h1
    by_cases h2 : f 2 = v
    · exact hcenter_forbidden e23 e30 e01 e12 (Ne.symm h02) (Ne.symm h13) h2
    by_cases h3 : f 3 = v
    · exact hcenter_forbidden e30 e01 e12 e23 (Ne.symm h13) h02 h3
    exact hG (OMA.R_Erdos86_erdos_86_R2.four_cycle G
      ((haway h0 h1).mp e01) ((haway h1 h2).mp e12)
      ((haway h2 h3).mp e23) ((haway h3 h0).mp e30) h02 h13)

section Finite

open scoped Classical

variable [Fintype V]

lemma replaceStar_outsideEdges (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) :
    ((replaceStar G v S hv).edgeFinset.filter fun e => v ∉ e) =
      (G.edgeFinset.filter fun e => v ∉ e) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  by_cases hx : x = v
  · subst x
    simp
  by_cases hy : y = v
  · subst y
    simp
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rw [replaceStar_adj_of_ne G v S hv hx hy]

lemma replaceStar_edgeCard_le_iff (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) :
    (replaceStar G v S hv).edgeFinset.card ≤ G.edgeFinset.card ↔
      (replaceStar G v S hv).degree v ≤ G.degree v := by
  have hdecomp (H : SimpleGraph V) :
      H.degree v + (H.edgeFinset.filter fun e => v ∉ e).card = H.edgeFinset.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (fun e => v ∈ e)
    rw [← H.incidenceFinset_eq_filter v, H.card_incidenceFinset_eq_degree v] at h
    exact h
  have hR := hdecomp (replaceStar G v S hv)
  have hG := hdecomp G
  rw [replaceStar_outsideEdges G v S hv] at hR
  omega

lemma replaceStar_degree_center (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) : (replaceStar G v (S : Set V) hv).degree v = S.card := by
  have hN : (replaceStar G v (S : Set V) hv).neighborFinset v = S := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    exact replaceStar_adj_center G v (S : Set V) hv x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]

theorem replaceStar_edgeCard_le_iff_card (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) :
    (replaceStar G v (S : Set V) hv).edgeFinset.card ≤ G.edgeFinset.card ↔
      S.card ≤ G.degree v := by
  rw [replaceStar_edgeCard_le_iff, replaceStar_degree_center]

end Finite

end MathFleet.W33.StarReplacement


/-
## Cube-coordinate form of the star-replacement criterion

Only subsets of the `n` coordinate directions need be considered when a
replacement remains a cube subgraph. This interface connects finite mask
enumeration with local optimality quantified over every permitted star.
-/

namespace MathFleet.W33.CubeStar

open MathFleet.W33.CubeBridge MathFleet.W33.StarReplacement

def selectedVertices {n : ℕ} (v : Fin n → Bool) (T : Finset (Fin n)) :
    Finset (Fin n → Bool) := T.image (MathFleet.W33.CubeBridge.flip v)

lemma selectedVertices_not_center {n : ℕ} (v : Fin n → Bool) (T : Finset (Fin n)) :
    v ∉ selectedVertices v T := by
  intro h
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
  exact OMA.R_Erdos86_erdos_86_R2.flip_ne_self v i heq

lemma selectedVertices_card {n : ℕ} (v : Fin n → Bool) (T : Finset (Fin n)) :
    (selectedVertices v T).card = T.card := by
  apply Finset.card_image_of_injective
  intro i j h
  by_contra hij
  exact OMA.R_Erdos86_erdos_86_R2.flip_ne_flip v hij h

def replaceDirections {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (T : Finset (Fin n)) : SimpleGraph (Fin n → Bool) :=
  replaceStar H v (selectedVertices v T : Set (Fin n → Bool))
    (selectedVertices_not_center v T)

lemma replaceDirections_le_hypercube {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (v : Fin n → Bool) (T : Finset (Fin n)) :
    replaceDirections H v T ≤ hypercube n := by
  apply replaceStar_le_of H (hypercube n) v _ _ hH
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨i, rfl⟩

theorem replaceDirections_c4_free_iff {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) (T : Finset (Fin n)) :
    (¬ cycleGraph 4 ⊑ replaceDirections H v T) ↔
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        ¬ (H.Adj (MathFleet.W33.CubeBridge.flip v i) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) ∧
          H.Adj (MathFleet.W33.CubeBridge.flip v j) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j)) := by
  unfold replaceDirections
  rw [replaceStar_c4_free_iff H v _ _ hfree]
  constructor
  · intro hcriterion i hi j hj hij
    exact hcriterion (MathFleet.W33.CubeBridge.flip v i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      (MathFleet.W33.CubeBridge.flip v j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      (OMA.R_Erdos86_erdos_86_R2.flip_ne_flip v hij)
      (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) (OMA.R_Erdos86_erdos_86_R2.flip_two_ne_self v hij)
  · intro hpairs x hx y hy hxy z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := by
      intro h
      exact hxy (congrArg (MathFleet.W33.CubeBridge.flip v) h)
    rintro ⟨hiz, hjz⟩
    have hzf := cube_common_neighbor v z hij hz (hH hiz) (hH hjz)
    exact hpairs i hi j hj hij
      ⟨by simpa only [hzf] using hiz, by simpa only [hzf] using hjz⟩

lemma selectedVertices_represent {n : ℕ} (v : Fin n → Bool)
    (S : Finset (Fin n → Bool))
    (hS : ∀ x ∈ S, (hypercube n).Adj v x) :
    ∃ T : Finset (Fin n), selectedVertices v T = S := by
  classical
  let T := Finset.univ.filter fun i : Fin n => MathFleet.W33.CubeBridge.flip v i ∈ S
  refine ⟨T, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hS x hx)
    have hi' : x = MathFleet.W33.CubeBridge.flip v i := hi
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hi'.symm⟩
    change MathFleet.W33.CubeBridge.flip v i ∈ S
    exact hi' ▸ hx

section Counting

open scoped Classical

theorem local_optimality_of_direction_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hbound : ∀ (v : Fin n → Bool) (T : Finset (Fin n)),
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        ¬ (H.Adj (MathFleet.W33.CubeBridge.flip v i) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) ∧
          H.Adj (MathFleet.W33.CubeBridge.flip v j) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j))) → T.card ≤ H.degree v) :
    ∀ (v : Fin n → Bool) (S : Finset (Fin n → Bool)) (hv : v ∉ S),
      replaceStar H v (S : Set (Fin n → Bool)) hv ≤ hypercube n →
      (¬ cycleGraph 4 ⊑ replaceStar H v (S : Set (Fin n → Bool)) hv) →
      (replaceStar H v (S : Set (Fin n → Bool)) hv).edgeFinset.card ≤ H.edgeFinset.card := by
  intro v S hv hsub hnewfree
  have hS : ∀ x ∈ S, (hypercube n).Adj v x := by
    intro x hx
    exact hsub ((replaceStar_adj_center H v (S : Set (Fin n → Bool)) hv x).mpr hx)
  obtain ⟨T, hT⟩ := selectedVertices_represent v S hS
  have hTfree : ¬ cycleGraph 4 ⊑ replaceDirections H v T := by
    simpa only [replaceDirections, hT] using hnewfree
  have hcard : T.card ≤ H.degree v :=
    hbound v T ((replaceDirections_c4_free_iff H hH hfree v T).mp hTfree)
  apply (replaceStar_edgeCard_le_iff_card H v S hv).mpr
  rw [← hT, selectedVertices_card]
  exact hcard

end Counting

end MathFleet.W33.CubeStar


/-
## Explicit local-optimality obstruction with positive square defect

This graph is a finite obstruction to the assertion that every star-local
edge maximum above density one half has nonpositive square defect. It does
not assert global extremality and does not address the asymptotic conjecture.
`emptyOrbits` and `oppositeOrbits` use the ordered vertex/direction-pair
normalization of the canonical reduction's `empty_square_excess` identity.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace MathFleet.W33.StarLocalWitness6

open MathFleet.W33.CubeBridge MathFleet.W33.StarReplacement MathFleet.W33.CubeStar
open Finset
open scoped BigOperators

abbrev Cube := Fin 6 → Bool

def outgoingMasks : List Nat :=
  [22, 62, 33, 56, 43, 2, 56, 56, 23, 32, 49, 4, 17, 34, 33, 48,
   15, 44, 41, 12, 34, 42, 9, 32, 32, 32, 4, 36, 34, 34, 33, 0,
   23, 4, 28, 28, 24, 26, 17, 0, 18, 22, 5, 4, 3, 16, 16, 16,
   9, 2, 9, 12, 11, 0, 9, 0, 7, 2, 4, 4, 1, 2, 1, 0]

def vertexCode (v : Cube) : Nat :=
  ((List.finRange 6).map fun i => if v i then 2 ^ i.val else 0).sum

def retained (v : Cube) (i : Fin 6) : Bool :=
  (outgoingMasks.getD (vertexCode v) 0).testBit i.val

def increasingEdge (v w : Cube) : Prop :=
  ∃ i : Fin 6, v i = false ∧ w = MathFleet.W33.CubeBridge.flip v i ∧ retained v i = true

def witnessGraph : SimpleGraph Cube where
  Adj v w := increasingEdge v w ∨ increasingEdge w v
  symm.symm _ _ := Or.symm
  loopless.irrefl v := by
    rintro (⟨i, _, h, _⟩ | ⟨i, _, h, _⟩)
    all_goals exact OMA.R_Erdos86_erdos_86_R2.flip_ne_self v i h.symm

theorem witnessGraph_le_hypercube : witnessGraph ≤ hypercube 6 := by
  intro v w h
  rcases h with ⟨i, _, hw, _⟩ | ⟨i, _, hv, _⟩
  · exact OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨i, hw⟩
  · exact (OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨i, hv⟩).symm

def selectedDirections (b : Fin 6 → Bool) : Finset (Fin 6) :=
  univ.filter fun i => b i = true

section Computation

local instance (v w : Cube) : Decidable (increasingEdge v w) := by
  unfold increasingEdge
  infer_instance

local instance : DecidableRel witnessGraph.Adj := by
  intro v w
  change Decidable (increasingEdge v w ∨ increasingEdge w v)
  infer_instance

theorem witnessGraph_no_square :
    ∀ (v : Cube) (i j : Fin 6), i ≠ j →
      ¬ (witnessGraph.Adj v (MathFleet.W33.CubeBridge.flip v i) ∧
        witnessGraph.Adj (MathFleet.W33.CubeBridge.flip v i) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) ∧
        witnessGraph.Adj (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) (MathFleet.W33.CubeBridge.flip v j) ∧
        witnessGraph.Adj (MathFleet.W33.CubeBridge.flip v j) v) := by decide +kernel

def directionDegree (v : Cube) : Nat :=
  (univ.filter fun i : Fin 6 => witnessGraph.Adj v (MathFleet.W33.CubeBridge.flip v i)).card

theorem finite_direction_bound :
    ∀ (v : Cube) (b : Fin 6 → Bool),
      (∀ i ∈ selectedDirections b, ∀ j ∈ selectedDirections b, i ≠ j →
        ¬ (witnessGraph.Adj (MathFleet.W33.CubeBridge.flip v i) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j) ∧
          witnessGraph.Adj (MathFleet.W33.CubeBridge.flip v j) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip v i) j))) →
      (selectedDirections b).card ≤ directionDegree v := by decide +kernel

theorem finite_sum_directionDegrees : (∑ v : Cube, directionDegree v) = 248 := by
  decide +kernel

def directionPairs : Finset (Fin 6 × Fin 6) :=
  (univ ×ˢ univ).filter fun p => p.1 ≠ p.2

def emptyOrbits : Nat :=
  ((univ ×ˢ directionPairs).filter fun q : Cube × (Fin 6 × Fin 6) =>
    ¬ witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.1) ∧
    ¬ witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.2) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2) ∧
    ¬ witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.2) ∧
    ¬ witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.1) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2)).card

def oppositeOrbits : Nat :=
  ((univ ×ˢ directionPairs).filter fun q : Cube × (Fin 6 × Fin 6) =>
    (witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.1) ∧
     witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.2) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2) ∧
     ¬ witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.2) ∧
     ¬ witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.1) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2)) ∨
    (¬ witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.1) ∧
     ¬ witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.2) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2) ∧
     witnessGraph.Adj q.1 (MathFleet.W33.CubeBridge.flip q.1 q.2.2) ∧
     witnessGraph.Adj (MathFleet.W33.CubeBridge.flip q.1 q.2.1) (MathFleet.W33.CubeBridge.flip (MathFleet.W33.CubeBridge.flip q.1 q.2.1) q.2.2))).card

theorem emptyOrbits_eq_48 : emptyOrbits = 48 := by decide +kernel

theorem oppositeOrbits_eq_40 : oppositeOrbits = 40 := by decide +kernel

end Computation

open scoped Classical

theorem witnessGraph_c4_free : ¬ cycleGraph 4 ⊑ witnessGraph :=
  c4_free_of_no_square witnessGraph witnessGraph_le_hypercube witnessGraph_no_square

lemma degree_eq_directionDegree (v : Cube) : witnessGraph.degree v = directionDegree v := by
  rw [OMA.R_Erdos86_erdos_86_R2.degree_eq_card_flip witnessGraph witnessGraph_le_hypercube v]
  unfold directionDegree
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem witnessGraph_edge_count : witnessGraph.edgeSet.ncard = 124 := by
  have hsum : (∑ v : Cube, witnessGraph.degree v) = 248 := by
    simp_rw [degree_eq_directionDegree]
    exact finite_sum_directionDegrees
  have hcount := OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard witnessGraph
  rw [hsum] at hcount
  omega

theorem witnessGraph_star_local_optimal :
    ∀ (v : Cube) (S : Finset Cube) (hv : v ∉ S),
      replaceStar witnessGraph v (S : Set Cube) hv ≤ hypercube 6 →
      (¬ cycleGraph 4 ⊑ replaceStar witnessGraph v (S : Set Cube) hv) →
      (replaceStar witnessGraph v (S : Set Cube) hv).edgeFinset.card ≤
        witnessGraph.edgeFinset.card := by
  apply local_optimality_of_direction_bound witnessGraph
    witnessGraph_le_hypercube witnessGraph_c4_free
  intro v T hpairs
  let b : Fin 6 → Bool := fun i => decide (i ∈ T)
  have hT : selectedDirections b = T := by
    ext i
    simp [selectedDirections, b]
  have hfinite := finite_direction_bound v b (by simpa only [hT] using hpairs)
  rw [degree_eq_directionDegree]
  simpa only [hT] using hfinite

theorem witnessGraph_star_local_optimal_ncard :
    ∀ (v : Cube) (S : Finset Cube) (hv : v ∉ S),
      replaceStar witnessGraph v (S : Set Cube) hv ≤ hypercube 6 →
      (¬ cycleGraph 4 ⊑ replaceStar witnessGraph v (S : Set Cube) hv) →
      (replaceStar witnessGraph v (S : Set Cube) hv).edgeSet.ncard ≤
        witnessGraph.edgeSet.ncard := by
  intro v S hv hsub hfree
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact witnessGraph_star_local_optimal v S hv hsub hfree

theorem counterexample_to_nonpositive_local_square_defect :
    witnessGraph ≤ hypercube 6 ∧ ¬ cycleGraph 4 ⊑ witnessGraph ∧
      witnessGraph.edgeSet.ncard = 124 ∧ 96 < witnessGraph.edgeSet.ncard ∧
      oppositeOrbits < emptyOrbits ∧
      (∀ (v : Cube) (S : Finset Cube) (hv : v ∉ S),
        replaceStar witnessGraph v (S : Set Cube) hv ≤ hypercube 6 →
        (¬ cycleGraph 4 ⊑ replaceStar witnessGraph v (S : Set Cube) hv) →
        (replaceStar witnessGraph v (S : Set Cube) hv).edgeSet.ncard ≤
          witnessGraph.edgeSet.ncard) := by
  refine ⟨witnessGraph_le_hypercube, witnessGraph_c4_free, witnessGraph_edge_count,
    ?_, ?_, witnessGraph_star_local_optimal_ncard⟩
  · rw [witnessGraph_edge_count]
    decide
  · rw [emptyOrbits_eq_48, oppositeOrbits_eq_40]
    decide

end MathFleet.W33.StarLocalWitness6
#print "FLEET_AUDIT_03e101189c025af6dd3a11abf1cefec3"
#print axioms _root_.MathFleet.W33.CubeBridge.cube_common_neighbor
#print "FLEET_AUDIT_fc104ce207eeb2e804ea0e5632d988d5"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_of_no_square
#print "FLEET_AUDIT_5ceb0acabcd89aa6293801c9e9457e2c"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_iff_no_square
#print "FLEET_AUDIT_e9d5d10ec587325755ad006724c38c88"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_center
#print "FLEET_AUDIT_1d92c1c4020803dc1067aaf0fb4883cf"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_of_ne
#print "FLEET_AUDIT_aac91400a187004295e73f58a222fcaa"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_le_of
#print "FLEET_AUDIT_8d4b1c6e865cd56cc8b2ceea9d0ca75a"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_c4_free_iff
#print "FLEET_AUDIT_eee9661b4d5ed9e37459b1b00360625d"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_outsideEdges
#print "FLEET_AUDIT_9b2f95ea9ee0f87c13ee9fefabd8fdde"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff
#print "FLEET_AUDIT_9876a122f7c95ca7301c224c2c92efd3"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_degree_center
#print "FLEET_AUDIT_dd7e99ded358e9273b28624f4ee84f61"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff_card
#print "FLEET_AUDIT_33b14155898f448fd53b6cec8ffc1ca9"
#print axioms _root_.MathFleet.W33.CubeStar.selectedVertices_not_center
#print "FLEET_AUDIT_1307109087023a7cc8788062f4592438"
#print axioms _root_.MathFleet.W33.CubeStar.selectedVertices_card
#print "FLEET_AUDIT_c66e56301eafe609a3bfeaeaa8fec333"
#print axioms _root_.MathFleet.W33.CubeStar.replaceDirections_le_hypercube
#print "FLEET_AUDIT_745586e394ab59aee8872d05fa2c204d"
#print axioms _root_.MathFleet.W33.CubeStar.replaceDirections_c4_free_iff
#print "FLEET_AUDIT_f1b9734811f16d8b7a0278fe6cce8956"
#print axioms _root_.MathFleet.W33.CubeStar.selectedVertices_represent
#print "FLEET_AUDIT_c4a0dc1af814076d4e42004187cffebe"
#print axioms _root_.MathFleet.W33.CubeStar.local_optimality_of_direction_bound
#print "FLEET_AUDIT_d61e2ab2d0cfba01b79349b29d7100e0"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_le_hypercube
#print "FLEET_AUDIT_eca22589735ae38d938fe5abb39fdc93"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_no_square
#print "FLEET_AUDIT_1ae604a451857665d16b2846ca602c0b"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.finite_direction_bound
#print "FLEET_AUDIT_4f6b3a03f33ec7e26665428fd0b1a86a"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.finite_sum_directionDegrees
#print "FLEET_AUDIT_d0d611051f37990a3dbb7fb09d22a5db"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.emptyOrbits_eq_48
#print "FLEET_AUDIT_257cdd77cd01ef4f625d4eb67e8424b5"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.oppositeOrbits_eq_40
#print "FLEET_AUDIT_527a372a9765693f489ee2fe1f99449c"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_c4_free
#print "FLEET_AUDIT_d5564df819582560da2033a5597b1e2a"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.degree_eq_directionDegree
#print "FLEET_AUDIT_2f87d986ac776863134f5dbf63a2225d"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_edge_count
#print "FLEET_AUDIT_ebf6ea46294facee0bbafa5d55ba4c53"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_star_local_optimal
#print "FLEET_AUDIT_f3ccc33ec10054a1d36077011b26f205"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.witnessGraph_star_local_optimal_ncard
#print "FLEET_AUDIT_bba8401a1b0d83d28bd00e4058449c1c"
#print axioms _root_.MathFleet.W33.StarLocalWitness6.counterexample_to_nonpositive_local_square_defect
