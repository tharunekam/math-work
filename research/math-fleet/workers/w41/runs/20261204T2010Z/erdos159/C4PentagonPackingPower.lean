import C4PentagonPacking
import C4CanonicalDegreeBridge

/-! Quantitative equivalence between the Erdős 159 Ramsey bound and a power
bound for the vertices covered by disjoint pentagons in triangle-free graphs. -/

namespace Erdos159Research

open Finset SimpleGraph
open scoped Classical

universe u

/-- Count covered vertices without choosing an ordering of the five vertices
of the carrier beyond the copy already supplied. -/
theorem pentagon_packing_card_le {V : Type u} (G : SimpleGraph V)
    (P : List (Copy (cycleGraph 5) G)) (S : Finset V)
    (hp : P.Pairwise (fun f g => ∀ i j, f i ≠ g j))
    (hloc : ∀ f ∈ P, ∀ i, f i ∈ S) : 5 * P.length ≤ S.card := by
  classical
  induction P generalizing S with
  | nil => simp
  | cons f P ih =>
    let C := (Finset.univ : Finset (Fin 5)).map f.toEmbedding
    have hCS : C ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hloc f (by simp) i
    have hc : C.card = 5 := by simp [C]
    obtain ⟨hdisj, htail⟩ := List.pairwise_cons.mp hp
    have hrest : 5 * P.length ≤ (S \ C).card := by
      apply ih (S \ C) htail
      intro g hg j
      refine Finset.mem_sdiff.mpr ⟨hloc g (List.mem_cons_of_mem _ hg) j, ?_⟩
      intro hj
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
      exact hdisj g hg i j hi
    have hsum := Finset.card_sdiff_add_card_eq_card hCS
    simp only [List.length_cons]
    omega

/-- A remainder of the size given by the packing theorem costs at most
four times the three-halves power of the forbidden independent-set size. -/
theorem pentagon_remainder_le_three_halves {a n t : ℕ} (hn : 1 ≤ n)
    (ha : a ≤ n) (ht : t ≤ a * (Nat.sqrt (2*a-1) + 2)) :
    (t : ℝ) ≤ 4 * (n : ℝ) ^ (3/2 : ℝ) := by
  let s := Nat.sqrt (2*a-1)
  have hsn : s ≤ 2*n := (Nat.sqrt_le_self _).trans (by omega)
  have hs2 : s*s ≤ 2*n := (Nat.sqrt_le _).trans (by omega)
  have hs : (s+2)^2 ≤ 16*n := by nlinarith only [hsn, hs2, hn]
  have htn : t ≤ n*(s+2) := ht.trans (Nat.mul_le_mul_right _ ha)
  have hsquare : t^2 ≤ 16*n^3 := calc
    t^2 ≤ (n*(s+2))^2 := Nat.pow_le_pow_left htn 2
    _ = n^2*(s+2)^2 := by ring
    _ ≤ n^2*(16*n) := Nat.mul_le_mul_left _ hs
    _ = 16*n^3 := by ring
  have hreal : (t : ℝ)^2 ≤ 16*(n : ℝ)^3 := by exact_mod_cast hsquare
  have hrpow : ((n : ℝ) ^ (3/2 : ℝ)) ^ 2 = (n : ℝ)^3 := calc
    _ = ((n : ℝ) ^ (3/2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = (n : ℝ) ^ ((3/2 : ℝ)*2) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
    _ = _ := by norm_num
  have hnpos := Real.rpow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (3/2 : ℝ)
  apply (sq_le_sq₀ (Nat.cast_nonneg t) (mul_nonneg (by norm_num) hnpos)).mp
  nlinarith only [hreal, hrpow]

/-- Apart from the explicit three-halves error, a single disjoint packing
covers the order of every C₄-free graph with no independent n-set. -/
theorem exists_packing_covering_order {n m : ℕ} (G : SimpleGraph (Fin m))
    (hn : 1 ≤ n) (h4 : ¬ (cycleGraph 4).IsContained G)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ∃ P : List (Copy (cycleGraph 5) G),
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (m : ℝ) ≤ ((5 * P.length : ℕ) : ℝ) + 4*(n : ℝ)^(3/2 : ℝ) := by
  classical
  obtain ⟨I,hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have hcl : Gᶜ.IsClique (I : Set _) :=
    (SimpleGraph.isClique_compl (G := G)).mpr hI.isIndepSet
  have hiNum : G.indepNum ≤ n := by
    rw [← hI.card_eq]
    exact (Erdos159DegreeNormalization.compl_clique_card_lt G hi hcl).le
  obtain ⟨P,R,hp,_,_,hR,hcount⟩ := exists_pentagon_packing_with_small_remainder G h4
  have hb := pentagon_remainder_le_three_halves hn hiNum hR
  rw [Fintype.card_fin] at hcount
  have hreal : (m : ℝ) = ((5*P.length : ℕ) : ℝ) + R.card := by exact_mod_cast hcount
  exact ⟨P,hp,hreal.le.trans (add_le_add_left hb _)⟩

/-- One pair of constants controls the covered vertices of every disjoint
packing in every triangle-free, C₄-free graph with no independent n-set. -/
def PentagonPackingPowerBound : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
    ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    ∀ P : List (Copy (cycleGraph 5) G),
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      ((5 * P.length : ℕ) : ℝ) ≤ A * (n : ℝ)^(2-ε)

/-- A packing bound with constants ε,A gives an order bound with exponent
saving min(ε,1/2) and coefficient A+4. -/
theorem uniform_bound_of_pentagon_packing (h : PentagonPackingPowerBound) :
    Erdos159DegreeNormalization.UniformBound := by
  obtain ⟨ε,A,hε,hA,hp⟩ := h
  refine ⟨min ε (1/2), A+4, lt_min hε (by norm_num), by linarith, ?_⟩
  intro n m G hn h4 h3 hi
  obtain ⟨P,hd,hsize⟩ := exists_packing_covering_order G hn h4 hi
  have hpack := hp n m G hn h4 h3 hi P hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow₁ := Real.rpow_le_rpow_of_exponent_le hn1
    (show 2-ε ≤ 2-min ε (1/2) from sub_le_sub_left (min_le_left _ _) _)
  have hpow₂ := Real.rpow_le_rpow_of_exponent_le hn1
    (show (3/2 : ℝ) ≤ 2-min ε (1/2) by linarith [min_le_right ε (1/2 : ℝ)])
  have hA0 : 0 ≤ A := by linarith
  nlinarith only [hsize, hpack, mul_le_mul_of_nonneg_left hpow₁ hA0, hpow₂]

/-- Exact equivalence with the registered Ramsey statement. -/
theorem pentagon_packing_power_iff_root :
    PentagonPackingPowerBound ↔ (type_of% @Erdos159.erdos_159) := by
  constructor
  · intro h
    obtain ⟨ε,A,hε,hA,hb⟩ := uniform_bound_of_pentagon_packing h
    apply Erdos159CanonicalNormalization.root_of_canonical_low
    exact ⟨ε,A,hε,hA,fun n m G hn h4 h3 hi _ => hb n m G hn h4 h3 hi⟩
  · intro h
    obtain ⟨ε,A,hε,hA,hb⟩ := Erdos159DegreeNormalization.uniform_of_erdos159 h
    refine ⟨ε,A,hε,hA,?_⟩
    intro n m G hn h4 h3 hi P hd
    have hc := pentagon_packing_card_le G P Finset.univ hd (fun _ _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact (show ((5*P.length : ℕ) : ℝ) ≤ m by exact_mod_cast hc).trans (hb n m G hn h4 h3 hi)

end Erdos159Research
