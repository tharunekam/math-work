import ArbitraryAlgebraicProfile
import OMAStatements.S_erdos_132

namespace Erdos132.AlgebraicRareTransfer

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances minRareCount)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pairs {V : Type*} (f : V ↪ Plane) : (V × V) ↪ (Plane × Plane) where
  toFun p := (f p.1, f p.2)
  inj' := by
    intro x y h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))

private theorem off_map {V : Type*} [DecidableEq V] (A : Finset V) (f : V ↪ Plane) :
    (A.map f).offDiag = A.offDiag.map (pairs f) := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,fun eq => ne (congrArg f eq)⟩,rfl⟩
  · intro h
    obtain ⟨⟨p,q⟩,hp,h⟩ := mem_map.mp h
    obtain ⟨pa,qa,ne⟩ := mem_offDiag.mp hp
    change (f p,f q) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact mem_offDiag.mpr ⟨mem_map.mpr ⟨p,pa,rfl⟩,mem_map.mpr ⟨q,qa,rfl⟩,f.injective.ne ne⟩

/-- Exact unordered multiplicity, not just an ordered-pair estimate.
A uniform similarity is unnecessary; the fibers of the two labelings agree. -/
theorem pairMultiplicity_profile {V : Type*} [DecidableEq V]
    (A : Finset V) (f g : V ↪ Plane)
    (h : ∀ i j k l : V, dist (g i) (g j) = dist (g k) (g l) ↔
      dist (f i) (f j) = dist (f k) (f l)) (i j : V) :
    pairMultiplicity (A.map g) (dist (g i) (g j)) =
      pairMultiplicity (A.map f) (dist (f i) (f j)) := by
  classical
  have same : A.offDiag.filter ((fun p : Plane × Plane =>
        dist p.1 p.2 = dist (g i) (g j)) ∘ pairs g) =
      A.offDiag.filter ((fun p : Plane × Plane =>
        dist p.1 p.2 = dist (f i) (f j)) ∘ pairs f) := by
    apply filter_congr
    intro p _
    exact h p.1 p.2 i j
  simp only [pairMultiplicity, off_map, filter_map, card_map, same]

private theorem rare_le {V : Type*} [DecidableEq V] (A : Finset V)
    (f g : V ↪ Plane)
    (h : ∀ i j k l : V, dist (g i) (g j) = dist (g k) (g l) ↔
      dist (f i) (f j) = dist (f k) (f l)) :
    (rareDistances (A.map f)).card ≤ (rareDistances (A.map g)).card := by
  classical
  let old : V × V → ℝ := fun p => dist (f p.1) (f p.2)
  let new : V × V → ℝ := fun p => dist (g p.1) (g p.2)
  let relabel : ℝ → ℝ := fun d =>
    if hd : ∃ p ∈ A.offDiag, old p = d then new hd.choose else 0
  have at_pair (p : V × V) (hp : p ∈ A.offDiag) : relabel (old p) = new p := by
    have ex : ∃ q ∈ A.offDiag, old q = old p := ⟨p,hp,rfl⟩
    change (if hd : ∃ q ∈ A.offDiag, old q = old p then new hd.choose else 0) = new p
    rw [dif_pos ex]
    exact (h ex.choose.1 ex.choose.2 p.1 p.2).mpr ex.choose_spec.2
  have rep {d : ℝ} (hd : d ∈ rareDistances (A.map f)) :
      ∃ p ∈ A.offDiag, old p = d := by
    have hm := (mem_filter.mp hd).1
    rw [off_map, map_eq_image, image_image] at hm
    exact mem_image.mp hm
  have maps (d : ℝ) (hd : d ∈ rareDistances (A.map f)) :
      relabel d ∈ rareDistances (A.map g) := by
    obtain ⟨p,hp,he⟩ := rep hd
    have rr : relabel d = new p := he ▸ at_pair p hp
    have oldRare := (mem_filter.mp hd).2
    rw [← he] at oldRare
    rw [rr]
    apply mem_filter.mpr
    constructor
    · rw [off_map]
      exact mem_image.mpr ⟨pairs g p, mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
    · rw [pairMultiplicity_profile A f g h p.1 p.2, card_map]
      simpa only [card_map] using oldRare
  have inj : Set.InjOn relabel (↑(rareDistances (A.map f)) : Set ℝ) := by
    intro d hd e he eq
    obtain ⟨p,hp,dp⟩ := rep hd
    obtain ⟨q,hq,dq⟩ := rep he
    rw [← dp, ← dq, at_pair p hp, at_pair q hq] at eq
    exact dp.symm.trans (((h p.1 p.2 q.1 q.2).mp eq).trans dq)
  exact card_le_card_of_injOn relabel maps inj

/-- Exact count of the canonical rare lengths, including the realized-label
condition and the threshold of one unordered pair per site. -/
theorem rare_card_profile {V : Type*} [DecidableEq V] (A : Finset V)
    (f g : V ↪ Plane)
    (h : ∀ i j k l : V, dist (g i) (g j) = dist (g k) (g l) ↔
      dist (f i) (f j) = dist (f k) (f l)) :
    (rareDistances (A.map g)).card = (rareDistances (A.map f)).card := by
  exact le_antisymm (rare_le A g f (fun i j k l => (h i j k l).symm))
    (rare_le A f g h)

private theorem metric_sq (x y : Plane) :
    (dist x y)^2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem eq_square (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b ↔ a^2 = b^2 := by
  constructor
  · intro h
    rw [h]
  · intro h
    calc
      a = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
      _ = Real.sqrt (b^2) := congrArg Real.sqrt h
      _ = b := Real.sqrt_sq hb

def algebraicSites (A : Finset Plane) : Prop :=
  ∀ x ∈ A, ∀ k : Fin 2, IsAlgebraic ℚ (x k)

/-- Every finite Euclidean set has a real-algebraic counterpart with the
same cardinality and exactly the same canonical rare-distance count. -/
theorem realize_rare (A : Finset Plane) :
    ∃ B : Finset Plane, B.card = A.card ∧
      (rareDistances B).card = (rareDistances A).card ∧ algebraicSites B := by
  classical
  let V := {x : Plane // x ∈ A}
  let P : V → Fin 2 → ℝ := fun i k => i.val k
  have hP : Function.Injective P := by
    intro i j h
    have hzero : (dist i.val j.val)^2 = 0 := by
      rw [metric_sq]
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      change i.val 0 = j.val 0 at h0
      change i.val 1 = j.val 1 at h1
      simp [h0,h1]
    apply Subtype.ext
    apply dist_eq_zero.mp
    by_contra hn
    exact (pow_ne_zero 2 hn) hzero
  obtain ⟨Q,hQ,hprof,_,hinj⟩ := ArbitraryAlgebraicProfile.realize P
  let point : V → Plane := fun i => !₂[Q i 0,Q i 1]
  have hcoord (i : V) (k : Fin 2) : point i k = Q i k := by
    fin_cases k <;> simp [point]
  let f : V ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  let g : V ↪ Plane := ⟨point, by
    intro i j he
    apply hinj hP
    funext k
    simpa only [hcoord] using congrArg (fun x : Plane => x k) he⟩
  have gf (i j k l : V) : dist (g i) (g j) = dist (g k) (g l) ↔
      dist (f i) (f j) = dist (f k) (f l) := by
    rw [eq_square (dist (g i) (g j)) (dist (g k) (g l)) dist_nonneg dist_nonneg,
      eq_square (dist (f i) (f j)) (dist (f k) (f l)) dist_nonneg dist_nonneg]
    have gs (u v : V) : (dist (g u) (g v))^2 =
        AlgebraicProfileReconstruction.sq Q u v := by
      rw [metric_sq]
      change (point u 0 - point v 0)^2 + (point u 1 - point v 1)^2 = _
      simp only [hcoord, AlgebraicProfileReconstruction.sq]
    have fs (u v : V) : (dist (f u) (f v))^2 =
        AlgebraicProfileReconstruction.sq P u v := metric_sq _ _
    rw [gs, gs, fs, fs]
    exact (hprof i j k l).2
  let U : Finset V := univ
  have hf : U.map f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_map.mp hx
      change i.val = x at hi
      exact hi ▸ i.property
    · intro hx
      exact mem_map.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  refine ⟨U.map g, ?_, ?_, ?_⟩
  · rw [← hf, card_map, card_map]
  · rw [← hf]
    exact rare_card_profile U f g gf
  · intro x hx k
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    change IsAlgebraic ℚ (point i k)
    rw [hcoord]
    exact hQ i k

/-- The first unrestricted conjecture is equivalent to its restriction
to real-algebraic coordinates. This is a reduction, not the conjecture. -/
theorem two_rare_iff :
    (∀ A : Finset Plane, 5 ≤ A.card → 2 ≤ (rareDistances A).card) ↔
      (∀ A : Finset Plane, algebraicSites A → 5 ≤ A.card → 2 ≤ (rareDistances A).card) := by
  constructor
  · intro h A _ hA
    exact h A hA
  · intro h A hA
    obtain ⟨B,hB,hr,hAlg⟩ := realize_rare A
    rw [← hr]
    exact h B hAlg (by rw [hB]; exact hA)

/-- The same minimum is attained over algebraic configurations, so the
second unrestricted assertion has exactly the same algebraic restriction. -/
theorem minRareCount_eq (n : ℕ) :
    minRareCount n = sInf {k : ℕ | ∃ A : Finset Plane,
      algebraicSites A ∧ A.card = n ∧ (rareDistances A).card = k} := by
  unfold minRareCount
  congr 1
  ext k
  constructor
  · rintro ⟨A,hA,hk⟩
    obtain ⟨B,hB,hr,hAlg⟩ := realize_rare A
    exact ⟨B,hAlg,hB.trans hA,hr.trans hk⟩
  · rintro ⟨A,_,hA,hk⟩
    exact ⟨A,hA,hk⟩

end Erdos132.AlgebraicRareTransfer

#print axioms Erdos132.AlgebraicRareTransfer.pairMultiplicity_profile
#print axioms Erdos132.AlgebraicRareTransfer.rare_card_profile
#print axioms Erdos132.AlgebraicRareTransfer.realize_rare
#print axioms Erdos132.AlgebraicRareTransfer.two_rare_iff
#print axioms Erdos132.AlgebraicRareTransfer.minRareCount_eq
