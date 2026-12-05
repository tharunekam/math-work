import OMAReductions.R_erdos_132_R1_H1_R1_H4_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- CollinearRare
section
namespace Erdos132.CollinearRare
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- A coordinate on a finite collinear set, in the distance units of the plane. -/
theorem line_coordinate (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    ∃ f : Plane → ℝ, ∀ x ∈ A, ∀ y ∈ A, dist x y = |f x - f y| := by
  classical
  obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  let r (x : Plane) : ℝ := if hx : x ∈ A then (hv x hx).choose else 0
  have hr (x : Plane) (hx : x ∈ A) : x = r x • v +ᵥ o := by
    simpa [r, hx] using (hv x hx).choose_spec
  refine ⟨fun x => r x * ‖v‖, ?_⟩
  intro x hx y hy
  calc
    dist x y = dist (r x • v +ᵥ o) (r y • v +ᵥ o) := congrArg₂ dist (hr x hx) (hr y hy)
    _ = |r x - r y| * ‖v‖ := by
      rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ = |r x * ‖v‖ - r y * ‖v‖| := by rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]

private theorem coordinate_injective {A : Finset Plane} {f : Plane → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, dist x y = |f x - f y|) :
    Set.InjOn f (A : Set Plane) := by
  intro a ha b hb he
  apply dist_eq_zero.mp
  simp [hf a ha b hb, he]

/- For fixed positive distance, code each ordered pair by its left endpoint and
its orientation. The largest point never occurs as a left endpoint. -/
theorem ordered_edges_le_twice_pred (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane))
    (d : ℝ) : (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * (A.card - 1) := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨f, hf⟩ := line_coordinate A hc
  have hfInj := coordinate_injective hf
  obtain ⟨m, hm, hmax⟩ := A.exists_max_image f hA
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  let T := (A.erase m) ×ˢ (Finset.univ : Finset Bool)
  let code (p : Plane × Plane) : Plane × Bool :=
    if f p.1 < f p.2 then (p.1, true) else (p.2, false)
  have data {a b : Plane} (h : (a,b) ∈ F) :
      a ∈ A ∧ b ∈ A ∧ f a ≠ f b ∧ |f a - f b| = d := by
    obtain ⟨hab, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
    exact ⟨ha, hb, fun he => hne (hfInj ha hb he), (hf a ha b hb).symm.trans hd⟩
  have hcard : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha, hb, hne, _⟩ := data hab
      by_cases h : f a < f b
      · have hm' : a ≠ m := by
          rintro rfl
          exact (not_lt_of_ge (hmax b hb)) h
        simpa [T, code, h] using (And.intro ha hm')
      · have hm' : b ≠ m := by
          rintro rfl
          exact h (lt_of_le_of_ne (hmax a ha) hne)
        simpa [T, code, h] using (And.intro hb hm')
    · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
      obtain ⟨ha, hb, hne, hd⟩ := data hab
      obtain ⟨hu, hv, hne', hd'⟩ := data huv
      by_cases h : f a < f b <;> by_cases h' : f u < f v <;> simp [code, h, h'] at he
      · subst u
        rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hd
        rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at hd'
        exact Prod.ext rfl (hfInj hb hv (by linarith))
      · subst v
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hd
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h'))] at hd'
        exact Prod.ext (hfInj ha hu (by linarith)) rfl
  have ht : T.card = (A.card - 1) * 2 := by simp [T, card_erase_of_mem hm]
  change F.card ≤ _
  omega

theorem multiplicity_le_pred (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane))
    (d : ℝ) : pairMultiplicity A d ≤ A.card - 1 := by
  exact Nat.div_le_of_le_mul (ordered_edges_le_twice_pred A hc d)

theorem realized_pos {A : Finset Plane} {d : ℝ}
    (h : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨a,b⟩, hab, hd⟩ := mem_image.mp h
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have htwo : 1 < F.card := by
    apply Finset.one_lt_card.mpr
    exact ⟨(a,b), mem_filter.mpr ⟨hab,hd⟩, (b,a),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hne.symm⟩, (dist_comm b a).trans hd⟩,
      fun he => hne (congrArg Prod.fst he)⟩
  change 1 ≤ F.card / 2
  omega

theorem rare_eq_realized (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd, realized_pos hd, (multiplicity_le_pred A hc d).trans (Nat.sub_le _ _)⟩

/- Distances from a least point distinguish all other points. -/
theorem pred_card_le_rare (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    A.card - 1 ≤ (rareDistances A).card := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨f, hf⟩ := line_coordinate A hc
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image f hA
  rw [rare_eq_realized A hc, ← card_erase_of_mem hm]
  apply Finset.card_le_card_of_injOn (fun a => dist m a)
  · intro a ha
    obtain ⟨ham, ha'⟩ := mem_erase.mp ha
    exact mem_image.mpr ⟨(m,a), mem_offDiag.mpr ⟨hm,ha',ham.symm⟩,rfl⟩
  · intro a ha b hb he
    have ha' := (mem_erase.mp ha).2
    have hb' := (mem_erase.mp hb).2
    change dist m a = dist m b at he
    rw [hf m hm a ha', hf m hm b hb', abs_of_nonpos (sub_nonpos.mpr (hmin a ha')),
      abs_of_nonpos (sub_nonpos.mpr (hmin b hb'))] at he
    exact coordinate_injective hf ha' hb' (by linarith)

end Erdos132.CollinearRare
end

-- FrequencyBudget
section
namespace Erdos132.FrequencyBudget

open Finset
open scoped Classical
open OMA.S_erdos_132

/- The total budget is the ordered off-diagonal, with each frequent
distance accounting for at least twice (n+1) of its members. -/
theorem frequent_budget (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    let F := D.filter (fun d => A.card < pairMultiplicity A d)
    (2*(A.card+1))*F.card ≤ A.card*(A.card-1) := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.filter (fun d => A.card < pairMultiplicity A d)
  let c := fun d : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card
  change (2*(A.card+1))*F.card ≤ _
  calc
    (2*(A.card+1))*F.card = ∑ _d ∈ F, 2*(A.card+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ F, c d := by
      apply sum_le_sum
      intro d hd
      have h := (mem_filter.mp hd).2
      change A.card < c d / 2 at h
      omega
    _ ≤ ∑ d ∈ D, c d := sum_le_sum_of_subset (filter_subset _ _)
    _ = A.offDiag.card := by
      symm
      apply card_eq_sum_card_fiberwise
      exact fun p hp => mem_image_of_mem _ hp
    _ = A.card*(A.card-1) := by rw [offDiag_card, Nat.mul_sub]; simp

/- For at least two sites, the number of rare distances plus floor(n/2)
strictly exceeds the number of distinct realized distances. -/
theorem distinct_lt_rare_add_half (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : 2 ≤ A.card) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card < (rareDistances A).card + A.card/2 := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.filter (fun d => A.card < pairMultiplicity A d)
  have hb : (2*(A.card+1))*F.card ≤ A.card*(A.card-1) := frequent_budget A
  have hf : F.card < A.card/2 := by
    by_contra! h
    have h₁ : A.card-1 ≤ 2*F.card := by omega
    have h₂ := Nat.mul_le_mul_right (A.card+1) h₁
    have h₃ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self A.card) (by omega : 0 < A.card-1)
    apply (Nat.not_lt_of_ge ?_) h₃
    calc
      (A.card-1)*(A.card+1) ≤ (2*F.card)*(A.card+1) := h₂
      _ = (2*(A.card+1))*F.card := by ac_rfl
      _ ≤ A.card*(A.card-1) := hb
      _ = (A.card-1)*A.card := Nat.mul_comm _ _
  have heq : D.filter (fun d => ¬ A.card < pairMultiplicity A d) = rareDistances A := by
    ext d
    change (d ∈ D.filter _ ↔ d ∈ D.filter _)
    simp only [mem_filter, not_lt]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,Erdos132.CollinearRare.realized_pos hd,h⟩
    · rintro ⟨hd,_,h⟩
      exact ⟨hd,h⟩
  have hsum := card_filter_add_card_filter_not (s := D) (fun d => A.card < pairMultiplicity A d)
  rw [heq] at hsum
  change F.card + (rareDistances A).card = D.card at hsum
  change D.card < _
  omega

end Erdos132.FrequencyBudget
end

-- Bridge
section
namespace Erdos132.FiveBridge

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Lexicographic enumeration of the ten unordered pairs of labels. -/
def edge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private def oriented (z : Bool × Fin 10) : Fin 5 × Fin 5 :=
  if z.1 then (edge z.2).swap else edge z.2

private theorem oriented_injective : Function.Injective oriented := by decide
private theorem oriented_distinct : ∀ z, (oriented z).1 ≠ (oriented z).2 := by decide
private theorem oriented_covers : ∀ x y : Fin 5, x ≠ y → ∃ z, oriented z = (x,y) := by decide

/- Ordered-pair multiplicity agrees with the count in the ten undirected slots. -/
theorem pairMultiplicity_eq_edge_count (A : Finset Plane) (p : Fin 5 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i = x) (d : ℝ) :
    pairMultiplicity A d =
      (univ.filter (fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2) = d)).card := by
  classical
  let f : Bool × Fin 10 ↪ Plane × Plane :=
    ⟨fun z => (p (oriented z).1, p (oriented z).2), fun u v huv =>
      oriented_injective (Prod.ext (hp (congrArg Prod.fst huv)) (hp (congrArg Prod.snd huv)))⟩
  have hmap : A.offDiag = univ.map f := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
      obtain ⟨i,rfl⟩ := (hr x).mp hx
      obtain ⟨j,rfl⟩ := (hr y).mp hy
      obtain ⟨z,hz⟩ := oriented_covers i j (fun he => hxy (congrArg p he))
      apply mem_map.mpr
      refine ⟨z,mem_univ _,?_⟩
      change (p (oriented z).1,p (oriented z).2) = (p i,p j)
      rw [hz]
    · intro h
      obtain ⟨z,_,he⟩ := mem_map.mp h
      have hx : p (oriented z).1 = x := congrArg Prod.fst he
      have hy : p (oriented z).2 = y := congrArg Prod.snd he
      exact mem_offDiag.mpr ⟨(hr _).mpr ⟨_,hx⟩, (hr _).mpr ⟨_,hy⟩,
        fun hxy => oriented_distinct z (hp (hx.trans (hxy.trans hy.symm)))⟩
  let G := univ.filter (fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2) = d)
  have he : (univ.filter (fun z : Bool × Fin 10 => dist (f z).1 (f z).2 = d)) =
      (univ : Finset Bool) ×ˢ G := by
    ext ⟨b,k⟩
    simp only [G, mem_filter, mem_product, mem_univ, true_and]
    cases b
    · rfl
    · change dist (p (edge k).2) (p (edge k).1) = d ↔ dist (p (edge k).1) (p (edge k).2) = d
      rw [dist_comm (p (edge k).2) (p (edge k).1)]
  unfold pairMultiplicity
  rw [hmap, filter_map, card_map]
  change (univ.filter (fun z : Bool × Fin 10 => dist (f z).1 (f z).2 = d)).card / 2 = G.card
  rw [he,card_product]
  simp

/- A hypothetical five-site failure has two positive squared lengths, with
at most four of the ten unordered pairs outside a single length class. -/
theorem five_pattern (A : Finset Plane) (hn : A.card = 5)
    (hrare : (rareDistances A).card < 2) :
    ∃ (p : Fin 5 → Plane) (a b : ℝ) (mask : Fin 10 → Bool),
      Function.Injective p ∧ (∀ x, x ∈ A ↔ ∃ i, p i = x) ∧
      0 < a ∧ 0 < b ∧ (univ.filter (fun k => mask k = true)).card ≤ 4 ∧
      ∀ k, dist (p (edge k).1) (p (edge k).2) ^ 2 = if mask k then b else a := by
  classical
  let iso := (A.equivFinOfCardEq hn).symm
  let p : Fin 5 → Plane := fun i => (iso i).val
  have hp : Function.Injective p := fun _ _ he => iso.injective (Subtype.ext he)
  have hr : ∀ x, x ∈ A ↔ ∃ i, p i = x := by
    intro x
    constructor
    · intro hx
      exact ⟨iso.symm ⟨x,hx⟩, congrArg Subtype.val (iso.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (iso i).property
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let len := fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2)
  have hm : ∀ k, len k ∈ D := by
    intro k
    apply mem_image.mpr
    refine ⟨(p (edge k).1,p (edge k).2), mem_offDiag.mpr ⟨(hr _).mpr ⟨_,rfl⟩,
      (hr _).mpr ⟨_,rfl⟩, ?_⟩,rfl⟩
    exact fun h => oriented_distinct (false,k) (hp h)
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  have hD : D.card ≤ 2 := by
    have h := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change D.card < _ at h
    omega
  have hmajor : ∃ a ∈ D, 5 < pairMultiplicity A a := by
    by_contra! h
    have hsub : D ⊆ rareDistances A := by
      intro d hd
      exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,by simpa [hn] using h d hd⟩
    have hone : D.card ≤ 1 := by have := card_le_card hsub; omega
    let a := len 0
    have hall : ∀ k, len k = a := fun k => card_le_one.mp hone _ (hm k) _ (hm 0)
    have hcount : pairMultiplicity A a = 10 := by
      rw [pairMultiplicity_eq_edge_count A p hp hr a]
      change (univ.filter (fun k => len k = a)).card = 10
      simp [hall]
    exact (by have := h a (hm 0); omega : False)
  obtain ⟨a,ha,hfreq⟩ := hmajor
  have hsecond : ∃ b ∈ D, ∀ d ∈ D, d ≠ a → d = b := by
    by_cases h : (D.erase a).Nonempty
    · obtain ⟨b,hb⟩ := h
      refine ⟨b,(mem_erase.mp hb).2,?_⟩
      have hsmall : (D.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
      exact fun d hd hne => card_le_one.mp hsmall _ (mem_erase.mpr ⟨hne,hd⟩) _ hb
    · exact ⟨a,ha,fun d hd hne => (h ⟨d,mem_erase.mpr ⟨hne,hd⟩⟩).elim⟩
  obtain ⟨b,hb,hs⟩ := hsecond
  let mask := fun k : Fin 10 => decide (len k ≠ a)
  refine ⟨p,a^2,b^2,mask,hp,hr,sq_pos_of_pos (hpos _ ha),sq_pos_of_pos (hpos _ hb),?_,?_⟩
  · have hedge := pairMultiplicity_eq_edge_count A p hp hr a
    change pairMultiplicity A a = (univ.filter (fun k => len k = a)).card at hedge
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (fun k => mask k = true)
    have same : (univ.filter (fun k : Fin 10 => ¬mask k = true)) =
        univ.filter (fun k => len k = a) := by
      ext k
      simp [mask]
    rw [same] at hsum
    simp only [card_univ, Fintype.card_fin] at hsum
    omega
  · intro k
    change len k ^ 2 = if mask k then b^2 else a^2
    by_cases h : len k = a
    · simp [mask,h]
    · have he : mask k = true := by simp [mask,h]
      rw [he,if_pos rfl, hs _ (hm k) h]

end Erdos132.FiveBridge
end

-- PlanarGram
section
namespace Erdos132.PlanarGram

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Squared Euclidean distance. -/
noncomputable def sqDist (x y : Plane) : ℝ := dist x y ^ 2

theorem sqDist_pos {x y : Plane} (h : x ≠ y) : 0 < sqDist x y :=
  pow_pos (dist_pos.mpr h) _

theorem sqDist_coords (x y : Plane) :
    sqDist x y = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [sqDist, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/- The determinant of twice the Gram matrix with point 0 as origin, in
lexicographic order on the six unordered pairs of four points. -/
def gramPolynomial (s01 s02 s03 s12 s13 s23 : ℝ) : ℝ :=
  let a := 2*s01
  let b := 2*s02
  let c := 2*s03
  let u := s01+s02-s12
  let v := s01+s03-s13
  let w := s02+s03-s23
  a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2

/- Three vectors in the Euclidean plane have vanishing Gram determinant. -/
theorem gram_eq_zero (p₀ p₁ p₂ p₃ : Plane) :
    gramPolynomial (sqDist p₀ p₁) (sqDist p₀ p₂) (sqDist p₀ p₃)
      (sqDist p₁ p₂) (sqDist p₁ p₃) (sqDist p₂ p₃) = 0 := by
  simp only [gramPolynomial, sqDist_coords]
  ring

end Erdos132.PlanarGram
end

-- FiveColors
section
namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def edgeAt : Fin 10 → Fin 5 × Fin 5 := ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def edgeIndex : Fin 5 → Fin 5 → Fin 10 := ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def quads : Fin 5 → Fin 4 → Fin 5 := ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4], ![1, 2, 3, 4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def partitions : Fin 10 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 2, 1, 3, 4], ![0, 3, 1, 2, 4], ![0, 4, 1, 2, 3], ![1, 2, 0, 3, 4], ![1, 3, 0, 2, 4], ![1, 4, 0, 2, 3], ![2, 3, 0, 1, 4], ![2, 4, 0, 1, 3], ![3, 4, 0, 1, 2]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
inductive Shape where
  | one | threeA | quadratic | other | threeB | quadraticB | two | allLight | oneThirdA | oneThirdB | half
  deriving DecidableEq
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
inductive Kind where
  | one | three | two | half | quad | other
  deriving DecidableEq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def shape : Bool → Bool → Bool → Bool → Bool → Bool → Shape
  | false, false, false, false, false, false => .one
  | false, false, false, false, false, true => .threeA
  | false, false, false, false, true, false => .threeA
  | false, false, false, false, true, true => .quadratic
  | false, false, false, true, false, false => .threeA
  | false, false, false, true, false, true => .quadratic
  | false, false, false, true, true, false => .quadratic
  | false, false, false, true, true, true => .threeB
  | false, false, true, false, false, false => .threeA
  | false, false, true, false, false, true => .quadratic
  | false, false, true, false, true, false => .quadratic
  | false, false, true, false, true, true => .oneThirdA
  | false, false, true, true, false, false => .two
  | false, false, true, true, false, true => .other
  | false, false, true, true, true, false => .other
  | false, false, true, true, true, true => .quadraticB
  | false, true, false, false, false, false => .threeA
  | false, true, false, false, false, true => .quadratic
  | false, true, false, false, true, false => .two
  | false, true, false, false, true, true => .other
  | false, true, false, true, false, false => .quadratic
  | false, true, false, true, false, true => .oneThirdA
  | false, true, false, true, true, false => .other
  | false, true, false, true, true, true => .quadraticB
  | false, true, true, false, false, false => .quadratic
  | false, true, true, false, false, true => .threeB
  | false, true, true, false, true, false => .other
  | false, true, true, false, true, true => .quadraticB
  | false, true, true, true, false, false => .other
  | false, true, true, true, false, true => .quadraticB
  | false, true, true, true, true, false => .half
  | false, true, true, true, true, true => .oneThirdB
  | true, false, false, false, false, false => .threeA
  | true, false, false, false, false, true => .two
  | true, false, false, false, true, false => .quadratic
  | true, false, false, false, true, true => .other
  | true, false, false, true, false, false => .quadratic
  | true, false, false, true, false, true => .other
  | true, false, false, true, true, false => .oneThirdA
  | true, false, false, true, true, true => .quadraticB
  | true, false, true, false, false, false => .quadratic
  | true, false, true, false, false, true => .other
  | true, false, true, false, true, false => .threeB
  | true, false, true, false, true, true => .quadraticB
  | true, false, true, true, false, false => .other
  | true, false, true, true, false, true => .half
  | true, false, true, true, true, false => .quadraticB
  | true, false, true, true, true, true => .oneThirdB
  | true, true, false, false, false, false => .quadratic
  | true, true, false, false, false, true => .other
  | true, true, false, false, true, false => .other
  | true, true, false, false, true, true => .half
  | true, true, false, true, false, false => .threeB
  | true, true, false, true, false, true => .quadraticB
  | true, true, false, true, true, false => .quadraticB
  | true, true, false, true, true, true => .oneThirdB
  | true, true, true, false, false, false => .oneThirdA
  | true, true, true, false, false, true => .quadraticB
  | true, true, true, false, true, false => .quadraticB
  | true, true, true, false, true, true => .oneThirdB
  | true, true, true, true, false, false => .quadraticB
  | true, true, true, true, false, true => .oneThirdB
  | true, true, true, true, true, false => .oneThirdB
  | true, true, true, true, true, true => .allLight

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def kind : Shape → Kind
  | .one => .one
  | .threeA => .three
  | .quadratic => .quad
  | .other => .other
  | .threeB => .three
  | .quadraticB => .quad
  | .two => .two
  | .allLight => .other
  | .oneThirdA => .other
  | .oneThirdB => .other
  | .half => .half

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def factor (x : ℝ) : Shape → ℝ
  | .one => 4
  | .threeA => -2*x*(x-3)
  | .quadratic => -2*(x^2-4*x+1)
  | .other => -2*(x+1)*(x^2-3*x+1)
  | .threeB => -2*x^2*(x-3)
  | .quadraticB => -2*x*(x^2-4*x+1)
  | .two => -4*x^2*(x-2)
  | .allLight => 4*x^3
  | .oneThirdA => 2*(3*x-1)
  | .oneThirdB => 2*x*(3*x-1)
  | .half => 4*(2*x-1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def weight (b : Bool) (x : ℝ) : ℝ := if b then x else 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem shape_eq (a b c d e f : Bool) (x : ℝ) :
    gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = factor x (shape a b c d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [weight,shape,factor,gramPolynomial] <;> ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def constraint (x : ℝ) : Kind → Prop
  | .one => False
  | .three => x=3
  | .two => x=2
  | .half => 2*x=1
  | .quad => x^2-4*x+1=0
  | .other => True

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem constr_of_zero (s : Shape) (x : ℝ) (hx : 0<x) (h : factor x s=0) :
    constraint x (kind s) := by
  cases s <;> simp only [factor,kind,constraint] at * <;> try trivial
  all_goals
    simp [mul_eq_zero, hx.ne', pow_ne_zero _ hx.ne'] at h <;> linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def quadShape (f : Fin 10 → Bool) (i : Fin 5) : Shape :=
  let q := quads i
  let z := fun a b => f (edgeIndex (q a) (q b))
  shape (z 0 1) (z 0 2) (z 0 3) (z 1 2) (z 1 3) (z 2 3)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def twins (f : Fin 10 → Bool) (k : Fin 10) : Bool :=
  let q := partitions k
  let z := fun a b => !(f (edgeIndex (q a) (q b)))
  z 0 2 && z 0 3 && z 0 4 && z 1 2 && z 1 3 && z 1 4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def occurs (f : Fin 10 → Bool) (s : Kind) : Prop := ∃ i : Fin 5, kind (quadShape f i) = s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def witness (f : Fin 10 → Bool) : Prop :=
  (∃ k : Fin 10, twins f k = true) ∨ occurs f .one ∨
    (occurs f .quad ∧ (occurs f .three ∨ occurs f .two ∨ occurs f .half))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (f : Fin 10 → Bool) (s : Kind) : Decidable (occurs f s) :=
  inferInstanceAs (Decidable (∃ i : Fin 5, kind (quadShape f i) = s))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (f : Fin 10 → Bool) : Decidable (witness f) :=
  inferInstanceAs (Decidable ((∃ k : Fin 10, twins f k = true) ∨ occurs f .one ∨
    (occurs f .quad ∧ (occurs f .three ∨ occurs f .two ∨ occurs f .half))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block0 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block1 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block2 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block3 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block4 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block5 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block6 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block7 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block8 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block9 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block10 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block11 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block12 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block13 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block14 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block15 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block16 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block17 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block18 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block19 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block20 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block21 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block22 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block23 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block24 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block25 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block26 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block27 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block28 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block29 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block30 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem block31 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, true, true, f, g, h, i, j] := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem exhaustive (f : Fin 10 → Bool)
    (hl : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card ≤ 4) : witness f := by
  have cases10 (a b c d e f g h i j : Bool) :
      ((univ : Finset (Fin 10)).filter (fun k => ![a, b, c, d, e, f, g, h, i, j] k = true)).card ≤ 4 →
      witness ![a, b, c, d, e, f, g, h, i, j] := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e
    · exact block0 f g h i j
    · exact block1 f g h i j
    · exact block2 f g h i j
    · exact block3 f g h i j
    · exact block4 f g h i j
    · exact block5 f g h i j
    · exact block6 f g h i j
    · exact block7 f g h i j
    · exact block8 f g h i j
    · exact block9 f g h i j
    · exact block10 f g h i j
    · exact block11 f g h i j
    · exact block12 f g h i j
    · exact block13 f g h i j
    · exact block14 f g h i j
    · exact block15 f g h i j
    · exact block16 f g h i j
    · exact block17 f g h i j
    · exact block18 f g h i j
    · exact block19 f g h i j
    · exact block20 f g h i j
    · exact block21 f g h i j
    · exact block22 f g h i j
    · exact block23 f g h i j
    · exact block24 f g h i j
    · exact block25 f g h i j
    · exact block26 f g h i j
    · exact block27 f g h i j
    · exact block28 f g h i j
    · exact block29 f g h i j
    · exact block30 f g h i j
    · exact block31 f g h i j
  have hfun : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by funext i; fin_cases i <;> rfl
  rw [hfun] at hl ⊢
  exact cases10 _ _ _ _ _ _ _ _ _ _ hl

end Erdos132.FiveColors
end

-- GramConnector
section
namespace Erdos132.PlanarGram
open EuclideanGeometry

theorem not_three_common {ι : Type*} (p : ι → Plane) (hp : Function.Injective p)
    {a b c d e : ι} (hab : a ≠ b) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {R S : ℝ}
    (hac : sqDist (p a) (p c) = R) (had : sqDist (p a) (p d) = R)
    (hae : sqDist (p a) (p e) = R) (hbc : sqDist (p b) (p c) = S)
    (hbd : sqDist (p b) (p d) = S) (hbe : sqDist (p b) (p e) = S) : False := by
  have compare {x y z : Plane} {q : ℝ} (hy : sqDist x y = q) (hz : sqDist x z = q) :
      dist y x = dist z x := by
    rw [dist_comm y x, dist_comm z x]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hy.trans hz.symm)
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have out := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim
    (hp.ne hab) (hp.ne hcd) rfl (compare had hac) (compare hae hac)
    rfl (compare hbd hbc) (compare hbe hbc)
  exact out.elim (fun h => hce (hp h).symm) (fun h => hde (hp h).symm)

theorem gramPolynomial_scale (A x y z u v w : ℝ) :
    gramPolynomial (A*x) (A*y) (A*z) (A*u) (A*v) (A*w) =
      A^3 * gramPolynomial x y z u v w := by
  unfold gramPolynomial
  ring

theorem gram_at_scale {ι : Type*} (p : ι → Plane) (w : ι → ι → ℝ)
    {A : ℝ} (hA : 0 < A) (hw : ∀ i j, i ≠ j → sqDist (p i) (p j) = A * w i j)
    (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    gramPolynomial (w a b) (w a c) (w a d) (w b c) (w b d) (w c d) = 0 := by
  have h := gram_eq_zero (p a) (p b) (p c) (p d)
  rw [hw a b hab, hw a c hac, hw a d had, hw b c hbc, hw b d hbd, hw c d hcd,
    gramPolynomial_scale] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hA.ne')

end Erdos132.PlanarGram
end

-- FiveObstruction
section
namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram
open scoped Classical

private theorem edge_ends : ∀ i j : Fin 5, i ≠ j →
    edgeAt (edgeIndex i j) = (i,j) ∨ edgeAt (edgeIndex i j) = (j,i) := by decide
private theorem quartets_inj : ∀ i : Fin 5, Function.Injective (quads i) := by
  intro i
  change ∀ a b, quads i a = quads i b → a=b
  exact (by decide : ∀ (i : Fin 5) (a b : Fin 4), quads i a = quads i b → a=b) i
private theorem parts_inj : ∀ i : Fin 10, Function.Injective (partitions i) := by
  intro i
  exact (by decide : ∀ (i : Fin 10) (a b : Fin 5), partitions i a = partitions i b → a=b) i

private theorem all_six_false : ∀ a b c d e f : Bool,
    ((!a) && (!b) && (!c) && (!d) && (!e) && (!f)) = true →
    a=false ∧ b=false ∧ c=false ∧ d=false ∧ e=false ∧ f=false := by decide

/- All four-site determinants vanish and no two circles share three labeled sites. -/
theorem geometric_facts (p : Fin 5 → Plane) (hp : Function.Injective p)
    (a b : ℝ) (ha : 0<a) (f : Fin 10 → Bool)
    (lengths : ∀ k, dist (p (edgeAt k).1) (p (edgeAt k).2)^2 =
      if f k then b else a) :
    (∀ k, twins f k ≠ true) ∧ (∀ i, factor (b/a) (quadShape f i)=0) := by
  let x := b/a
  have raw (i j : Fin 5) (hne : i ≠ j) :
      sqDist (p i) (p j) = if f (edgeIndex i j) then b else a := by
    have h := lengths (edgeIndex i j)
    rcases edge_ends i j hne with ij | ji
    · simpa [ij,sqDist] using h
    · simpa [ji,sqDist,dist_comm (p j) (p i)] using h
  let w := fun i j => weight (f (edgeIndex i j)) x
  have scaled (i j : Fin 5) (h : i ≠ j) : sqDist (p i) (p j) = a*w i j := by
    rw [raw i j h]
    cases e : f (edgeIndex i j) <;> simp [w,weight,e,x,ha.ne'] <;> field_simp
  constructor
  · intro k hk
    let q := partitions k
    have inj : Function.Injective q := parts_inj k
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := all_six_false _ _ _ _ _ _ hk
    apply not_three_common p hp (a:=q 0) (b:=q 1) (c:=q 2) (d:=q 3) (e:=q 4)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (R:=a) (S:=a)
    · rw [raw (q 0) (q 2) (inj.ne (by decide)), e1] <;> rfl
    · rw [raw (q 0) (q 3) (inj.ne (by decide)), e2] <;> rfl
    · rw [raw (q 0) (q 4) (inj.ne (by decide)), e3] <;> rfl
    · rw [raw (q 1) (q 2) (inj.ne (by decide)), e4] <;> rfl
    · rw [raw (q 1) (q 3) (inj.ne (by decide)), e5] <;> rfl
    · rw [raw (q 1) (q 4) (inj.ne (by decide)), e6] <;> rfl
  · intro i
    let q := quads i
    have inj : Function.Injective q := quartets_inj i
    have hg := gram_at_scale p w ha scaled (q 0) (q 1) (q 2) (q 3)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    change factor x (shape _ _ _ _ _ _) = 0
    rw [← shape_eq]
    exact hg

theorem disprove_witness (f : Fin 10 → Bool) (x : ℝ) (hx : 0<x)
    (noTwins : ∀ k, twins f k ≠ true) (zero : ∀ i, factor x (quadShape f i)=0)
    (hw : witness f) : False := by
  have atKind (s : Kind) (h : occurs f s) : constraint x s := by
    obtain ⟨i,hi⟩ := h
    simpa [hi] using constr_of_zero (quadShape f i) x hx (zero i)
  rcases hw with ⟨k,hk⟩ | hOne | ⟨hQuad,hs⟩
  · exact noTwins k hk
  · exact atKind .one hOne
  · have hq : x^2-4*x+1=0 := atKind .quad hQuad
    rcases hs with h | h | h
    · have he : x=3 := atKind .three h
      rw [he] at hq
      norm_num at hq
    · have he : x=2 := atKind .two h
      rw [he] at hq
      norm_num at hq
    · have he : 2*x=1 := atKind .half h
      have he' : x=1/2 := by linarith
      rw [he'] at hq
      norm_num at hq

/- Six equal lengths already preclude a two-distance configuration on five sites. -/
theorem no_five_pattern (p : Fin 5 → Plane) (hp : Function.Injective p)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : Fin 10 → Bool)
    (light : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card ≤ 4)
    (lengths : ∀ k, dist (p (edgeAt k).1) (p (edgeAt k).2)^2 =
      if f k then b else a) : False := by
  obtain ⟨noTwins,zero⟩ := geometric_facts p hp a b ha f lengths
  exact disprove_witness f (b/a) (div_pos hb ha) noTwins zero (exhaustive f light)

end Erdos132.FiveColors
end

-- FiveMain
section
namespace Erdos132.FiveSites

open OMA.S_erdos_132

/- The first unrestricted cardinality in Erdős 132. -/
theorem two_rare_of_card_five (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : A.card = 5) : 2 ≤ (rareDistances A).card := by
  by_contra! h
  obtain ⟨p,a,b,mask,hp,_,ha,hb,light,lengths⟩ := FiveBridge.five_pattern A hn h
  exact FiveColors.no_five_pattern p hp a b ha hb mask light lengths

end Erdos132.FiveSites
end

-- Geometry
section
namespace Erdos132.SixGeometry

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Every distinct pair has one of the two specified distances. -/
def UsesTwo (S : Finset Plane) (a b : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b

/- The first color graph in a five-point two-distance configuration has degree two
at each of its vertices. The geometric classifier supplies this predicate. -/
def RegularFive : Prop :=
  ∀ (S : Finset Plane) (a b : ℝ), S.card = 5 → 0 < a → 0 < b → a ≠ b →
    UsesTwo S a b → ∀ x ∈ S, (S.filter (fun y => dist x y = a)).card = 2

theorem collinear_of_equidistant {S : Finset Plane} {p q : Plane} (hpq : p ≠ q)
    (heq : ∀ x ∈ S, dist x p = dist x q) : Collinear ℝ (S : Set Plane) := by
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  let H := AffineSubspace.perpBisector p q
  have hsub : (S : Set Plane) ⊆ H := fun x hx =>
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (heq x hx)
  have hle := AffineSubspace.direction_le (affineSpan_le_of_subset_coe hsub)
  rw [direction_affineSpan] at hle
  have hdim := Submodule.finrank_mono hle
  have hn : q -ᵥ p ≠ (0 : Plane) := vsub_ne_zero.mpr hpq.symm
  change Module.finrank ℝ (vectorSpan ℝ (S : Set Plane)) ≤
    Module.finrank ℝ (AffineSubspace.perpBisector p q).direction at hdim
  rw [AffineSubspace.direction_perpBisector,
      Submodule.finrank_orthogonal_span_singleton (n := 1) hn] at hdim
  exact collinear_iff_finrank_le_one.mpr hdim

theorem no_four_equidistant_two_length {S : Finset Plane} {p q : Plane} {a b : ℝ}
    (hs : S.card = 4) (hpq : p ≠ q) (heq : ∀ x ∈ S, dist x p = dist x q)
    (htwo : UsesTwo S a b) : False := by
  classical
  have hcol := collinear_of_equidistant hpq heq
  have hlow := Erdos132.CollinearRare.pred_card_le_rare S hcol
  have hsub : rareDistances S ⊆ ({a,b} : Finset ℝ) := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    simpa using htwo x hx y hy hne
  have hup := card_le_card hsub
  have hab : ({a,b} : Finset ℝ).card ≤ 2 := by
    by_cases h : a = b <;> simp [h]
  omega

/- Two different one-site extensions of the same four sites cannot both
have the same two positive distances and the five-site degree regularity. -/
theorem no_two_completions (hreg : RegularFive) {S : Finset Plane} {p q : Plane} {a b : ℝ}
    (hs : S.card = 4) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hP : UsesTwo (insert p S) a b) (hQ : UsesTwo (insert q S) a b) : False := by
  classical
  have hp5 : (insert p S).card = 5 := by simp [hp,hs]
  have hq5 : (insert q S).card = 5 := by simp [hq,hs]
  apply no_four_equidistant_two_length hs hpq
  · intro z hz
    have hp' := hreg (insert p S) a b hp5 ha hb hab hP z (mem_insert_of_mem hz)
    have hq' := hreg (insert q S) a b hq5 ha hb hab hQ z (mem_insert_of_mem hz)
    have hzp := hP z (mem_insert_of_mem hz) p (mem_insert_self p S) (by rintro rfl; exact hp hz)
    have hzq := hQ z (mem_insert_of_mem hz) q (mem_insert_self q S) (by rintro rfl; exact hq hz)
    by_cases h₁ : dist z p = a <;> by_cases h₂ : dist z q = a
    · exact h₁.trans h₂.symm
    · simp [Finset.filter_insert,h₁,hp] at hp'
      simp [Finset.filter_insert,h₂] at hq'
      omega
    · simp [Finset.filter_insert,h₂,hq] at hq'
      simp [Finset.filter_insert,h₁] at hp'
      omega
    · exact (hzp.resolve_left h₁).trans (hzq.resolve_left h₂).symm
  · exact fun x hx y hy hxy => hP x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy


/- A six-site configuration cannot have all but one unordered pair in two
length classes, once the five-site degree classifier is available. -/
theorem no_six_almost_two (hreg : RegularFive) {A : Finset Plane} {p q : Plane} {a b : ℝ}
    (hn : A.card = 6) (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (htwo : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
      dist x y = a ∨ dist x y = b) : False := by
  classical
  let S := (A.erase p).erase q
  have hs : S.card = 4 := by
    change ((A.erase p).erase q).card = 4
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hq⟩),card_erase_of_mem hp,hn]
  have sub : S ⊆ A := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have hpS : p ∉ S := by simp [S]
  have hqS : q ∉ S := by simp [S]
  have extend (z w : Plane) (hz : z ∈ A) (hw : w ∉ S) (hzw : z ≠ w)
      (avoid : ∀ x y, x ≠ w → y ≠ w → (x,y) ≠ (p,q) ∧ (x,y) ≠ (q,p)) :
      UsesTwo (insert z S) a b := by
    have hsub : insert z S ⊆ A := insert_subset hz sub
    have huw : w ∉ insert z S := by simpa [hzw.symm] using hw
    intro x hx y hy hxy
    have ha := avoid x y (fun he => huw (he ▸ hx)) (fun he => huw (he ▸ hy))
    exact htwo _ (hsub hx) _ (hsub hy) hxy ha.1 ha.2
  apply no_two_completions hreg hs hpS hqS hpq ha hb hab
  · apply extend p q hp hqS hpq
    intro x y hx hy
    exact ⟨fun he => hy (congrArg Prod.snd he), fun he => hx (congrArg Prod.fst he)⟩
  · apply extend q p hq hpS hpq.symm
    intro x y hx hy
    exact ⟨fun he => hx (congrArg Prod.fst he), fun he => hy (congrArg Prod.snd he)⟩

end Erdos132.SixGeometry
end

-- SixFrequency
section
namespace Erdos132.SixFrequency

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Under the six-site counterexample hypothesis, all distances except possibly
that of one unordered pair lie in two distinct positive length classes. -/
theorem almost_two (A : Finset Plane) (hn : A.card = 6) (hr : (rareDistances A).card < 2) :
    ∃ (p q : Plane) (a b : ℝ), p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
        dist x y = a ∨ dist x y = b := by
  classical
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let F := D.filter (fun d => 6 < pairMultiplicity A d)
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1 < A.card)
  by_cases hf : 1 < F.card
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hf
    have haD := (mem_filter.mp ha).1
    have hbD := (mem_filter.mp hb).1
    let E := fun d : ℝ => A.offDiag.filter (fun z => dist z.1 z.2 = d)
    let T := A.offDiag \ (E a ∪ E b)
    have hdist : Disjoint (E a) (E b) := by
      refine disjoint_left.mpr (fun z h₁ h₂ => hab ?_)
      exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    have least (d : ℝ) (hd : d ∈ F) : 14 ≤ (E d).card := by
      have h := (mem_filter.mp hd).2
      change 6 < (E d).card / 2 at h
      omega
    have hT : T.card ≤ 2 := by
      have sub : E a ∪ E b ⊆ A.offDiag := union_subset (filter_subset _ _) (filter_subset _ _)
      change (A.offDiag \ (E a ∪ E b)).card ≤ 2
      rw [card_sdiff_of_subset sub,card_union_of_disjoint hdist,offDiag_card,hn]
      have h₁ := least a ha
      have h₂ := least b hb
      omega
    have memT {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
        (x,y) ∈ T ↔ dist x y ≠ a ∧ dist x y ≠ b := by
      simp [T,E,hx,hy,hne]
    by_cases hex : T.Nonempty
    · obtain ⟨⟨p,q⟩,hpqT⟩ := hex
      obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp (mem_sdiff.mp hpqT).1
      obtain ⟨h₁,h₂⟩ := (memT hp hq hpq).mp hpqT
      have hrev : (q,p) ∈ T := (memT hq hp hpq.symm).mpr (by rw [dist_comm]; exact ⟨h₁,h₂⟩)
      have hp2 : (p,q) ≠ (q,p) := fun he => hpq (congrArg Prod.fst he)
      have eqT : T = {(p,q),(q,p)} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le
        · exact insert_subset hpqT (singleton_subset_iff.mpr hrev)
        · simpa [hp2] using hT
      refine ⟨p,q,a,b,hp,hq,hpq,hpos _ haD,hpos _ hbD,hab,?_⟩
      intro x hx y hy hxy hneq hneq'
      by_contra! h
      have hxyT := (memT hx hy hxy).mpr h
      simp [eqT,hneq,hneq'] at hxyT
    · refine ⟨u,v,a,b,hu,hv,huv,hpos _ haD,hpos _ hbD,hab,?_⟩
      intro x hx y hy hxy _ _
      by_contra! h
      exact hex ⟨(x,y),(memT hx hy hxy).mpr h⟩
  · have hsub : D ⊆ F ∪ rareDistances A := by
      intro d hd
      by_cases h : 6 < pairMultiplicity A d
      · exact mem_union_left _ (mem_filter.mpr ⟨hd,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,by omega⟩)
    have hD : D.card ≤ 2 := by
      have h := (card_le_card hsub).trans (card_union_le F (rareDistances A))
      omega
    let a := dist u v
    have ha : a ∈ D := mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩
    have colors : ∃ b : ℝ, 0 < b ∧ a ≠ b ∧ ∀ d ∈ D, d = a ∨ d = b := by
      by_cases hx : (D.erase a).Nonempty
      · obtain ⟨b,hb⟩ := hx
        have hh : (D.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
        refine ⟨b,hpos _ (mem_erase.mp hb).2,(mem_erase.mp hb).1.symm,?_⟩
        intro d hd
        by_cases he : d = a
        · exact Or.inl he
        · exact Or.inr (card_le_one.mp hh d (mem_erase.mpr ⟨he,hd⟩) b hb)
      · refine ⟨a+1,by have := hpos _ ha; linarith,by linarith,?_⟩
        intro d hd
        by_cases he : d = a
        · exact Or.inl he
        · exact (hx ⟨d,mem_erase.mpr ⟨he,hd⟩⟩).elim
    obtain ⟨b,hb,hab,hcol⟩ := colors
    exact ⟨u,v,a,b,hu,hv,huv,hpos _ ha,hb,hab,fun x hx y hy hxy _ _ =>
      hcol _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩)⟩

end Erdos132.SixFrequency
end

-- CycleOnSet
section
namespace Erdos132.CycleOnSet

open Finset
open scoped Classical
open Erdos132.FiveBridge (Plane edge)

/- The lexicographic slot of a pair; diagonal values are unused. -/
def label : Fin 5 → Fin 5 → Fin 10 :=
  ![![0,0,1,2,3], ![0,0,4,5,6], ![1,4,0,7,8], ![2,5,7,0,9], ![3,6,8,9,0]]

private theorem ends :
    ∀ i j : Fin 5, i ≠ j → edge (label i j) = (i,j) ∨ edge (label i j) = (j,i) := by decide

def Lengths (p : Fin 5 → Plane) (a b : ℝ) (f : Fin 10 → Bool) : Prop :=
  ∀ k, dist (p (edge k).1) (p (edge k).2)^2 = if f k then b else a

/- Transport the five-point colored-graph classifier to degree counts on an arbitrary Finset. -/
theorem classifier_to_finset
    (few : ∀ (p : Fin 5 → Plane), Function.Injective p → ∀ (a b : ℝ), 0 < a → 0 < b →
      ∀ (f : Fin 10 → Bool), (univ.filter (fun k => f k = true)).card ≤ 4 →
      Lengths p a b f → False)
    (cycle : ∀ (p : Fin 5 → Plane), Function.Injective p → ∀ (a b : ℝ), 0 < a → 0 < b →
      ∀ (f : Fin 10 → Bool), (univ.filter (fun k => f k = true)).card = 5 →
      Lengths p a b f →
      ∀ i : Fin 5, ((univ.erase i).filter (fun j => f (label i j) = true)).card = 2)
    (S : Finset Plane) (a b : ℝ) (hs : S.card = 5) (ha : 0 < a) (hb : 0 < b)
    (htwo : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b)
    (x : Plane) (hx : x ∈ S) : (S.filter (fun y => dist x y = a)).card = 2 := by
  classical
  let e := (S.equivFinOfCardEq hs).symm
  let p : Fin 5 → Plane := fun i => (e i).val
  have hp : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have inside (i : Fin 5) : p i ∈ S := (e i).property
  have all (y : Plane) (hy : y ∈ S) : ∃ j, p j = y :=
    ⟨e.symm ⟨y,hy⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let d := fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2)
  let f := fun k : Fin 10 => decide (d k = a)
  let g := fun k : Fin 10 => !(f k)
  have hends : ∀ k : Fin 10, (edge k).1 ≠ (edge k).2 := by decide
  have hf : Lengths p (b^2) (a^2) f := by
    intro k
    change d k ^ 2 = if f k then a^2 else b^2
    by_cases h : d k = a
    · simp [f,h]
    · have hlong := (htwo _ (inside _) _ (inside _) (hp.ne (hends k))).resolve_left h
      have hfalse : f k = false := by simp [f,h]
      change d k = b at hlong
      simp [hfalse,hlong]
  have hg : Lengths p (a^2) (b^2) g := by
    intro k
    have h := hf k
    cases hbit : f k <;> simpa [g,hbit] using h
  have bpos : 0 < b ^ 2 := sq_pos_of_pos hb
  have apos : 0 < a ^ 2 := sq_pos_of_pos ha
  have nf : 5 ≤ (univ.filter (fun k => f k = true)).card := by
    by_contra! h
    exact few p hp _ _ bpos apos f (by omega) hf
  have ng : 5 ≤ (univ.filter (fun k => g k = true)).card := by
    by_contra! h
    exact few p hp _ _ apos bpos g (by omega) hg
  have parts := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (fun k => f k = true)
  have comp : (univ.filter (fun k => ¬ f k = true)) = univ.filter (fun k => g k = true) := by
    ext k
    cases hk : f k <;> simp [g,hk]
  rw [comp] at parts
  simp only [card_univ, Fintype.card_fin] at parts
  have n5 : (univ.filter (fun k => f k = true)).card = 5 := by omega
  obtain ⟨i,rfl⟩ := all x hx
  have degree := cycle p hp _ _ bpos apos f n5 hf i
  have char (j : Fin 5) (hne : i ≠ j) : f (label i j) = true ↔ dist (p i) (p j) = a := by
    rcases ends i j hne with he | he
    · simp [f,d,he]
    · simp [f,d,he,dist_comm (p j) (p i)]
  let emb : Fin 5 ↪ Plane := ⟨p,hp⟩
  have eqset : S.filter (fun y => dist (p i) y = a) =
      (((univ.erase i).filter (fun j => f (label i j) = true)).map emb) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hdist⟩ := mem_filter.mp hy
      obtain ⟨j,rfl⟩ := all y hy
      have hij : i ≠ j := by rintro rfl; simp at hdist; linarith
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,mem_univ _⟩,
        (char j hij).mpr hdist⟩,rfl⟩
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
      obtain ⟨hj,hbit⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨inside _,(char _ (mem_erase.mp hj).1.symm).mp hbit⟩
  rw [eqset,card_map,degree]

end Erdos132.CycleOnSet
end

-- FiveCycle
section
namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def two_regular (f : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
    (fun j => f (edgeIndex i j) = true)).card = 2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def cycleWitness (f : Fin 10 → Bool) : Prop :=
  two_regular f ∨ witness f ∨ (occurs f .quad ∧ ∃ i : Fin 5, quadShape f i = .other)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (f : Fin 10 → Bool) : Decidable (two_regular f) :=
  inferInstanceAs (Decidable (∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
    (fun j => f (edgeIndex i j) = true)).card = 2))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (f : Fin 10 → Bool) : Decidable (cycleWitness f) :=
  inferInstanceAs (Decidable (two_regular f ∨ witness f ∨
    (occurs f .quad ∧ ∃ i : Fin 5, quadShape f i = .other)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock0 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock1 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock2 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock3 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock4 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock5 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock6 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock7 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock8 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock9 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock10 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock11 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock12 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock13 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock14 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock15 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock16 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock17 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock18 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock19 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock20 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock21 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock22 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock23 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock24 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock25 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock26 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock27 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, true, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock28 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, false, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock29 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, false, true, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock30 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, true, false, f, g, h, i, j] := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem fiveCycleBlock31 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, true, true, f, g, h, i, j] := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem cycle_exhaustive (f : Fin 10 → Bool)
    (hl : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card = 5) : cycleWitness f := by
  have cases10 (a b c d e f g h i j : Bool) :
      ((univ : Finset (Fin 10)).filter (fun k => ![a, b, c, d, e, f, g, h, i, j] k = true)).card = 5 →
      cycleWitness ![a, b, c, d, e, f, g, h, i, j] := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e
    · exact fiveCycleBlock0 f g h i j
    · exact fiveCycleBlock1 f g h i j
    · exact fiveCycleBlock2 f g h i j
    · exact fiveCycleBlock3 f g h i j
    · exact fiveCycleBlock4 f g h i j
    · exact fiveCycleBlock5 f g h i j
    · exact fiveCycleBlock6 f g h i j
    · exact fiveCycleBlock7 f g h i j
    · exact fiveCycleBlock8 f g h i j
    · exact fiveCycleBlock9 f g h i j
    · exact fiveCycleBlock10 f g h i j
    · exact fiveCycleBlock11 f g h i j
    · exact fiveCycleBlock12 f g h i j
    · exact fiveCycleBlock13 f g h i j
    · exact fiveCycleBlock14 f g h i j
    · exact fiveCycleBlock15 f g h i j
    · exact fiveCycleBlock16 f g h i j
    · exact fiveCycleBlock17 f g h i j
    · exact fiveCycleBlock18 f g h i j
    · exact fiveCycleBlock19 f g h i j
    · exact fiveCycleBlock20 f g h i j
    · exact fiveCycleBlock21 f g h i j
    · exact fiveCycleBlock22 f g h i j
    · exact fiveCycleBlock23 f g h i j
    · exact fiveCycleBlock24 f g h i j
    · exact fiveCycleBlock25 f g h i j
    · exact fiveCycleBlock26 f g h i j
    · exact fiveCycleBlock27 f g h i j
    · exact fiveCycleBlock28 f g h i j
    · exact fiveCycleBlock29 f g h i j
    · exact fiveCycleBlock30 f g h i j
    · exact fiveCycleBlock31 f g h i j
  have hfun : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by funext i; fin_cases i <;> rfl
  rw [hfun] at hl ⊢
  exact cases10 _ _ _ _ _ _ _ _ _ _ hl


/- Balanced two-distance colorings on five planar sites are 2-regular. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem cycle_of_five_light (p : Fin 5 → Plane) (hp : Function.Injective p)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : Fin 10 → Bool)
    (light : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card = 5)
    (lengths : ∀ k, dist (p (edgeAt k).1) (p (edgeAt k).2)^2 =
      if f k then b else a) : ∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
      (fun j => f (edgeIndex i j) = true)).card = 2 := by
  let x := b/a
  have hx : 0<x := div_pos hb ha
  obtain ⟨noTwins,zero⟩ := geometric_facts p hp a b ha f lengths
  rcases cycle_exhaustive f light with reg | hw | ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · exact reg
  · exact (disprove_witness f x hx noTwins zero hw).elim
  · have hq := constr_of_zero (quadShape f i) x hx (zero i)
    rw [hi] at hq
    change x^2-4*x+1=0 at hq
    have hother := zero j
    rw [hj] at hother
    change -2*(x+1)*(x^2-3*x+1)=0 at hother
    have hp' := (mul_eq_zero.mp hother).resolve_left
      (mul_ne_zero (by norm_num) (by linarith))
    exfalso
    linarith

end Erdos132.FiveColors
end

-- SixMain
section
namespace Erdos132.SixSites

open OMA.S_erdos_132 (rareDistances)

/- The unrestricted six-point case of the first Erdős 132 question. -/
theorem two_rare_of_card_six (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : A.card = 6) : 2 ≤ (rareDistances A).card := by
  by_contra! h
  obtain ⟨p,q,a,b,hp,hq,hpq,ha,hb,hab,all⟩ := SixFrequency.almost_two A hn h
  apply SixGeometry.no_six_almost_two ?_ hn hp hq hpq ha hb hab all
  intro S c d hs hc hd _ htwo x hx
  exact CycleOnSet.classifier_to_finset FiveColors.no_five_pattern
    FiveColors.cycle_of_five_light S c d hs hc hd htwo x hx

end Erdos132.SixSites
end

-- DiameterArc
section
namespace Erdos132.DiameterArc

/- A point strictly between two others in horizontal coordinate on an upper
semicircle is strictly closer to a nonzero upper-half-plane pin than one of the ends. -/
theorem middle_not_farthest (a u b v c w p q : ℝ)
    (hab : a < b) (hbc : b < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (q0 : 0 ≤ q) (pin : p ≠ 0 ∨ q ≠ 0)
    (rab : a^2 + u^2 = b^2 + v^2) (rcb : c^2 + w^2 = b^2 + v^2) :
    (b-p)^2 + (v-q)^2 < (a-p)^2 + (u-q)^2 ∨
    (b-p)^2 + (v-q)^2 < (c-p)^2 + (w-q)^2 := by
  by_cases hq : q = 0
  · subst q
    have hp := pin.resolve_right (by simp)
    rcases lt_or_gt_of_ne hp with hp | hp
    · right
      nlinarith [mul_pos (sub_pos.mpr hbc) (neg_pos.mpr hp)]
    · left
      nlinarith [mul_pos (sub_pos.mpr hab) hp]
  have qpos := q0.lt_of_ne' hq
  let t := (b-a)/(c-a)
  have hca : 0 < c-a := by linarith
  have tpos : 0 < t := div_pos (sub_pos.mpr hab) hca
  have tlt : t < 1 := (div_lt_one hca).mpr (by linarith)
  have mixX : (1-t)*a+t*c=b := by
    dsimp [t]
    field_simp
    ring
  let mid := (1-t)*u+t*w
  have mid0 : 0 ≤ mid := add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg tpos.le hw)
  have ssq : 0 < (a-c)^2 + (u-w)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)
  have correction := mul_pos (mul_pos tpos (sub_pos.mpr tlt)) ssq
  have id : ((1-t)*a+t*c)^2+mid^2 + t*(1-t)*((a-c)^2+(u-w)^2) =
      (1-t)*(a^2+u^2)+t*(c^2+w^2) := by dsimp [mid]; ring
  rw [mixX,rab,rcb] at id
  have vm : mid < v := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg mid0 hv)]
  have higher := mul_pos (sub_pos.mpr vm) qpos
  by_contra! hh
  have left : b*p+v*q ≤ a*p+u*q := by nlinarith only [hh.1,rab]
  have right : b*p+v*q ≤ c*p+w*q := by nlinarith only [hh.2,rcb]
  have h1 := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr tlt.le)
  have h2 := mul_le_mul_of_nonneg_left right tpos.le
  dsimp [mid] at higher
  nlinarith only [h1,h2,congrArg (fun x : ℝ => x*p) mixX,higher]

end Erdos132.DiameterArc
end

-- HullDiameterIncidence
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem dist_sq_coords (a b : Plane) :
    dist a b ^ 2 = (a 0-b 0)^2+(a 1-b 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/- Coordinate specification of a hull pin: the chosen support line is horizontal.
At any subdiameter radius there are at most two diameter endpoints in its fiber. -/
theorem horizontal_diameter_fiber (A : Finset Plane) (x : Plane) (d D : ℝ)
    (small : d < D) (support : ∀ y ∈ A, x 1 ≤ y 1)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)).card ≤ 2 := by
  classical
  let F := A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)
  change F.card ≤ 2
  obtain he|hn := F.eq_empty_or_nonempty
  · simp [he]
  let U := fun y : Plane => y 0-x 0
  let V := fun y : Plane => y 1-x 1
  have vu (y : Plane) (hy : y ∈ A) : 0 ≤ V y := sub_nonneg.mpr (support y hy)
  have coords (a b : Plane) : dist a b ^ 2 = (U a-U b)^2+(V a-V b)^2 := by
    rw [dist_sq_coords]
    dsimp [U,V]
    ring
  have circle (y : Plane) (hy : y ∈ F) : U y ^ 2 + V y ^ 2 = d^2 := by
    have eq := coords y x
    have hd := (mem_filter.mp hy).2.1
    rw [dist_comm y x,hd] at eq
    simpa [U,V] using eq.symm
  have ext (a b : Plane) (h : U a = U b) (k : V a = V b) : a=b := by
    have u : a 0 = b 0 := sub_left_inj.mp h
    have v : a 1 = b 1 := sub_left_inj.mp k
    ext i
    fin_cases i
    · exact u
    · exact v
  have inj : Set.InjOn U (F : Set Plane) := by
    intro a ha b hb eq
    have ra := circle a ha
    have rb := circle b hb
    rw [eq] at ra
    have ha0 := vu a (mem_filter.mp ha).1
    have hb0 := vu b (mem_filter.mp hb).1
    apply ext a b eq
    nlinarith only [ra,rb,ha0,hb0,sq_nonneg (V a - V b)]
  obtain ⟨a,ha,lo⟩ := F.exists_min_image U hn
  obtain ⟨c,hc,hi⟩ := F.exists_max_image U hn
  apply (card_le_card (t := {a,c}) ?_).trans card_le_two
  intro b hb
  by_contra bad
  have ba : b ≠ a := fun eq => bad (by simp [eq])
  have bc : b ≠ c := fun eq => bad (by simp [eq])
  have ab : U a < U b := (lo _ hb).lt_of_ne (fun eq => ba (inj ha hb eq).symm)
  have bc' : U b < U c := (hi _ hb).lt_of_ne (fun eq => bc (inj hb hc eq))
  obtain ⟨hbA,hbd,z,hz,hbz⟩ := mem_filter.mp hb
  have nz : U z ≠ 0 ∨ V z ≠ 0 := by
    by_contra! eq
    have zx : z=x := ext z x (by simpa [U] using eq.1) (by simpa [V] using eq.2)
    rw [zx,dist_comm,hbd] at hbz
    exact small.ne hbz
  have ra := circle a ha
  have rb := circle b hb
  have rc := circle c hc
  have hit := middle_not_farthest (U a) (V a) (U b) (V b) (U c) (V c) (U z) (V z)
    ab bc' (vu a (mem_filter.mp ha).1) (vu b hbA) (vu c (mem_filter.mp hc).1) (vu z hz) nz
    (ra.trans rb.symm) (rc.trans rb.symm)
  rw [←coords b z, ←coords a z, ←coords c z,hbz] at hit
  rcases hit with lt|lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper a (mem_filter.mp ha).1 z hz,(dist_nonneg : 0 ≤ dist a z)]) (upper a (mem_filter.mp ha).1 z hz))) lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper c (mem_filter.mp hc).1 z hz,(dist_nonneg : 0 ≤ dist c z)]) (upper c (mem_filter.mp hc).1 z hz))) lt

end Erdos132.DiameterArc
end

-- DiameterChart
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/- Invariant form of the incidence bound. The supporting line at the pin may be
sent to the horizontal axis by any Euclidean isometry. -/
theorem diameter_fiber_of_support_chart (A : Finset Plane) (x : Plane) (d D : ℝ)
    (small : d < D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (support : ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)).card ≤ 2 := by
  classical
  obtain ⟨f,iso,hf⟩ := support
  let B := A.image f
  have hB : ∀ v ∈ B, (f x) 1 ≤ v 1 := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact hf y hy
  have diamB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    simpa [iso.dist_eq] using upper a ha b hb
  apply le_trans _ (horizontal_diameter_fiber B (f x) d D small hB diamB)
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hyA,hd,z,hz,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,hyA,rfl⟩, (iso.dist_eq x y).trans hd,
      f z,mem_image.mpr ⟨z,hz,rfl⟩,(iso.dist_eq y z).trans he⟩
  · exact iso.injective.injOn

end Erdos132.DiameterArc
end

-- RefinedFiber
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical
/- Coordinate specification of a hull pin: the chosen support line is horizontal.
At any subdiameter radius there are at most two diameter endpoints in its fiber. -/
theorem horizontal_diameter_fiber_other (A : Finset Plane) (x : Plane) (d D : ℝ)
    (support : ∀ y ∈ A, x 1 ≤ y 1)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, z ≠ x ∧ dist y z = D)).card ≤ 2 := by
  classical
  let F := A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, z ≠ x ∧ dist y z = D)
  change F.card ≤ 2
  obtain he|hn := F.eq_empty_or_nonempty
  · simp [he]
  let U := fun y : Plane => y 0-x 0
  let V := fun y : Plane => y 1-x 1
  have vu (y : Plane) (hy : y ∈ A) : 0 ≤ V y := sub_nonneg.mpr (support y hy)
  have coords (a b : Plane) : dist a b ^ 2 = (U a-U b)^2+(V a-V b)^2 := by
    rw [dist_sq_coords]
    dsimp [U,V]
    ring
  have circle (y : Plane) (hy : y ∈ F) : U y ^ 2 + V y ^ 2 = d^2 := by
    have eq := coords y x
    have hd := (mem_filter.mp hy).2.1
    rw [dist_comm y x,hd] at eq
    simpa [U,V] using eq.symm
  have ext (a b : Plane) (h : U a = U b) (k : V a = V b) : a=b := by
    have u : a 0 = b 0 := sub_left_inj.mp h
    have v : a 1 = b 1 := sub_left_inj.mp k
    ext i
    fin_cases i
    · exact u
    · exact v
  have inj : Set.InjOn U (F : Set Plane) := by
    intro a ha b hb eq
    have ra := circle a ha
    have rb := circle b hb
    rw [eq] at ra
    have ha0 := vu a (mem_filter.mp ha).1
    have hb0 := vu b (mem_filter.mp hb).1
    apply ext a b eq
    nlinarith only [ra,rb,ha0,hb0,sq_nonneg (V a - V b)]
  obtain ⟨a,ha,lo⟩ := F.exists_min_image U hn
  obtain ⟨c,hc,hi⟩ := F.exists_max_image U hn
  apply (card_le_card (t := {a,c}) ?_).trans card_le_two
  intro b hb
  by_contra bad
  have ba : b ≠ a := fun eq => bad (by simp [eq])
  have bc : b ≠ c := fun eq => bad (by simp [eq])
  have ab : U a < U b := (lo _ hb).lt_of_ne (fun eq => ba (inj ha hb eq).symm)
  have bc' : U b < U c := (hi _ hb).lt_of_ne (fun eq => bc (inj hb hc eq))
  obtain ⟨hbA,_,z,hz,hzx,hbz⟩ := mem_filter.mp hb
  have nz : U z ≠ 0 ∨ V z ≠ 0 := by
    by_contra! eq
    have zx : z=x := ext z x (by simpa [U] using eq.1) (by simpa [V] using eq.2)
    exact hzx zx
  have ra := circle a ha
  have rb := circle b hb
  have rc := circle c hc
  have hit := middle_not_farthest (U a) (V a) (U b) (V b) (U c) (V c) (U z) (V z)
    ab bc' (vu a (mem_filter.mp ha).1) (vu b hbA) (vu c (mem_filter.mp hc).1) (vu z hz) nz
    (ra.trans rb.symm) (rc.trans rb.symm)
  rw [←coords b z, ←coords a z, ←coords c z,hbz] at hit
  rcases hit with lt|lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper a (mem_filter.mp ha).1 z hz,(dist_nonneg : 0 ≤ dist a z)]) (upper a (mem_filter.mp ha).1 z hz))) lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper c (mem_filter.mp hc).1 z hz,(dist_nonneg : 0 ≤ dist c z)]) (upper c (mem_filter.mp hc).1 z hz))) lt

/- Invariant form of the incidence bound. The supporting line at the pin may be
sent to the horizontal axis by any Euclidean isometry. -/
theorem diameter_fiber_other_of_chart (A : Finset Plane) (x : Plane) (d D : ℝ)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (support : ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, z ≠ x ∧ dist y z = D)).card ≤ 2 := by
  classical
  obtain ⟨f,iso,hf⟩ := support
  let B := A.image f
  have hB : ∀ v ∈ B, (f x) 1 ≤ v 1 := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact hf y hy
  have diamB : ∀ u ∈ B, ∀ v ∈ B, dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    simpa [iso.dist_eq] using upper a ha b hb
  apply le_trans _ (horizontal_diameter_fiber_other B (f x) d D hB diamB)
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hyA,hd,z,hz,hzx,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,hyA,rfl⟩, (iso.dist_eq x y).trans hd,
      f z,mem_image.mpr ⟨z,hz,rfl⟩,iso.injective.ne hzx,(iso.dist_eq y z).trans he⟩
  · exact iso.injective.injOn

end Erdos132.DiameterArc
end

-- DiameterCountBase
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/- The ordered diameter pairs of a planar set number at most twice its cardinality. -/
theorem diameter_edges_of_charts (A : Finset Plane) (D : ℝ)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (charts : ∀ x ∈ A, ∀ z ∈ A, dist x z = D → ∃ f : Plane → Plane,
      Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card ≤ 2*A.card := by
  classical
  let F := fun x : Plane => A.filter (fun y => dist x y = D)
  let H := A.filter fun x => 2 ≤ (F x).card
  let L := A \ H
  let G := fun x : Plane => H.filter fun y => dist x y = D
  have aux (x : Plane) (hx : x ∈ H) : (G x).card ≤ 2 := by
    have hxA := (mem_filter.mp hx).1
    have h2 : 2 ≤ (F x).card := (mem_filter.mp hx).2
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (F x).card)
    obtain ⟨hzA,hxz⟩ := mem_filter.mp hz
    have chart := charts x hxA z hzA hxz
    apply le_trans _ (diameter_fiber_other_of_chart A x D D upper chart)
    apply card_le_card
    intro y hxy
    obtain ⟨hy,distxy⟩ := mem_filter.mp hxy
    have hyA := (mem_filter.mp hy).1
    have hy2 : 2 ≤ (F y).card := (mem_filter.mp hy).2
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1 < (F y).card)
    refine mem_filter.mpr ⟨hyA,distxy,?_⟩
    by_cases eq : u = x
    · exact ⟨v,(mem_filter.mp hv).1,fun h => huv (eq.trans h.symm),(mem_filter.mp hv).2⟩
    · exact ⟨u,(mem_filter.mp hu).1,eq,(mem_filter.mp hu).2⟩
  let E := H.biUnion fun x => (G x).image (fun y => (x,y))
  let M := L.biUnion fun x => (F x).image (fun y => (x,y))
  have e : E.card ≤ 2*H.card := calc
    E.card ≤ ∑ x ∈ H, ((G x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _ ∈ H, 2 := sum_le_sum (fun x hx => card_image_le.trans (aux x hx))
    _ = 2*H.card := by simp [Nat.mul_comm]
  have m : M.card ≤ L.card := calc
    M.card ≤ ∑ x ∈ L, ((F x).image (fun y => (x,y))).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, 1 := by
      apply sum_le_sum
      intro x hx
      have no := (mem_sdiff.mp hx).2
      have xA := (mem_sdiff.mp hx).1
      have bound : ¬ 2 ≤ (F x).card := fun h => no (mem_filter.mpr ⟨xA,h⟩)
      exact card_image_le.trans (by omega)
    _ = L.card := by simp
  have cover : A.offDiag.filter (fun p => dist p.1 p.2 = D) ⊆ (E ∪ M) ∪ M.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    by_cases xh : x ∈ H
    · by_cases yh : y ∈ H
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨x,xh,mem_image.mpr ⟨y,mem_filter.mpr ⟨yh,hd⟩,rfl⟩⟩))
      · apply mem_union_right _ (mem_image.mpr ?_)
        exact ⟨(y,x),mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,yh⟩,mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hx,(dist_comm y x).trans hd⟩,rfl⟩⟩,rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,mem_sdiff.mpr ⟨hx,xh⟩,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,rfl⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have first := card_union_le E M
  have imgs : (M.image Prod.swap).card ≤ M.card := card_image_le
  have part : L.card + H.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Erdos132.DiameterArc
end

-- EndpointChart
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/- The diameter disk supplies an isometric supporting chart at each of its
points of tangency with a diameter endpoint. -/
theorem support_chart_of_diameter (A : Finset Plane) (x z : Plane) (D : ℝ)
    (pos : 0 < D) (partner : dist x z = D) (upper : ∀ y ∈ A, dist y z ≤ D) :
    ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1 := by
  let k := (z 0 - x 0) / D
  let l := (z 1 - x 1) / D
  have hvec : (z 0-x 0)^2 + (z 1-x 1)^2 = D^2 := by
    rw [←dist_sq_coords,dist_comm,partner]
  have norm : k^2+l^2=1 := by
    dsimp [k,l]
    field_simp
    nlinarith only [hvec]
  let f := fun p : Plane => WithLp.toLp 2 ![l * p 0 - k * p 1, k * p 0 + l * p 1]
  have f₀ (p : Plane) : f p 0 = l*p 0-k*p 1 := rfl
  have f₁ (p : Plane) : f p 1 = k*p 0+l*p 1 := rfl
  refine ⟨f,isometry_iff_dist_eq.mpr ?_,?_⟩
  · intro a b
    have e : dist (f a) (f b)^2 = dist a b ^ 2 := by
      rw [dist_sq_coords, dist_sq_coords, f₀, f₀, f₁, f₁]
      calc
        _ = (k^2+l^2) * ((a 0-b 0)^2 + (a 1-b 1)^2) := by ring
        _ = _ := by rw [norm,one_mul]
    nlinarith only [e, (dist_nonneg : 0 ≤ dist (f a) (f b)), (dist_nonneg : 0 ≤ dist a b)]
  · intro y hy
    rw [f₁,f₁]
    have bound : dist y z ^ 2 ≤ D^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (upper y hy)) (add_nonneg pos.le (dist_nonneg : 0 ≤ dist y z))]
    rw [dist_sq_coords] at bound
    have both : (z 0-x 0)*x 0+(z 1-x 1)*x 1 ≤ (z 0-x 0)*y 0+(z 1-x 1)*y 1 := by
      nlinarith only [hvec,bound,sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1)]
    dsimp [k,l]
    field_simp
    linarith only [both]

end Erdos132.DiameterArc
end

-- DiameterCount
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/- Hopf–Pannwitz bound on the number of ordered pairs at the diameter. -/
theorem diameter_edges (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = D)).card ≤ 2*A.card := by
  apply diameter_edges_of_charts A D upper
  intro x _ z hz partner
  exact support_chart_of_diameter A x z D pos partner (fun y hy => upper y hy z hz)

end Erdos132.DiameterArc
end

-- EndpointEdges
section
namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/- Ordered pairs at any subdiameter length in a configuration whose points
all have supporting charts and all attain its diameter. -/
theorem subdiameter_edges_of_charts (A : Finset Plane) (d D : ℝ)
    (small : d < D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D)
    (charts : ∀ x ∈ A, ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have pin (p : Plane × Plane) (hp : p ∈ E) : p.1 ∈ A :=
    (mem_offDiag.mp (mem_filter.mp hp).1).1
  calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp => pin p hp)
    _ ≤ ∑ _x ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (diameter_fiber_of_support_chart A x d D small upper (charts x hx))
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨he,eq⟩ := mem_filter.mp hp
        obtain ⟨hpair,hd⟩ := mem_filter.mp he
        have hy := (mem_offDiag.mp hpair).2.1
        exact mem_filter.mpr ⟨hy,eq ▸ hd,diam _ hy⟩
      · intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    _ = 2 * A.card := by simp [Nat.mul_comm]

end Erdos132.DiameterArc
end

-- AllDiameter
section
namespace Erdos132.DiameterArc
open Finset OMA.S_erdos_132
open scoped Classical

/- A diameter-spanning configuration has multiplicity at most its cardinality
at every realized length. -/
theorem endpoint_edges (A : Finset Plane) (d D : ℝ) (pos : 0 < D)
    (leD : d ≤ D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card := by
  rcases leD.lt_or_eq with small | eq
  · apply subdiameter_edges_of_charts A d D small upper diam
    intro x hx
    obtain ⟨z,hz,partner⟩ := diam x hx
    exact support_chart_of_diameter A x z D pos partner (fun y hy => upper y hy z hz)
  · rw [eq]
    exact diameter_edges A D pos upper

theorem all_rare_of_diameter_spanning (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d hd
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp hd
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
  have hle : d ≤ D := eq ▸ upper x hx y hy
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (endpoint_edges A d D pos hle upper diam)⟩

/- At least ceil((n−1)/2) distinct rare lengths occur if every site
attains the common diameter. -/
theorem twice_rare_ge_pred (A : Finset Plane) (D : ℝ) (pos : 0 < D)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D) :
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  rw [all_rare_of_diameter_spanning A D pos upper diam]
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  change A.card-1 ≤ 2*J.card
  by_cases h0 : A.card = 0
  · simp [h0]
  have count : A.offDiag.card ≤ (2*A.card)*J.card := calc
    A.offDiag.card = ∑ d ∈ J, (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
      card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
    _ ≤ ∑ _ ∈ J, 2*A.card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp hd
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
      apply endpoint_edges A d D pos _ upper diam
      exact eq ▸ upper x hx y hy
    _ = (2*A.card)*J.card := by simp [Nat.mul_comm]
  have side : A.offDiag.card = A.card*(A.card-1) := by rw [offDiag_card,Nat.mul_sub]; simp
  rw [side] at count
  have mul : A.card*(A.card-1) ≤ A.card*(2*J.card) := by
    calc
      _ ≤ (2*A.card)*J.card := count
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left mul (by omega)

/- Every planar configuration of at least two sites has a realized rare
distance, namely its largest pairwise distance. -/
theorem one_le_rare_of_two_le_card (A : Finset Plane) (hn : 2 ≤ A.card) :
    1 ≤ (rareDistances A).card := by
  classical
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (by omega : 1 < A.card)
  have hJ : J.Nonempty :=
    ⟨dist u v,mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,hne⟩,rfl⟩⟩
  let D := J.max' hJ
  have hd : D ∈ J := max'_mem J hJ
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hd
  have pos : 0 < D := eq ▸ dist_pos.mpr (mem_offDiag.mp hab).2.2
  have upper (y : Plane) (hy : y ∈ A) (z : Plane) (hz : z ∈ A) : dist y z ≤ D := by
    by_cases h : y = z
    · simpa [h] using pos.le
    · exact le_max' J _ (mem_image.mpr ⟨(y,z),mem_offDiag.mpr ⟨hy,hz,h⟩,rfl⟩)
  have rare : D ∈ rareDistances A := mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (diameter_edges A D pos upper)⟩
  exact card_pos.mpr ⟨D,rare⟩

end Erdos132.DiameterArc
end

-- SevenFrequency
section
namespace Erdos132.SevenFrequency
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- The six-site geometric obstruction also excludes any seven-site set
using at most two distances, independently of their multiplicities. -/
theorem seven_not_two_lengths (A : Finset Plane) (hn : A.card=7)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (htwo : Erdos132.SixGeometry.UsesTwo A a b) : False := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<A.card)
  let S := A.erase z
  have hs : S.card=6 := by rw [show S=A.erase z by rfl,card_erase_of_mem hz,hn]
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1<S.card)
  have reg : Erdos132.SixGeometry.RegularFive := by
    intro T c d ht hc hd _ hT x hx
    exact Erdos132.CycleOnSet.classifier_to_finset Erdos132.FiveColors.no_five_pattern
      Erdos132.FiveColors.cycle_of_five_light T c d ht hc hd hT x hx
  exact Erdos132.SixGeometry.no_six_almost_two reg hs hu hv huv ha hb hab
    (fun x hx y hy hxy _ _ => htwo x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)

/- A seven-site counterexample has exactly three positive distances.
The unique rare length is the diameter, with at most five unordered pairs;
the other two lengths occur at least eight times each. -/
theorem seven_failure_spectrum (A : Finset Plane) (hn : A.card=7)
    (hr : (rareDistances A).card<2) :
    ∃ a b d : ℝ, 0<a ∧ a<b ∧ b<d ∧
      8≤pairMultiplicity A a ∧ 8≤pairMultiplicity A b ∧
      pairMultiplicity A d≤5 ∧
      ∀ x ∈ A, ∀ y ∈ A, x≠y →
        dist x y=a ∨ dist x y=b ∨ dist x y=d := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have hpos (d : ℝ) (hd : d ∈ D) : 0<d := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp h).2.2
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1<A.card)
  have hD : D.Nonempty := ⟨dist u v,mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩⟩
  let d := D.max' hD
  have hd : d ∈ D := max'_mem D hD
  have hdpos := hpos d hd
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤d := by
    by_cases h : x=y
    · simpa [h] using hdpos.le
    · exact le_max' D _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,h⟩,rfl⟩)
  have hdrare : d∈rareDistances A := mem_filter.mpr ⟨hd,
    Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A d hdpos upper)⟩
  have rare_eq : rareDistances A = {d} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hdrare)
    simpa using (by omega : (rareDistances A).card≤1)
  have cardUpper : D.card≤3 := by
    have h := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change D.card < (rareDistances A).card + A.card/2 at h
    omega
  let F := D.erase d
  have cardF : F.card≤2 := by
    change (D.erase d).card≤2
    rw [card_erase_of_mem hd]
    omega
  have twoF : 1<F.card := by
    by_contra! hc
    by_cases he : F.Nonempty
    · obtain ⟨c,hcF⟩ := he
      have hcD := (mem_erase.mp hcF).2
      have hcd := (mem_erase.mp hcF).1
      apply seven_not_two_lengths A hn c d (hpos c hcD) hdpos hcd
      intro x hx y hy hxy
      let t := dist x y
      have ht : t∈D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
      by_cases htd : t=d
      · exact Or.inr htd
      · exact Or.inl (card_le_one.mp hc t (mem_erase.mpr ⟨htd,ht⟩) c hcF)
    · apply seven_not_two_lengths A hn d (d+1) hdpos (by linarith) (by linarith)
      intro x hx y hy hxy
      left
      by_contra h
      exact he ⟨dist x y,mem_erase.mpr ⟨h,
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩⟩⟩
  obtain ⟨c,hc,e,he,hce⟩ := one_lt_card.mp twoF
  have f_eq : F={c,e} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset hc (singleton_subset_iff.mpr he))
    simpa [hce] using cardF
  let a := min c e
  let b := max c e
  have hab : a<b := by
    rcases lt_or_gt_of_ne hce with h|h
    · simpa [a,b,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [a,b,min_eq_right h.le,max_eq_left h.le] using h
  have haF : a∈F := by
    rcases le_total c e with h|h
    · simpa only [a,min_eq_left h] using hc
    · simpa only [a,min_eq_right h] using he
  have hbF : b∈F := by
    rcases le_total c e with h|h
    · simpa only [b,max_eq_right h] using he
    · simpa only [b,max_eq_left h] using hc
  have haD := (mem_erase.mp haF).2
  have hbD := (mem_erase.mp hbF).2
  have hbd : b<d := lt_of_le_of_ne (le_max' D _ hbD) (mem_erase.mp hbF).1
  have frequent (t : ℝ) (ht : t∈F) : 8≤pairMultiplicity A t := by
    by_contra! h
    have hR : t∈rareDistances A := mem_filter.mpr ⟨(mem_erase.mp ht).2,
      Erdos132.CollinearRare.realized_pos (mem_erase.mp ht).2,by omega⟩
    rw [rare_eq,mem_singleton] at hR
    exact (mem_erase.mp ht).1 hR
  have ha8 := frequent a haF
  have hb8 := frequent b hbF
  let E (t : ℝ) := A.offDiag.filter (fun p => dist p.1 p.2=t)
  have disj (s t : ℝ) (h : s≠t) : Disjoint (E s) (E t) := by
    exact disjoint_left.mpr (fun z h₁ h₂ => h ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))
  have disjAB := disj a b hab.ne
  have disjAD := disj a d (hab.trans hbd).ne
  have disjBD := disj b d hbd.ne
  have hdisj : Disjoint (E a ∪ E b) (E d) := by
    exact disjoint_union_left.mpr ⟨disjAD,disjBD⟩
  have hsum : (E a).card+(E b).card+(E d).card≤42 := by
    have sub : E a ∪ E b ∪ E d ⊆ A.offDiag :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have h := card_le_card sub
    rw [card_union_of_disjoint hdisj,card_union_of_disjoint disjAB,offDiag_card,hn] at h
    norm_num at h
    exact h
  change 8≤(E a).card/2 at ha8
  change 8≤(E b).card/2 at hb8
  have hd5 : pairMultiplicity A d≤5 := by
    change (E d).card/2≤5
    omega
  refine ⟨a,b,d,hpos a haD,hab,hbd,ha8,hb8,hd5,?_⟩
  intro x hx y hy hxy
  let t := dist x y
  have ht : t∈D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
  by_cases h : t=d
  · exact Or.inr (Or.inr h)
  · have hF : t∈F := mem_erase.mpr ⟨h,ht⟩
    rw [f_eq] at hF
    simp only [mem_insert,mem_singleton] at hF
    rcases hF with hF|hF <;> rcases le_total c e with hle|hle
    · exact Or.inl (by simpa [a,min_eq_left hle] using hF)
    · exact Or.inr (Or.inl (by simpa [b,max_eq_left hle] using hF))
    · exact Or.inr (Or.inl (by simpa [b,max_eq_right hle] using hF))
    · exact Or.inl (by simpa [a,min_eq_right hle] using hF)

end Erdos132.SevenFrequency
end

-- IndependentFour
section
namespace Erdos132.Seven


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
abbrev SevenGraph := Fin 7 → Fin 7 → Bool

/- Each list entry represents an unordered edge. Loops are ignored. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenEdge (a b u v : Fin 7) : Bool :=
  decide (u ≠ v ∧ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenInsert (g : SevenGraph) (a b : Fin 7) : SevenGraph :=
  fun u v => sevenEdge a b u v || g u v

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenAdj : List (Fin 7 × Fin 7) → SevenGraph
  | [] => fun _ _ => false
  | (a,b)::l => sevenInsert (sevenAdj l) a b

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def SevenIso (p : Fin 7 → Fin 7) (g h : SevenGraph) : Prop :=
  (∀ i j, p i = p j → i=j) ∧ (∀ i, ∃ j, p j=i) ∧
    ∀ i j, g (p i) (p j)=h i j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (p : Fin 7 → Fin 7) (g h : SevenGraph) : Decidable (SevenIso p g h) := by
  unfold SevenIso
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def IndependentFour (p : Fin 4 → Fin 7) (g : SevenGraph) : Prop :=
  (∀ i j, p i = p j → i=j) ∧ ∀ i j, i ≠ j → g (p i) (p j)=false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (p : Fin 4 → Fin 7) (g : SevenGraph) : Decidable (IndependentFour p g) := by
  unfold IndependentFour
  infer_instance

-- Forty representatives of graphs with at most five edges on seven vertices.
-- No completeness assumption about the external enumeration is used:
-- the extension table below proves closure under inserting one more edge.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenRepList (k : Fin 40) : List (Fin 7 × Fin 7) :=
  ![[],[(0,1)],[(0,1),(0,2)],[(0,3),(1,2)],[(0,1),(0,2),(0,3)],[(0,1),(0,2),(1,2)],[(0,1),(0,3),(1,2)],[(0,3),(0,4),(1,2)],[(0,5),(1,4),(2,3)],[(0,1),(0,2),(0,3),(0,4)],[(0,1),(0,2),(0,3),(1,2)],[(0,1),(0,3),(0,4),(1,2)],[(0,3),(0,4),(0,5),(1,2)],[(0,4),(1,2),(1,3),(2,3)],[(0,2),(0,3),(1,2),(1,3)],[(0,2),(0,4),(1,2),(1,3)],[(0,1),(0,5),(1,4),(2,3)],[(0,4),(0,5),(1,2),(1,3)],[(0,5),(0,6),(1,4),(2,3)],[(0,1),(0,2),(0,3),(0,4),(0,5)],[(0,1),(0,2),(0,3),(0,4),(1,2)],[(0,1),(0,3),(0,4),(0,5),(1,2)],[(0,3),(0,4),(0,5),(0,6),(1,2)],[(0,1),(0,2),(0,3),(1,2),(1,3)],[(0,1),(0,2),(0,4),(1,2),(1,3)],[(0,1),(0,4),(1,2),(1,3),(2,3)],[(0,2),(0,3),(0,5),(1,4),(2,3)],[(0,1),(0,4),(0,5),(1,2),(1,3)],[(0,2),(0,3),(0,4),(1,2),(1,3)],[(0,2),(0,4),(0,5),(1,2),(1,3)],[(0,1),(0,2),(0,5),(1,4),(2,3)],[(0,1),(0,5),(0,6),(1,4),(2,3)],[(0,4),(0,5),(0,6),(1,2),(1,3)],[(0,4),(0,5),(1,2),(1,3),(2,3)],[(0,6),(1,5),(2,3),(2,4),(3,4)],[(0,4),(0,5),(1,4),(1,5),(2,3)],[(0,3),(0,4),(1,2),(1,4),(2,3)],[(0,3),(0,5),(1,2),(1,4),(2,3)],[(0,4),(0,6),(1,4),(1,5),(2,3)],[(0,5),(0,6),(1,2),(1,4),(2,3)]] k

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenRep (k : Fin 40) : SevenGraph := sevenAdj (sevenRepList k)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenLevel (k : Fin 40) : ℕ := (sevenRepList k).length

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenIndex (i j : Fin 7) : Fin 22 :=
  ![![21,0,1,2,3,4,5],![0,21,6,7,8,9,10],![1,6,21,11,12,13,14],![2,7,11,21,15,16,17],![3,8,12,15,21,18,19],![4,9,13,16,18,21,20],![5,10,14,17,19,20,21]] i j

-- Entry gives a representative and a relabeling from that representative
-- to the old graph with the indicated edge inserted.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenExtend (k : Fin 40) (e : Fin 22) : Fin 40 × (Fin 7 → Fin 7) :=
  match k.val with
  | 0 => ![(1,![0,1,2,3,4,5,6]),(1,![0,2,1,3,4,5,6]),(1,![0,3,1,2,4,5,6]),(1,![0,4,1,2,3,5,6]),(1,![0,5,1,2,3,4,6]),(1,![0,6,1,2,3,4,5]),(1,![1,2,0,3,4,5,6]),(1,![1,3,0,2,4,5,6]),(1,![1,4,0,2,3,5,6]),(1,![1,5,0,2,3,4,6]),(1,![1,6,0,2,3,4,5]),(1,![2,3,0,1,4,5,6]),(1,![2,4,0,1,3,5,6]),(1,![2,5,0,1,3,4,6]),(1,![2,6,0,1,3,4,5]),(1,![3,4,0,1,2,5,6]),(1,![3,5,0,1,2,4,6]),(1,![3,6,0,1,2,4,5]),(1,![4,5,0,1,2,3,6]),(1,![4,6,0,1,2,3,5]),(1,![5,6,0,1,2,3,4]),(0,![0,1,2,3,4,5,6])] e
  | 1 => ![(1,![0,1,2,3,4,5,6]),(2,![0,1,2,3,4,5,6]),(2,![0,1,3,2,4,5,6]),(2,![0,1,4,2,3,5,6]),(2,![0,1,5,2,3,4,6]),(2,![0,1,6,2,3,4,5]),(2,![1,0,2,3,4,5,6]),(2,![1,0,3,2,4,5,6]),(2,![1,0,4,2,3,5,6]),(2,![1,0,5,2,3,4,6]),(2,![1,0,6,2,3,4,5]),(3,![0,2,3,1,4,5,6]),(3,![0,2,4,1,3,5,6]),(3,![0,2,5,1,3,4,6]),(3,![0,2,6,1,3,4,5]),(3,![0,3,4,1,2,5,6]),(3,![0,3,5,1,2,4,6]),(3,![0,3,6,1,2,4,5]),(3,![0,4,5,1,2,3,6]),(3,![0,4,6,1,2,3,5]),(3,![0,5,6,1,2,3,4]),(1,![0,1,2,3,4,5,6])] e
  | 2 => ![(2,![0,1,2,3,4,5,6]),(2,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(4,![0,1,2,4,3,5,6]),(4,![0,1,2,5,3,4,6]),(4,![0,1,2,6,3,4,5]),(5,![0,1,2,3,4,5,6]),(6,![0,1,3,2,4,5,6]),(6,![0,1,4,2,3,5,6]),(6,![0,1,5,2,3,4,6]),(6,![0,1,6,2,3,4,5]),(6,![0,2,3,1,4,5,6]),(6,![0,2,4,1,3,5,6]),(6,![0,2,5,1,3,4,6]),(6,![0,2,6,1,3,4,5]),(7,![0,3,4,1,2,5,6]),(7,![0,3,5,1,2,4,6]),(7,![0,3,6,1,2,4,5]),(7,![0,4,5,1,2,3,6]),(7,![0,4,6,1,2,3,5]),(7,![0,5,6,1,2,3,4]),(2,![0,1,2,3,4,5,6])] e
  | 3 => ![(6,![0,1,2,3,4,5,6]),(6,![0,2,1,3,4,5,6]),(3,![0,1,2,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(7,![0,1,2,3,5,4,6]),(7,![0,1,2,3,6,4,5]),(3,![0,1,2,3,4,5,6]),(6,![1,3,0,2,4,5,6]),(7,![1,0,3,2,4,5,6]),(7,![1,0,3,2,5,4,6]),(7,![1,0,3,2,6,4,5]),(6,![2,3,0,1,4,5,6]),(7,![2,0,3,1,4,5,6]),(7,![2,0,3,1,5,4,6]),(7,![2,0,3,1,6,4,5]),(7,![3,1,2,0,4,5,6]),(7,![3,1,2,0,5,4,6]),(7,![3,1,2,0,6,4,5]),(8,![0,1,4,5,2,3,6]),(8,![0,1,4,6,2,3,5]),(8,![0,1,5,6,2,3,4]),(3,![0,1,2,3,4,5,6])] e
  | 4 => ![(4,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(4,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,5,4,6]),(9,![0,1,2,3,6,4,5]),(10,![0,1,2,3,4,5,6]),(10,![0,1,3,2,4,5,6]),(11,![0,1,4,2,3,5,6]),(11,![0,1,5,2,3,4,6]),(11,![0,1,6,2,3,4,5]),(10,![0,2,3,1,4,5,6]),(11,![0,2,4,1,3,5,6]),(11,![0,2,5,1,3,4,6]),(11,![0,2,6,1,3,4,5]),(11,![0,3,4,1,2,5,6]),(11,![0,3,5,1,2,4,6]),(11,![0,3,6,1,2,4,5]),(12,![0,4,5,1,2,3,6]),(12,![0,4,6,1,2,3,5]),(12,![0,5,6,1,2,3,4]),(4,![0,1,2,3,4,5,6])] e
  | 5 => ![(5,![0,1,2,3,4,5,6]),(5,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(10,![0,1,2,4,3,5,6]),(10,![0,1,2,5,3,4,6]),(10,![0,1,2,6,3,4,5]),(5,![0,1,2,3,4,5,6]),(10,![1,0,2,3,4,5,6]),(10,![1,0,2,4,3,5,6]),(10,![1,0,2,5,3,4,6]),(10,![1,0,2,6,3,4,5]),(10,![2,0,1,3,4,5,6]),(10,![2,0,1,4,3,5,6]),(10,![2,0,1,5,3,4,6]),(10,![2,0,1,6,3,4,5]),(13,![3,0,1,2,4,5,6]),(13,![3,0,1,2,5,4,6]),(13,![3,0,1,2,6,4,5]),(13,![4,0,1,2,5,3,6]),(13,![4,0,1,2,6,3,5]),(13,![5,0,1,2,6,3,4]),(5,![0,1,2,3,4,5,6])] e
  | 6 => ![(6,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(6,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(11,![0,1,2,3,5,4,6]),(11,![0,1,2,3,6,4,5]),(6,![0,1,2,3,4,5,6]),(10,![1,0,3,2,4,5,6]),(11,![1,0,3,2,4,5,6]),(11,![1,0,3,2,5,4,6]),(11,![1,0,3,2,6,4,5]),(14,![0,2,1,3,4,5,6]),(15,![0,2,1,4,3,5,6]),(15,![0,2,1,5,3,4,6]),(15,![0,2,1,6,3,4,5]),(15,![1,3,0,4,2,5,6]),(15,![1,3,0,5,2,4,6]),(15,![1,3,0,6,2,4,5]),(16,![0,1,4,5,2,3,6]),(16,![0,1,4,6,2,3,5]),(16,![0,1,5,6,2,3,4]),(6,![0,1,2,3,4,5,6])] e
  | 7 => ![(11,![0,1,2,3,4,5,6]),(11,![0,2,1,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(7,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,6,5]),(7,![0,1,2,3,4,5,6]),(15,![0,1,3,2,4,5,6]),(15,![0,1,4,2,3,5,6]),(17,![0,1,2,5,3,4,6]),(17,![0,1,2,6,3,4,5]),(15,![0,2,3,1,4,5,6]),(15,![0,2,4,1,3,5,6]),(17,![0,2,1,5,3,4,6]),(17,![0,2,1,6,3,4,5]),(13,![1,0,3,4,2,5,6]),(16,![0,3,1,2,5,4,6]),(16,![0,3,1,2,6,4,5]),(16,![0,4,1,2,5,3,6]),(16,![0,4,1,2,6,3,5]),(18,![0,1,5,6,2,3,4]),(7,![0,1,2,3,4,5,6])] e
  | 8 => ![(16,![0,1,2,3,4,5,6]),(16,![0,2,1,4,3,5,6]),(16,![0,3,1,4,2,5,6]),(16,![0,4,2,3,1,5,6]),(8,![0,1,2,3,4,5,6]),(18,![0,1,2,3,4,5,6]),(16,![1,2,0,5,3,4,6]),(16,![1,3,0,5,2,4,6]),(8,![0,1,2,3,4,5,6]),(16,![1,5,2,3,0,4,6]),(18,![1,0,2,3,5,4,6]),(8,![0,1,2,3,4,5,6]),(16,![2,4,0,5,1,3,6]),(16,![2,5,1,4,0,3,6]),(18,![2,0,1,4,5,3,6]),(16,![3,4,0,5,1,2,6]),(16,![3,5,1,4,0,2,6]),(18,![3,0,1,4,5,2,6]),(16,![4,5,2,3,0,1,6]),(18,![4,0,2,3,5,1,6]),(18,![5,1,2,3,4,0,6]),(8,![0,1,2,3,4,5,6])] e
  | 9 => ![(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(9,![0,1,2,3,4,5,6]),(19,![0,1,2,3,4,5,6]),(19,![0,1,2,3,4,6,5]),(20,![0,1,2,3,4,5,6]),(20,![0,1,3,2,4,5,6]),(20,![0,1,4,2,3,5,6]),(21,![0,1,5,2,3,4,6]),(21,![0,1,6,2,3,4,5]),(20,![0,2,3,1,4,5,6]),(20,![0,2,4,1,3,5,6]),(21,![0,2,5,1,3,4,6]),(21,![0,2,6,1,3,4,5]),(20,![0,3,4,1,2,5,6]),(21,![0,3,5,1,2,4,6]),(21,![0,3,6,1,2,4,5]),(21,![0,4,5,1,2,3,6]),(21,![0,4,6,1,2,3,5]),(22,![0,5,6,1,2,3,4]),(9,![0,1,2,3,4,5,6])] e
  | 10 => ![(10,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(10,![0,1,2,3,4,5,6]),(20,![0,1,2,3,4,5,6]),(20,![0,1,2,3,5,4,6]),(20,![0,1,2,3,6,4,5]),(10,![0,1,2,3,4,5,6]),(23,![0,1,2,3,4,5,6]),(24,![0,1,2,4,3,5,6]),(24,![0,1,2,5,3,4,6]),(24,![0,1,2,6,3,4,5]),(23,![0,2,1,3,4,5,6]),(24,![0,2,1,4,3,5,6]),(24,![0,2,1,5,3,4,6]),(24,![0,2,1,6,3,4,5]),(25,![3,0,1,2,4,5,6]),(25,![3,0,1,2,5,4,6]),(25,![3,0,1,2,6,4,5]),(26,![0,4,1,2,5,3,6]),(26,![0,4,1,2,6,3,5]),(26,![0,5,1,2,6,3,4]),(10,![0,1,2,3,4,5,6])] e
  | 11 => ![(11,![0,1,2,3,4,5,6]),(20,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(11,![0,1,2,3,4,5,6]),(21,![0,1,2,3,4,5,6]),(21,![0,1,2,3,4,6,5]),(11,![0,1,2,3,4,5,6]),(24,![0,1,3,2,4,5,6]),(24,![0,1,4,2,3,5,6]),(27,![0,1,2,5,3,4,6]),(27,![0,1,2,6,3,4,5]),(28,![0,2,1,3,4,5,6]),(28,![0,2,1,4,3,5,6]),(29,![0,2,1,5,3,4,6]),(29,![0,2,1,6,3,4,5]),(25,![1,0,3,4,2,5,6]),(30,![0,1,3,5,2,4,6]),(30,![0,1,3,6,2,4,5]),(30,![0,1,4,5,2,3,6]),(30,![0,1,4,6,2,3,5]),(31,![0,1,5,6,2,3,4]),(11,![0,1,2,3,4,5,6])] e
  | 12 => ![(21,![0,1,2,3,4,5,6]),(21,![0,2,1,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(22,![0,1,2,3,4,5,6]),(12,![0,1,2,3,4,5,6]),(29,![0,1,3,2,4,5,6]),(29,![0,1,4,2,3,5,6]),(29,![0,1,5,2,3,4,6]),(32,![0,1,2,6,3,4,5]),(29,![0,2,3,1,4,5,6]),(29,![0,2,4,1,3,5,6]),(29,![0,2,5,1,3,4,6]),(32,![0,2,1,6,3,4,5]),(26,![0,1,3,4,2,5,6]),(26,![0,1,3,5,2,4,6]),(31,![0,3,1,2,6,4,5]),(26,![0,1,4,5,2,3,6]),(31,![0,4,1,2,6,3,5]),(31,![0,5,1,2,6,3,4]),(12,![0,1,2,3,4,5,6])] e
  | 13 => ![(25,![0,1,2,3,4,5,6]),(25,![0,2,1,3,4,5,6]),(25,![0,3,1,2,4,5,6]),(13,![0,1,2,3,4,5,6]),(33,![0,1,2,3,4,5,6]),(33,![0,1,2,3,4,6,5]),(13,![0,1,2,3,4,5,6]),(13,![0,1,2,3,4,5,6]),(25,![4,1,2,3,0,5,6]),(26,![1,0,2,3,4,5,6]),(26,![1,0,2,3,4,6,5]),(13,![0,1,2,3,4,5,6]),(25,![4,2,1,3,0,5,6]),(26,![2,0,1,3,4,5,6]),(26,![2,0,1,3,4,6,5]),(25,![4,3,1,2,0,5,6]),(26,![3,0,1,2,4,5,6]),(26,![3,0,1,2,4,6,5]),(33,![4,1,2,3,0,5,6]),(33,![4,1,2,3,0,6,5]),(34,![0,5,1,2,3,6,4]),(13,![0,1,2,3,4,5,6])] e
  | 14 => ![(23,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(28,![0,1,2,3,4,5,6]),(28,![0,1,2,3,5,4,6]),(28,![0,1,2,3,6,4,5]),(14,![0,1,2,3,4,5,6]),(14,![0,1,2,3,4,5,6]),(28,![1,0,2,3,4,5,6]),(28,![1,0,2,3,5,4,6]),(28,![1,0,2,3,6,4,5]),(23,![2,3,0,1,4,5,6]),(28,![2,3,0,1,4,5,6]),(28,![2,3,0,1,5,4,6]),(28,![2,3,0,1,6,4,5]),(28,![3,2,0,1,4,5,6]),(28,![3,2,0,1,5,4,6]),(28,![3,2,0,1,6,4,5]),(35,![0,1,4,5,2,3,6]),(35,![0,1,4,6,2,3,5]),(35,![0,1,5,6,2,3,4]),(14,![0,1,2,3,4,5,6])] e
  | 15 => ![(24,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(28,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,6,5]),(15,![0,1,2,3,4,5,6]),(15,![0,1,2,3,4,5,6]),(28,![1,0,2,4,3,5,6]),(29,![1,0,2,4,3,5,6]),(29,![1,0,2,4,3,6,5]),(25,![0,2,1,3,4,5,6]),(25,![1,2,0,4,3,5,6]),(30,![2,0,1,3,4,5,6]),(30,![2,0,1,3,4,6,5]),(36,![0,1,3,4,2,5,6]),(37,![0,3,1,2,5,4,6]),(37,![0,3,1,2,6,4,5]),(37,![1,4,0,2,5,3,6]),(37,![1,4,0,2,6,3,5]),(38,![0,1,5,6,2,3,4]),(15,![0,1,2,3,4,5,6])] e
  | 16 => ![(16,![0,1,2,3,4,5,6]),(30,![0,1,2,3,4,5,6]),(30,![0,1,3,2,4,5,6]),(26,![0,2,1,4,3,5,6]),(16,![0,1,2,3,4,5,6]),(31,![0,1,2,3,4,5,6]),(30,![1,0,2,3,5,4,6]),(30,![1,0,3,2,5,4,6]),(16,![0,1,2,3,4,5,6]),(26,![1,2,0,5,3,4,6]),(31,![1,0,2,3,5,4,6]),(16,![0,1,2,3,4,5,6]),(37,![0,2,4,1,3,5,6]),(37,![2,1,0,5,4,3,6]),(39,![2,0,1,4,5,3,6]),(37,![0,3,4,1,2,5,6]),(37,![3,1,0,5,4,2,6]),(39,![3,0,1,4,5,2,6]),(35,![0,4,2,3,1,5,6]),(38,![0,4,2,3,1,6,5]),(38,![1,5,2,3,0,6,4]),(16,![0,1,2,3,4,5,6])] e
  | 17 => ![(27,![0,1,2,3,4,5,6]),(29,![0,1,2,3,4,5,6]),(29,![0,1,3,2,4,5,6]),(17,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(32,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(17,![0,1,2,3,4,5,6]),(29,![1,0,4,5,2,3,6]),(29,![1,0,5,4,2,3,6]),(32,![1,0,4,5,2,3,6]),(33,![0,1,2,3,4,5,6]),(37,![0,1,2,4,3,5,6]),(37,![0,1,2,5,3,4,6]),(39,![0,1,2,6,3,4,5]),(37,![0,1,3,4,2,5,6]),(37,![0,1,3,5,2,4,6]),(39,![0,1,3,6,2,4,5]),(33,![1,0,4,5,2,3,6]),(39,![1,0,4,6,5,2,3]),(39,![1,0,5,6,4,2,3]),(17,![0,1,2,3,4,5,6])] e
  | 18 => ![(31,![0,1,2,3,4,5,6]),(31,![0,2,1,4,3,5,6]),(31,![0,3,1,4,2,5,6]),(31,![0,4,2,3,1,5,6]),(18,![0,1,2,3,4,5,6]),(18,![0,1,2,3,4,5,6]),(39,![0,1,2,3,4,5,6]),(39,![0,1,3,2,4,5,6]),(18,![0,1,2,3,4,5,6]),(38,![0,1,2,3,5,4,6]),(38,![0,1,2,3,6,4,5]),(18,![0,1,2,3,4,5,6]),(39,![0,2,4,1,3,5,6]),(38,![0,2,1,4,5,3,6]),(38,![0,2,1,4,6,3,5]),(39,![0,3,4,1,2,5,6]),(38,![0,3,1,4,5,2,6]),(38,![0,3,1,4,6,2,5]),(38,![0,4,2,3,5,1,6]),(38,![0,4,2,3,6,1,5]),(34,![1,2,0,5,6,3,4]),(18,![0,1,2,3,4,5,6])] e
  | _ => (0, id)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def SevenStepOK (k : Fin 40) (a b : Fin 7) : Prop :=
  let w := sevenExtend k (sevenIndex a b)
  sevenLevel w.1 ≤ sevenLevel k + 1 ∧
    SevenIso w.2 (sevenInsert (sevenRep k) a b) (sevenRep w.1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
instance (k : Fin 40) (a b : Fin 7) : Decidable (SevenStepOK k a b) := by
  unfold SevenStepOK
  infer_instance

-- Each block independently checks 49 edge insertions, the relabeling,
-- and the exact full adjacency matrix, using kernel computation only.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_0 : ∀ a b : Fin 7, sevenLevel 0<5 → SevenStepOK 0 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_1 : ∀ a b : Fin 7, sevenLevel 1<5 → SevenStepOK 1 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_2 : ∀ a b : Fin 7, sevenLevel 2<5 → SevenStepOK 2 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_3 : ∀ a b : Fin 7, sevenLevel 3<5 → SevenStepOK 3 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_4 : ∀ a b : Fin 7, sevenLevel 4<5 → SevenStepOK 4 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_5 : ∀ a b : Fin 7, sevenLevel 5<5 → SevenStepOK 5 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_6 : ∀ a b : Fin 7, sevenLevel 6<5 → SevenStepOK 6 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_7 : ∀ a b : Fin 7, sevenLevel 7<5 → SevenStepOK 7 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_8 : ∀ a b : Fin 7, sevenLevel 8<5 → SevenStepOK 8 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_9 : ∀ a b : Fin 7, sevenLevel 9<5 → SevenStepOK 9 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_10 : ∀ a b : Fin 7, sevenLevel 10<5 → SevenStepOK 10 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_11 : ∀ a b : Fin 7, sevenLevel 11<5 → SevenStepOK 11 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_12 : ∀ a b : Fin 7, sevenLevel 12<5 → SevenStepOK 12 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_13 : ∀ a b : Fin 7, sevenLevel 13<5 → SevenStepOK 13 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_14 : ∀ a b : Fin 7, sevenLevel 14<5 → SevenStepOK 14 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_15 : ∀ a b : Fin 7, sevenLevel 15<5 → SevenStepOK 15 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_16 : ∀ a b : Fin 7, sevenLevel 16<5 → SevenStepOK 16 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_17 : ∀ a b : Fin 7, sevenLevel 17<5 → SevenStepOK 17 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_18 : ∀ a b : Fin 7, sevenLevel 18<5 → SevenStepOK 18 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_19 : ∀ a b : Fin 7, sevenLevel 19<5 → SevenStepOK 19 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_20 : ∀ a b : Fin 7, sevenLevel 20<5 → SevenStepOK 20 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_21 : ∀ a b : Fin 7, sevenLevel 21<5 → SevenStepOK 21 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_22 : ∀ a b : Fin 7, sevenLevel 22<5 → SevenStepOK 22 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_23 : ∀ a b : Fin 7, sevenLevel 23<5 → SevenStepOK 23 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_24 : ∀ a b : Fin 7, sevenLevel 24<5 → SevenStepOK 24 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_25 : ∀ a b : Fin 7, sevenLevel 25<5 → SevenStepOK 25 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_26 : ∀ a b : Fin 7, sevenLevel 26<5 → SevenStepOK 26 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_27 : ∀ a b : Fin 7, sevenLevel 27<5 → SevenStepOK 27 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_28 : ∀ a b : Fin 7, sevenLevel 28<5 → SevenStepOK 28 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_29 : ∀ a b : Fin 7, sevenLevel 29<5 → SevenStepOK 29 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_30 : ∀ a b : Fin 7, sevenLevel 30<5 → SevenStepOK 30 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_31 : ∀ a b : Fin 7, sevenLevel 31<5 → SevenStepOK 31 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_32 : ∀ a b : Fin 7, sevenLevel 32<5 → SevenStepOK 32 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_33 : ∀ a b : Fin 7, sevenLevel 33<5 → SevenStepOK 33 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_34 : ∀ a b : Fin 7, sevenLevel 34<5 → SevenStepOK 34 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_35 : ∀ a b : Fin 7, sevenLevel 35<5 → SevenStepOK 35 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_36 : ∀ a b : Fin 7, sevenLevel 36<5 → SevenStepOK 36 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_37 : ∀ a b : Fin 7, sevenLevel 37<5 → SevenStepOK 37 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_38 : ∀ a b : Fin 7, sevenLevel 38<5 → SevenStepOK 38 a b := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem seven_step_39 : ∀ a b : Fin 7, sevenLevel 39<5 → SevenStepOK 39 a b := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_step (k : Fin 40) (a b : Fin 7) (h : sevenLevel k<5) :
    SevenStepOK k a b := by
  fin_cases k
  · exact seven_step_0 a b h
  · exact seven_step_1 a b h
  · exact seven_step_2 a b h
  · exact seven_step_3 a b h
  · exact seven_step_4 a b h
  · exact seven_step_5 a b h
  · exact seven_step_6 a b h
  · exact seven_step_7 a b h
  · exact seven_step_8 a b h
  · exact seven_step_9 a b h
  · exact seven_step_10 a b h
  · exact seven_step_11 a b h
  · exact seven_step_12 a b h
  · exact seven_step_13 a b h
  · exact seven_step_14 a b h
  · exact seven_step_15 a b h
  · exact seven_step_16 a b h
  · exact seven_step_17 a b h
  · exact seven_step_18 a b h
  · exact seven_step_19 a b h
  · exact seven_step_20 a b h
  · exact seven_step_21 a b h
  · exact seven_step_22 a b h
  · exact seven_step_23 a b h
  · exact seven_step_24 a b h
  · exact seven_step_25 a b h
  · exact seven_step_26 a b h
  · exact seven_step_27 a b h
  · exact seven_step_28 a b h
  · exact seven_step_29 a b h
  · exact seven_step_30 a b h
  · exact seven_step_31 a b h
  · exact seven_step_32 a b h
  · exact seven_step_33 a b h
  · exact seven_step_34 a b h
  · exact seven_step_35 a b h
  · exact seven_step_36 a b h
  · exact seven_step_37 a b h
  · exact seven_step_38 a b h
  · exact seven_step_39 a b h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
def sevenIndependentWitness (k : Fin 40) : Fin 4 → Fin 7 :=
  ![![0,1,2,3],![0,2,3,4],![0,3,4,5],![0,1,4,5],![0,4,5,6],![0,3,4,5],![0,2,4,5],![0,1,5,6],![0,1,2,6],![1,2,3,4],![0,4,5,6],![0,2,5,6],![1,3,4,5],![0,1,5,6],![0,1,4,5],![0,1,5,6],![0,2,4,6],![0,2,3,6],![1,2,5,6],![1,2,3,4],![1,3,4,5],![1,3,4,5],![1,3,4,5],![0,4,5,6],![0,3,5,6],![0,2,5,6],![1,2,5,6],![0,2,3,6],![0,1,5,6],![1,4,5,6],![0,3,4,6],![1,2,5,6],![1,4,5,6],![1,4,5,6],![0,1,2,3],![0,1,2,6],![0,1,5,6],![0,2,4,6],![2,4,5,6],![1,3,5,6]] k

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_rep_cover : ∀ k : Fin 40,
    k=34 ∨ IndependentFour (sevenIndependentWitness k) (sevenRep k) := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_exception_edges :
    sevenRep 34 = sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)] := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_empty : SevenIso id (sevenAdj []) (sevenRep 0) := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem sevenEdge_transport (p : Fin 7 → Fin 7)
    (hp : ∀ i j, p i=p j → i=j) (a b u v : Fin 7) :
    sevenEdge (p a) (p b) (p u) (p v)=sevenEdge a b u v := by
  have he (i j : Fin 7) : p i=p j ↔ i=j :=
    ⟨hp i j, fun h => congrArg p h⟩
  simp only [sevenEdge, he, ne_eq]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_iso_insert (p q : Fin 7 → Fin 7) (g h k : SevenGraph)
    (hp : SevenIso p g h) (a b : Fin 7)
    (hq : SevenIso q (sevenInsert h a b) k) :
    SevenIso (p ∘ q) (sevenInsert g (p a) (p b)) k := by
  rcases hp with ⟨pi,ps,pe⟩
  rcases hq with ⟨qi,qs,qe⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    exact qi i j (pi _ _ he)
  · intro i
    obtain ⟨j,hj⟩ := ps i
    obtain ⟨l,hl⟩ := qs j
    exact ⟨l, by simp only [Function.comp_apply,hl,hj]⟩
  · intro i j
    simp only [Function.comp_apply,sevenInsert,sevenEdge_transport p pi,pe]
    exact qe i j

/- The list length is an upper bound; repetitions and loops are harmless. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem seven_graph_representable (l : List (Fin 7 × Fin 7)) (hl : l.length≤5) :
    ∃ k : Fin 40, ∃ p : Fin 7 → Fin 7,
      sevenLevel k ≤ l.length ∧ SevenIso p (sevenAdj l) (sevenRep k) := by
  induction l with
  | nil => exact ⟨0,id,by decide,seven_empty⟩
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    have hlen : l.length < 5 := by simp only [List.length_cons] at hl; omega
    obtain ⟨k,p,hk,hp⟩ := ih (by omega)
    obtain ⟨a',ha⟩ := hp.2.1 a
    obtain ⟨b',hb⟩ := hp.2.1 b
    have hs := seven_step k a' b' (by omega)
    let w := sevenExtend k (sevenIndex a' b')
    change sevenLevel w.1 ≤ sevenLevel k+1 ∧
      SevenIso w.2 (sevenInsert (sevenRep k) a' b') (sevenRep w.1) at hs
    refine ⟨w.1,p ∘ w.2,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · have hi := seven_iso_insert p w.2 _ _ _ hp a' b' hs.2
      rw [ha,hb] at hi
      exact hi

/- Exhaustive independent-four reduction for all graphs represented by at
most five unordered edges on seven sites. The only alternative is the
triangle with two disjoint edges; it is given by a full graph isomorphism. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem independent_four_or_exception (l : List (Fin 7 × Fin 7)) (hl : l.length≤5) :
    (∃ p : Fin 4 → Fin 7, IndependentFour p (sevenAdj l)) ∨
      ∃ p : Fin 7 → Fin 7, SevenIso p (sevenAdj l)
        (sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)]) := by
  obtain ⟨k,p,hk,hp⟩ := seven_graph_representable l hl
  rcases seven_rep_cover k with he | hi
  · subst k
    exact Or.inr ⟨p,by rwa [seven_exception_edges] at hp⟩
  · left
    refine ⟨p ∘ sevenIndependentWitness k,?_,?_⟩
    · intro i j h
      exact hi.1 i j (hp.1 _ _ h)
    · intro i j h
      exact (hp.2.2 _ _).trans (hi.2 i j h)

end Erdos132.Seven
end

-- AnchorGram
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

/- The numerator of the inverse-Gram norm, minus the determinant times
the proposed squared length; no division or square roots are needed. -/
def residual {K : Type*} [CommRing K] (a b c p q l : K) : K :=
  let s := a+b-c
  b*p^2-s*p*q+a*q^2-(4*a*b-s^2)*l

/- Twice the scalar-product coordinates of a site coded by its three
squared distances d,e,f to the ordered triangle anchors. -/
def ipCode {K : Type*} [CommRing K] (a d e : K) : K := d+a-e

theorem extension_residual (o u v z : Plane) :
    residual (sqDist o u) (sqDist o v) (sqDist u v)
      (ipCode (sqDist o u) (sqDist o z) (sqDist u z))
      (ipCode (sqDist o v) (sqDist o z) (sqDist v z)) (sqDist o z) = 0 := by
  have h := gram_eq_zero o u v z
  unfold gramPolynomial at h
  unfold residual ipCode
  linarith only [h]

theorem pair_residual (o u v z w : Plane) :
    residual (sqDist o u) (sqDist o v) (sqDist u v)
      (ipCode (sqDist o u) (sqDist o z) (sqDist u z) -
       ipCode (sqDist o u) (sqDist o w) (sqDist u w))
      (ipCode (sqDist o v) (sqDist o z) (sqDist v z) -
       ipCode (sqDist o v) (sqDist o w) (sqDist v w)) (sqDist z w) = 0 := by
  simp only [residual,ipCode,sqDist_coords]
  ring

theorem scale_residual (k a b c p q l : ℝ) :
    residual (k*a) (k*b) (k*c) (k*p) (k*q) (k*l) = k^3 * residual a b c p q l := by
  unfold residual
  ring

end Erdos132.Seven
end

-- IrrationalPairObstructions
section
namespace Erdos132.Seven


-- Exact pair-residual certificates at x² - 4x + 1 = 0 and y = 2x.
-- Codes are ordered as in irrational-extensions.md. Every forbidden
-- pair excludes all three permitted lengths by polynomial reduction.

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_adjacent_bad_03 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) (-1 + (2)*x) (0) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_adjacent_bad_12 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) (0) (-1 + (2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (4) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_adjacent_bad_23 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 (1) ((1)*x) ((-1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-6 + (12)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (9)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]
  · have hr : (-3 + (6)*x : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def sqrt3_adjacent_forbidden (i j : Fin 4) : Prop :=
  (i=0 ∧ j=3) ∨
  (i=3 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨
  (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨
  (i=3 ∧ j=2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
instance (i j : Fin 4) : Decidable (sqrt3_adjacent_forbidden i j) := by
  unfold sqrt3_adjacent_forbidden
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_adjacent_triple_forbidden :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      sqrt3_adjacent_forbidden i j ∨ sqrt3_adjacent_forbidden i k ∨ sqrt3_adjacent_forbidden j k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_complement_bad_01 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (-1 + (1)*x) (1 + (-1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (2 + (-1)*x : ℝ) = 0 := by
      linear_combination h - (2) * hm
    linarith only [hr,hx]
  · have hr : (2 + (-2)*x : ℝ) = 0 := by
      linear_combination h - (2 + (1)*x) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_complement_bad_03 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) ((1)*x) (2 + (-2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 + (1)*x : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_complement_bad_12 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (2 + (-2)*x) ((1)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 + (1)*x : ℝ) = 0 := by
      linear_combination h - (3 + (-1)*x) * hm
    linarith only [hr,hx]
  · have hr : (1 : ℝ) = 0 := by
      linear_combination h - (3) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_complement_bad_23 (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 ((1)*x) (-1 + (2)*x) (1 + (-2)*x) l = 0) : False := by
  rcases hl with h1 | h1 | h1 <;> subst l <;> simp only [residual] at h
  · have hr : (-1 + (3)*x : ℝ) = 0 := by
      linear_combination h - (5 + (-4)*x) * hm
    linarith only [hr,hx]
  · have hr : ((2)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-3)*x) * hm
    linarith only [hr,hx]
  · have hr : ((1)*x : ℝ) = 0 := by
      linear_combination h - (4 + (-2)*x) * hm
    linarith only [hr,hx]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def sqrt3_complement_forbidden (i j : Fin 4) : Prop :=
  (i=0 ∧ j=1) ∨
  (i=1 ∧ j=0) ∨
  (i=0 ∧ j=3) ∨
  (i=3 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨
  (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨
  (i=3 ∧ j=2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
instance (i j : Fin 4) : Decidable (sqrt3_complement_forbidden i j) := by
  unfold sqrt3_complement_forbidden
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sqrt3_complement_triple_forbidden :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      sqrt3_complement_forbidden i j ∨ sqrt3_complement_forbidden i k ∨ sqrt3_complement_forbidden j k := by
  decide

end Erdos132.Seven
end

-- IrrationalCertificateCore
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

/- Determinant-cleared first three anchor equations for a four-letter code. -/
def fourCodeF (a b c d0 d1 d2 : ℝ) : ℝ :=
  residual a b c (ipCode a d0 d1) (ipCode b d0 d2) d0

/- The fourth anchor's distance constraint. Anchor edges are ordered
a=01, b=02, c=12, d=03, e=13, f=23. -/
def fourCodeG (a b c d e f d0 d1 d2 d3 : ℝ) : ℝ :=
  residual a b c (ipCode a d0 d1 - ipCode a d e)
    (ipCode b d0 d2 - ipCode b d f) d3

theorem four_code_vanish (o u v w z : Plane) :
    fourCodeF (sqDist o u) (sqDist o v) (sqDist u v)
      (sqDist o z) (sqDist u z) (sqDist v z) = 0 ∧
    fourCodeG (sqDist o u) (sqDist o v) (sqDist u v)
      (sqDist o w) (sqDist u w) (sqDist v w)
      (sqDist o z) (sqDist u z) (sqDist v z) (sqDist w z) = 0 := by
  constructor
  · exact extension_residual o u v z
  · have h := pair_residual o u v z w
    rw [show sqDist z w = sqDist w z by simp only [sqDist,dist_comm z w]] at h
    exact h

/- If the anchor Gram determinant is nonzero, equal three-letter codes
belong to the same site. This is the injectivity step in the finite search. -/
theorem code_injective_of_det (o u v z t : Plane)
    (hdet : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (h0 : sqDist o z = sqDist o t) (h1 : sqDist u z = sqDist u t)
    (h2 : sqDist v z = sqDist v t) : z = t := by
  have h := pair_residual o u v z t
  rw [h0,h1,h2] at h
  simp only [residual,ipCode] at h
  have hh : (4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2) *
      sqDist z t = 0 := by linarith only [h]
  have hz := (mul_eq_zero.mp hh).resolve_left hdet
  have hd : dist z t ^ 2 = 0 := by simpa only [sqDist] using hz
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)

end Erdos132.Seven
end

-- IrrationalAdjacent
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2)) * hf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 x = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * y^2 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 1 y = 0) (hg : fourCodeG 1 1 1 1 x x 1 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((4 : ℝ) / 3) + ((-5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x x = 0) (hg : fourCodeG 1 1 1 1 x x 1 x x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-29 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((7 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-11 : ℝ) / 9) + ((-11 : ℝ) / 18) * y^1 + ((5 : ℝ) / 18) * y^2 + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 x y = 0) (hg : fourCodeG 1 1 1 1 x x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 9) + ((-5 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-13 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 9) * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * y^2 + ((1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y 1 = 0) (hg : fourCodeG 1 1 1 1 x x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((4 : ℝ) / 3) + ((-5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-29 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((7 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-11 : ℝ) / 9) + ((-11 : ℝ) / 18) * y^1 + ((5 : ℝ) / 18) * y^2 + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y x = 0) (hg : fourCodeG 1 1 1 1 x x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 9) + ((-5 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-13 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 9) * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 27) + ((-4 : ℝ) / 27) * y^1 + ((-4 : ℝ) / 27) * x^1 + ((2 : ℝ) / 27) * x^1 * y^1) * hf + (((-11 : ℝ) / 27) + ((4 : ℝ) / 27) * y^1 + ((4 : ℝ) / 27) * x^1 + ((-2 : ℝ) / 27) * x^1 * y^1) * hg - (((5 : ℝ) / 27) + ((-4 : ℝ) / 9) * y^1 + ((4 : ℝ) / 27) * y^2 + ((4 : ℝ) / 27) * x^1 + ((-2 : ℝ) / 27) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-7 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-14 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((7 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-7 : ℝ) / 9) + ((-4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 9) * y^2 + ((7 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_0222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 1 y y = 0) (hg : fourCodeG 1 1 1 1 x x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((-7 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-14 : ℝ) / 9) + ((7 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 9) * y^2 + ((4 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-52 : ℝ) / 23) + ((32 : ℝ) / 23) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 9) + ((2 : ℝ) / 9) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 x = 0) (hg : fourCodeG 1 1 1 1 x x x 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-13 : ℝ) / 9) + ((1 : ℝ) / 18) * y^1 + ((2 : ℝ) / 9) * y^2 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-11 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((55 : ℝ) / 18) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-13 : ℝ) / 9) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x 1 y = 0) (hg : fourCodeG 1 1 1 1 x x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 9) + ((11 : ℝ) / 9) * y^1 + ((8 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((5 : ℝ) / 3) + ((-11 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((7 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 3) * y^2 + ((-8 : ℝ) / 9) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 9) + ((2 : ℝ) / 9) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x 1 = 0) (hg : fourCodeG 1 1 1 1 x x x x 1 y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3)) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x x = 0) (hg : fourCodeG 1 1 1 1 x x x x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 2) + ((-3 : ℝ) / 2) * x^1) * hf - (((9 : ℝ) / 2)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-1 : ℝ) / 6) + ((-11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((1 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x x y = 0) (hg : fourCodeG 1 1 1 1 x x x x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((32 : ℝ) / 9) + ((-11 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((11 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-13 : ℝ) / 9) + ((1 : ℝ) / 18) * y^1 + ((2 : ℝ) / 9) * y^2 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-11 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((55 : ℝ) / 18) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-13 : ℝ) / 9) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y 1 = 0) (hg : fourCodeG 1 1 1 1 x x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 9) + ((11 : ℝ) / 9) * y^1 + ((8 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((5 : ℝ) / 3) + ((-11 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((7 : ℝ) / 9) + ((-1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 3) * y^2 + ((-8 : ℝ) / 9) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 9) + ((11 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-1 : ℝ) / 6) + ((-11 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 6) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((1 : ℝ) / 3) * x^1) * hf + (((2 : ℝ) / 3) + ((-1 : ℝ) / 3) * x^1) * hg - (((1 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y x = 0) (hg : fourCodeG 1 1 1 1 x x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((32 : ℝ) / 9) + ((-11 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((11 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((4 : ℝ) / 9) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 9) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-23 : ℝ) / 3) + ((-52 : ℝ) / 9) * y^1 + ((2 : ℝ) / 1) * x^1 + ((14 : ℝ) / 9) * x^1 * y^1) * hf + (((-37 : ℝ) / 3) + ((52 : ℝ) / 9) * y^1 + ((10 : ℝ) / 3) * x^1 + ((-14 : ℝ) / 9) * x^1 * y^1) * hg - (((-21 : ℝ) / 1) + ((-28 : ℝ) / 3) * y^1 + ((28 : ℝ) / 9) * y^2 + ((46 : ℝ) / 3) * x^1 + ((-14 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_1222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 x y y = 0) (hg : fourCodeG 1 1 1 1 x x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-26 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((7 : ℝ) / 9) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((26 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-7 : ℝ) / 9) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((14 : ℝ) / 9) * y^2 + ((10 : ℝ) / 3) * x^1 + ((-7 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-7 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 3) + ((-5 : ℝ) / 18) * y^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((1 : ℝ) / 2) + ((5 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((1 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 6) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 1 = 0) (hg : fourCodeG 1 1 1 1 x x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-31 : ℝ) / 33) + ((16 : ℝ) / 99) * y^1 + ((8 : ℝ) / 33) * x^1 + ((-2 : ℝ) / 99) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-16 : ℝ) / 99) * y^1 + ((2 : ℝ) / 99) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((-16 : ℝ) / 99) * y^1 + ((4 : ℝ) / 99) * y^2 + ((2 : ℝ) / 99) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 9) + ((-1 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((1 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 18) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x x = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 x = 0) (hg : fourCodeG 1 1 1 1 x x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 3) + ((8 : ℝ) / 9) * y^1 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hf + (((14 : ℝ) / 9) + ((-8 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-16 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * y^2 + ((8 : ℝ) / 9) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-8 : ℝ) / 9) + ((1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((-5 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y 1 y = 0) (hg : fourCodeG 1 1 1 1 x x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-2 : ℝ) / 3) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 9) + ((-1 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 9) * x^1 + ((1 : ℝ) / 18) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((1 : ℝ) / 6) * y^1 + ((5 : ℝ) / 18) * x^1 + ((-1 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 18) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 x = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x 1 = 0) (hg : fourCodeG 1 1 1 1 x x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 3) + ((8 : ℝ) / 9) * y^1 + ((11 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hf + (((14 : ℝ) / 9) + ((-8 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-16 : ℝ) / 9) * y^1 + ((4 : ℝ) / 9) * y^2 + ((8 : ℝ) / 9) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 18) * y^1 + ((-1 : ℝ) / 9) * x^1) * hf + (((-7 : ℝ) / 18) + ((1 : ℝ) / 18) * y^1) * hg - (((2 : ℝ) / 9) + ((1 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 9) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((26 : ℝ) / 9) + ((-19 : ℝ) / 18) * y^1 + ((-7 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hf + (((-43 : ℝ) / 18) + ((19 : ℝ) / 18) * y^1 + ((11 : ℝ) / 18) * x^1 + ((-5 : ℝ) / 18) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((17 : ℝ) / 9) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((-7 : ℝ) / 9) * x^1 + ((5 : ℝ) / 18) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x x = 0) (hg : fourCodeG 1 1 1 1 x x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((13 : ℝ) / 3) + ((-8 : ℝ) / 9) * y^1 + ((-10 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-11 : ℝ) / 9) + ((8 : ℝ) / 9) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((19 : ℝ) / 9) + ((16 : ℝ) / 9) * y^1 + ((-4 : ℝ) / 9) * y^2 + ((-10 : ℝ) / 9) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((19 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((5 : ℝ) / 9) * y^2 + ((-2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hf + (((-4 : ℝ) / 1) + ((19 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hg - (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y x y = 0) (hg : fourCodeG 1 1 1 1 x x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((10 : ℝ) / 3) + ((-7 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((7 : ℝ) / 9) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hf + (((-8 : ℝ) / 9) + ((1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hg - (((-5 : ℝ) / 9) + ((5 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 9) * y^2 + ((1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((2 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-1 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((7 : ℝ) / 3) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-4 : ℝ) / 9) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y 1 = 0) (hg : fourCodeG 1 1 1 1 x x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 9) + ((4 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 + ((-1 : ℝ) / 9) * x^1 * y^1) * hf + (((13 : ℝ) / 9) + ((-4 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hg - (((10 : ℝ) / 9) + ((-2 : ℝ) / 3) * y^1 + ((1 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 9) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((19 : ℝ) / 9) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hf + (((1 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hg - (((2 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((5 : ℝ) / 9) * y^2 + ((-2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((-19 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((5 : ℝ) / 9) * x^1 * y^1) * hf + (((-4 : ℝ) / 1) + ((19 : ℝ) / 9) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 9) * x^1 * y^1) * hg - (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 9) * y^2 + ((2 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y x = 0) (hg : fourCodeG 1 1 1 1 x x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((10 : ℝ) / 3) + ((-7 : ℝ) / 9) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 9) * x^1 * y^1) * hf + (((-2 : ℝ) / 1) + ((7 : ℝ) / 9) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 9) * x^1 * y^1) * hg - (((1 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((-2 : ℝ) / 9) * y^2 + ((-1 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hg - (((-1 : ℝ) / 11) + ((2 : ℝ) / 11) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-5 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_000011_2222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 1 y y y = 0) (hg : fourCodeG 1 1 1 1 x x y y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hf + (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * x^1) * hm

/- Complete code restrictions, obtained by the 81 polynomial certificates. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem code_table_000011 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-4*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 1 d0 d1 d2=0) (hg : fourCodeG 1 1 1 1 x x d0 d1 d2 d3=0) :
    y=2*x ∧
    ((d0=x ∧ d1=1 ∧ d2=x ∧ d3=y) ∨
     (d0=x ∧ d1=x ∧ d2=1 ∧ d3=y) ∨
     (d0=x ∧ d1=x ∧ d2=y ∧ d3=x) ∨
     (d0=x ∧ d1=y ∧ d2=x ∧ d3=x)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_000011_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1012 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1102 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1121 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1211 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_000011_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
end

-- IrrationalComplement
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x x x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x x x 1 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((3 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 2) * y^2 + ((11 : ℝ) / 2) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x x x 1 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((5 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-3 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * y^2 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x x x 1 x 1 y = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 23) * x^1 + ((8 : ℝ) / 23) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((7 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((-38 : ℝ) / 3) * x^1 + ((14 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x x x 1 x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 2) + ((3 : ℝ) / 2) * x^1) * hf - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((3 : ℝ) / 2) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x x x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-19 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * y^2 + ((1 : ℝ) / 3) * x^1 * y^1 + ((5 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((3 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((9 : ℝ) / 2) + ((-3 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 2) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 2) * y^2 + ((11 : ℝ) / 2) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x x x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((5 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-3 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * y^2 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((-5 : ℝ) / 6) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x x x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-19 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * y^2 + ((1 : ℝ) / 3) * x^1 * y^1 + ((5 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((15 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hf + (((-31 : ℝ) / 1) + ((8 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-35 : ℝ) / 1) * x^1 + ((10 : ℝ) / 1) * x^1 * y^1 + ((8 : ℝ) / 1) * x^2 + ((-2 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_0222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x x x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-10 : ℝ) / 1) + ((2 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hf + (((7 : ℝ) / 1) + ((-2 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-4 : ℝ) / 1) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 23) + ((8 : ℝ) / 23) * x^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 23) * x^1 + ((8 : ℝ) / 23) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 3) + ((7 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) + ((-38 : ℝ) / 3) * x^1 + ((14 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x x x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 3) + ((7 : ℝ) / 6) * x^1) * hf - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((7 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x x x x 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * x^1) * hf - (((13 : ℝ) / 6) + ((3 : ℝ) / 2) * x^1 + ((-5 : ℝ) / 6) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-7 : ℝ) / 6) + ((-5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 6) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 6) * y^2 + ((3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x x x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-6 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * y^2 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 1) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((1 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-10 : ℝ) / 3) + ((4 : ℝ) / 3) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((3 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x x x x x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 6) + ((-5 : ℝ) / 6) * x^1) * hf - (((13 : ℝ) / 6) + ((3 : ℝ) / 2) * x^1 + ((-5 : ℝ) / 6) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x x x x x x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((11 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((-11 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 2) * y^2 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x x x x x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((31 : ℝ) / 3) + ((-19 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hf + (((-17 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((14 : ℝ) / 3) * y^2 + ((19 : ℝ) / 3) * x^1 + ((-10 : ℝ) / 3) * x^1 * y^1 + ((-5 : ℝ) / 3) * x^1 * y^2 + ((-8 : ℝ) / 3) * x^2 + ((5 : ℝ) / 3) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 3) + ((5 : ℝ) / 6) * y^1 + ((-2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-7 : ℝ) / 6) + ((-5 : ℝ) / 6) * y^1 + ((5 : ℝ) / 6) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((1 : ℝ) / 6) * y^2 + ((3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 x = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf + (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x x x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-6 : ℝ) / 1) + ((3 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * y^2 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 1) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((1 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 6) * x^1 * y^1) * hf + (((-5 : ℝ) / 6) + ((-1 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 6) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 6) * y^2 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 6) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((11 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((-11 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 2) * y^2 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x x x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((31 : ℝ) / 3) + ((-19 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((5 : ℝ) / 3) * x^1 * y^1) * hf + (((-17 : ℝ) / 3) + ((19 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-5 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((14 : ℝ) / 3) * y^2 + ((19 : ℝ) / 3) * x^1 + ((-10 : ℝ) / 3) * x^1 * y^1 + ((-5 : ℝ) / 3) * x^1 * y^2 + ((-8 : ℝ) / 3) * x^2 + ((5 : ℝ) / 3) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^1 + ((4 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^1 * y^1) * hf + (((-3 : ℝ) / 1) + ((8 : ℝ) / 1) * y^1 + ((-2 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 1) * x^1 + ((-14 : ℝ) / 1) * x^1 * y^1 + ((8 : ℝ) / 1) * x^2 + ((2 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 3) + ((-8 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-14 : ℝ) / 3) * x^1 + ((-4 : ℝ) / 3) * x^1 * y^1 + ((8 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_1222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x x x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((78 : ℝ) / 11) + ((-17 : ℝ) / 11) * y^1 + ((-19 : ℝ) / 11) * x^1 + ((4 : ℝ) / 11) * x^1 * y^1) * hf + (((-48 : ℝ) / 11) + ((17 : ℝ) / 11) * y^1 + ((10 : ℝ) / 11) * x^1 + ((-4 : ℝ) / 11) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((34 : ℝ) / 11) * x^1 + ((19 : ℝ) / 11) * x^1 * y^1 + ((-4 : ℝ) / 11) * x^1 * y^2 + ((-28 : ℝ) / 11) * x^2 + ((4 : ℝ) / 11) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2000 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((-3 : ℝ) / 2) + ((1 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1 + ((3 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2001 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((7 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1 + ((-2 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2002 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x x x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-20 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((7 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hf + (((4 : ℝ) / 1) + ((-4 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2010 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2011 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((13 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((7 : ℝ) / 2) + ((7 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2012 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x x x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2020 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-7 : ℝ) / 3) + ((5 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((1 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2021 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hf + (((26 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((-7 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-16 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * y^2 + ((26 : ℝ) / 1) * x^1 + ((-6 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 1) * x^1 * y^2 + ((-7 : ℝ) / 1) * x^2 + ((3 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2022 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x x x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((12 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-11 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2100 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 1 = 0) :
    (((-2 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hf + (((7 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1) * hg - (((2 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((-4 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2101 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((13 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((7 : ℝ) / 2) + ((7 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2 + ((1 : ℝ) / 2) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2102 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x x x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((19 : ℝ) / 3) + ((-4 : ℝ) / 3) * y^1 + ((-8 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-11 : ℝ) / 3) + ((4 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((5 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2110 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 1) + ((5 : ℝ) / 2) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1) * hf + (((-1 : ℝ) / 2) + ((-5 : ℝ) / 2) * y^1 + ((1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 2) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1 + ((5 : ℝ) / 2) * x^1 * y^1 + ((-1 : ℝ) / 2) * x^1 * y^2 + ((-3 : ℝ) / 2) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2111 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-7 : ℝ) / 2) * y^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) + ((7 : ℝ) / 2) * y^1 + ((3 : ℝ) / 2) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 2) * x^1 * y^1 + ((1 : ℝ) / 1) * x^1 * y^2 + ((3 : ℝ) / 1) * x^2 + ((-1 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2112 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x x x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((90 : ℝ) / 11) + ((-20 : ℝ) / 11) * y^1 + ((-27 : ℝ) / 11) * x^1 + ((6 : ℝ) / 11) * x^1 * y^1) * hf + (((-50 : ℝ) / 11) + ((20 : ℝ) / 11) * y^1 + ((15 : ℝ) / 11) * x^1 + ((-6 : ℝ) / 11) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((46 : ℝ) / 11) * x^1 + ((-12 : ℝ) / 11) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2120 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 1) + ((5 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2121 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hf + (((-7 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^2 + ((-5 : ℝ) / 1) * x^1 + ((8 : ℝ) / 1) * x^1 * y^1 + ((3 : ℝ) / 1) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2122 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x x x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((16 : ℝ) / 3) + ((-7 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((7 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * y^2 + ((4 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2200 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hf + (((-7 : ℝ) / 3) + ((5 : ℝ) / 3) * y^1 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hg - (((-7 : ℝ) / 3) + ((8 : ℝ) / 3) * y^1 + ((-4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((1 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2201 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hf + (((26 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((-7 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-16 : ℝ) / 1) * y^1 + ((8 : ℝ) / 1) * y^2 + ((26 : ℝ) / 1) * x^1 + ((-6 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 1) * x^1 * y^2 + ((-7 : ℝ) / 1) * x^2 + ((3 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2202 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x x x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((12 : ℝ) / 1) + ((-4 : ℝ) / 1) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1) * hf + (((-11 : ℝ) / 1) + ((4 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hg - (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2210 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 1) + ((5 : ℝ) / 3) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1) * hf + (((-2 : ℝ) / 3) + ((-5 : ℝ) / 3) * y^1 + ((1 : ℝ) / 3) * x^1 + ((1 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((4 : ℝ) / 3) * y^2 + ((2 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 3) * x^1 * y^1 + ((-1 : ℝ) / 3) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2211 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * y^1 + ((3 : ℝ) / 1) * x^1 * y^1) * hf + (((-7 : ℝ) / 1) + ((11 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-8 : ℝ) / 1) * y^2 + ((-5 : ℝ) / 1) * x^1 + ((8 : ℝ) / 1) * x^1 * y^1 + ((3 : ℝ) / 1) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 1) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2212 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x x x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((16 : ℝ) / 3) + ((-7 : ℝ) / 3) * y^1 + ((-5 : ℝ) / 3) * x^1 + ((2 : ℝ) / 3) * x^1 * y^1) * hf + (((-14 : ℝ) / 3) + ((7 : ℝ) / 3) * y^1 + ((4 : ℝ) / 3) * x^1 + ((-2 : ℝ) / 3) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((2 : ℝ) / 3) * y^2 + ((4 : ℝ) / 3) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2220 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2221 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001111_2222 (x y : ℝ) (hm : x^2-4*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x x x y y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hf + (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1)) * hm

/- Complete code restrictions, obtained by the 81 polynomial certificates. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem code_table_001111 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-4*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 x d0 d1 d2=0) (hg : fourCodeG 1 1 x x x x d0 d1 d2 d3=0) :
    y=2*x ∧
    ((d0=1 ∧ d1=1 ∧ d2=x ∧ d3=y) ∨
     (d0=1 ∧ d1=x ∧ d2=1 ∧ d3=y) ∨
     (d0=x ∧ d1=1 ∧ d2=y ∧ d3=x) ∨
     (d0=x ∧ d1=y ∧ d2=1 ∧ d3=x)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_001111_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0012 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0102 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1021 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1201 x y hm hf hg
    refine ⟨by linarith only [h], ?_⟩
    simp
  · have h := certificate_001111_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
end

-- IrrationalGolden
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

-- Generated from code-certificates.jsonl. Each identity is checked by
-- linear_combination over the real polynomial ring, with exact rationals.

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hf - (((-1 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 2) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hg - (((-1 : ℝ) / 1) + ((-6 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 x = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hf + (((-1 : ℝ) / 1) + ((4 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-22 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 5) + ((-5 : ℝ) / 1) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-33 : ℝ) / 5) * x^1 + ((27 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((8 : ℝ) / 5) * x^2 + ((-4 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 1 y = 0) (hg : fourCodeG 1 1 x x 1 x 1 1 y y = 0) :
    (((-2 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((2 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0100 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1) * hg - (((31 : ℝ) / 1) + ((-15 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-4 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 3) + ((2 : ℝ) / 3) * x^1) * hg - (((-8 : ℝ) / 3) + ((-2 : ℝ) / 3) * x^1 + ((4 : ℝ) / 3) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((8 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1) * hg - (((7 : ℝ) / 1) + ((18 : ℝ) / 1) * x^1 + ((-9 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x x = 0) (hg : fourCodeG 1 1 x x 1 x 1 x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 10) + ((-9 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((7 : ℝ) / 10) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 10) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((11 : ℝ) / 10) * y^2 + ((9 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 2) * x^1 * y^1 + ((-7 : ℝ) / 10) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hf + (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((4 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 x y = 0) (hg : fourCodeG 1 1 x x 1 x 1 x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hf + (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hg - (((6 : ℝ) / 5) + ((22 : ℝ) / 5) * y^1 + ((-8 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((7 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hf + (((2 : ℝ) / 1) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 1) + ((-31 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-22 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((7 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((1 : ℝ) / 5) + ((-38 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-5 : ℝ) / 1) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2 + ((7 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y 1 = 0) (hg : fourCodeG 1 1 x x 1 x 1 y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-2 : ℝ) / 1) + ((3 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((1 : ℝ) / 1) + ((-3 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((1 : ℝ) / 1) + ((-9 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 1) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x 1 = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-7 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-22 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((7 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 5) + ((-32 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((17 : ℝ) / 5) * x^1 + ((-38 : ℝ) / 5) * x^1 * y^1 + ((-6 : ℝ) / 5) * x^2 + ((14 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y x = 0) (hg : fourCodeG 1 1 x x 1 x 1 y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-33 : ℝ) / 10) + ((11 : ℝ) / 10) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((4 : ℝ) / 5) + ((-11 : ℝ) / 10) * y^1 + ((-1 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 5) + ((-27 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 10) * y^2 + ((4 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2 + ((-1 : ℝ) / 5) * x^2 + ((2 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hf + (((-12 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hg - (((-17 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((7 : ℝ) / 10) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1) * hf + (((16 : ℝ) / 5) + ((-7 : ℝ) / 10) * y^1 + ((-13 : ℝ) / 10) * x^1 + ((3 : ℝ) / 10) * x^1 * y^1) * hg - (((11 : ℝ) / 5) + ((-7 : ℝ) / 10) * y^1 + ((53 : ℝ) / 10) * x^1 + ((-13 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 10) * x^1 * y^2 + ((-13 : ℝ) / 10) * x^2 + ((3 : ℝ) / 10) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_0222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x 1 y y = 0) (hg : fourCodeG 1 1 x x 1 x 1 y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-14 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hf + (((9 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-14 : ℝ) / 5) * x^1 * y^1 + ((4 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x x 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 2) + ((1 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((2 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) + ((1 : ℝ) / 5) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) + ((-3 : ℝ) / 1) * x^1 + ((4 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 x = 0) (hg : fourCodeG 1 1 x x 1 x x 1 x y = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-8 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-1 : ℝ) / 5) * x^1 + ((-21 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((6 : ℝ) / 5) * x^2 + ((8 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-11 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-3 : ℝ) / 1) + ((11 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-1 : ℝ) / 1) + ((-11 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * y^2 + ((-3 : ℝ) / 1) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((1 : ℝ) / 1) * x^2 + ((4 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x 1 y = 0) (hg : fourCodeG 1 1 x x 1 x x 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * x^1) * hf + (((-11 : ℝ) / 5) + ((4 : ℝ) / 5) * x^1) * hg - (((6 : ℝ) / 5) + ((-22 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((8 : ℝ) / 5) * x^1 * y^1 + ((-8 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1100 (x y : ℝ) (hm : x^2-3*x+1=0) :
    fourCodeF 1 1 x x x 1 = 0 ∧ fourCodeG 1 1 x x 1 x x x 1 1 = 0 := by
  constructor
  · simp only [fourCodeF,residual,ipCode]
    linear_combination (((1 : ℝ) / 1) + ((1 : ℝ) / 1) * x^1) * hm
  · simp only [fourCodeG,residual,ipCode]
    linear_combination (((4 : ℝ) / 1) + ((-1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x 1 x x x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((23 : ℝ) / 5) + ((-6 : ℝ) / 5) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x 1 = 0) (hg : fourCodeG 1 1 x x 1 x x x 1 y = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-11 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((7 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x x = 0) (hg : fourCodeG 1 1 x x 1 x x x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hf - (((-1 : ℝ) / 1) + ((-11 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y 1 = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hf + (((4 : ℝ) / 5) + ((-1 : ℝ) / 5) * x^1) * hg - (((9 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-18 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hf + (((-22 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((8 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hg - (((-27 : ℝ) / 5) + ((-3 : ℝ) / 1) * y^1 + ((18 : ℝ) / 5) * y^2 + ((-3 : ℝ) / 5) * x^1 + ((-21 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((7 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x x y = 0) (hg : fourCodeG 1 1 x x 1 x x x y y = 0) :
    (((-1 : ℝ) / 1) + ((1 : ℝ) / 1) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((2 : ℝ) / 1) + ((2 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-21 : ℝ) / 5) + ((9 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((-6 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-29 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((11 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((22 : ℝ) / 5) + ((-52 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * y^2 + ((-17 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((16 : ℝ) / 5) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y 1 = 0) (hg : fourCodeG 1 1 x x 1 x x y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-5 : ℝ) / 1) + ((7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hf + (((2 : ℝ) / 1) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hg - (((2 : ℝ) / 1) + ((-11 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * y^2 + ((-6 : ℝ) / 1) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^1 * y^2 + ((4 : ℝ) / 1) * x^2 + ((-6 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((29 : ℝ) / 10) + ((-11 : ℝ) / 10) * y^1 + ((-11 : ℝ) / 10) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-19 : ℝ) / 10) + ((11 : ℝ) / 10) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-29 : ℝ) / 10) + ((49 : ℝ) / 10) * y^1 + ((-6 : ℝ) / 5) * y^2 + ((12 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 10) * x^1 * y^1 + ((-11 : ℝ) / 10) * x^2 + ((2 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-76 : ℝ) / 5) + ((47 : ℝ) / 5) * y^1 + ((29 : ℝ) / 5) * x^1 + ((-18 : ℝ) / 5) * x^1 * y^1) * hf + (((36 : ℝ) / 5) + ((-47 : ℝ) / 5) * y^1 + ((-14 : ℝ) / 5) * x^1 + ((18 : ℝ) / 5) * x^1 * y^1) * hg - (((31 : ℝ) / 5) + ((-119 : ℝ) / 5) * y^1 + ((54 : ℝ) / 5) * y^2 + ((3 : ℝ) / 5) * x^1 + ((-36 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y x = 0) (hg : fourCodeG 1 1 x x 1 x x y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-54 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((21 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((9 : ℝ) / 5) + ((-46 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * y^2 + ((-33 : ℝ) / 5) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1 + ((7 : ℝ) / 5) * x^1 * y^2 + ((21 : ℝ) / 5) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hf + (((-8 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hg - (((-13 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-26 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2 + ((6 : ℝ) / 5) * x^2 + ((8 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((29 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-11 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hf + (((-69 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((26 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hg - (((-74 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((-29 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((4 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_1222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x x y y = 0) (hg : fourCodeG 1 1 x x 1 x x y y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-83 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((32 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hf + (((43 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-17 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hg - (((38 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((-72 : ℝ) / 5) * x^1 + ((-42 : ℝ) / 5) * x^1 * y^1 + ((14 : ℝ) / 5) * x^1 * y^2 + ((64 : ℝ) / 5) * x^2 + ((-14 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2000 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((2 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * x^1 + ((-12 : ℝ) / 5) * x^1 * y^1 + ((4 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2001 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 x = 0) :
    (((1 : ℝ) / 1) * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((7 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((4 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2002 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 1 = 0) (hg : fourCodeG 1 1 x x 1 x y 1 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-16 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hf + (((11 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hg - (((6 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-8 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2010 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-13 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((7 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((3 : ℝ) / 5) * x^2 + ((-3 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2011 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-14 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-6 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-17 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((12 : ℝ) / 5) * x^2 + ((-6 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2012 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 x = 0) (hg : fourCodeG 1 1 x x 1 x y 1 x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 2) + ((-7 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 2) * x^1 + ((3 : ℝ) / 10) * x^1 * y^1) * hf + (((-5 : ℝ) / 2) + ((7 : ℝ) / 10) * y^1 + ((1 : ℝ) / 1) * x^1 + ((-3 : ℝ) / 10) * x^1 * y^1) * hg - (((5 : ℝ) / 2) + ((-7 : ℝ) / 10) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((-9 : ℝ) / 10) * x^1 * y^1 + ((3 : ℝ) / 10) * x^1 * y^2 + ((1 : ℝ) / 1) * x^2 + ((-3 : ℝ) / 10) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2020 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 5) + ((-3 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-6 : ℝ) / 5) + ((3 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-4 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * y^2 + ((8 : ℝ) / 5) * x^1 + ((-8 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2021 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 10) + ((-11 : ℝ) / 10) * y^1 + ((1 : ℝ) / 10) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1) * hf + (((-13 : ℝ) / 5) + ((11 : ℝ) / 10) * y^1 + ((9 : ℝ) / 10) * x^1 + ((-2 : ℝ) / 5) * x^1 * y^1) * hg - (((-9 : ℝ) / 10) + ((-13 : ℝ) / 10) * y^1 + ((-3 : ℝ) / 10) * y^2 + ((-13 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((2 : ℝ) / 5) * x^1 * y^2 + ((9 : ℝ) / 10) * x^2 + ((-2 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2022 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y 1 y = 0) (hg : fourCodeG 1 1 x x 1 x y 1 y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((9 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-6 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-14 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((4 : ℝ) / 5) + ((-5 : ℝ) / 1) * y^1 + ((9 : ℝ) / 5) * y^2 + ((6 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2100 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 1 = 0) :
    (((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 1) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((21 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((-18 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2101 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 2) + ((2 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 10) * x^1 * y^1) * hf + (((3 : ℝ) / 2) + ((-2 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 2) * x^1 + ((1 : ℝ) / 10) * x^1 * y^1) * hg - (((9 : ℝ) / 2) + ((-6 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 1) * x^1 + ((1 : ℝ) / 1) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2 + ((-1 : ℝ) / 2) * x^2 + ((1 : ℝ) / 10) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2102 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x 1 = 0) (hg : fourCodeG 1 1 x x 1 x y x 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-26 : ℝ) / 5) + ((11 : ℝ) / 5) * y^1 + ((9 : ℝ) / 5) * x^1 + ((-4 : ℝ) / 5) * x^1 * y^1) * hf + (((11 : ℝ) / 5) + ((-11 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1) * hg - (((13 : ℝ) / 5) + ((-33 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((24 : ℝ) / 5) * x^1 * y^1 + ((-4 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2110 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 + ((-22 : ℝ) / 5) * x^1 * y^1 + ((6 : ℝ) / 5) * x^1 * y^2 + ((8 : ℝ) / 5) * x^2 + ((-3 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2111 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((1 : ℝ) / 5) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hf + (((-36 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((14 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hg - (((-41 : ℝ) / 5) + ((18 : ℝ) / 5) * y^1 + ((-41 : ℝ) / 5) * x^1 + ((-7 : ℝ) / 1) * x^1 * y^1 + ((14 : ℝ) / 5) * x^1 * y^2 + ((43 : ℝ) / 5) * x^2 + ((-14 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2112 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x x = 0) (hg : fourCodeG 1 1 x x 1 x y x x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-98 : ℝ) / 5) + ((29 : ℝ) / 5) * y^1 + ((37 : ℝ) / 5) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hf + (((58 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-22 : ℝ) / 5) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hg - (((53 : ℝ) / 5) + ((-29 : ℝ) / 5) * y^1 + ((-77 : ℝ) / 5) * x^1 + ((33 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((-7 : ℝ) / 5) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2120 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((3 : ℝ) / 5) * x^1 * y^1) * hf + (((-7 : ℝ) / 5) + ((7 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * x^1 + ((-3 : ℝ) / 5) * x^1 * y^1) * hg - (((-12 : ℝ) / 5) + ((-7 : ℝ) / 5) * y^1 + ((-1 : ℝ) / 5) * y^2 + ((3 : ℝ) / 1) * x^1 + ((-13 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2121 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-3 : ℝ) / 1) + ((-18 : ℝ) / 5) * y^1 + ((1 : ℝ) / 1) * x^1 + ((7 : ℝ) / 5) * x^1 * y^1) * hf + (((-5 : ℝ) / 1) + ((18 : ℝ) / 5) * y^1 + ((2 : ℝ) / 1) * x^1 + ((-7 : ℝ) / 5) * x^1 * y^1) * hg - (((-6 : ℝ) / 1) + ((-32 : ℝ) / 5) * y^1 + ((-4 : ℝ) / 5) * y^2 + ((1 : ℝ) / 1) * x^1 + ((2 : ℝ) / 5) * x^1 * y^1 + ((7 : ℝ) / 5) * x^1 * y^2 + ((2 : ℝ) / 1) * x^2 + ((-7 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2122 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y x y = 0) (hg : fourCodeG 1 1 x x 1 x y x y y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((5 : ℝ) / 1) + ((-47 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 1) * x^1 + ((18 : ℝ) / 5) * x^1 * y^1) * hf + (((-13 : ℝ) / 1) + ((47 : ℝ) / 5) * y^1 + ((5 : ℝ) / 1) * x^1 + ((-18 : ℝ) / 5) * x^1 * y^1) * hg - (((-14 : ℝ) / 1) + ((-83 : ℝ) / 5) * y^1 + ((54 : ℝ) / 5) * y^2 + ((20 : ℝ) / 1) * x^1 + ((-57 : ℝ) / 5) * x^1 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2200 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 1 = 0) :
    (((1 : ℝ) / 1) + ((-3 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((3 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2201 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hf + (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hg - (((16 : ℝ) / 5) + ((-14 : ℝ) / 5) * y^1 + ((4 : ℝ) / 5) * x^1 + ((6 : ℝ) / 5) * x^1 * y^1 + ((-3 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2202 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y 1 = 0) (hg : fourCodeG 1 1 x x 1 x y y 1 y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-13 : ℝ) / 5) + ((4 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-1 : ℝ) / 5) * x^1 * y^1) * hf + (((8 : ℝ) / 5) + ((-4 : ℝ) / 5) * y^1 + ((-2 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hg - (((14 : ℝ) / 5) + ((-18 : ℝ) / 5) * y^1 + ((3 : ℝ) / 5) * y^2 + ((-4 : ℝ) / 5) * x^1 + ((4 : ℝ) / 5) * x^1 * y^1 + ((-1 : ℝ) / 5) * x^1 * y^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2210 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((7 : ℝ) / 5) + ((-3 : ℝ) / 5) * x^1) * hf + (((-7 : ℝ) / 5) + ((3 : ℝ) / 5) * x^1) * hg - (((-12 : ℝ) / 5) + ((14 : ℝ) / 5) * y^1 + ((2 : ℝ) / 5) * x^1 + ((-6 : ℝ) / 5) * x^1 * y^1 + ((3 : ℝ) / 5) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2211 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x x = 0) :
    (((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 1) * y^2 + ((1 : ℝ) / 1) * x^1 + ((-2 : ℝ) / 1) * x^1 * y^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((1 : ℝ) / 1)) * hg - (((1 : ℝ) / 1) + ((-1 : ℝ) / 1) * y^1 + ((2 : ℝ) / 1) * x^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2212 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y x = 0) (hg : fourCodeG 1 1 x x 1 x y y x y = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-16 : ℝ) / 1) + ((29 : ℝ) / 5) * y^1 + ((6 : ℝ) / 1) * x^1 + ((-11 : ℝ) / 5) * x^1 * y^1) * hf + (((8 : ℝ) / 1) + ((-29 : ℝ) / 5) * y^1 + ((-3 : ℝ) / 1) * x^1 + ((11 : ℝ) / 5) * x^1 * y^1) * hg - (((7 : ℝ) / 1) + ((-109 : ℝ) / 5) * y^1 + ((18 : ℝ) / 5) * y^2 + ((2 : ℝ) / 1) * x^1 + ((23 : ℝ) / 5) * x^1 * y^1 + ((-11 : ℝ) / 5) * x^1 * y^2 + ((-3 : ℝ) / 1) * x^2 + ((11 : ℝ) / 5) * x^2 * y^1) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2220 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y 1 = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-1 : ℝ) / 1)) * hg - (((-2 : ℝ) / 1)) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2221 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y x = 0) :
    (((1 : ℝ) / 1)) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-8 : ℝ) / 1) + ((3 : ℝ) / 1) * x^1) * hg - (((-9 : ℝ) / 1) + ((-8 : ℝ) / 1) * x^1 + ((3 : ℝ) / 1) * x^2) * hm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem certificate_001101_2222 (x y : ℝ) (hm : x^2-3*x+1=0)
    (hf : fourCodeF 1 1 x y y y = 0) (hg : fourCodeG 1 1 x x 1 x y y y y = 0) :
    (((-1 : ℝ) / 5) + ((1 : ℝ) / 1) * y^1 + ((-1 : ℝ) / 5) * x^1) = 0 := by
  simp only [fourCodeF,fourCodeG,residual,ipCode] at hf hg
  linear_combination (((-4 : ℝ) / 5) + ((1 : ℝ) / 5) * x^1) * hg - (((-3 : ℝ) / 5) + ((-1 : ℝ) / 1) * y^1 + ((1 : ℝ) / 5) * x^1 + ((1 : ℝ) / 5) * x^1 * y^1) * hm

/- Complete code restrictions, obtained by the 81 polynomial certificates. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem code_table_001101 (x y d0 d1 d2 d3 : ℝ)
    (hm : x^2-3*x+1=0) (hx : 2<x) (hy : x<y)
    (h0 : d0=1 ∨ d0=x ∨ d0=y) (h1 : d1=1 ∨ d1=x ∨ d1=y)
    (h2 : d2=1 ∨ d2=x ∨ d2=y) (h3 : d3=1 ∨ d3=x ∨ d3=y)
    (hf : fourCodeF 1 1 x d0 d1 d2=0) (hg : fourCodeG 1 1 x x 1 x d0 d1 d2 d3=0) :
    ((d0=x ∧ d1=x ∧ d2=1 ∧ d3=1) ∨
     (d0=1 ∧ d1=1 ∧ d2=y ∧ d3=y ∧ y^2-(2+x)*y+x=0) ∨
     (d0=x ∧ d1=x ∧ d2=y ∧ d3=y ∧ y=3*x-1) ∨
     (d0=y ∧ d1=y ∧ d2=x ∧ d3=x ∧ y^2-(1+2*x)*y+x=0)) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
    subst d0 <;> subst d1 <;> subst d2 <;> subst d3
  · have h := certificate_001101_0000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0022 x y hm hf hg
    have hval : y^2-(2+x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hval⟩)
  · have h := certificate_001101_0100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  · have h := certificate_001101_1101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1122 x y hm hf hg
    have hp : (y-1)*(y-3*x+1)=0 := by linear_combination h
    have hh := (mul_eq_zero.mp hp).resolve_left (by linarith only [hx,hy])
    have hval : y=3*x-1 := by linarith only [hh]
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hval⟩))
  · have h := certificate_001101_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2002 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2022 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2110 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2111 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2122 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2200 x y hm hf hg
    have hp : (y-x)*(y+x-3)=0 := by linear_combination h - hm
    exfalso
    exact (mul_ne_zero (by linarith only [hy]) (by linarith only [hx,hy])) hp
  · have h := certificate_001101_2201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2202 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2211 x y hm hf hg
    have hval : y^2-(1+2*x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,hval⟩)))
  · have h := certificate_001101_2212 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2220 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2221 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
end

-- GoldenNonfree
section
namespace Erdos132.Seven

/- The three admissible nonfree golden-ratio cases are mutually exclusive.
This reduces the golden-ratio orbit to at most two distinct codes. -/
theorem golden_nonfree_disjoint (x y : ℝ) (hx : 2<x) (hy : x<y)
    (hm : x^2-3*x+1=0) :
    ¬ ((y^2-(2+x)*y+x=0 ∧ y^2-(1+2*x)*y+x=0) ∨
       (y=3*x-1 ∧ y^2-(2+x)*y+x=0) ∨
       (y=3*x-1 ∧ y^2-(1+2*x)*y+x=0)) := by
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩)
  · have h : (x-1)*y=0 := by linear_combination h1-h2
    exact (mul_ne_zero (by linarith only [hx]) (by linarith only [hx,hy])) h
  · subst y
    have h : 8*x-3=0 := by linear_combination h2-6*hm
    linarith only [h,hx]
  · subst y
    have h : 3*x-1=0 := by linear_combination h2-3*hm
    linarith only [h,hx]

end Erdos132.Seven
end

-- IrrationalCodeTables
section
namespace Erdos132.Seven


-- Exhaust all four-letter codes against the individual rational certificates.

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem irrational_adjacent_code_table (x y a b c d : ℝ) (hx : 3 < x) (hy : x < y)
    (hm : x^2-4*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 1 a b c = 0) (hg : fourCodeG 1 1 1 1 x x a b c d = 0) :
    y=2*x ∧
    ((a=x ∧ b=1 ∧ c=x ∧ d=y) ∨
     (a=x ∧ b=x ∧ c=1 ∧ d=y) ∨
     (a=x ∧ b=x ∧ c=y ∧ d=x) ∨
     (a=x ∧ b=y ∧ c=x ∧ d=x)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_000011_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0012 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0021 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0102 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0121 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0201 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_0211 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1012 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inl (⟨rfl,rfl,rfl,rfl⟩)⟩
  · have h := certificate_000011_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1021 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1102 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩))⟩
  · have h := certificate_000011_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1112 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1120 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1121 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_000011_1122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1201 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1211 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_000011_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2000 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2001 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2010 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2011 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2100 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2101 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_000011_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2200 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2211 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_000011_2222 x y hm hf hg
    norm_num at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem irrational_complement_code_table (x y a b c d : ℝ) (hx : 3 < x) (hy : x < y)
    (hm : x^2-4*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 x a b c = 0) (hg : fourCodeG 1 1 x x x x a b c d = 0) :
    y=2*x ∧
    ((a=1 ∧ b=1 ∧ c=x ∧ d=y) ∨
     (a=1 ∧ b=x ∧ c=1 ∧ d=y) ∨
     (a=x ∧ b=1 ∧ c=y ∧ d=x) ∨
     (a=x ∧ b=y ∧ c=1 ∧ d=x)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_001111_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0012 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inl (⟨rfl,rfl,rfl,rfl⟩)⟩
  · have h := certificate_001111_0020 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0021 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0102 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩))⟩
  · have h := certificate_001111_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0112 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0201 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0211 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1012 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1021 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_001111_1022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1100 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1102 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1112 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_1120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1121 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1200 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1201 x y hm hf hg
    have hy2 : y=2*x := by linarith only [h]
    exact ⟨hy2, Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl⟩)))⟩
  · have h := certificate_001111_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1211 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2000 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2010 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2011 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001111_2101 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2200 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2211 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_001111_2222 x y hm hf hg
    norm_num at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem irrational_golden_code_table (x y a b c d : ℝ) (hx : 2 < x) (hy : x < y)
    (hm : x^2-3*x+1=0)
    (ha : a=1 ∨ a=x ∨ a=y) (hb : b=1 ∨ b=x ∨ b=y)
    (hc : c=1 ∨ c=x ∨ c=y) (hd : d=1 ∨ d=x ∨ d=y)
    (hf : fourCodeF 1 1 x a b c = 0) (hg : fourCodeG 1 1 x x 1 x a b c d = 0) :
    (a=x ∧ b=x ∧ c=1 ∧ d=1) ∨
     (a=1 ∧ b=1 ∧ c=y ∧ d=y ∧ y^2-(2+x)*y+x=0) ∨
     (a=x ∧ b=x ∧ c=y ∧ d=y ∧ y=3*x-1) ∨
     (a=y ∧ b=y ∧ c=x ∧ d=x ∧ y^2-(1+2*x)*y+x=0) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d
  · have h := certificate_001101_0000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0001 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0012 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0022 x y hm hf hg
    have hp : y^2-(2+x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,hp⟩))
  · have h := certificate_001101_0100 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0102 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0120 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0121 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0122 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0200 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0210 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_0211 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_0222 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1001 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1012 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1022 x y hm hf hg
    norm_num at h
  · exact Or.inl (⟨rfl,rfl,rfl,rfl⟩)
  · have h := certificate_001101_1101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1102 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1120 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1121 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1122 x y hm hf hg
    have hp : (y-1)*(y-(3*x-1))=0 := by linear_combination h
    have hy2 : y=3*x-1 := by
      have hh := (mul_eq_zero.mp hp).resolve_left (by linarith only [hx,hy])
      linarith only [hh]
    exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,rfl,rfl,hy2⟩)))
  · have h := certificate_001101_1200 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_1201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1210 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1211 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_1222 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2000 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2001 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2002 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2010 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2011 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2012 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2020 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2021 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2022 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2100 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]
  · have h := certificate_001101_2101 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2102 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2110 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2111 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2112 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2120 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2121 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2122 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2200 x y hm hf hg
    have hp : (y-x)*(y+x-3)=0 := by linear_combination h-hm
    rcases mul_eq_zero.mp hp with hp | hp <;> linarith only [hp,hx,hy]
  · have h := certificate_001101_2201 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2202 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2210 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2211 x y hm hf hg
    have hp : y^2-(1+2*x)*y+x=0 := by linear_combination h
    exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,rfl,hp⟩)))
  · have h := certificate_001101_2212 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2220 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2221 x y hm hf hg
    norm_num at h
  · have h := certificate_001101_2222 x y hm hf hg
    exfalso
    linarith only [h,hx,hy]

end Erdos132.Seven
end

-- IrrationalChartTriples
section
namespace Erdos132.Seven

@[local simp] private theorem RangeIrrationalChartTriples_label_0_ne_1 : (0 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_0_ne_2 : (0 : Fin 4) ≠ 2 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_0_ne_3 : (0 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_1_ne_0 : (1 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_1_ne_2 : (1 : Fin 4) ≠ 2 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_1_ne_3 : (1 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_2_ne_0 : (2 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_2_ne_1 : (2 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_2_ne_3 : (2 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_3_ne_0 : (3 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_3_ne_1 : (3 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeIrrationalChartTriples_label_3_ne_2 : (3 : Fin 4) ≠ 2 := by decide


-- A chart records the two anchor distance differences; the fourth code
-- has already served to restrict these four possible chart sites.

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def sqrt3_adjacent_P (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then -1 + (1)*x else if i=1 then 0 else if i=2 then 0 else (-1)*x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def sqrt3_adjacent_Q (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 0 else if i=1 then -1 + (1)*x else if i=2 then (-1)*x else 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_adjacent_chart_forbidden (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j : Fin 4) (hb : sqrt3_adjacent_forbidden i j) (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x j) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x j) l=0) : False := by
  unfold sqrt3_adjacent_forbidden at hb
  rcases hb with hb | hb | hb | hb | hb | hb
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_03 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_03 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_12 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_12 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_23 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_23 x l hx hm hl
    simp [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_adjacent_code_chart (x a b c d : ℝ)
    (h : (a=x ∧ b=1 ∧ c=x ∧ d=2*x) ∨
      (a=x ∧ b=x ∧ c=1 ∧ d=2*x) ∨
      (a=x ∧ b=x ∧ c=2*x ∧ d=x) ∨
      (a=x ∧ b=2*x ∧ c=x ∧ d=x)) :
    ∃ i : Fin 4, a-b=sqrt3_adjacent_P x i ∧ a-c=sqrt3_adjacent_Q x i := by
  rcases h with h | h | h | h
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨0, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨1, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨2, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨3, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_adjacent_Q] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_adjacent_no_three_charts (x l₁ l₂ l₃ : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : l₁=1 ∨ l₁=x ∨ l₁=2*x) (h₂ : l₂=1 ∨ l₂=x ∨ l₂=2*x)
    (h₃ : l₃=1 ∨ l₃=x ∨ l₃=2*x)
    (p₁ : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x j) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x j) l₁=0)
    (p₂ : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x k) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x k) l₂=0)
    (p₃ : residual 1 1 1 (sqrt3_adjacent_P x j-sqrt3_adjacent_P x k) (sqrt3_adjacent_Q x j-sqrt3_adjacent_Q x k) l₃=0) : False := by
  rcases sqrt3_adjacent_triple_forbidden i j k hij hik hjk with h | h | h
  · exact sqrt3_adjacent_chart_forbidden x l₁ hx hm i j h h₁ p₁
  · exact sqrt3_adjacent_chart_forbidden x l₂ hx hm i k h h₂ p₂
  · exact sqrt3_adjacent_chart_forbidden x l₃ hx hm j k h h₃ p₃

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def sqrt3_complement_P (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 0 else if i=1 then 1 + (-1)*x else if i=2 then -1 + (1)*x else (-1)*x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def sqrt3_complement_Q (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 1 + (-1)*x else if i=1 then 0 else if i=2 then (-1)*x else -1 + (1)*x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_complement_chart_forbidden (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j : Fin 4) (hb : sqrt3_complement_forbidden i j) (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x j) (sqrt3_complement_Q x i-sqrt3_complement_Q x j) l=0) : False := by
  unfold sqrt3_complement_forbidden at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_01 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_01 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_03 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_03 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_12 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_12 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_23 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_23 x l hx hm hl
    simp [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_complement_code_chart (x a b c d : ℝ)
    (h : (a=1 ∧ b=1 ∧ c=x ∧ d=2*x) ∨
      (a=1 ∧ b=x ∧ c=1 ∧ d=2*x) ∨
      (a=x ∧ b=1 ∧ c=2*x ∧ d=x) ∨
      (a=x ∧ b=2*x ∧ c=1 ∧ d=x)) :
    ∃ i : Fin 4, a-b=sqrt3_complement_P x i ∧ a-c=sqrt3_complement_Q x i := by
  rcases h with h | h | h | h
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨0, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨1, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨2, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨3, ?_, ?_⟩
    · rw [ha,hb]
      simp [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp [sqrt3_complement_Q] <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_complement_no_three_charts (x l₁ l₂ l₃ : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : l₁=1 ∨ l₁=x ∨ l₁=2*x) (h₂ : l₂=1 ∨ l₂=x ∨ l₂=2*x)
    (h₃ : l₃=1 ∨ l₃=x ∨ l₃=2*x)
    (p₁ : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x j) (sqrt3_complement_Q x i-sqrt3_complement_Q x j) l₁=0)
    (p₂ : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x k) (sqrt3_complement_Q x i-sqrt3_complement_Q x k) l₂=0)
    (p₃ : residual 1 1 x (sqrt3_complement_P x j-sqrt3_complement_P x k) (sqrt3_complement_Q x j-sqrt3_complement_Q x k) l₃=0) : False := by
  rcases sqrt3_complement_triple_forbidden i j k hij hik hjk with h | h | h
  · exact sqrt3_complement_chart_forbidden x l₁ hx hm i j h h₁ p₁
  · exact sqrt3_complement_chart_forbidden x l₂ hx hm i k h h₂ p₂
  · exact sqrt3_complement_chart_forbidden x l₃ hx hm j k h h₃ p₃

end Erdos132.Seven
end

-- CenteredMoments
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

/- For an equilateral triangle on the unit circle about o, the sum and
centered second moment of a site's three squared distances depend only
on its squared radius. The vertices may have any position and orientation. -/
theorem centered_triangle_moments (o u v w z : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (how : sqDist o w = 1)
    (huv : sqDist u v = 3) (huw : sqDist u w = 3) (hvw : sqDist v w = 3) :
    let t := sqDist o z
    let d₁ := sqDist u z
    let d₂ := sqDist v z
    let d₃ := sqDist w z
    d₁+d₂+d₃ = 3*(t+1) ∧
      (d₁-t-1)^2 + (d₂-t-1)^2 + (d₃-t-1)^2 = 6*t := by
  dsimp only
  have hn := extension_residual o u v z
  have hw := pair_residual o u v z w
  have hzw : sqDist z w = sqDist w z := by simp only [sqDist,dist_comm z w]
  rw [hou,hov,huv] at hn
  rw [hou,hov,huv,how,huw,hvw,hzw] at hw
  simp only [residual,ipCode] at hn hw
  have third : sqDist w z = 3*(sqDist o z+1) - sqDist u z - sqDist v z := by
    linarith only [hn,hw]
  rw [third]
  constructor
  · ring
  · linarith only [hn]

end Erdos132.Seven
end

-- ScaledMoments
section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/- Isotropic rescaling by the inverse square root of a squared radius. -/
noncomputable def normalizePlane (a : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 (fun i => p i / Real.sqrt a)

theorem sqDist_normalize (a : ℝ) (ha : 0 ≤ a) (p q : Plane) :
    sqDist (normalizePlane a p) (normalizePlane a q) = sqDist p q / a := by
  rw [sqDist_coords,sqDist_coords]
  change (p 0 / Real.sqrt a - q 0 / Real.sqrt a)^2 +
    (p 1 / Real.sqrt a - q 1 / Real.sqrt a)^2 = _
  rw [← sub_div, ← sub_div, div_pow, div_pow, Real.sq_sqrt ha, add_div]

/- Moments for any centered equilateral triangle of positive squared
radius a. The normalized output uses the original, unscaled points. -/
theorem scaled_centered_triangle_moments (o u v w z : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (how : sqDist o w = a)
    (huv : sqDist u v = 3*a) (huw : sqDist u w = 3*a) (hvw : sqDist v w = 3*a) :
    let t := sqDist o z/a
    let d₁ := sqDist u z/a
    let d₂ := sqDist v z/a
    let d₃ := sqDist w z/a
    d₁+d₂+d₃ = 3*(t+1) ∧
      (d₁-t-1)^2 + (d₂-t-1)^2 + (d₃-t-1)^2 = 6*t := by
  have unit {p q : Plane} (h : sqDist p q = a) :
      sqDist (normalizePlane a p) (normalizePlane a q) = 1 := by
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  have triple {p q : Plane} (h : sqDist p q = 3*a) :
      sqDist (normalizePlane a p) (normalizePlane a q) = 3 := by
    rw [sqDist_normalize a ha.le,h,mul_div_cancel_right₀ _ ha.ne']
  have moments := centered_triangle_moments _ _ _ _ (normalizePlane a z)
    (unit hou) (unit hov) (unit how) (triple huv) (triple huw) (triple hvw)
  simpa only [sqDist_normalize a ha.le] using moments

end Erdos132.Seven
end

-- IrrationalGeometry
section
namespace Erdos132.Seven
open Erdos132.PlanarGram


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_root_gt_three (x : ℝ) (hx : 1 < x) (hm : x^2-4*x+1=0) : 3<x := by
  by_contra! h
  have hp : 0 ≤ x*(3-x) := mul_nonneg (by linarith) (sub_nonneg.mpr h)
  nlinarith only [hp,hm,hx]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem golden_root_gt_two (x : ℝ) (hx : 1 < x) (hm : x^2-3*x+1=0) : 2<x := by
  by_contra! h
  have hp : 0 ≤ x*(2-x) := mul_nonneg (by linarith) (sub_nonneg.mpr h)
  nlinarith only [hp,hm,hx]

/- Normalize the squared distance to the third anchor before applying the
code-injectivity lemma. Two matching chart coordinates suffice. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem chart_difference_injective (o u v z t : Plane)
    (hdet : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (hp : sqDist o z-sqDist u z=sqDist o t-sqDist u t)
    (hq : sqDist o z-sqDist v z=sqDist o t-sqDist v t) : z=t := by
  have h := pair_residual o u v z t
  have hp' : ipCode (sqDist o u) (sqDist o z) (sqDist u z) -
      ipCode (sqDist o u) (sqDist o t) (sqDist u t) = 0 := by
    unfold ipCode
    linarith only [hp]
  have hq' : ipCode (sqDist o v) (sqDist o z) (sqDist v z) -
      ipCode (sqDist o v) (sqDist o t) (sqDist v t) = 0 := by
    unfold ipCode
    linarith only [hq]
  rw [hp',hq'] at h
  have h0 : (4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2) *
      sqDist z t = 0 := by
    unfold residual at h
    linear_combination -h
  have hz := (mul_eq_zero.mp h0).resolve_left hdet
  have hd : dist z t ^ 2 = 0 := by simpa only [sqDist] using hz
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)


/- The adjacent irrational mask cannot accommodate three distinct extensions. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_adjacent_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-4*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=1)
    (how : sqDist o w=1) (huw : sqDist u w=x) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=y) : False := by
  have hx3 := sqrt3_root_gt_three x hx hm
  have codes (i : Fin 3) : y=2*x ∧
      ((sqDist o (p i)=x ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=x ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=y ∧ sqDist w (p i)=x) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=y ∧ sqDist v (p i)=x ∧ sqDist w (p i)=x)) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_adjacent_code_table x y _ _ _ _ hx3 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have hy2 := (codes 0).1
  have charts (i : Fin 3) : ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=sqrt3_adjacent_P x j ∧
      sqDist o (p i)-sqDist v (p i)=sqrt3_adjacent_Q x j := by
    have h := (codes i).2
    rw [hy2] at h
    exact sqrt3_adjacent_code_chart x _ _ _ _ h
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    norm_num
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (sqrt3_adjacent_P x) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (sqrt3_adjacent_Q x) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 3) : residual 1 1 1
      (sqrt3_adjacent_P x (idx i)-sqrt3_adjacent_P x (idx j))
      (sqrt3_adjacent_Q x (idx i)-sqrt3_adjacent_Q x (idx j)) (sqDist (p i) (p j))=0 := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode 1 (sqDist o (p i)) (sqDist u (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist u (p j)) =
        sqrt3_adjacent_P x (idx i)-sqrt3_adjacent_P x (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode 1 (sqDist o (p i)) (sqDist v (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist v (p j)) =
        sqrt3_adjacent_Q x (idx i)-sqrt3_adjacent_Q x (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rwa [hp,hq] at h
  have lens (i j : Fin 3) (hne : i≠j) : sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=2*x := by
    simpa only [hy2] using inside i j hne
  exact sqrt3_adjacent_no_three_charts x _ _ _ hx3 hm (idx 0) (idx 1) (idx 2)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (lens 0 1 (by decide)) (lens 0 2 (by decide)) (lens 1 2 (by decide))
    (pair 0 1) (pair 0 2) (pair 1 2)

/- The complement irrational mask cannot accommodate three distinct extensions. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sqrt3_complement_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-4*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=x)
    (how : sqDist o w=x) (huw : sqDist u w=x) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=y) : False := by
  have hx3 := sqrt3_root_gt_three x hx hm
  have codes (i : Fin 3) : y=2*x ∧
      ((sqDist o (p i)=1 ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=x ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=1 ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=y) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=y ∧ sqDist w (p i)=x) ∨
       (sqDist o (p i)=x ∧ sqDist u (p i)=y ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=x)) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_complement_code_table x y _ _ _ _ hx3 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have hy2 := (codes 0).1
  have charts (i : Fin 3) : ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=sqrt3_complement_P x j ∧
      sqDist o (p i)-sqDist v (p i)=sqrt3_complement_Q x j := by
    have h := (codes i).2
    rw [hy2] at h
    exact sqrt3_complement_code_chart x _ _ _ _ h
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    intro he
    nlinarith only [he,hm]
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (sqrt3_complement_P x) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (sqrt3_complement_Q x) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 3) : residual 1 1 x
      (sqrt3_complement_P x (idx i)-sqrt3_complement_P x (idx j))
      (sqrt3_complement_Q x (idx i)-sqrt3_complement_Q x (idx j)) (sqDist (p i) (p j))=0 := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode 1 (sqDist o (p i)) (sqDist u (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist u (p j)) =
        sqrt3_complement_P x (idx i)-sqrt3_complement_P x (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode 1 (sqDist o (p i)) (sqDist v (p i)) -
        ipCode 1 (sqDist o (p j)) (sqDist v (p j)) =
        sqrt3_complement_Q x (idx i)-sqrt3_complement_Q x (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rwa [hp,hq] at h
  have lens (i j : Fin 3) (hne : i≠j) : sqDist (p i) (p j)=1 ∨
      sqDist (p i) (p j)=x ∨ sqDist (p i) (p j)=2*x := by
    simpa only [hy2] using inside i j hne
  exact sqrt3_complement_no_three_charts x _ _ _ hx3 hm (idx 0) (idx 1) (idx 2)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (lens 0 1 (by decide)) (lens 0 2 (by decide)) (lens 1 2 (by decide))
    (pair 0 1) (pair 0 2) (pair 1 2)

/- Three different points cannot have only two possible exact triples of
squared anchor distances when the anchor Gram determinant is nonzero. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem three_sites_two_codes (o u v : Plane) (p : Fin 3 → Plane)
    (hinj : Function.Injective p)
    (det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (a b c d e f : ℝ)
    (codes : ∀ i, (sqDist o (p i)=a ∧ sqDist u (p i)=b ∧ sqDist v (p i)=c) ∨
      (sqDist o (p i)=d ∧ sqDist u (p i)=e ∧ sqDist v (p i)=f)) : False := by
  have same {i j : Fin 3} {A B C : ℝ} (hne : i≠j)
      (hi : sqDist o (p i)=A ∧ sqDist u (p i)=B ∧ sqDist v (p i)=C)
      (hj : sqDist o (p j)=A ∧ sqDist u (p j)=B ∧ sqDist v (p j)=C) : False := by
    exact hinj.ne hne (code_injective_of_det o u v _ _ det
      (hi.1.trans hj.1.symm) (hi.2.1.trans hj.2.1.symm) (hi.2.2.trans hj.2.2.symm))
  rcases codes 0 with h0 | h0 <;> rcases codes 1 with h1 | h1 <;> rcases codes 2 with h2 | h2
  all_goals first
    | exact same (i:=0) (j:=1) (by decide) h0 h1
    | exact same (i:=0) (j:=2) (by decide) h0 h2
    | exact same (i:=1) (j:=2) (by decide) h1 h2

/- The golden-ratio path cannot extend by three different sites. At most
one of the three nonfree code types can coexist with the unique free code. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem golden_seven_impossible (o u v w : Plane) (x y : ℝ)
    (hx : 1 < x) (hy : x < y) (hm : x^2-3*x+1=0)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=x)
    (how : sqDist o w=x) (huw : sqDist u w=1) (hvw : sqDist v w=x)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=x ∨ sqDist q (p i)=y) : False := by
  have hx2 := golden_root_gt_two x hx hm
  have codes (i : Fin 3) :
      (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=1 ∧ sqDist w (p i)=1) ∨
      (sqDist o (p i)=1 ∧ sqDist u (p i)=1 ∧ sqDist v (p i)=y ∧ sqDist w (p i)=y ∧
        y^2-(2+x)*y+x=0) ∨
      (sqDist o (p i)=x ∧ sqDist u (p i)=x ∧ sqDist v (p i)=y ∧ sqDist w (p i)=y ∧
        y=3*x-1) ∨
      (sqDist o (p i)=y ∧ sqDist u (p i)=y ∧ sqDist v (p i)=x ∧ sqDist w (p i)=x ∧
        y^2-(1+2*x)*y+x=0) := by
    obtain ⟨hf,hg⟩ := four_code_vanish o u v w (p i)
    rw [hou,hov,huv] at hf
    rw [hou,hov,huv,how,huw,hvw] at hg
    exact irrational_golden_code_table x y _ _ _ _ hx2 hy hm
      (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
      (cross i w (by simp)) hf hg
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0 := by
    rw [hou,hov,huv]
    intro he
    nlinarith only [he,hm,hx]
  have disjoint := golden_nonfree_disjoint x y hx2 hy hm
  by_cases hA : y^2-(2+x)*y+x=0
  · have hB : y≠3*x-1 := fun h => disjoint (Or.inr (Or.inl ⟨h,hA⟩))
    have hC : y^2-(1+2*x)*y+x≠0 := fun h => disjoint (Or.inl ⟨hA,h⟩)
    apply three_sites_two_codes o u v p hinj det x x 1 1 1 y
    intro i
    rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
    · exact Or.inl ⟨a,b,c⟩
    · exact Or.inr ⟨a,b,c⟩
    · exact (hB h).elim
    · exact (hC h).elim
  · by_cases hB : y=3*x-1
    · have hC : y^2-(1+2*x)*y+x≠0 := fun h => disjoint (Or.inr (Or.inr ⟨hB,h⟩))
      apply three_sites_two_codes o u v p hinj det x x 1 x x y
      intro i
      rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
      · exact Or.inl ⟨a,b,c⟩
      · exact (hA h).elim
      · exact Or.inr ⟨a,b,c⟩
      · exact (hC h).elim
    · apply three_sites_two_codes o u v p hinj det x x 1 y y x
      intro i
      rcases codes i with ⟨a,b,c,d⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩ | ⟨a,b,c,d,h⟩
      · exact Or.inl ⟨a,b,c⟩
      · exact (hA h).elim
      · exact (hB h).elim
      · exact Or.inr ⟨a,b,c⟩

end Erdos132.Seven
end

-- EquilateralMatching
section
namespace Erdos132.Seven

@[local simp] private theorem RangeEquilateralMatching_label_0_ne_1 : (0 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_0_ne_2 : (0 : Fin 4) ≠ 2 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_0_ne_3 : (0 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_1_ne_0 : (1 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_1_ne_2 : (1 : Fin 4) ≠ 2 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_1_ne_3 : (1 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_2_ne_0 : (2 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_2_ne_1 : (2 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_2_ne_3 : (2 : Fin 4) ≠ 3 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_3_ne_0 : (3 : Fin 4) ≠ 0 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_3_ne_1 : (3 : Fin 4) ≠ 1 := by decide
@[local simp] private theorem RangeEquilateralMatching_label_3_ne_2 : (3 : Fin 4) ≠ 2 := by decide
open Erdos132.PlanarGram


/- Difference coordinates of a point on the three axes of an equilateral
triangle, including the circumcenter. The common nonzero signed difference
r is determined by the two frequent squared lengths. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def equiP (r : ℝ) (i : Fin 4) : ℝ :=
  if i=1 then r else if i=2 then -r else 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
def equiQ (r : ℝ) (i : Fin 4) : ℝ :=
  if i=1 then r else if i=3 then -r else 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_chart_classify (r P Q : ℝ)
    (h : (P=0 ∧ Q=0) ∨ (P=r ∧ Q=r) ∨ (P= -r ∧ Q=0) ∨ (P=0 ∧ Q= -r)) :
    ∃ i : Fin 4, P=equiP r i ∧ Q=equiQ r i := by
  rcases h with h | h | h | h
  · exact ⟨0, by simpa [equiP,equiQ] using h⟩
  · exact ⟨1, by simpa [equiP,equiQ] using h⟩
  · exact ⟨2, by simpa [equiP,equiQ] using h⟩
  · exact ⟨3, by simpa [equiP,equiQ] using h⟩

/- A site seeing only A and B from three equilateral anchors is either the
center or has exactly one exceptional entry. The norm equation distinguishes
the two possible exceptional-entry types. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_two_code (o u v z : Plane) (t A B : ℝ) (ht : 0<t)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (h0 : sqDist o z=A ∨ sqDist o z=B)
    (h1 : sqDist u z=A ∨ sqDist u z=B)
    (h2 : sqDist v z=A ∨ sqDist v z=B) :
    let P := sqDist o z-sqDist u z
    let Q := sqDist o z-sqDist v z
    (P=0 ∧ Q=0) ∨
    (t^2+(A-B)^2=t*(2*A+B) ∧
      ((P=B-A ∧ Q=B-A) ∨ (P= -(B-A) ∧ Q=0) ∨ (P=0 ∧ Q= -(B-A)))) ∨
    (t^2+(A-B)^2=t*(A+2*B) ∧
      ((P=A-B ∧ Q=A-B) ∨ (P= -(A-B) ∧ Q=0) ∨ (P=0 ∧ Q= -(A-B)))) := by
  dsimp only
  have h := extension_residual o u v z
  rw [hou,hov,huv] at h
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h0,h1,h2] at h ⊢ <;> simp only [residual,ipCode] at h
  · left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    right; right
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    right; left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(2*A+B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(2*A+B) := by linarith only [hz']
    right; left
    refine ⟨he, ?_⟩
    left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    right; left
    constructor <;> ring
  · have hz : t*(t^2+(A-B)^2-t*(A+2*B))=0 := by
      linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have he : t^2+(A-B)^2=t*(A+2*B) := by linarith only [hz']
    right; right
    refine ⟨he, ?_⟩
    right; right
    constructor <;> ring
  · left
    constructor <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_type_disjoint (t A B : ℝ) (ht : 0<t) (hne : A≠B)
    (h1 : t^2+(A-B)^2=t*(2*A+B))
    (h2 : t^2+(A-B)^2=t*(A+2*B)) : False := by
  have hh : t*(A-B)=0 := by linarith only [h1,h2]
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne'))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_chart_norm (r : ℝ) (i j : Fin 4) (hne : i≠j) :
    let P := equiP r i-equiP r j
    let Q := equiQ r i-equiQ r j
    P^2-P*Q+Q^2 = (if i=0 ∨ j=0 then 1 else 3)*r^2 := by
  fin_cases i <;> fin_cases j <;> simp [equiP,equiQ] at hne ⊢ <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_matching_center :
    ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      ((i=0 ∨ j=0) ∧ ¬(k=0 ∨ l=0)) ∨
      (¬(i=0 ∨ j=0) ∧ (k=0 ∨ l=0)) := by decide

/- Four distinct chart sites consist of one center and three outer sites.
A matching always contains one center spoke and one outer edge, whose
squared lengths differ by the exact factor three. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_no_equal_matching_charts (o u v : Plane) (t r : ℝ) (ht : 0<t)
    (hr : r≠0)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (p : Fin 4 → Plane) (hinj : Function.Injective p)
    (charts : ∀ i, ∃ j : Fin 4,
      sqDist o (p i)-sqDist u (p i)=equiP r j ∧
      sqDist o (p i)-sqDist v (p i)=equiQ r j)
    (matching : sqDist (p 0) (p 1)=sqDist (p 2) (p 3)) : False := by
  choose idx hP hQ using charts
  have det : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2≠0 := by
    rw [hou,hov,huv]
    have he : 4*t*t-(t+t-t)^2=3*t^2 := by ring
    rw [he]
    positivity
  have idxinj : Function.Injective idx := by
    intro i j he
    have hp := (hP i).trans ((congrArg (equiP r) he).trans (hP j).symm)
    have hq := (hQ i).trans ((congrArg (equiQ r) he).trans (hQ j).symm)
    exact hinj (chart_difference_injective o u v _ _ det hp hq)
  have pair (i j : Fin 4) (hne : i≠j) :
      (if idx i=0 ∨ idx j=0 then 1 else 3)*r^2 =
        3*t*sqDist (p i) (p j) := by
    have h := pair_residual o u v (p i) (p j)
    rw [hou,hov,huv] at h
    have hp : ipCode t (sqDist o (p i)) (sqDist u (p i)) -
        ipCode t (sqDist o (p j)) (sqDist u (p j)) =
        equiP r (idx i)-equiP r (idx j) := by
      unfold ipCode
      linarith only [hP i,hP j]
    have hq : ipCode t (sqDist o (p i)) (sqDist v (p i)) -
        ipCode t (sqDist o (p j)) (sqDist v (p j)) =
        equiQ r (idx i)-equiQ r (idx j) := by
      unfold ipCode
      linarith only [hQ i,hQ j]
    rw [hp,hq] at h
    let P := equiP r (idx i)-equiP r (idx j)
    let Q := equiQ r (idx i)-equiQ r (idx j)
    change residual t t t P Q (sqDist (p i) (p j))=0 at h
    have he : t*(P^2-P*Q+Q^2-3*t*sqDist (p i) (p j))=0 := by
      unfold residual at h
      linear_combination h
    have hz := (mul_eq_zero.mp he).resolve_left ht.ne'
    have hn := equi_chart_norm r (idx i) (idx j) (idxinj.ne hne)
    change P^2-P*Q+Q^2=(if idx i=0 ∨ idx j=0 then 1 else 3)*r^2 at hn
    linarith only [hz,hn]
  have h01 := pair 0 1 (by decide)
  have h23 := pair 2 3 (by decide)
  rcases equi_matching_center (idx 0) (idx 1) (idx 2) (idx 3)
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide))
    (idxinj.ne (by decide)) (idxinj.ne (by decide)) (idxinj.ne (by decide)) with
    ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [if_pos h1,if_neg h2] at h01 h23
    have hz : r^2=0 := by rw [matching] at h01; linarith only [h01,h23]
    exact hr ((sq_eq_zero_iff).mp hz)
  · simp only [if_neg h1,if_pos h2] at h01 h23
    have hz : r^2=0 := by rw [matching] at h01; linarith only [h01,h23]
    exact hr ((sq_eq_zero_iff).mp hz)

/- The graph exception in the seven-site four-anchor argument is
geometrically impossible: three equilateral anchors and four other points
seeing two lengths cannot have equal lengths on a perfect matching. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem equi_two_length_no_matching (o u v : Plane) (t A B : ℝ) (ht : 0<t)
    (hne : A≠B)
    (hou : sqDist o u=t) (hov : sqDist o v=t) (huv : sqDist u v=t)
    (p : Fin 4 → Plane) (hinj : Function.Injective p)
    (cross : ∀ i, ∀ q ∈ ([o,u,v] : List Plane),
      sqDist q (p i)=A ∨ sqDist q (p i)=B)
    (matching : sqDist (p 0) (p 1)=sqDist (p 2) (p 3)) : False := by
  have code (i : Fin 4) := equi_two_code o u v (p i) t A B ht hou hov huv
    (cross i o (by simp)) (cross i u (by simp)) (cross i v (by simp))
  by_cases hA : t^2+(A-B)^2=t*(2*A+B)
  · apply equi_no_equal_matching_charts o u v t (B-A) ht (sub_ne_zero.mpr hne.symm)
      hou hov huv p hinj _ matching
    intro i
    apply equi_chart_classify
    rcases code i with h | ⟨_,h⟩ | ⟨hB,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (equi_type_disjoint t A B ht hne hA hB).elim
  · apply equi_no_equal_matching_charts o u v t (A-B) ht (sub_ne_zero.mpr hne)
      hou hov huv p hinj _ matching
    intro i
    apply equi_chart_classify
    rcases code i with h | ⟨hB,_⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact (hA hB).elim
    · exact Or.inr h

end Erdos132.Seven
end

-- SevenEdgeBridge
section
namespace Erdos132.SevenBridge

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Lexicographic enumeration of the twenty-one unordered pairs of labels. -/
def edge : Fin 21 → Fin 7 × Fin 7 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

private def oriented (z : Bool × Fin 21) : Fin 7 × Fin 7 :=
  if z.1 then (edge z.2).swap else edge z.2

private theorem oriented_injective : Function.Injective oriented := by decide
private theorem oriented_distinct : ∀ z, (oriented z).1 ≠ (oriented z).2 := by decide
private theorem oriented_covers : ∀ x y : Fin 7, x ≠ y → ∃ z, oriented z = (x,y) := by decide

/- Ordered-pair multiplicity agrees with the count in the twenty-one undirected slots. -/
theorem pairMultiplicity_eq_edge_count (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i = x) (d : ℝ) :
    pairMultiplicity A d =
      (univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2) = d)).card := by
  classical
  let f : Bool × Fin 21 ↪ Plane × Plane :=
    ⟨fun z => (p (oriented z).1, p (oriented z).2), fun u v huv =>
      oriented_injective (Prod.ext (hp (congrArg Prod.fst huv)) (hp (congrArg Prod.snd huv)))⟩
  have hmap : A.offDiag = univ.map f := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
      obtain ⟨i,rfl⟩ := (hr x).mp hx
      obtain ⟨j,rfl⟩ := (hr y).mp hy
      obtain ⟨z,hz⟩ := oriented_covers i j (fun he => hxy (congrArg p he))
      apply mem_map.mpr
      refine ⟨z,mem_univ _,?_⟩
      change (p (oriented z).1,p (oriented z).2) = (p i,p j)
      rw [hz]
    · intro h
      obtain ⟨z,_,he⟩ := mem_map.mp h
      have hx : p (oriented z).1 = x := congrArg Prod.fst he
      have hy : p (oriented z).2 = y := congrArg Prod.snd he
      exact mem_offDiag.mpr ⟨(hr _).mpr ⟨_,hx⟩, (hr _).mpr ⟨_,hy⟩,
        fun hxy => oriented_distinct z (hp (hx.trans (hxy.trans hy.symm)))⟩
  let G := univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2) = d)
  have he : (univ.filter (fun z : Bool × Fin 21 => dist (f z).1 (f z).2 = d)) =
      (univ : Finset Bool) ×ˢ G := by
    ext ⟨b,k⟩
    simp only [G, mem_filter, mem_product, mem_univ, true_and]
    cases b
    · rfl
    · change dist (p (edge k).2) (p (edge k).1) = d ↔ dist (p (edge k).1) (p (edge k).2) = d
      rw [dist_comm (p (edge k).2) (p (edge k).1)]
  unfold pairMultiplicity
  rw [hmap, filter_map, card_map]
  change (univ.filter (fun z : Bool × Fin 21 => dist (f z).1 (f z).2 = d)).card / 2 = G.card
  rw [he,card_product]
  simp

open Erdos132.Seven

/- Exact correspondence between a list of undirected edges and its adjacency. -/
theorem adj_true_iff (l : List (Fin 7 × Fin 7)) (i j : Fin 7) :
    sevenAdj l i j = true ↔ i ≠ j ∧ ((i,j) ∈ l ∨ (j,i) ∈ l) := by
  induction l with
  | nil => simp [sevenAdj]
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    simp only [sevenAdj, sevenInsert, Bool.or_eq_true, sevenEdge, decide_eq_true_eq,
      ih, List.mem_cons, Prod.mk.injEq]
    tauto

/- No rare-length graph with at most five edges can avoid four independent
sites when every other distance has one of two distinct squared lengths. -/
theorem four_anchors_of_small_rare_graph (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i=x)
    (a b d : ℝ) (hab : a≠b) (hd : 0<d)
    (hm : pairMultiplicity A d ≤ 5)
    (hlen : ∀ i j : Fin 7, i≠j → dist (p i) (p j)≠d →
      Erdos132.PlanarGram.sqDist (p i) (p j)=a ∨ Erdos132.PlanarGram.sqDist (p i) (p j)=b) :
    ∃ q : Fin 4 → Fin 7, Function.Injective q ∧
      ∀ i j : Fin 4, i≠j → Erdos132.PlanarGram.sqDist (p (q i)) (p (q j))=a ∨
        Erdos132.PlanarGram.sqDist (p (q i)) (p (q j))=b := by
  classical
  let G := univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2)=d)
  let l := G.toList.map edge
  have hcard : l.length ≤ 5 := by
    have he := pairMultiplicity_eq_edge_count A p hp hr d
    change pairMultiplicity A d = G.card at he
    simpa [l,← he] using hm
  have hgraph (i j : Fin 7) (hne : i≠j) :
      sevenAdj l i j=true ↔ dist (p i) (p j)=d := by
    rw [adj_true_iff]
    constructor
    · rintro ⟨_,h|h⟩ <;>
        obtain ⟨k,hk,he⟩ := List.mem_map.mp h <;>
        have hh := (mem_filter.mp (Finset.mem_toList.mp hk)).2 <;>
        rw [he] at hh
      · exact hh
      · simpa only [dist_comm (p j) (p i)] using hh
    · intro he
      obtain ⟨⟨z,k⟩,hk⟩ := oriented_covers i j hne
      cases z
      · change edge k=(i,j) at hk
        refine ⟨hne,Or.inl (List.mem_map.mpr ⟨k,Finset.mem_toList.mpr ?_,hk⟩)⟩
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [hk] using he⟩
      · have hk' : edge k=(j,i) := by
          have he' := congrArg Prod.swap hk
          simpa [oriented] using he'
        refine ⟨hne,Or.inr (List.mem_map.mpr ⟨k,Finset.mem_toList.mpr ?_,hk'⟩)⟩
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [hk',dist_comm (p j) (p i)] using he⟩
  rcases independent_four_or_exception l hcard with ⟨q,hq⟩ | ⟨q,hq⟩
  · refine ⟨q,hq.1,?_⟩
    intro i j hij
    apply hlen _ _ (fun h => hij (hq.1 _ _ h))
    intro h
    have ht := (hgraph _ _ (fun e => hij (hq.1 _ _ e))).mpr h
    rw [hq.2 i j hij] at ht
    contradiction
  · exfalso
    have qi : Function.Injective q := hq.1
    let P := p ∘ q
    have Pi : Function.Injective P := hp.comp qi
    let E := sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)]
    have H (i j : Fin 7) (hne : i≠j) :
        E i j=true ↔ dist (P i) (P j)=d := by
      change sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)] i j=true ↔ _
      rw [← hq.2.2 i j]
      exact hgraph _ _ (qi.ne hne)
    have hrare (i j : Fin 7) (hne : i≠j) (he : E i j=true) :
        Erdos132.PlanarGram.sqDist (P i) (P j)=d^2 := by
      unfold Erdos132.PlanarGram.sqDist
      rw [(H i j hne).mp he]
    have hcommon (i j : Fin 7) (hne : i≠j) (he : E i j=false) :
        Erdos132.PlanarGram.sqDist (P i) (P j)=a ∨ Erdos132.PlanarGram.sqDist (P i) (P j)=b := by
      apply hlen _ _ (qi.ne hne)
      intro h
      have hh := (H i j hne).mpr h
      rw [he] at hh
      contradiction
    let other : Fin 4 → Fin 7 := ![0,6,1,5]
    have oi : Function.Injective other := by decide
    apply equi_two_length_no_matching (P 2) (P 3) (P 4) (d^2) a b
      (sq_pos_of_pos hd) hab
      (hrare 2 3 (by decide) (by decide))
      (hrare 2 4 (by decide) (by decide))
      (hrare 3 4 (by decide) (by decide))
      (P ∘ other) (Pi.comp oi)
    · intro i z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> fin_cases i <;>
        first | exact hcommon _ _ (by decide) (by decide)
    · exact (hrare 0 6 (by decide) (by decide)).trans
        (hrare 1 5 (by decide) (by decide)).symm

end Erdos132.SevenBridge
end

-- AnchorRatios
section
namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

private theorem ratio_polynomials (s : Shape) (x : ℝ) (hx : 1 < x)
    (hf : factor x s = 0) :
    x = 2 ∨ x = 3 ∨ x^2 - 4*x + 1 = 0 ∨ x^2 - 3*x + 1 = 0 := by
  have hp : 0 < x := by linarith
  have hplus : x + 1 ≠ 0 := by linarith
  cases s <;> simp [factor, mul_eq_zero, hp.ne', hplus] at hf <;> grind

/- The normalized larger squared length of a four-point two-distance set has
one of these four values. The Boolean labels may be in any edge order induced
by the given numbering of the four sites. -/
theorem four_anchor_ratios (p : Fin 4 → Plane) (labels : Fin 4 → Fin 4 → Bool)
    {a x : ℝ} (ha : 0 < a) (hx : 1 < x)
    (lengths : ∀ i j, i ≠ j → sqDist (p i) (p j) = a * weight (labels i j) x) :
    x = 2 ∨ x = 3 ∨ x = 2 + Real.sqrt 3 ∨ x = (3 + Real.sqrt 5)/2 := by
  have hg := gram_at_scale p (fun i j => weight (labels i j) x) ha lengths
    0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [shape_eq] at hg
  rcases ratio_polynomials _ x hx hg with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; left
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
    have hl := Real.sqrt_nonneg (3 : ℝ)
    have hp : 1 < Real.sqrt 3 := by nlinarith
    have prod : (x-2-Real.sqrt 3)*(x-2+Real.sqrt 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with z | z <;> linarith
  · right; right; right
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))
    have hl := Real.sqrt_nonneg (5 : ℝ)
    have hp : 1 < Real.sqrt 5 := by nlinarith
    have prod : (2*x-3-Real.sqrt 5)*(2*x-3+Real.sqrt 5) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with z | z <;> linarith

end Erdos132.Seven
end

-- SquareExtension
section
namespace Erdos132.Seven

/- Exact squared-distance constraints for a fifth site relative to the
four vertices (0,0), (1,0), (0,1), (1,1) of a square. -/
theorem square_code_equations (u v : ℝ) :
    let d := u^2+v^2
    let e := (u-1)^2+v^2
    let f := u^2+(v-1)^2
    let g := (u-1)^2+(v-1)^2
    d+g=e+f ∧ (d+1-e)^2+(d+1-f)^2=4*d := by
  dsimp
  constructor <;> ring

/- If the two frequent squared lengths are 1 and 2, and the third is
the diameter y>2, an extension of a unit square lies on a side bisector.
All 81 ordered four-distance codes are covered. -/
theorem square_code_bisector (y d e f g : ℝ) (hy : 2 < y)
    (hd : d=1 ∨ d=2 ∨ d=y) (he : e=1 ∨ e=2 ∨ e=y)
    (hf : f=1 ∨ f=2 ∨ f=y) (hg : g=1 ∨ g=2 ∨ g=y)
    (par : d+g=e+f) (norm : (d+1-e)^2+(d+1-f)^2=4*d) :
    (d=e ∧ f=g) ∨ (d=f ∧ e=g) := by
  rcases hd with hd | hd | hd <;> rcases he with he | he | he <;>
    rcases hf with hf | hf | hf <;> rcases hg with hg | hg | hg <;>
    subst d <;> subst e <;> subst f <;> subst g <;> first
      | exact Or.inl ⟨rfl,rfl⟩
      | exact Or.inr ⟨rfl,rfl⟩
      | exfalso; linarith only [par,hy]
      | (exfalso
         have h3 : y=3 := by linarith only [par]
         norm_num [h3] at norm)

/- On opposite arms of the square bisectors, both beyond distance one
from the center, the mutual squared distance exceeds the squared distance
from the first site to its farthest square vertex. -/
theorem square_opposite_arms (r s : ℝ) (hr : 1 < r) (hs : 1 < s) :
    r^2+r+1/2 < (r+s)^2 := by
  nlinarith [mul_pos (show 0 < r by linarith) (show 0 < s-1 by linarith),
    mul_pos (show 0 < s-1 by linarith) (show 0 < s+1 by linarith)]

end Erdos132.Seven
end

-- SquareDirections
section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/- Signed horizontal and vertical offsets for the east, north, west and
south side bisectors of a square. -/
noncomputable def squareX (i : Fin 4) (r : ℝ) : ℝ := ![r,0,-r,0] i
noncomputable def squareY (i : Fin 4) (r : ℝ) : ℝ := ![0,r,0,-r] i

/- Among any three distinct arms one pair is opposite. -/
theorem three_arms_opposite : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    i+2 = j ∨ i+2 = k ∨ j+2 = k := by decide

/- Opposite arms have squared separation (r+s)² even when the two radii
are different. Translating the square center leaves the formula unchanged. -/
theorem opposite_arm_distance (i j : Fin 4) (g : i+2 = j) (r s : ℝ) :
    (squareX i r - squareX j s)^2 + (squareY i r - squareY j s)^2 = (r+s)^2 := by
  subst j
  fin_cases i
  · change (r - -s)^2 + (0-0)^2 = (r+s)^2
    ring
  · change (0-0)^2 + (r - -s)^2 = (r+s)^2
    ring
  · change (-r - s)^2 + (0-0)^2 = (r+s)^2
    ring
  · change (0-0)^2 + (-r - s)^2 = (r+s)^2
    ring

/- In plane coordinates centered at any point, three distinct equally
distant arm sites include two at squared distance four times the radius
squared. The index type of the three sites is independent of Fin 4. -/
theorem three_arms_opposite_sq (p : Fin 3 → Plane) (arm : Fin 3 → Fin 4)
    (hi : Function.Injective arm) (cx cy r : ℝ)
    (hx : ∀ i, p i 0 = cx + squareX (arm i) r)
    (hy : ∀ i, p i 1 = cy + squareY (arm i) r) :
    ∃ i j : Fin 3, i ≠ j ∧ sqDist (p i) (p j) = 4*r^2 := by
  have pair (i j : Fin 3) (hopp : arm i + 2 = arm j) :
      sqDist (p i) (p j) = 4*r^2 := by
    rw [sqDist_coords,hx,hx,hy,hy]
    simp only [add_sub_add_left_eq_sub]
    rw [opposite_arm_distance _ _ hopp]
    ring
  rcases three_arms_opposite (arm 0) (arm 1) (arm 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) with h | h | h
  · exact ⟨0,1,by decide,pair _ _ h⟩
  · exact ⟨0,2,by decide,pair _ _ h⟩
  · exact ⟨1,2,by decide,pair _ _ h⟩

end Erdos132.Seven
end

-- SquareArms
section
namespace Erdos132.Seven

/- Allowed squared distances in a seven-site counterexample with a unit
square as its four frequent-only anchors. -/
abbrev SquareAllowed (y d : ℝ) := d = 1 ∨ d = 2 ∨ d = y

/- The square is centered at zero and has side length one. -/
def squareSees (y u v : ℝ) : Prop :=
  SquareAllowed y ((u+1/2)^2+(v+1/2)^2) ∧
  SquareAllowed y ((u-1/2)^2+(v+1/2)^2) ∧
  SquareAllowed y ((u+1/2)^2+(v-1/2)^2) ∧
  SquareAllowed y ((u-1/2)^2+(v-1/2)^2)

private theorem radius_bounds (y r : ℝ) (hy : 2 < y) (hr : 0 ≤ r)
    (lo : SquareAllowed y (r^2-r+1/2)) (hi : SquareAllowed y (r^2+r+1/2)) :
    1 < r ∧ y = r^2+r+1/2 := by
  have low : 1 ≤ r^2-r+1/2 := by rcases lo with h | h | h <;> linarith
  have big : 1 < r := by
    by_contra! h
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
  refine ⟨big, ?_⟩
  rcases hi with h | h | h
  · nlinarith [sq_nonneg (r-1)]
  · nlinarith [sq_nonneg (r-1)]
  · exact h.symm

private theorem signed_radius (y t : ℝ) (hy : 2 < y)
    (lo : SquareAllowed y (t^2-t+1/2)) (hi : SquareAllowed y (t^2+t+1/2)) :
    1 < |t| ∧ y = |t|^2+|t|+1/2 := by
  rcases le_total 0 t with pos | neg
  · rw [abs_of_nonneg pos]
    exact radius_bounds y t hy pos lo hi
  · rw [abs_of_nonpos neg]
    apply radius_bounds y (-t) hy (by linarith)
    · convert hi using 1; ring
    · convert lo using 1; ring

/- The points lie on the two bisectors and all occupy the same radius,
which the largest squared length y determines. -/
theorem square_bisector_radius (y u v : ℝ) (hy : 2 < y) (h : squareSees y u v) :
    (u=0 ∧ 1 < |v| ∧ y= |v|^2+|v|+1/2) ∨ (v=0 ∧ 1 < |u| ∧ y= |u|^2+|u|+1/2) := by
  obtain ⟨hd,he,hf,hg⟩ := h
  have equations := square_code_equations (u+1/2) (v+1/2)
  dsimp only at equations
  rw [show u+1/2-1 = u-1/2 by ring, show v+1/2-1 = v-1/2 by ring] at equations
  rcases square_code_bisector y _ _ _ _ hy hd he hf hg equations.1 equations.2 with h | h
  · have hu : u=0 := by linarith only [h.1]
    subst u
    left
    refine ⟨rfl,signed_radius y v hy ?_ ?_⟩
    · convert hf using 1; ring
    · convert hd using 1; ring
  · have hv : v=0 := by linarith only [h.1]
    subst v
    right
    refine ⟨rfl,signed_radius y u hy ?_ ?_⟩
    · convert he using 1; ring
    · convert hd using 1; ring

private theorem same_radius {r s : ℝ} (hr : 1<r) (hs : 1<s)
    (h : r^2+r+1/2 = s^2+s+1/2) : r=s := by
  have fact : (r-s)*(r+s+1)=0 := by linarith only [h]
  rcases mul_eq_zero.mp fact with h | h <;> linarith

private theorem square_arm_coordinates (y u v : ℝ) (hy : 2 < y) (h : squareSees y u v) :
    ∃ (r : ℝ) (a : Fin 4), 1 < r ∧ y=r^2+r+1/2 ∧ u=squareX a r ∧ v=squareY a r := by
  rcases square_bisector_radius y u v hy h with ⟨hu,hr,eq⟩ | ⟨hv,hr,eq⟩
  · rcases le_total 0 v with hp | hn
    · refine ⟨|v|,1,hr,eq,hu,?_⟩
      change v = |v|
      rw [abs_of_nonneg hp]
    · refine ⟨|v|,3,hr,eq,hu,?_⟩
      change v = -|v|
      simp [abs_of_nonpos hn]
  · rcases le_total 0 u with hp | hn
    · refine ⟨|u|,0,hr,eq,?_,hv⟩
      change u = |u|
      rw [abs_of_nonneg hp]
    · refine ⟨|u|,2,hr,eq,?_,hv⟩
      change u = -|u|
      simp [abs_of_nonpos hn]

open Erdos132.PlanarGram

/- The four vertices of a centered side-one square cannot be extended by
three distinct planar sites with all squared lengths in {1,2,y} and y>2
the diameter squared. The three mutual distances only need the upper bound. -/
theorem square_seven_impossible (y : ℝ) (hy : 2<y) (p : Fin 3 → Plane)
    (distinct : Function.Injective p)
    (codes : ∀ i, squareSees y (p i 0) (p i 1))
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ y) : False := by
  choose r a hr he hx hv using fun i => square_arm_coordinates y (p i 0) (p i 1) hy (codes i)
  have same (i : Fin 3) : r i = r 0 := same_radius (hr i) (hr 0) ((he i).symm.trans (he 0))
  have fx (i) : p i 0 = squareX (a i) (r 0) := (hx i).trans (congrArg _ (same i))
  have fy (i) : p i 1 = squareY (a i) (r 0) := (hv i).trans (congrArg _ (same i))
  have injective : Function.Injective a := by
    intro i j h
    apply distinct
    ext k
    fin_cases k
    · exact (fx i).trans ((congrArg (fun k => squareX k (r 0)) h).trans (fx j).symm)
    · exact (fy i).trans ((congrArg (fun k => squareY k (r 0)) h).trans (fy j).symm)
  obtain ⟨i,j,ne,far⟩ := three_arms_opposite_sq p a injective 0 0 (r 0)
    (fun i => by simpa using fx i) (fun i => by simpa using fy i)
  have bound := diam i j ne
  have tooFar := square_opposite_arms (r 0) (r 0) (hr 0) (hr 0)
  rw [far,he 0] at bound
  linarith only [bound,tooFar]

end Erdos132.Seven
end

-- SquareChart
section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/- Centered normalized coordinate along an edge of squared length a. -/
noncomputable def squareChart (o u : Plane) (a : ℝ) (z : Plane) : ℝ :=
  (sqDist o z - sqDist u z)/(2*a)

/- Three square anchors determine coordinates on the entire plane.
The scale factor relating normalized squared separations to physical
squared distances is the squared side length. -/
theorem square_chart_distance (o u v : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (z w : Plane) :
    a * ((squareChart o u a z - squareChart o u a w)^2 +
        (squareChart o v a z - squareChart o v a w)^2) = sqDist z w := by
  have h := pair_residual o u v z w
  rw [hou,hov,huv] at h
  simp only [residual,ipCode] at h
  unfold squareChart
  rw [← sub_div, ← sub_div]
  field_simp
  apply mul_left_cancel₀ (a := a) ha.ne'
  linarith only [h]

/- The full squared-distance pattern fixes all eight coordinates of
the four corners in the centered normalized chart. -/
theorem square_chart_corners (o u v w : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (how : sqDist o w = 2*a) (huw : sqDist u w = a) (hvw : sqDist v w = a) :
    (squareChart o u a o = -(1/2) ∧ squareChart o v a o = -(1/2)) ∧
    (squareChart o u a u = 1/2 ∧ squareChart o v a u = -(1/2)) ∧
    (squareChart o u a v = -(1/2) ∧ squareChart o v a v = 1/2) ∧
    (squareChart o u a w = 1/2 ∧ squareChart o v a w = 1/2) := by
  have self (p : Plane) : sqDist p p = 0 := by simp [sqDist]
  have comm (p q : Plane) : sqDist p q = sqDist q p := by simp only [sqDist,dist_comm p q]
  have huo := (comm u o).trans hou
  have hvo := (comm v o).trans hov
  have hvu := (comm v u).trans huv
  simp only [squareChart,self,hou,hov,huv,how,huw,hvw,huo,hvo,hvu]
  field_simp
  simp
  ring_nf
  simp

end Erdos132.Seven
end

-- TwoPattern
section
namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/- The long edges constitute one of the three perfect matchings on the
numbered four sites. The six arguments are ordered 01,02,03,12,13,23. -/
def longMatching (a b c d e f : Bool) : Prop :=
  (a = true ∧ f = true ∧ b = false ∧ c = false ∧ d = false ∧ e = false) ∨
  (b = true ∧ e = true ∧ a = false ∧ c = false ∧ d = false ∧ f = false) ∨
  (c = true ∧ d = true ∧ a = false ∧ b = false ∧ e = false ∧ f = false)

/- Among all 64 assignments of squared lengths 1 and 2, exactly three
have zero planar Gram determinant. -/
theorem two_gram_iff_matching (a b c d e f : Bool) :
    gramPolynomial (weight a 2) (weight b 2) (weight c 2)
      (weight d 2) (weight e 2) (weight f 2) = 0 ↔ longMatching a b c d e f := by
  rw [shape_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [shape, factor, longMatching]

/- The two long distances in a four-anchor configuration at ratio 2
are disjoint and cover the four anchors. The common scale may be arbitrary. -/
theorem two_anchor_long_matching (pts : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (pts i) (pts j) = s * weight (lab i j) 2) :
    longMatching (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) := by
  apply (two_gram_iff_matching _ _ _ _ _ _).mp
  exact gram_at_scale pts (fun i j => weight (lab i j) 2) hs labels 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos132.Seven
end

-- ReindexSquare
section
namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/- The four sides have squared length s, and the two diagonals 2s.
Vertices in this predicate are numbered 00,10,01,11. -/
def squareLabels (p : Fin 4 → Plane) (s : ℝ) : Prop :=
  sqDist (p 0) (p 1) = s ∧ sqDist (p 0) (p 2) = s ∧
  sqDist (p 1) (p 3) = s ∧ sqDist (p 2) (p 3) = s ∧
  sqDist (p 0) (p 3) = 2*s ∧ sqDist (p 1) (p 2) = 2*s

/- Given arbitrary labels, identify the long perfect matching and reorder
the points into canonical square order by one of two transpositions or
the identity. Symmetry of the input Boolean labels is unnecessary. -/
theorem reindex_ratio_two (p : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (p i) (p j) = s * weight (lab i j) 2) :
    ∃ σ : Equiv.Perm (Fin 4), squareLabels (p ∘ σ) s := by
  have h := two_anchor_long_matching p lab hs labels
  have ab := labels 0 1 (by decide)
  have ac := labels 0 2 (by decide)
  have ad := labels 0 3 (by decide)
  have bc := labels 1 2 (by decide)
  have bd := labels 1 3 (by decide)
  have cd := labels 2 3 (by decide)
  have sym (i j : Fin 4) : sqDist (p j) (p i) = sqDist (p i) (p j) := by
    simp only [sqDist, dist_comm (p j) (p i)]
  rcases h with ⟨fa,ff,fb,fc,fd,fe⟩ | ⟨fb,fe,fa,fc,fd,ff⟩ | ⟨fc,fd,fa,fb,fe,ff⟩
  · refine ⟨Equiv.swap 1 3, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    change sqDist (p 0) (p 3) = s ∧ sqDist (p 0) (p 2) = s ∧
      sqDist (p 3) (p 1) = s ∧ sqDist (p 2) (p 1) = s ∧
      sqDist (p 0) (p 1) = 2*s ∧ sqDist (p 3) (p 2) = 2*s
    exact ⟨ad, ac, (sym 1 3).trans bd, (sym 1 2).trans bc, ab, (sym 2 3).trans cd⟩
  · refine ⟨Equiv.swap 2 3, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    change sqDist (p 0) (p 1) = s ∧ sqDist (p 0) (p 3) = s ∧
      sqDist (p 1) (p 2) = s ∧ sqDist (p 3) (p 2) = s ∧
      sqDist (p 0) (p 2) = 2*s ∧ sqDist (p 1) (p 3) = 2*s
    exact ⟨ab, ad, bc, (sym 2 3).trans cd, ac, bd⟩
  · refine ⟨Equiv.refl _, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    exact ⟨ab, ac, bd, cd, ad, bc⟩

end Erdos132.Seven
end

-- ScaledSquare
section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/- A square in an arbitrary position, orientation and scale cannot extend
to seven planar sites with two frequent squared lengths a,2a and a single
larger rare squared length a*y. The three other sites need only the
indicated corner lengths and an upper bound on mutual distances. -/
theorem scaled_square_seven_impossible (o u v w : Plane) {a y : ℝ} (ha : 0 < a) (hy : 2 < y)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (how : sqDist o w = 2*a) (huw : sqDist u w = a) (hvw : sqDist v w = a)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (lengths : ∀ i, ∀ z ∈ ([o,u,v,w] : List Plane),
      sqDist (p i) z = a ∨ sqDist (p i) z = 2*a ∨ sqDist (p i) z = a*y)
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ a*y) : False := by
  let chart (z : Plane) : Plane :=
    WithLp.toLp 2 ![squareChart o u a z, squareChart o v a z]
  have metric (z t : Plane) : a * sqDist (chart z) (chart t) = sqDist z t := by
    rw [sqDist_coords]
    exact square_chart_distance o u v ha hou hov huv z t
  have inj : Function.Injective chart := by
    intro z t he
    have hh := metric z t
    rw [he] at hh
    have hzt : dist z t ^ 2 = 0 := by simpa [sqDist] using hh.symm
    exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hzt)
  obtain ⟨⟨xo,yo⟩,⟨xu,yu⟩,⟨xv,yv⟩,⟨xw,yw⟩⟩ :=
    square_chart_corners o u v w ha hou hov huv how huw hvw
  have allowed (i : Fin 3) (z : Plane) (hz : z ∈ ([o,u,v,w] : List Plane)) :
      SquareAllowed y ((squareChart o u a (p i) - squareChart o u a z)^2 +
        (squareChart o v a (p i) - squareChart o v a z)^2) := by
    have met := square_chart_distance o u v ha hou hov huv (p i) z
    rcases lengths i z hz with h | h | h
    · left
      apply mul_left_cancel₀ ha.ne'
      simpa [h] using met
    · right; left
      apply mul_left_cancel₀ ha.ne'
      simpa [h,mul_comm] using met
    · exact Or.inr (Or.inr (mul_left_cancel₀ ha.ne' (met.trans h)))
  apply square_seven_impossible y hy (chart ∘ p) (inj.comp hinj)
  · intro i
    change squareSees y (squareChart o u a (p i)) (squareChart o v a (p i))
    exact ⟨by simpa only [xo,yo,sub_neg_eq_add] using allowed i o (by simp),
      by simpa only [xu,yu,sub_neg_eq_add] using allowed i u (by simp),
      by simpa only [xv,yv,sub_neg_eq_add] using allowed i v (by simp),
      by simpa only [xw,yw,sub_neg_eq_add] using allowed i w (by simp)⟩
  · intro i j hij
    apply (mul_le_mul_iff_right₀ ha).mp
    exact (metric (p i) (p j)).le.trans (diam i j hij)

open Erdos132.FiveColors

/- Exclusion of the whole ratio-two branch with any ordering of the four
anchors, any positive common scale, and the diameter as third length. -/
theorem ratio_two_seven_impossible (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    {a y : ℝ} (ha : 0 < a) (hy : 2 < y) (hinj : Function.Injective p)
    (anchor : ∀ i j, i ≠ j → sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = 2*a)
    (crossing : ∀ i j, sqDist (p i) (q j) = a ∨ sqDist (p i) (q j) = 2*a ∨
                        sqDist (p i) (q j) = a*y)
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ a*y) : False := by
  classical
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j) ≠ a)
  have labels (i j) (hij : i ≠ j) : sqDist (q i) (q j) = a * weight (lab i j) 2 := by
    rcases anchor i j hij with h | h
    · simp [lab,h,weight]
    · have ne : sqDist (q i) (q j) ≠ a := by linarith
      simpa [lab,ne,weight,mul_comm] using h
  obtain ⟨σ,h⟩ := reindex_ratio_two q lab ha labels
  obtain ⟨ou,ov,uw,vw,ow,uv⟩ := h
  apply scaled_square_seven_impossible _ _ _ _ ha hy ou ov uv ow uw vw p hinj _ diam
  intro i z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h | h | h | h <;> subst z <;> exact crossing _ _

end Erdos132.Seven
end

-- ThreePattern
section
namespace Erdos132.Seven

open Erdos132.PlanarGram Erdos132.FiveColors

/- Long-edge bit vectors in order 01,02,03,12,13,23. The first six
possibilities are single edges and the last four are triangle edge sets. -/
def threePatterns (a b c d e f : Bool) : Prop :=
  let mask : Fin 6 → Bool := ![a,b,c,d,e,f]
  mask = ![true,false,false,false,false,false] ∨
  mask = ![false,true,false,false,false,false] ∨
  mask = ![false,false,true,false,false,false] ∨
  mask = ![false,false,false,true,false,false] ∨
  mask = ![false,false,false,false,true,false] ∨
  mask = ![false,false,false,false,false,true] ∨
  mask = ![true,true,false,true,false,false] ∨
  mask = ![true,false,true,false,true,false] ∨
  mask = ![false,true,true,false,false,true] ∨
  mask = ![false,false,false,true,true,true]

theorem three_gram_iff (a b c d e f : Bool) :
    gramPolynomial (weight a 3) (weight b 3) (weight c 3)
      (weight d 3) (weight e 3) (weight f 3) = 0 ↔ threePatterns a b c d e f := by
  rw [shape_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [shape,factor] <;> unfold threePatterns <;> decide

theorem three_anchor_patterns (p : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (p i) (p j) = s * weight (lab i j) 3) :
    threePatterns (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) := by
  apply (three_gram_iff _ _ _ _ _ _).mp
  exact gram_at_scale p (fun i j => weight (lab i j) 3) hs labels 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos132.Seven
end

-- QuadraticMasks
section
namespace Erdos132.Seven
open Erdos132.FiveColors

/- Symmetric Boolean adjacency matrix, with edge bits 01,02,03,12,13,23. -/
def fourAdj (a b c d e f : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false,a,b,c], ![a,false,d,e], ![b,d,false,f], ![c,e,f,false]]

/- An explicit vertex renumbering for each irrational-ratio mask. -/
def quadraticRenumber : Bool → Bool → Bool → Bool → Bool → Bool → (Fin 4 → Fin 4)
  | false, false, false, false, true, true => ![0,1,2,3]
  | false, false, false, true, false, true => ![0,1,3,2]
  | false, false, false, true, true, false => ![0,2,3,1]
  | false, false, true, false, false, true => ![1,0,2,3]
  | false, false, true, false, true, false => ![2,0,1,3]
  | false, false, true, true, false, true => ![0,1,2,3]
  | false, false, true, true, true, false => ![0,2,1,3]
  | false, false, true, true, true, true => ![0,1,2,3]
  | false, true, false, false, false, true => ![1,0,3,2]
  | false, true, false, false, true, true => ![0,1,3,2]
  | false, true, false, true, false, false => ![3,0,1,2]
  | false, true, false, true, true, false => ![0,3,1,2]
  | false, true, false, true, true, true => ![0,1,3,2]
  | false, true, true, false, false, false => ![1,2,3,0]
  | false, true, true, false, true, false => ![1,2,0,3]
  | false, true, true, false, true, true => ![1,0,2,3]
  | false, true, true, true, false, false => ![1,3,0,2]
  | false, true, true, true, false, true => ![1,0,3,2]
  | true, false, false, false, true, false => ![2,0,3,1]
  | true, false, false, false, true, true => ![0,2,3,1]
  | true, false, false, true, false, false => ![3,0,2,1]
  | true, false, false, true, false, true => ![0,3,2,1]
  | true, false, false, true, true, true => ![0,2,3,1]
  | true, false, true, false, false, false => ![2,1,3,0]
  | true, false, true, false, false, true => ![1,2,3,0]
  | true, false, true, false, true, true => ![2,0,1,3]
  | true, false, true, true, false, false => ![2,3,0,1]
  | true, false, true, true, true, false => ![2,0,3,1]
  | true, true, false, false, false, false => ![3,1,2,0]
  | true, true, false, false, false, true => ![1,3,2,0]
  | true, true, false, false, true, false => ![2,3,1,0]
  | true, true, false, true, false, true => ![3,0,1,2]
  | true, true, false, true, true, false => ![3,0,2,1]
  | true, true, true, false, false, true => ![1,2,3,0]
  | true, true, true, false, true, false => ![2,1,3,0]
  | true, true, true, true, false, false => ![3,1,2,0]
  | _, _, _, _, _, _ => ![0,1,2,3]

/- The relabeling sends *every* entry of the full adjacency matrix to
the claimed representative and is a permutation of the four vertices. -/
def Renumbers (p : Fin 4 → Fin 4) (raw standard : Fin 4 → Fin 4 → Bool) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ ∀ i j, raw (p i) (p j) = standard i j

instance (p : Fin 4 → Fin 4) (raw standard : Fin 4 → Fin 4 → Bool) :
    Decidable (Renumbers p raw standard) := inferInstanceAs (Decidable
      ((∀ i j, p i = p j → i = j) ∧ ∀ i j, raw (p i) (p j) = standard i j))


/- The two larger edges are 13 and 23, sharing vertex 3. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem adjacent_pair_mask : ∀ a b c d e f : Bool, shape a b c d e f = .quadratic →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false false true true) := by decide

/- Here the absent edges 01 and 02 share vertex 0. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem complement_adjacent_pair_mask : ∀ a b c d e f : Bool, shape a b c d e f = .quadraticB →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true true true) := by decide

/- The larger edges 03,12,23 form the path 0–3–2–1. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem four_vertex_path_mask : ∀ a b c d e f : Bool, shape a b c d e f = .other →
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true false true) := by decide

end Erdos132.Seven
end

-- QuadraticShapes
section
namespace Erdos132.Seven

open Erdos132.FiveColors

private theorem quadratic_shape_table (s : Shape) (x : ℝ) (hx : 1 < x)
    (h2 : x ≠ 2) (h3 : x ≠ 3) :
    factor x s = 0 ↔
      ((s = .quadratic ∨ s = .quadraticB) ∧ x^2-4*x+1 = 0) ∨
      (s = .other ∧ x^2-3*x+1 = 0) := by
  have h0 : x ≠ 0 := by linarith
  have hp : x + 1 ≠ 0 := by linarith
  have ha : 3*x - 1 ≠ 0 := by linarith
  have hb : 2*x - 1 ≠ 0 := by linarith
  have h2s : x-2 ≠ 0 := sub_ne_zero.mpr h2
  have h3s : x-3 ≠ 0 := sub_ne_zero.mpr h3
  cases s <;> simp [factor,mul_eq_zero,h0,h2s,h3s,hp,ha,hb]

/- At the four-anchor ratio 2+√3 the only zero shapes are the two
whose determinants contain x²−4x+1. -/
theorem square_root_three_shapes (s : Shape) (x : ℝ) (hx : 1 < x)
    (h : x^2-4*x+1 = 0) :
    factor x s = 0 ↔ s = .quadratic ∨ s = .quadraticB := by
  have h2 : x ≠ 2 := by rintro rfl; norm_num at h
  have h3 : x ≠ 3 := by rintro rfl; norm_num at h
  have hg : x^2-3*x+1 ≠ 0 := by linarith
  simp [quadratic_shape_table s x hx h2 h3,h,hg]

/- At the four-anchor ratio (3+√5)/2 a determinant vanishes exactly
for a shape whose factor contains x²−3x+1. -/
theorem golden_ratio_shapes (s : Shape) (x : ℝ) (hx : 1 < x)
    (h : x^2-3*x+1 = 0) :
    factor x s = 0 ↔ s = .other := by
  have h2 : x ≠ 2 := by rintro rfl; norm_num at h
  have h3 : x ≠ 3 := by rintro rfl; norm_num at h
  have hg : x^2-4*x+1 ≠ 0 := by linarith
  simp [quadratic_shape_table s x hx h2 h3,h,hg]

end Erdos132.Seven
end

-- RemainingAnchors
section
namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/- At x=2+√3 a vanishing four-anchor determinant forces either two
incident long edges or the complement of two incident long edges. -/
theorem root_three_anchor_graph (a b c d e f : Bool) (x : ℝ) (hx : 1 < x)
    (root : x^2-4*x+1 = 0)
    (zero : gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = 0) :
    let p := quadraticRenumber a b c d e f
    let g := fourAdj a b c d e f
    Renumbers p g (fourAdj false false false false true true) ∨
      Renumbers p g (fourAdj false false true true true true) := by
  rw [shape_eq] at zero
  rcases (square_root_three_shapes _ x hx root).mp zero with h | h
  · exact Or.inl (adjacent_pair_mask _ _ _ _ _ _ h)
  · exact Or.inr (complement_adjacent_pair_mask _ _ _ _ _ _ h)

/- At x=(3+√5)/2 the long edges form a path on all four vertices. -/
theorem golden_anchor_graph (a b c d e f : Bool) (x : ℝ) (hx : 1 < x)
    (root : x^2-3*x+1 = 0)
    (zero : gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = 0) :
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true false true) := by
  rw [shape_eq] at zero
  exact four_vertex_path_mask _ _ _ _ _ _ ((golden_ratio_shapes _ x hx root).mp zero)

end Erdos132.Seven
end

-- ScaledIrrational
section
namespace Erdos132.Seven
open Erdos132.PlanarGram Erdos132.FiveColors

/- Normalization preserves distinct sites at every positive scale. -/
set_option maxHeartbeats 4000000 in
theorem normalizePlane_injective {a : ℝ} (ha : 0<a) :
    Function.Injective (normalizePlane a) := by
  intro p q h
  have hs := sqDist_normalize a ha.le p q
  rw [h] at hs
  have hz : sqDist p q / a = 0 := by simpa [sqDist] using hs.symm
  have hd : sqDist p q = 0 := by
    have h0 := (div_eq_iff ha.ne').mp hz
    simpa using h0
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)

/- The symmetric Boolean matrix reconstructed from the six upper-triangle
entries supplies the distance labels in either orientation. -/
set_option maxHeartbeats 4000000 in
theorem fourAdj_distance_labels (q : Fin 4 → Plane) (x : ℝ)
    (lab : Fin 4 → Fin 4 → Bool)
    (h : ∀ i j, i≠j → sqDist (q i) (q j)=weight (lab i j) x) :
    ∀ i j, i≠j → sqDist (q i) (q j)=weight
      (fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) i j) x := by
  intro i j ne
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · change sqDist (q 1) (q 0) = weight (lab 0 1) x
    rw [show sqDist (q 1) (q 0) = sqDist (q 0) (q 1) from by unfold sqDist; rw [dist_comm]]
    exact h 0 1 (by decide)
  · exact h 1 2 (by decide)
  · exact h 1 3 (by decide)
  · change sqDist (q 2) (q 0) = weight (lab 0 2) x
    rw [show sqDist (q 2) (q 0) = sqDist (q 0) (q 2) from by unfold sqDist; rw [dist_comm]]
    exact h 0 2 (by decide)
  · change sqDist (q 2) (q 1) = weight (lab 1 2) x
    rw [show sqDist (q 2) (q 1) = sqDist (q 1) (q 2) from by unfold sqDist; rw [dist_comm]]
    exact h 1 2 (by decide)
  · exact h 2 3 (by decide)
  · change sqDist (q 3) (q 0) = weight (lab 0 3) x
    rw [show sqDist (q 3) (q 0) = sqDist (q 0) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 0 3 (by decide)
  · change sqDist (q 3) (q 1) = weight (lab 1 3) x
    rw [show sqDist (q 3) (q 1) = sqDist (q 1) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 1 3 (by decide)
  · change sqDist (q 3) (q 2) = weight (lab 2 3) x
    rw [show sqDist (q 3) (q 2) = sqDist (q 2) (q 3) from by unfold sqDist; rw [dist_comm]]
    exact h 2 3 (by decide)

/- A canonical mask carries the corresponding six normalized lengths. -/
set_option maxHeartbeats 4000000 in
theorem renumber_distance_labels (q : Fin 4 → Plane) (x : ℝ)
    (raw standard : Fin 4 → Fin 4 → Bool) (σ : Fin 4 → Fin 4)
    (h : ∀ i j, i≠j → sqDist (q i) (q j)=weight (raw i j) x)
    (r : Renumbers σ raw standard) :
    ∀ i j, i≠j → sqDist (q (σ i)) (q (σ j))=weight (standard i j) x := by
  intro i j ne
  rw [h _ _ (fun he => ne (r.1 _ _ he)),r.2]

/- Exclude both irrational anchor orbits, with arbitrary positive scale
and arbitrary numbering of the four anchor sites. -/
set_option maxHeartbeats 4000000 in
theorem irrational_ratio_seven_impossible (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    {a x y : ℝ} (ha : 0<a) (hx : 1<x) (hy : x<y)
    (root : x^2-4*x+1=0 ∨ x^2-3*x+1=0)
    (hinj : Function.Injective p)
    (anchor : ∀ i j, i≠j → sqDist (q i) (q j)=a ∨ sqDist (q i) (q j)=a*x)
    (crossing : ∀ i j, sqDist (q j) (p i)=a ∨ sqDist (q j) (p i)=a*x ∨
      sqDist (q j) (p i)=a*y)
    (inside : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=a*x ∨ sqDist (p i) (p j)=a*y) : False := by
  classical
  let Q := normalizePlane a ∘ q
  let P := normalizePlane a ∘ p
  have Pi : Function.Injective P := (normalizePlane_injective ha).comp hinj
  have norm {u v : Plane} {k : ℝ} (h : sqDist u v=a*k) :
      sqDist (normalizePlane a u) (normalizePlane a v)=k := by
    rw [sqDist_normalize a ha.le,h,mul_comm a k,mul_div_cancel_right₀ _ ha.ne']
  have normal {u v : Plane} (h : sqDist u v=a) :
      sqDist (normalizePlane a u) (normalizePlane a v)=1 := by
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j)≠a)
  have labels (i j : Fin 4) (ne : i≠j) :
      sqDist (Q i) (Q j)=weight (lab i j) x := by
    rcases anchor i j ne with h | h
    · change sqDist (normalizePlane a (q i)) (normalizePlane a (q j)) = _
      simpa [lab,h,weight] using normal h
    · have hn : sqDist (q i) (q j)≠a := by
        rw [h]
        nlinarith
      change sqDist (normalizePlane a (q i)) (normalizePlane a (q j)) = _
      simpa [lab,hn,weight] using norm h
  let raw := fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  let σ := quadraticRenumber (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  have rawlabels : ∀ i j, i≠j → sqDist (Q i) (Q j)=weight (raw i j) x :=
    fourAdj_distance_labels Q x lab labels
  have gram := gram_eq_zero (Q 0) (Q 1) (Q 2) (Q 3)
  rw [labels 0 1 (by decide), labels 0 2 (by decide), labels 0 3 (by decide),
    labels 1 2 (by decide), labels 1 3 (by decide), labels 2 3 (by decide)] at gram
  have cross (i : Fin 3) (z : Plane)
      (hz : z ∈ ([Q (σ 0),Q (σ 1),Q (σ 2),Q (σ 3)] : List Plane)) :
      sqDist z (P i)=1 ∨ sqDist z (P i)=x ∨ sqDist z (P i)=y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have h (j : Fin 4) : sqDist (Q j) (P i)=1 ∨ sqDist (Q j) (P i)=x ∨
        sqDist (Q j) (P i)=y := by
      rcases crossing i j with h | h | h
      · exact Or.inl (normal h)
      · exact Or.inr (Or.inl (norm h))
      · exact Or.inr (Or.inr (norm h))
    rcases hz with rfl|rfl|rfl|rfl <;> exact h _
  have inner (i j : Fin 3) (ne : i≠j) :
      sqDist (P i) (P j)=1 ∨ sqDist (P i) (P j)=x ∨ sqDist (P i) (P j)=y := by
    rcases inside i j ne with h | h | h
    · exact Or.inl (normal h)
    · exact Or.inr (Or.inl (norm h))
    · exact Or.inr (Or.inr (norm h))
  rcases root with hm | hm
  · have r := root_three_anchor_graph _ _ _ _ _ _ x hx hm gram
    change Renumbers σ raw (fourAdj false false false false true true) ∨
      Renumbers σ raw (fourAdj false false true true true true) at r
    rcases r with r|r
    · have h := renumber_distance_labels Q x raw _ σ rawlabels r
      apply sqrt3_adjacent_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
        _ _ _ _ _ _ P Pi cross inner
      all_goals first
        | exact h 0 1 (by decide)
        | exact h 0 2 (by decide)
        | exact h 1 2 (by decide)
        | exact h 0 3 (by decide)
        | exact h 1 3 (by decide)
        | exact h 2 3 (by decide)
    · have h := renumber_distance_labels Q x raw _ σ rawlabels r
      apply sqrt3_complement_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
        _ _ _ _ _ _ P Pi cross inner
      all_goals first
        | exact h 0 1 (by decide)
        | exact h 0 2 (by decide)
        | exact h 1 2 (by decide)
        | exact h 0 3 (by decide)
        | exact h 1 3 (by decide)
        | exact h 2 3 (by decide)
  · have r := golden_anchor_graph _ _ _ _ _ _ x hx hm gram
    change Renumbers σ raw (fourAdj false false true true false true) at r
    have h := renumber_distance_labels Q x raw _ σ rawlabels r
    apply golden_seven_impossible (Q (σ 0)) (Q (σ 1)) (Q (σ 2)) (Q (σ 3)) x y hx hy hm
      _ _ _ _ _ _ P Pi cross
    all_goals first
      | exact h 0 1 (by decide)
      | exact h 0 2 (by decide)
      | exact h 1 2 (by decide)
      | exact h 0 3 (by decide)
      | exact h 1 3 (by decide)
      | exact h 2 3 (by decide)

end Erdos132.Seven
end

-- ThreeReindex
section
namespace Erdos132.Seven
open Erdos132.PlanarGram Erdos132.FiveColors

/- Canonical order for all ten ratio-three masks: the unique long edge
is 23, or the long triangle is 123. -/
def threeRenumber : Bool → Bool → Bool → Bool → Bool → Bool → (Fin 4 → Fin 4)
  | true, false, false, false, false, false => ![2,3,0,1]
  | false, true, false, false, false, false => ![1,3,0,2]
  | false, false, true, false, false, false => ![1,2,0,3]
  | false, false, false, true, false, false => ![0,3,1,2]
  | false, false, false, false, true, false => ![0,2,1,3]
  | false, false, false, false, false, true => ![0,1,2,3]
  | true, true, false, true, false, false => ![3,0,1,2]
  | true, false, true, false, true, false => ![2,0,1,3]
  | false, true, true, false, false, true => ![1,0,2,3]
  | false, false, false, true, true, true => ![0,1,2,3]
  | _, _, _, _, _, _ => ![0,1,2,3]

instance (a b c d e f : Bool) : Decidable (threePatterns a b c d e f) := by
  unfold threePatterns
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem three_renumber_masks : ∀ a b c d e f : Bool,
    threePatterns a b c d e f →
    (Renumbers (threeRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false false false true) ∨
     Renumbers (threeRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false true true true)) := by
  decide

/- Reordering arbitrary scaled anchors gives either a unit rhombus or
a centered equilateral triangle, expressed by their six squared lengths. -/
theorem reindex_ratio_three (q : Fin 4 → Plane) {a : ℝ} (ha : 0<a)
    (anchor : ∀ i j, i≠j → sqDist (q i) (q j)=a ∨ sqDist (q i) (q j)=3*a) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧
      sqDist (q (σ 0)) (q (σ 1))=a ∧
      sqDist (q (σ 0)) (q (σ 2))=a ∧
      sqDist (q (σ 0)) (q (σ 3))=a ∧
      sqDist (q (σ 2)) (q (σ 3))=3*a ∧
      ((sqDist (q (σ 1)) (q (σ 2))=a ∧ sqDist (q (σ 1)) (q (σ 3))=a) ∨
       (sqDist (q (σ 1)) (q (σ 2))=3*a ∧ sqDist (q (σ 1)) (q (σ 3))=3*a)) := by
  classical
  let Q := normalizePlane a ∘ q
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j)≠a)
  have labels (i j : Fin 4) (ne : i≠j) :
      sqDist (q i) (q j)=a*weight (lab i j) 3 := by
    rcases anchor i j ne with h|h
    · simp [lab,h,weight]
    · have hn : sqDist (q i) (q j)≠a := by rw [h]; linarith
      simpa [lab,hn,weight,mul_comm] using h
  have normalized (i j : Fin 4) (ne : i≠j) :
      sqDist (Q i) (Q j)=weight (lab i j) 3 := by
    change sqDist (normalizePlane a (q i)) (normalizePlane a (q j))=_
    rw [sqDist_normalize a ha.le,labels i j ne,mul_comm a _,mul_div_cancel_right₀ _ ha.ne']
  let raw := fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  let σ := threeRenumber (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  have rawlabels : ∀ i j, i≠j → sqDist (Q i) (Q j)=weight (raw i j) 3 :=
    fourAdj_distance_labels Q 3 lab normalized
  have masks := three_renumber_masks _ _ _ _ _ _ (three_anchor_patterns q lab ha labels)
  change Renumbers σ raw (fourAdj false false false false false true) ∨
    Renumbers σ raw (fourAdj false false false true true true) at masks
  have back {i j : Fin 4} {t : ℝ} (h : sqDist (Q i) (Q j)=t) :
      sqDist (q i) (q j)=t*a := by
    change sqDist (normalizePlane a (q i)) (normalizePlane a (q j))=t at h
    rw [sqDist_normalize a ha.le] at h
    exact (div_eq_iff ha.ne').mp h
  rcases masks with m|m
  · have h := renumber_distance_labels Q 3 raw _ σ rawlabels m
    refine ⟨σ,m.1,?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 1))=1 from h 0 1 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 2))=1 from h 0 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 3))=1 from h 0 3 (by decide))
    · exact back (show sqDist (Q (σ 2)) (Q (σ 3))=3 from h 2 3 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 1)) (Q (σ 2))=1 from h 1 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 1)) (Q (σ 3))=1 from h 1 3 (by decide))
  · have h := renumber_distance_labels Q 3 raw _ σ rawlabels m
    refine ⟨σ,m.1,?_,?_,?_,?_,Or.inr ⟨?_,?_⟩⟩
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 1))=1 from h 0 1 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 2))=1 from h 0 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 3))=1 from h 0 3 (by decide))
    · exact back (show sqDist (Q (σ 2)) (Q (σ 3))=3 from h 2 3 (by decide))
    · exact back (show sqDist (Q (σ 1)) (Q (σ 2))=3 from h 1 2 (by decide))
    · exact back (show sqDist (Q (σ 1)) (Q (σ 3))=3 from h 1 3 (by decide))

end Erdos132.Seven
end

-- TwoTripleBudget
section
namespace Erdos132.Seven

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/- If the only possible d-edges lie internally in either of two triples,
the two triples contribute at most six unordered pairs in total. No
disjointness assumption is needed on the triples or their distinguished site. -/
theorem two_triple_budget
    (A T E : Finset (EuclideanSpace ℝ (Fin 2))) (o : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (cover : A = insert o (T ∪ E)) (hT : T.card = 3) (hE : E.card = 3)
    (cross : ∀ x ∈ T, ∀ y ∈ E, x ≠ y → dist x y ≠ d)
    (center : ∀ x ∈ A, x ≠ o → dist o x ≠ d) :
    pairMultiplicity A d ≤ 6 := by
  classical
  have sub : A.offDiag.filter (fun z => dist z.1 z.2 = d) ⊆ T.offDiag ∪ E.offDiag := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hxy,hd⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    have hxo : x ≠ o := by
      rintro rfl
      exact center y hy ne.symm hd
    have hyo : y ≠ o := by
      rintro rfl
      exact center x hx ne ((dist_comm _ _).trans hd)
    rw [cover] at hx hy
    have hx' := mem_union.mp ((mem_insert.mp hx).resolve_left hxo)
    have hy' := mem_union.mp ((mem_insert.mp hy).resolve_left hyo)
    rcases hx' with xt | xe <;> rcases hy' with yt | ye
    · exact mem_union_left _ (mem_offDiag.mpr ⟨xt,yt,ne⟩)
    · exact (cross x xt y ye ne hd).elim
    · exact (cross y yt x xe ne.symm ((dist_comm y x).trans hd)).elim
    · exact mem_union_right _ (mem_offDiag.mpr ⟨xe,ye,ne⟩)
  have total := (card_le_card sub).trans (card_union_le T.offDiag E.offDiag)
  rw [offDiag_card,offDiag_card,hT,hE] at total
  unfold pairMultiplicity
  omega

end Erdos132.Seven
end

-- CenteredTriangleCode
section
namespace Erdos132.Seven

/- At the four anchors formed by an equilateral triangle and its center,
the three vertex codes are 1, 1 and the diameter parameter. The only
compatible squared center distance is 1 and the diameter parameter is 4. -/
theorem centered_triangle_code
    (y t d e f : ℝ) (hy : 3 < y)
    (ht : t = 1 ∨ t = 3 ∨ t = y) (hd : d = 1 ∨ d = 3 ∨ d = y)
    (he : e = 1 ∨ e = 3 ∨ e = y) (hf : f = 1 ∨ f = 3 ∨ f = y)
    (hs : d+e+f = 3*(t+1))
    (hq : (d-t-1)^2+(e-t-1)^2+(f-t-1)^2 = 6*t) :
    t = 1 ∧ y = 4 ∧
      ((d = 1 ∧ e = 1 ∧ f = y) ∨ (d = 1 ∧ e = y ∧ f = 1) ∨
       (d = y ∧ e = 1 ∧ f = 1)) := by
  have hm := congrArg (fun z : ℝ => z*y) hs
  rcases ht with ht | ht | ht <;> rcases hd with hd | hd | hd <;>
    rcases he with he | he | he <;> rcases hf with hf | hf | hf <;>
    subst t <;> subst d <;> subst e <;> subst f <;>
    first
      | (exfalso; linarith only [hs,hy])
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         norm_num at hq ⊢)
      | (exfalso; linarith only [hs,hm,hq,hy])

end Erdos132.Seven
end

-- CenteredTripleBound
section
namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/- If the anchors are an equilateral triangle together with its center,
three additional sites cannot make the triangle side frequent. All distances
are normalized by the single positive squared scale a. -/
theorem centered_triple_bound (A E : Finset Plane) (o u v w : Plane) {a y : ℝ}
    (ha : 0 < a) (hy : 3 < y)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (how : sqDist o w = a)
    (huv : sqDist u v = 3*a) (huw : sqDist u w = 3*a) (hvw : sqDist v w = 3*a)
    (cover : A = insert o ({u,v,w} ∪ E)) (hE : E.card = 3)
    (codes : ∀ z ∈ E, ∀ q ∈ ({o,u,v,w} : Finset Plane),
      sqDist q z/a = 1 ∨ sqDist q z/a = 3 ∨ sqDist q z/a = y) :
    pairMultiplicity A (Real.sqrt (3*a)) ≤ 6 := by
  classical
  have separate {p q : Plane} (h : sqDist p q = 3*a) : p ≠ q := by
    rintro rfl
    simp [sqDist] at h
    linarith
  have hT : ({u,v,w} : Finset Plane).card = 3 := by
    simp [separate huv,separate huw,separate hvw]
  have no_side {p q : Plane} (h : sqDist p q/a ≠ 3) : dist p q ≠ Real.sqrt (3*a) := by
    intro bad
    apply h
    rw [sqDist,bad,Real.sq_sqrt (by positivity)]
    exact (div_eq_iff ha.ne').2 rfl
  have ext_sites (z : Plane) (hz : z ∈ E) :
      sqDist o z/a ≠ 3 ∧ sqDist u z/a ≠ 3 ∧ sqDist v z/a ≠ 3 ∧ sqDist w z/a ≠ 3 := by
    have moments := scaled_centered_triangle_moments o u v w z ha hou hov how huv huw hvw
    have values := centered_triangle_code y _ _ _ _ hy (codes z hz o (by simp))
      (codes z hz u (by simp)) (codes z hz v (by simp)) (codes z hz w (by simp))
      moments.1 moments.2
    rcases values with ⟨ht,hy4,h⟩
    rcases h with h | h | h <;> obtain ⟨hd,he,hf⟩ := h <;> norm_num [ht,hd,he,hf,hy4]
  apply two_triple_budget A {u,v,w} E o _ cover hT hE
  · intro q hq z hz _
    have h := ext_sites z hz
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact no_side h.2.1
    · exact no_side h.2.2.1
    · exact no_side h.2.2.2
  · intro z hz hne
    rw [cover] at hz
    simp only [mem_insert,mem_union,mem_singleton] at hz
    rcases hz with rfl | (rfl | rfl | rfl) | he
    · exact (hne rfl).elim
    · apply no_side; rw [hou,div_self ha.ne']; norm_num
    · apply no_side; rw [hov,div_self ha.ne']; norm_num
    · apply no_side; rw [how,div_self ha.ne']; norm_num
    · exact no_side (ext_sites z he).1

/- The bounded triangle side is realized, so it belongs to the upstream
rare-distance finset whenever the ambient set has at least six sites. -/
theorem centered_side_rare_of_bound {A : Finset Plane} {u v : Plane} {a : ℝ}
    (ha : 0 < a) (hu : u ∈ A) (hv : v ∈ A) (huv : sqDist u v = 3*a)
    (hn : 6 ≤ A.card) (bound : pairMultiplicity A (Real.sqrt (3*a)) ≤ 6) :
    Real.sqrt (3*a) ∈ OMA.S_erdos_132.rareDistances A := by
  classical
  have ne : u ≠ v := by
    rintro rfl
    simp [sqDist] at huv
    linarith
  have side : dist u v = Real.sqrt (3*a) := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt huv
  have fwd : (u,v) ∈ A.offDiag := mem_offDiag.mpr ⟨hu,hv,ne⟩
  have rev : (v,u) ∈ A.offDiag := mem_offDiag.mpr ⟨hv,hu,ne.symm⟩
  have pairs : 1 < (A.offDiag.filter (fun p => dist p.1 p.2 = Real.sqrt (3*a))).card := by
    apply one_lt_card.mpr
    exact ⟨(u,v),mem_filter.mpr ⟨fwd,side⟩,(v,u),mem_filter.mpr
      ⟨rev,(dist_comm v u).trans side⟩,fun eq => ne (congrArg Prod.fst eq)⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(u,v),fwd,side⟩,?_,bound.trans hn⟩
  unfold pairMultiplicity
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr pairs

end Erdos132.Seven
end

-- RhombusCode
section
namespace Erdos132.Seven
open Erdos132.PlanarGram

/- Unit rhombus: the two equilateral triangles share the first edge.
The chart coordinates are U=a-b+1 and V=d-c. -/
theorem rhombus_chart_moments (o u v w z : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (huv : sqDist u v = 1)
    (how : sqDist o w = 1) (huw : sqDist u w = 1) (hvw : sqDist v w = 3) :
    let a := sqDist o z
    let b := sqDist u z
    let c := sqDist v z
    let d := sqDist w z
    c+d=a+b+1 ∧ 3*(a-b+1)^2+(d-c)^2=12*a := by
  dsimp only
  have hn := extension_residual o u v z
  have hw := pair_residual o u v z w
  have hzw : sqDist z w = sqDist w z := by simp only [sqDist,dist_comm z w]
  rw [hou,hov,huv] at hn
  rw [hou,hov,huv,how,huw,hvw,hzw] at hw
  simp only [residual,ipCode] at hn hw
  have fourth : sqDist w z = sqDist o z + sqDist u z + 1 - sqDist v z := by
    linarith only [hn,hw]
  rw [fourth]
  constructor
  · ring
  · linarith only [hn]

/- The same chart computes all pairwise distances without choosing a rotation. -/
theorem rhombus_chart_metric (o u v w z t : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (huv : sqDist u v = 1)
    (how : sqDist o w = 1) (huw : sqDist u w = 1) (hvw : sqDist v w = 3) :
    3*((sqDist o z-sqDist u z+1)-(sqDist o t-sqDist u t+1))^2 +
      ((sqDist w z-sqDist v z)-(sqDist w t-sqDist v t))^2 = 12*sqDist z t := by
  have hz := (rhombus_chart_moments o u v w z hou hov huv how huw hvw).1
  have ht := (rhombus_chart_moments o u v w t hou hov huv how huw hvw).1
  have dz : sqDist w z = sqDist o z + sqDist u z + 1 - sqDist v z := by linarith only [hz]
  have dt : sqDist w t = sqDist o t + sqDist u t + 1 - sqDist v t := by linarith only [ht]
  have hp := pair_residual o u v z t
  rw [hou,hov,huv] at hp
  simp only [residual,ipCode] at hp
  rw [dz,dt]
  linarith only [hp]

/- Every allowed extension code of a unit rhombus has diameter four.
The six surviving codes are in left-to-right chart order. -/
theorem rhombus_code_table (y a b c d : ℝ) (hy : 3 < y)
    (ha : a = 1 ∨ a = 3 ∨ a = y) (hb : b = 1 ∨ b = 3 ∨ b = y)
    (hc : c = 1 ∨ c = 3 ∨ c = y) (hd : d = 1 ∨ d = 3 ∨ d = y)
    (hs : c+d=a+b+1) (hq : 3*(a-b+1)^2+(d-c)^2=12*a) :
    y = 4 ∧
    ((a=1 ∧ b=4 ∧ c=3 ∧ d=3) ∨
     (a=1 ∧ b=3 ∧ c=4 ∧ d=1) ∨
     (a=1 ∧ b=3 ∧ c=1 ∧ d=4) ∨
     (a=3 ∧ b=1 ∧ c=4 ∧ d=1) ∨
     (a=3 ∧ b=1 ∧ c=1 ∧ d=4) ∨
     (a=4 ∧ b=1 ∧ c=3 ∧ d=3)) := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d <;>
    first
      | (exfalso; linarith only [hs,hy])
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         exfalso
         norm_num at hq
         done)
      | (have h4 : y=4 := by linarith only [hs]
         subst y
         norm_num
         done)
      | (have h6 : y=6 := by linarith only [hs]
         subst y
         norm_num at hq)
      | (have h7 : y=7/2 := by linarith only [hs]
         subst y
         norm_num at hq)

/- Integer coordinates and cross-edge counts for the six surviving codes. -/
def rhombusX (i : Fin 6) : ℤ := ![-2,-1,-1,3,3,4] i
def rhombusY (i : Fin 6) : ℤ := ![0,-3,3,-3,3,0] i
def rhombusCrossThree (i : Fin 6) : ℕ := ![2,1,1,1,1,2] i
def rhombusNumerator (i j : Fin 6) : ℤ :=
  3*(rhombusX i-rhombusX j)^2+(rhombusY i-rhombusY j)^2
def rhombusInnerThree (i j : Fin 6) : ℕ :=
  if rhombusNumerator i j = 36 then 1 else 0

/- Three different extension codes with no edge exceeding squared diameter
four have exactly five length-three edges outside the anchors. The anchors
themselves contribute one further edge. Pure finite kernel reduction. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rhombus_triple_budget :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    rhombusNumerator i j ≤ 48 → rhombusNumerator i k ≤ 48 →
    rhombusNumerator j k ≤ 48 →
    rhombusCrossThree i + rhombusCrossThree j + rhombusCrossThree k +
      rhombusInnerThree i j + rhombusInnerThree i k + rhombusInnerThree j k = 5 := by
  decide

end Erdos132.Seven
end

-- RhombusGeometry
section
namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/- The six extension codes induce the integer chart coordinates in RhombusCode. -/
theorem rhombus_code_chart (a b c d : ℝ)
    (h : (a=1 ∧ b=4 ∧ c=3 ∧ d=3) ∨
     (a=1 ∧ b=3 ∧ c=4 ∧ d=1) ∨
     (a=1 ∧ b=3 ∧ c=1 ∧ d=4) ∨
     (a=3 ∧ b=1 ∧ c=4 ∧ d=1) ∨
     (a=3 ∧ b=1 ∧ c=1 ∧ d=4) ∨
     (a=4 ∧ b=1 ∧ c=3 ∧ d=3)) :
    ∃ i : Fin 6, a-b+1=(rhombusX i : ℝ) ∧ d-c=(rhombusY i : ℝ) := by
  rcases h with h|h|h|h|h|h <;> obtain ⟨ha,hb,hc,hd⟩ := h
  · refine ⟨0, ?_, ?_⟩
    · change a-b+1 = ((-2 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((0 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨1, ?_, ?_⟩
    · change a-b+1 = ((-1 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((-3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨2, ?_, ?_⟩
    · change a-b+1 = ((-1 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨3, ?_, ?_⟩
    · change a-b+1 = ((3 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((-3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨4, ?_, ?_⟩
    · change a-b+1 = ((3 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨5, ?_, ?_⟩
    · change a-b+1 = ((4 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((0 : ℤ) : ℝ)
      norm_num [hc,hd]

/- Canonical chart for the complete seven-site configuration, indexed
by the three extension-code indices. -/
def rhombusSevenX (i j k : Fin 6) (v : Fin 7) : ℤ :=
  ![0,2,1,1,rhombusX i,rhombusX j,rhombusX k] v
def rhombusSevenY (i j k : Fin 6) (v : Fin 7) : ℤ :=
  ![0,0,3,-3,rhombusY i,rhombusY j,rhombusY k] v
def rhombusSevenNumerator (i j k : Fin 6) (u v : Fin 7) : ℤ :=
  3*(rhombusSevenX i j k u-rhombusSevenX i j k v)^2 +
    (rhombusSevenY i j k u-rhombusSevenY i j k v)^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rhombus_seven_slot_count :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator j k≤48 →
      (univ.filter (fun e : Fin 21 =>
        rhombusSevenNumerator i j k (SevenBridge.edge e).1 (SevenBridge.edge e).2=36)).card=6 := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rhombus_seven_unit_slot_count :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator j k≤48 →
      (univ.filter (fun e : Fin 21 =>
        rhombusSevenNumerator i j k (SevenBridge.edge e).1 (SevenBridge.edge e).2=12)).card=12 := by
  decide

/- The shortest length occurs on twelve of the twenty-one pairs and the
second length occurs on six. Both counts use the same integral chart. -/
theorem rhombus_seven_counts (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist (p 0) (p 1)=a) (hov : sqDist (p 0) (p 2)=a)
    (huv : sqDist (p 1) (p 2)=a) (how : sqDist (p 0) (p 3)=a)
    (huw : sqDist (p 1) (p 3)=a) (hvw : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    pairMultiplicity A (Real.sqrt a)=12 ∧ pairMultiplicity A (Real.sqrt (3*a))=6 := by
  classical
  let P := normalizePlane a ∘ p
  have Pi : Function.Injective P := (normalizePlane_injective ha).comp hp
  have unit {i j : Fin 7} (h : sqDist (p i) (p j)=a) :
      sqDist (P i) (P j)=1 := by
    change sqDist (normalizePlane a (p i)) (normalizePlane a (p j))=1
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  have norm {i j : Fin 7} {c : ℝ} (h : sqDist (p i) (p j)=a*c) :
      sqDist (P i) (P j)=c := by
    change sqDist (normalizePlane a (p i)) (normalizePlane a (p j))=c
    rw [sqDist_normalize a ha.le,h,mul_comm a c,mul_div_cancel_right₀ _ ha.ne']
  have h01 := unit hou
  have h02 := unit hov
  have h12 := unit huv
  have h03 := unit how
  have h13 := unit huw
  have h23 := norm (show sqDist (p 2) (p 3)=a*3 by simpa only [mul_comm] using hvw)
  have allowed (i j : Fin 7) (h : i≠j) :
      sqDist (P i) (P j)=1 ∨ sqDist (P i) (P j)=3 ∨ sqDist (P i) (P j)=y := by
    rcases lengths i j h with h|h|h
    · exact Or.inl (unit h)
    · exact Or.inr (Or.inl (norm (by simpa only [mul_comm] using h)))
    · exact Or.inr (Or.inr (norm h))
  let U (z : Plane) := sqDist (P 0) z-sqDist (P 1) z+1
  let V (z : Plane) := sqDist (P 3) z-sqDist (P 2) z
  have metric (z t : Plane) : 3*(U z-U t)^2+(V z-V t)^2=12*sqDist z t :=
    rhombus_chart_metric (P 0) (P 1) (P 2) (P 3) z t h01 h02 h12 h03 h13 h23
  let e : Fin 3 → Fin 7 := ![4,5,6]
  have ei : Function.Injective e := by decide
  have code (i : Fin 3) : y=4 ∧ ∃ j : Fin 6,
      U (P (e i))=(rhombusX j : ℝ) ∧ V (P (e i))=(rhombusY j : ℝ) := by
    have hm := rhombus_chart_moments (P 0) (P 1) (P 2) (P 3) (P (e i))
      h01 h02 h12 h03 h13 h23
    have h0 : 0≠e i := by fin_cases i <;> decide
    have h1 : 1≠e i := by fin_cases i <;> decide
    have h2 : 2≠e i := by fin_cases i <;> decide
    have h3 : 3≠e i := by fin_cases i <;> decide
    obtain ⟨h4,ht⟩ := rhombus_code_table y _ _ _ _ hy
      (allowed 0 _ h0) (allowed 1 _ h1) (allowed 2 _ h2) (allowed 3 _ h3) hm.1 hm.2
    exact ⟨h4,rhombus_code_chart _ _ _ _ ht⟩
  have hy4 := (code 0).1
  choose idx hx hy' using fun i => (code i).2
  have ii : Function.Injective idx := by
    intro i j h
    have hU := (hx i).trans ((congrArg (fun n => (rhombusX n : ℝ)) h).trans (hx j).symm)
    have hV := (hy' i).trans ((congrArg (fun n => (rhombusY n : ℝ)) h).trans (hy' j).symm)
    have hm := metric (P (e i)) (P (e j))
    rw [hU,hV] at hm
    have hz : sqDist (P (e i)) (P (e j))=0 := by linarith
    exact ei (Pi (dist_eq_zero.mp ((sq_eq_zero_iff).mp hz)))
  have le4 (i j : Fin 3) (h : i≠j) : rhombusNumerator (idx i) (idx j)≤48 := by
    have hm := metric (P (e i)) (P (e j))
    rw [hx i,hx j,hy' i,hy' j] at hm
    have hv := allowed (e i) (e j) (ei.ne h)
    rw [hy4] at hv
    have hle : (rhombusNumerator (idx i) (idx j) : ℝ)≤48 := by
      simp only [rhombusNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      rcases hv with hv|hv|hv <;> linarith
    exact_mod_cast hle
  have sym (i j : Fin 7) : sqDist (P j) (P i)=sqDist (P i) (P j) := by
    simp only [sqDist,dist_comm (P j) (P i)]
  have zero (i : Fin 7) : sqDist (P i) (P i)=0 := by simp [sqDist]
  have coords (i : Fin 7) :
      U (P i)=(rhombusSevenX (idx 0) (idx 1) (idx 2) i : ℝ) ∧
      V (P i)=(rhombusSevenY (idx 0) (idx 1) (idx 2) i : ℝ) := by
    fin_cases i
    · norm_num [U,V,zero,sym 0 1,sym 0 3,sym 0 2,h01,h03,h02,rhombusSevenX,rhombusSevenY]
    · norm_num [U,V,zero,sym 1 3,sym 1 2,h01,h13,h12,rhombusSevenX,rhombusSevenY]
    · change U (P 2) = ((1 : ℤ) : ℝ) ∧ V (P 2) = ((3 : ℤ) : ℝ)
      dsimp only [U,V]
      rw [h02,h12,sym 2 3,h23,zero]
      norm_num
    · change U (P 3) = ((1 : ℤ) : ℝ) ∧ V (P 3) = ((-3 : ℤ) : ℝ)
      dsimp only [U,V]
      rw [h03,h13,h23,zero]
      norm_num
    · exact ⟨hx 0,hy' 0⟩
    · exact ⟨hx 1,hy' 1⟩
    · exact ⟨hx 2,hy' 2⟩
  have metric' (i j : Fin 7) :
      (rhombusSevenNumerator (idx 0) (idx 1) (idx 2) i j : ℝ)=12*sqDist (P i) (P j) := by
    simp only [rhombusSevenNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
    rw [← (coords i).1,← (coords j).1,← (coords i).2,← (coords j).2]
    exact metric _ _
  have frequency (t : ℝ) (K : ℤ) (ht : 0≤t) (hK : (K : ℝ)=12*t) :
      pairMultiplicity A (Real.sqrt (t*a)) =
        (univ.filter (fun e : Fin 21 => rhombusSevenNumerator (idx 0) (idx 1) (idx 2)
          (SevenBridge.edge e).1 (SevenBridge.edge e).2=K)).card := by
    rw [SevenBridge.pairMultiplicity_eq_edge_count A p hp hr]
    apply congrArg Finset.card
    ext e
    simp only [mem_filter,mem_univ,true_and]
    let i := (SevenBridge.edge e).1
    let j := (SevenBridge.edge e).2
    change dist (p i) (p j)=Real.sqrt (t*a) ↔
      rhombusSevenNumerator (idx 0) (idx 1) (idx 2) i j=K
    have hm := metric' i j
    change _ = 12*sqDist (normalizePlane a (p i)) (normalizePlane a (p j)) at hm
    rw [sqDist_normalize a ha.le] at hm
    constructor
    · intro h
      have hs : sqDist (p i) (p j)=t*a := by rw [sqDist,h,Real.sq_sqrt (mul_nonneg ht ha.le)]
      rw [hs,mul_div_cancel_right₀ _ ha.ne'] at hm
      exact_mod_cast hm.trans hK.symm
    · intro h
      rw [h] at hm
      have hs := (div_eq_iff ha.ne').mp (show sqDist (p i) (p j)/a=t by linarith only [hm,hK])
      simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt hs
  have hf := frequency 1 12 (by norm_num) (by norm_num)
  simp only [one_mul] at hf
  constructor
  · rw [hf]
    exact rhombus_seven_unit_slot_count _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
      (ii.ne (by decide)) (le4 0 1 (by decide)) (le4 0 2 (by decide)) (le4 1 2 (by decide))
  · rw [frequency 3 36 (by norm_num) (by norm_num)]
    exact rhombus_seven_slot_count _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
      (ii.ne (by decide)) (le4 0 1 (by decide)) (le4 0 2 (by decide)) (le4 1 2 (by decide))

/- The ratio-three rhombus orbit cannot make its longer anchor distance
frequent. The full twenty-one-slot count is exactly six. -/
theorem rhombus_seven_bound (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist (p 0) (p 1)=a) (hov : sqDist (p 0) (p 2)=a)
    (huv : sqDist (p 1) (p 2)=a) (how : sqDist (p 0) (p 3)=a)
    (huw : sqDist (p 1) (p 3)=a) (hvw : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    pairMultiplicity A (Real.sqrt (3*a))=6 := by
  exact (rhombus_seven_counts A p hp hr ha hy hou hov huv how huw hvw lengths).2

end Erdos132.Seven
end

-- SevenMain
section
namespace Erdos132.Seven
open Finset Erdos132.PlanarGram Erdos132.FiveColors
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/- An injective four-site anchor enumeration has exactly three residual
sites, with a disjoint enumeration and exact coverage of the original set. -/
theorem seven_anchor_partition (A : Finset Plane) (hn : A.card = 7)
    (q : Fin 4 → Plane) (qi : Function.Injective q)
    (hq : ∀ i, q i ∈ A) :
    ∃ E : Finset Plane, E.card=3 ∧
      ∃ p : Fin 3 → Plane, Function.Injective p ∧
        (∀ z, z∈E ↔ ∃ i, p i=z) ∧
        (∀ i j, q i ≠ p j) ∧
        (∀ z, z∈A ↔ (∃ i, q i=z) ∨ (∃ j, p j=z)) := by
  classical
  let Q := univ.image q
  have Qsub : Q ⊆ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hq i
  have Qcard : Q.card=4 := by
    rw [show Q = univ.image q by rfl,card_image_of_injective _ qi]
    simp
  let E := A \ Q
  have Ecard : E.card=3 := by
    change (A \ Q).card=3
    rw [card_sdiff_of_subset Qsub,hn,Qcard]
  let e := (E.equivFinOfCardEq Ecard).symm
  let p : Fin 3 → Plane := fun i => (e i).val
  have pi : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have pr (z : Plane) : z∈E ↔ ∃ i, p i=z := by
    constructor
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  refine ⟨E,Ecard,p,pi,pr,?_,?_⟩
  · intro i j h
    have he := (mem_sdiff.mp (e j).property).2
    exact he (mem_image.mpr ⟨i,mem_univ _,h⟩)
  · intro z
    constructor
    · intro hz
      by_cases h : z∈Q
      · obtain ⟨i,_,hi⟩ := mem_image.mp h
        exact Or.inl ⟨i,hi⟩
      · exact Or.inr ((pr z).mp (mem_sdiff.mpr ⟨hz,h⟩))
    · rintro (⟨i,rfl⟩|h)
      · exact hq i
      · exact (mem_sdiff.mp ((pr z).mpr h)).1

/- Joining the anchor and extension enumerations preserves injectivity. -/
theorem seven_join_injective (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    (qi : Function.Injective q) (pi : Function.Injective p)
    (disj : ∀ i j, q i ≠ p j) : Function.Injective (Fin.append q p) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · refine Fin.addCases (fun j h => ?_) (fun j h => ?_)
    · rw [Fin.append_left,Fin.append_left] at h
      exact congrArg (Fin.castAdd 3) (qi h)
    · rw [Fin.append_left,Fin.append_right] at h
      exact (disj i j h).elim
  · refine Fin.addCases (fun j h => ?_) (fun j h => ?_)
    · rw [Fin.append_right,Fin.append_left] at h
      exact (disj j i h.symm).elim
    · rw [Fin.append_right,Fin.append_right] at h
      exact congrArg (Fin.natAdd 4) (pi h)

/- The seven-slot join covers precisely the union of the two enumerations. -/
theorem seven_join_range (q : Fin 4 → Plane) (p : Fin 3 → Plane) (z : Plane) :
    (∃ i, Fin.append q p i=z) ↔ (∃ i, q i=z) ∨ (∃ i, p i=z) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) i
    · rw [Fin.append_left] at h
      exact Or.inl ⟨j,h⟩
    · rw [Fin.append_right] at h
      exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨Fin.castAdd 3 i,by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd 4 i,by rwa [Fin.append_right]⟩

set_option maxHeartbeats 1400000 in
/- Complete seven-site composition.  The only four-anchor ratios are the
square, the two ratio-three shapes, and the two irrational ratios. -/
theorem two_rare_of_card_seven (A : Finset Plane) (hn : A.card=7) :
    2 ≤ (rareDistances A).card := by
  classical
  by_contra! fail
  obtain ⟨a,b,d,ha,hab,hbd,ha8,hb8,hd5,lengths⟩ :=
    SevenFrequency.seven_failure_spectrum A hn fail
  have hb : 0<b := ha.trans hab
  have hd : 0<d := hb.trans hbd
  let e := (A.equivFinOfCardEq hn).symm
  let f : Fin 7 → Plane := fun i => (e i).val
  have fi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have fr (z : Plane) : z∈A ↔ ∃ i, f i=z := by
    constructor
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  obtain ⟨j,ji,jlen⟩ := SevenBridge.four_anchors_of_small_rare_graph A f fi fr
    (a^2) (b^2) d (by nlinarith) hd hd5 (by
      intro i k ne hnD
      rcases lengths _ (e i).property _ (e k).property (fi.ne ne) with h|h|h
      · exact Or.inl (by rw [sqDist,h])
      · exact Or.inr (by rw [sqDist,h])
      · exact (hnD h).elim)
  let q := f ∘ j
  have qi : Function.Injective q := fi.comp ji
  have qmem (i : Fin 4) : q i∈A := (e (j i)).property
  obtain ⟨E,Ecard,p,pi,pr,disj,cover⟩ := seven_anchor_partition A hn q qi qmem
  have pmem (i : Fin 3) : p i∈A := (cover _).mpr (Or.inr ⟨i,rfl⟩)
  let s := a^2
  let x := b^2/s
  let y := d^2/s
  have hs : 0<s := sq_pos_of_pos ha
  have hx : 1<x := by
    apply (lt_div_iff₀ hs).mpr
    change 1*a^2 < b^2
    nlinarith
  have hy : x<y := by
    apply (div_lt_div_iff_of_pos_right hs).mpr
    nlinarith
  have sb : s*x=b^2 := by dsimp [x]; field_simp
  have sd : s*y=d^2 := by dsimp [y]; field_simp
  have anchor (i k : Fin 4) (ne : i≠k) :
      sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=s*x := by
    rw [sb]
    exact jlen i k ne
  have sqLengths (u v : Plane) (hu : u∈A) (hv : v∈A) (ne : u≠v) :
      sqDist u v=s ∨ sqDist u v=s*x ∨ sqDist u v=s*y := by
    rw [sb,sd]
    rcases lengths u hu v hv ne with h|h|h
    · exact Or.inl (by rw [sqDist,h])
    · exact Or.inr (Or.inl (by rw [sqDist,h]))
    · exact Or.inr (Or.inr (by rw [sqDist,h]))
  have cross (i : Fin 3) (k : Fin 4) :=
    sqLengths (q k) (p i) (qmem k) (pmem i) (disj k i)
  have inside (i k : Fin 3) (ne : i≠k) :=
    sqLengths (p i) (p k) (pmem i) (pmem k) (pi.ne ne)
  let lab (i k : Fin 4) : Bool := decide (sqDist (q i) (q k)≠s)
  have labels (i k : Fin 4) (ne : i≠k) :
      sqDist (q i) (q k)=s*weight (lab i k) x := by
    rcases anchor i k ne with h|h
    · simp [lab,h,weight]
    · have hne : sqDist (q i) (q k)≠s := by rw [h]; nlinarith
      simp [lab,hne,weight,h]
  rcases four_anchor_ratios q lab hs hx labels with h2|h3|hr|hg
  · have h2y : 2<y := h2 ▸ hy
    apply ratio_two_seven_impossible q p hs h2y pi
    · intro i k ne
      simpa [h2,mul_comm] using anchor i k ne
    · intro i k
      have h := cross i k
      simpa only [sqDist,dist_comm (q k) (p i),h2,mul_comm s 2] using h
    · intro i k ne
      rcases inside i k ne with h|h|h <;> nlinarith
  · have h3y : 3<y := h3 ▸ hy
    have a3 (i k : Fin 4) (ne : i≠k) :
        sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=3*s := by
      simpa [h3,mul_comm] using anchor i k ne
    obtain ⟨σ,si,h01,h02,h03,h23,pattern⟩ := reindex_ratio_three q hs a3
    let Q := q ∘ σ
    have Qi := qi.comp si
    have Qm (i : Fin 4) : Q i∈A := qmem _
    have Qdisj (i : Fin 4) (j : Fin 3) : Q i≠p j := disj _ _
    have σsurj : Function.Surjective σ := Finite.surjective_of_injective si
    have Qcover (z : Plane) : z∈A ↔ (∃ i, Q i=z) ∨ (∃ i, p i=z) := by
      rw [cover]
      constructor
      · rintro (⟨i,hi⟩|h)
        · obtain ⟨j,hj⟩ := σsurj i
          exact Or.inl ⟨j,by change q (σ j)=z; rwa [hj]⟩
        · exact Or.inr h
      · rintro (⟨i,hi⟩|h)
        · exact Or.inl ⟨σ i,hi⟩
        · exact Or.inr h
    have hside : b=Real.sqrt (3*s) := by
      have hsq : b^2=3*s := by rw [← sb,h3]; ring
      simpa only [Real.sqrt_sq hb.le] using congrArg Real.sqrt hsq
    have bounded : pairMultiplicity A (Real.sqrt (3*s))≤6 := by
      rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
      · let F : Fin 7 → Plane := Fin.append Q p
        have Fi : Function.Injective F := seven_join_injective Q p Qi pi Qdisj
        have Fr (z : Plane) : z∈A ↔ ∃ i, F i=z :=
          (Qcover z).trans (seven_join_range Q p z).symm
        have Fm (i : Fin 7) : F i∈A := (Fr _).mpr ⟨i,rfl⟩
        have Fl (i k : Fin 7) (ne : i≠k) :
            sqDist (F i) (F k)=s ∨ sqDist (F i) (F k)=3*s ∨
              sqDist (F i) (F k)=s*y := by
          simpa [h3,mul_comm s 3] using sqLengths _ _ (Fm i) (Fm k) (Fi.ne ne)
        exact (rhombus_seven_bound A F Fi Fr hs h3y h01 h02 h12 h03 h13 h23 Fl).le
      · have Ac : A=insert (Q 0) ({Q 1,Q 2,Q 3} ∪ E) := by
          ext z
          rw [Qcover]
          simp only [mem_insert,mem_union,mem_singleton,pr]
          constructor
          · rintro (⟨i,hi⟩|h)
            · fin_cases i
              · exact Or.inl hi.symm
              · exact Or.inr (Or.inl (Or.inl hi.symm))
              · exact Or.inr (Or.inl (Or.inr (Or.inl hi.symm)))
              · exact Or.inr (Or.inl (Or.inr (Or.inr hi.symm)))
            · exact Or.inr (Or.inr h)
          · rintro (h|((h|h|h)|h))
            · exact Or.inl ⟨0,h.symm⟩
            · exact Or.inl ⟨1,h.symm⟩
            · exact Or.inl ⟨2,h.symm⟩
            · exact Or.inl ⟨3,h.symm⟩
            · exact Or.inr h
        apply centered_triple_bound A E (Q 0) (Q 1) (Q 2) (Q 3) hs h3y
          h01 h02 h03 h12 h13 h23 Ac Ecard
        intro z hz w hw
        obtain ⟨i,hi⟩ := (pr z).mp hz
        subst z
        have hq : ∃ k : Fin 4, Q k=w := by
          simp only [mem_insert,mem_singleton] at hw
          rcases hw with h|h|h|h
          · exact ⟨0,h.symm⟩
          · exact ⟨1,h.symm⟩
          · exact ⟨2,h.symm⟩
          · exact ⟨3,h.symm⟩
        obtain ⟨k,rfl⟩ := hq
        rcases sqLengths _ _ (Qm k) (pmem i) (Qdisj k i) with h|h|h
        · exact Or.inl (by rw [h,div_self hs.ne'])
        · exact Or.inr (Or.inl (by rw [h,h3,mul_comm s 3,mul_div_cancel_right₀ _ hs.ne']))
        · exact Or.inr (Or.inr (by rw [h,mul_comm s y,mul_div_cancel_right₀ _ hs.ne']))
    rw [← hside] at bounded
    omega
  · apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    left
    have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    rw [hr]
    nlinarith
  · apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    right
    have h := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
end

-- EightAnchors
section
namespace Erdos132.Seven
open Erdos132.PlanarGram
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/- No four distinct codes of the unit rhombus can have all distances
bounded by the diameter. The two compatible triples are the two arms. -/
theorem rhombus_no_four_codes :
    ∀ i j k l : Fin 6, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator i l≤48 → rhombusNumerator j k≤48 →
      rhombusNumerator j l≤48 → rhombusNumerator k l≤48 → False := by
  decide

/- Unit rhombus with four further sites: exact code obstruction.
No multiplicity or finite-board hypothesis is needed. -/
theorem unit_rhombus_eight_impossible (o u v w : Plane) (p : Fin 4 → Plane)
    (pi : Function.Injective p) {y : ℝ} (hy : 3<y)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=1)
    (how : sqDist o w=1) (huw : sqDist u w=1) (hvw : sqDist v w=3)
    (codes : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=3 ∨ sqDist q (p i)=y)
    (diam : ∀ i j, i≠j → sqDist (p i) (p j)≤y) : False := by
  let U (z : Plane) := sqDist o z-sqDist u z+1
  let V (z : Plane) := sqDist w z-sqDist v z
  have metric (z t : Plane) : 3*(U z-U t)^2+(V z-V t)^2=12*sqDist z t :=
    rhombus_chart_metric o u v w z t hou hov huv how huw hvw
  have code (i : Fin 4) : y=4 ∧ ∃ j : Fin 6,
      U (p i)=(rhombusX j : ℝ) ∧ V (p i)=(rhombusY j : ℝ) := by
    have hm := rhombus_chart_moments o u v w (p i) hou hov huv how huw hvw
    obtain ⟨h4,ht⟩ := rhombus_code_table y _ _ _ _ hy
      (codes i o (by simp)) (codes i u (by simp))
      (codes i v (by simp)) (codes i w (by simp)) hm.1 hm.2
    exact ⟨h4,rhombus_code_chart _ _ _ _ ht⟩
  have hy4 := (code 0).1
  choose idx hx hv using fun i => (code i).2
  have ii : Function.Injective idx := by
    intro i j h
    have hU := (hx i).trans ((congrArg (fun n => (rhombusX n : ℝ)) h).trans (hx j).symm)
    have hV := (hv i).trans ((congrArg (fun n => (rhombusY n : ℝ)) h).trans (hv j).symm)
    have hm := metric (p i) (p j)
    rw [hU,hV] at hm
    have hz : sqDist (p i) (p j)=0 := by linarith
    exact pi (dist_eq_zero.mp ((sq_eq_zero_iff).mp hz))
  have bound (i j : Fin 4) (h : i≠j) : rhombusNumerator (idx i) (idx j)≤48 := by
    have hm := metric (p i) (p j)
    rw [hx i,hx j,hv i,hv j] at hm
    have hd := diam i j h
    rw [hy4] at hd
    have hle : (rhombusNumerator (idx i) (idx j) : ℝ)≤48 := by
      simp only [rhombusNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      linarith
    exact_mod_cast hle
  exact rhombus_no_four_codes _ _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
    (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide))
    (bound 0 1 (by decide)) (bound 0 2 (by decide)) (bound 0 3 (by decide))
    (bound 1 2 (by decide)) (bound 1 3 (by decide)) (bound 2 3 (by decide))

/- A two-length triangle with two equal sides of squared length a and
third side 3a determines every point by its three distances. -/
theorem centered_anchor_unique (o u v z t : Plane) {a : ℝ}
    (ha : 0<a) (hou : sqDist o u=a) (hov : sqDist o v=a) (huv : sqDist u v=3*a)
    (h0 : sqDist o z=sqDist o t) (h1 : sqDist u z=sqDist u t)
    (h2 : sqDist v z=sqDist v t) : z=t := by
  have h := pair_residual o u v z t
  rw [hou,hov,huv,h0,h1,h2] at h
  simp only [residual,ipCode,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_mul,zero_add,add_zero,sub_zero,zero_sub,neg_eq_zero] at h
  have hp : 0<4*a*a-(a+a-3*a)^2 := by nlinarith
  have hz : sqDist z t=0 := (mul_eq_zero.mp h).resolve_left hp.ne'
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hz)

/- Only three codes can extend a centered equilateral triangle.
The code index is a finite pigeonhole certificate, independent of the
distances between the four proposed extensions. -/
theorem centered_eight_impossible (o u v w : Plane) (p : Fin 4 → Plane)
    (pi : Function.Injective p) {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist o u=a) (hov : sqDist o v=a) (how : sqDist o w=a)
    (huv : sqDist u v=3*a) (huw : sqDist u w=3*a) (hvw : sqDist v w=3*a)
    (codes : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)/a=1 ∨ sqDist q (p i)/a=3 ∨ sqDist q (p i)/a=y) :
    False := by
  classical
  let U (j : Fin 3) : ℝ := if j=2 then y else 1
  let V (j : Fin 3) : ℝ := if j=1 then y else 1
  have code (i : Fin 4) : ∃ j : Fin 3,
      sqDist o (p i)/a=1 ∧ sqDist u (p i)/a=U j ∧ sqDist v (p i)/a=V j := by
    have hm := scaled_centered_triangle_moments o u v w (p i) ha hou hov how huv huw hvw
    obtain ⟨ht,_,h⟩ := centered_triangle_code y _ _ _ _ hy
      (codes i o (by simp)) (codes i u (by simp)) (codes i v (by simp))
      (codes i w (by simp)) hm.1 hm.2
    rcases h with ⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩
    · exact ⟨0,ht,by simpa [U] using hd,by simpa [V] using he⟩
    · exact ⟨1,ht,by simpa [U] using hd,by simpa [V] using he⟩
    · exact ⟨2,ht,by simpa [U] using hd,by simpa [V] using he⟩
  choose idx h0 h1 h2 using code
  have ii : Function.Injective idx := by
    intro i j h
    have eqdist (q : Plane) (c : ℝ)
        (hi : sqDist q (p i)/a=c) (hj : sqDist q (p j)/a=c) :
        sqDist q (p i)=sqDist q (p j) :=
      ((div_eq_iff ha.ne').mp hi).trans ((div_eq_iff ha.ne').mp hj).symm
    have eo := eqdist o 1 (h0 i) (h0 j)
    have eu := eqdist u (U (idx i)) (h1 i) (by rw [h]; exact h1 j)
    have ev := eqdist v (V (idx i)) (h2 i) (by rw [h]; exact h2 j)
    exact pi (centered_anchor_unique o u v (p i) (p j) ha hou hov huv eo eu ev)
  have hc := Fintype.card_le_of_injective idx ii
  norm_num at hc

/- Four anchors omitting the largest distance cannot coexist with four
other points of the same three-distance spectrum. This is independent of
multiplicity and is the local geometric part of the eight-site proof. -/
theorem four_anchor_eight_impossible (q p : Fin 4 → Plane)
    {a x y : ℝ} (ha : 0 < a) (hx : 1 < x) (hy : x < y)
    (pi : Function.Injective p)
    (anchor : ∀ i j, i ≠ j → sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = a*x)
    (crossing : ∀ i j, sqDist (q j) (p i) = a ∨ sqDist (q j) (p i) = a*x ∨
      sqDist (q j) (p i) = a*y)
    (inside : ∀ i j, i ≠ j → sqDist (p i) (p j) = a ∨
      sqDist (p i) (p j) = a*x ∨ sqDist (p i) (p j) = a*y) : False := by
  classical
  let e : Fin 3 → Fin 4 := fun i => ⟨i.val, by omega⟩
  have ei : Function.Injective e := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin 4 => k.val) h
  let P := p ∘ e
  have Pi : Function.Injective P := pi.comp ei
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j) ≠ a)
  have labels (i j : Fin 4) (ne : i ≠ j) :
      sqDist (q i) (q j) = a * Erdos132.FiveColors.weight (lab i j) x := by
    rcases anchor i j ne with h|h
    · simp [lab,h,Erdos132.FiveColors.weight]
    · have hn : sqDist (q i) (q j) ≠ a := by rw [h]; nlinarith
      simp [lab,hn,Erdos132.FiveColors.weight,h]
  rcases four_anchor_ratios q lab ha hx labels with h2|h3|hr|hg
  · apply ratio_two_seven_impossible q P ha (h2 ▸ hy) Pi
    · intro i j ne
      simpa [h2,mul_comm] using anchor i j ne
    · intro i j
      simpa only [P,Function.comp_apply,sqDist,dist_comm (q j) (p (e i)),h2,mul_comm a 2]
        using crossing (e i) j
    · intro i j ne
      change sqDist (p (e i)) (p (e j)) ≤ a*y
      rcases inside (e i) (e j) (ei.ne ne) with h|h|h <;> nlinarith
  · have hy3 : 3 < y := h3 ▸ hy
    have a3 (i j : Fin 4) (ne : i ≠ j) :
        sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = 3*a := by
      simpa [h3,mul_comm] using anchor i j ne
    obtain ⟨σ,_,h01,h02,h03,h23,pattern⟩ := reindex_ratio_three q ha a3
    let Q := q ∘ σ
    have codes (i j : Fin 4) : sqDist (Q j) (p i)/a=1 ∨
        sqDist (Q j) (p i)/a=3 ∨ sqDist (Q j) (p i)/a=y := by
      change sqDist (q (σ j)) (p i)/a=1 ∨
        sqDist (q (σ j)) (p i)/a=3 ∨ sqDist (q (σ j)) (p i)/a=y
      rcases crossing i (σ j) with h|h|h
      · exact Or.inl (by rw [h,div_self ha.ne'])
      · exact Or.inr (Or.inl (by rw [h,h3,mul_comm a 3,mul_div_cancel_right₀ _ ha.ne']))
      · exact Or.inr (Or.inr (by rw [h,mul_comm a y,mul_div_cancel_right₀ _ ha.ne']))
    rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
    · let N := normalizePlane a
      have norm {u v : Plane} {t : ℝ} (h : sqDist u v = a*t) :
          sqDist (N u) (N v) = t := by
        change sqDist (normalizePlane a u) (normalizePlane a v)=t
        rw [sqDist_normalize a ha.le,h,mul_comm a t,mul_div_cancel_right₀ _ ha.ne']
      have unit {u v : Plane} (h : sqDist u v=a) : sqDist (N u) (N v)=1 :=
        norm (by simpa using h)
      apply unit_rhombus_eight_impossible (N (Q 0)) (N (Q 1)) (N (Q 2)) (N (Q 3))
        (N ∘ p) ((normalizePlane_injective ha).comp pi) hy3
        (unit h01) (unit h02) (unit h12) (unit h03) (unit h13)
        (norm (h23.trans (mul_comm 3 a)))
      · intro i z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        obtain ⟨j,hj⟩ : ∃ j : Fin 4, N (Q j)=z := by
          rcases hz with h|h|h|h
          · exact ⟨0,h.symm⟩
          · exact ⟨1,h.symm⟩
          · exact ⟨2,h.symm⟩
          · exact ⟨3,h.symm⟩
        rw [← hj]
        change sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=1 ∨
          sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=3 ∨
          sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=y
        simp only [sqDist_normalize a ha.le]
        exact codes i j
      · intro i j ne
        change sqDist (normalizePlane a (p i)) (normalizePlane a (p j)) ≤ y
        rw [sqDist_normalize a ha.le]
        apply (div_le_iff₀ ha).mpr
        rcases inside i j ne with h|h|h <;> nlinarith
    · apply centered_eight_impossible (Q 0) (Q 1) (Q 2) (Q 3) p pi ha hy3
        h01 h02 h03 h12 h13 h23
      intro i z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h
      · simpa only [h] using codes i 0
      · simpa only [h] using codes i 1
      · simpa only [h] using codes i 2
      · simpa only [h] using codes i 3
  · apply irrational_ratio_seven_impossible q P ha hx hy _ Pi anchor
      (fun i j => crossing (e i) j) (fun i j ne => inside (e i) (e j) (ei.ne ne))
    left
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
    rw [hr]
    nlinarith
  · apply irrational_ratio_seven_impossible q P ha hx hy _ Pi anchor
      (fun i j => crossing (e i) j) (fun i j ne => inside (e i) (e j) (ei.ne ne))
    right
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
end

-- DiameterSeparation
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram

/- Projection onto a line of slope parameter k. -/
noncomputable def projection (k : ℝ) (p : Plane) : ℝ := p 0 + k*p 1

private noncomputable def X (a b p : Plane) : ℝ :=
  (b 0-a 0)*(p 0-a 0) + (b 1-a 1)*(p 1-a 1)

private noncomputable def Y (a b p : Plane) : ℝ :=
  (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)

private theorem chart_metric (a b p q : Plane) :
    (X a b p-X a b q)^2 + (Y a b p-Y a b q)^2 = sqDist a b * sqDist p q := by
  simp only [X,Y,sqDist_coords]
  ring

private theorem chart_center (a b : Plane) :
    X a b a=0 ∧ Y a b a=0 ∧ X a b b=sqDist a b ∧ Y a b b=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [X,Y,sqDist_coords] <;> ring

private theorem chart_projection (k : ℝ) (a b p : Plane) :
    sqDist a b * (projection k p - projection k a) =
      (projection k b - projection k a)*X a b p +
      (k*(b 0-a 0)-(b 1-a 1))*Y a b p := by
  simp only [X,Y,sqDist_coords,projection]
  ring

private theorem interior_and_side {r x y g h t : ℝ} (hr : 0<r)
    (first : 0<x^2+y^2) (last : 0<(r-x)^2+y^2)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2)
    (proj : r*t = g*x+h*y) (ht : 0<t) (hgt : g<t) :
    0<x ∧ x<r ∧ 0<h*y := by
  have px : 0<r*x := by nlinarith only [first,hi]
  have nx : 0<r*(r-x) := by nlinarith only [last,lo]
  have xpos := (mul_pos_iff_of_pos_left hr).mp px
  have xlt : x<r := by linarith [(mul_pos_iff_of_pos_left hr).mp nx]
  refine ⟨xpos,xlt,?_⟩
  rcases le_total g 0 with hg | hg
  · linarith only [mul_nonpos_of_nonpos_of_nonneg hg xpos.le,proj,mul_pos hr ht]
  · have bound := mul_nonneg hg (sub_nonneg.mpr xlt.le)
    have bigger := mul_pos hr (sub_pos.mpr hgt)
    nlinarith only [bound,bigger,proj]

private theorem convex_horizontal {r x s : ℝ} (hs : 0<s) (hR : s<r) :
    (x-s)^2 < x^2 ∨ (x-s)^2 < (r-x)^2 := by
  by_cases h : s ≤ x
  · left
    nlinarith only [mul_pos hs (show 0<2*x-s by linarith)]
  · right
    nlinarith only [mul_pos (sub_pos.mpr hR) (show 0<r+s-2*x by linarith)]

private theorem upper_lens {r x y s t : ℝ} (hs : 0<s) (hR : s<r) (ht : 0≤t) (hyt : t≤y)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2) :
    (x-s)^2+(y-t)^2 < r^2 := by
  have hh : (y-t)^2 ≤ y^2 := by
    nlinarith only [mul_nonneg ht (show 0≤2*y-t by linarith)]
  rcases convex_horizontal (x:=x) hs hR with h|h <;> linarith

private theorem same_side {r x y s t : ℝ} (hx : 0<x) (hxr : x<r) (hs : 0<s) (hsr : s<r)
    (lo : x^2+y^2 ≤ r^2) (hi : (r-x)^2+y^2 ≤ r^2)
    (lo' : s^2+t^2 ≤ r^2) (hi' : (r-s)^2+t^2 ≤ r^2)
    (sign : 0≤y*t) : (x-s)^2+(y-t)^2 < r^2 := by
  have pos_case {Y T : ℝ} (hY : 0≤Y) (hT : 0≤T)
      (l : x^2+Y^2 ≤ r^2) (u : (r-x)^2+Y^2 ≤ r^2)
      (l' : s^2+T^2 ≤ r^2) (u' : (r-s)^2+T^2 ≤ r^2) :
      (x-s)^2+(Y-T)^2 < r^2 := by
    rcases le_total T Y with h|h
    · exact upper_lens hs hsr hT h l u
    · nlinarith only [upper_lens hx hxr hY h l' u']
  rcases (mul_nonneg_iff.mp sign) with ⟨hy,ht⟩|⟨hy,ht⟩
  · exact pos_case hy ht lo hi lo' hi'
  · have e := pos_case (neg_nonneg.mpr hy) (neg_nonneg.mpr ht)
      (by simpa only [even_two.neg_pow] using lo) (by simpa only [even_two.neg_pow] using hi)
      (by simpa only [even_two.neg_pow] using lo') (by simpa only [even_two.neg_pow] using hi')
    nlinarith only [e]

private theorem lens_bounds (a b p : Plane) (ab : a≠b) (ap : a≠p) (bp : b≠p)
    (da : sqDist a p ≤ sqDist a b) (db : sqDist b p ≤ sqDist a b) :
    let r := sqDist a b
    0<X a b p ∧ X a b p<r ∧ (X a b p)^2+(Y a b p)^2≤r^2 ∧
      (r-X a b p)^2+(Y a b p)^2≤r^2 := by
  dsimp only
  obtain ⟨x0,y0,x1,y1⟩ := chart_center a b
  have hr := sqDist_pos ab
  have m := chart_metric a b a p
  have n := chart_metric a b b p
  rw [x0,y0] at m
  rw [x1,y1] at n
  simp only [zero_sub,even_two.neg_pow] at m n
  have lo : (X a b p)^2+(Y a b p)^2≤(sqDist a b)^2 := by
    rw [m,pow_two]
    exact mul_le_mul_of_nonneg_left da hr.le
  have hi : (sqDist a b-X a b p)^2+(Y a b p)^2≤(sqDist a b)^2 := by
    rw [n,pow_two]
    exact mul_le_mul_of_nonneg_left db hr.le
  have fst : 0<(X a b p)^2+(Y a b p)^2 := by rw [m]; exact mul_pos hr (sqDist_pos ap)
  have snd : 0<(sqDist a b-X a b p)^2+(Y a b p)^2 := by rw [n]; exact mul_pos hr (sqDist_pos bp)
  have px : 0<sqDist a b*X a b p := by nlinarith only [fst,hi]
  have nx : 0<sqDist a b*(sqDist a b-X a b p) := by nlinarith only [snd,lo]
  exact ⟨(mul_pos_iff_of_pos_left hr).mp px,by linarith [(mul_pos_iff_of_pos_left hr).mp nx],lo,hi⟩

private theorem opposite_sides (a b c d : Plane) (ab : a≠b)
    (ac : a≠c) (bc : b≠c) (ad : a≠d) (bd : b≠d) (eq : sqDist c d=sqDist a b)
    (acD : sqDist a c≤ sqDist a b) (bcD : sqDist b c≤ sqDist a b)
    (adD : sqDist a d≤ sqDist a b) (bdD : sqDist b d≤ sqDist a b) :
    Y a b c * Y a b d < 0 := by
  by_contra! pos
  obtain ⟨cx,cX,cl,ch⟩ := lens_bounds a b c ab ac bc acD bcD
  obtain ⟨dx,dX,dl,dh⟩ := lens_bounds a b d ab ad bd adD bdD
  have h := same_side cx cX dx dX cl ch dl dh pos
  rw [chart_metric,eq,pow_two] at h
  exact (lt_irrefl _ h)

/- Two distance-realizing pairs with all four cross distances bounded by the
first pair's distance cannot be strictly separated by a linear projection.
Squaring avoids square roots, and no general-position assumption is needed. -/
theorem separated_pair_shorter (k : ℝ) (a b c d : Plane) (ab : a≠b)
    (ac : projection k a < projection k c) (ad : projection k a < projection k d)
    (bc : projection k b < projection k c) (bd : projection k b < projection k d)
    (acD : sqDist a c ≤ sqDist a b) (adD : sqDist a d ≤ sqDist a b)
    (bcD : sqDist b c ≤ sqDist a b) (bdD : sqDist b d ≤ sqDist a b) :
    sqDist c d < sqDist a b := by
  let R := sqDist a b
  have hr : 0<R := sqDist_pos ab
  obtain ⟨x0,y0,x1,y1⟩ := chart_center a b
  have data (p : Plane) (ha : projection k a < projection k p) (hb : projection k b < projection k p)
      (da : sqDist a p ≤ R) (db : sqDist b p ≤ R) :
      0<X a b p ∧ X a b p<R ∧ 0<(k*(b 0-a 0)-(b 1-a 1))*Y a b p ∧
      (X a b p)^2+(Y a b p)^2 ≤ R^2 ∧ (R-X a b p)^2+(Y a b p)^2 ≤ R^2 := by
    have m := chart_metric a b a p
    have n := chart_metric a b b p
    rw [x0,y0] at m
    rw [x1,y1] at n
    simp only [zero_sub,even_two.neg_pow] at m n
    change (X a b p)^2 + (Y a b p)^2 = R * sqDist a p at m
    change (R-X a b p)^2 + (Y a b p)^2 = R * sqDist b p at n
    have hpa : 0 < sqDist a p := sqDist_pos (fun e => (ne_of_lt ha) (congrArg (projection k) e))
    have hpb : 0 < sqDist b p := sqDist_pos (fun e => (ne_of_lt hb) (congrArg (projection k) e))
    have lo : (X a b p)^2 + (Y a b p)^2 ≤ R^2 := by
      nlinarith only [m,mul_nonneg hr.le (sub_nonneg.mpr da)]
    have hi : (R-X a b p)^2 + (Y a b p)^2 ≤ R^2 := by
      nlinarith only [n,mul_nonneg hr.le (sub_nonneg.mpr db)]
    obtain ⟨p1,p2,p3⟩ := interior_and_side hr
      (by rw [m]; exact mul_pos hr hpa) (by rw [n]; exact mul_pos hr hpb) lo hi
      (chart_projection k a b p) (sub_pos.mpr ha) (sub_lt_sub_right hb _)
    exact ⟨p1,p2,p3,lo,hi⟩
  obtain ⟨cx,cX,cY,cl,ch⟩ := data c ac bc acD bcD
  obtain ⟨dx,dX,dY,dl,dh⟩ := data d ad bd adD bdD
  have sign : 0<Y a b c*Y a b d := by
    rcases (mul_pos_iff.mp cY) with ⟨hc,hy⟩|⟨hc,hy⟩ <;>
      rcases (mul_pos_iff.mp dY) with ⟨hd,hz⟩|⟨hd,hz⟩
    · exact mul_pos hy hz
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg hy hz
  have bound := same_side cx cX dx dX cl ch dl dh sign.le
  rw [chart_metric] at bound
  change R * sqDist c d < R^2 at bound
  rw [pow_two] at bound
  exact (mul_lt_mul_iff_right₀ hr).mp bound

/- No diameter edge can be disjoint from a triangle of diameter edges.
Each edge of the triangle would have its endpoints on opposite sides of
the line through the other diameter, which three vertices cannot satisfy. -/
theorem no_diameter_triangle_outside_edge (A : Finset Plane) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y ≤ D)
    (a b : Plane) (t : Fin 3 → Plane) (ha : a∈A) (hb : b∈A)
    (ht : ∀ i, t i∈A) (ab : a≠b) (ad : sqDist a b=D)
    (disja : ∀ i, a≠t i) (disjb : ∀ i, b≠t i)
    (tri : ∀ i j, i≠j → sqDist (t i) (t j)=D) : False := by
  have h (i j : Fin 3) (ne : i≠j) : Y a b (t i)*Y a b (t j)<0 := by
    apply opposite_sides a b (t i) (t j) ab (disja i) (disjb i) (disja j) (disjb j)
    · exact (tri i j ne).trans ad.symm
    all_goals rw [ad]; exact bound _ (by assumption) _ (ht _)
  have neg01 := h 0 1 (by decide)
  have neg12 := h 1 2 (by decide)
  have neg02 := h 0 2 (by decide)
  have pos := mul_pos_of_neg_of_neg neg01 neg12
  have nn := mul_nonpos_of_nonpos_of_nonneg neg02.le (sq_nonneg (Y a b (t 1)))
  nlinarith only [pos,nn]

end Erdos132.DiameterSeparation
end

-- EightDiameterSplit
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset

/- A finite planar set has a projection with distinct values on all sites;
each pair with distinct second coordinates rules out just one slope. -/
theorem exists_injective_projection (A : Finset Plane) :
    ∃ k : ℝ, Set.InjOn (projection k) (A : Set Plane) := by
  classical
  let bad := (A ×ˢ A).image (fun t => (t.2 0-t.1 0)/(t.1 1-t.2 1))
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset bad
  refine ⟨k,?_⟩
  intro p hp q hq he
  change p 0+k*p 1 = q 0+k*q 1 at he
  have eqy : p 1=q 1 := by
    by_contra ne
    have hdiv : k=(q 0-p 0)/(p 1-q 1) := (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by linarith)
    exact hk (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,hdiv.symm⟩)
  ext i
  fin_cases i
  · change p 0=q 0
    rw [eqy] at he
    exact add_right_cancel he
  · exact eqy

/- List an arbitrary finite set in strictly increasing projected order. -/
theorem ordered_sites (A : Finset Plane) {n : ℕ} (hcard : A.card=n) :
    ∃ (k : ℝ) (p : Fin n → Plane), StrictMono (projection k ∘ p) ∧
      (∀ i, p i ∈ A) ∧ (∀ z ∈ A, ∃ i, p i=z) := by
  classical
  obtain ⟨k,hi⟩ := exists_injective_projection A
  let S := A.image (projection k)
  have c : S.card=n := (card_image_of_injOn hi).trans hcard
  let e := S.orderIsoOfFin c
  have pre (i : Fin n) : ∃ z ∈ A, projection k z=(e i).val := mem_image.mp (e i).property
  choose p hm hp using pre
  have mono : StrictMono (projection k ∘ p) := by
    intro i j h
    change projection k (p i) < projection k (p j)
    rw [hp,hp]
    exact e.strictMono h
  refine ⟨k,p,mono,hm,?_⟩
  intro z hz
  let t : S := ⟨projection k z,mem_image_of_mem _ hz⟩
  obtain ⟨i,he⟩ := e.surjective t
  exact ⟨i,hi (hm i) hz ((hp i).trans (congrArg Subtype.val he))⟩

/- A set of eight sites always splits into two sets of four such that the
first contains no pair at the bounding diameter. The rows need not be in
increasing order after selecting which half avoids the diameter. -/
theorem eight_diameter_split (A : Finset Plane) (hcard : A.card=8) (D : ℝ)
    (bound : ∀ z ∈ A, ∀ w ∈ A, sqDist z w ≤ D) :
    ∃ q p : Fin 4 → Plane, Function.Injective q ∧ Function.Injective p ∧
      (∀ i, q i ∈ A) ∧ (∀ i, p i ∈ A) ∧ (∀ i j, q i ≠ p j) ∧
      (∀ z ∈ A, (∃ i, q i=z) ∨ (∃ j, p j=z)) ∧
      (∀ i j, i ≠ j → sqDist (q i) (q j)<D) := by
  classical
  obtain ⟨k,f,mono,mem,allSites⟩ := ordered_sites A hcard
  let left (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
  let right (i : Fin 4) : Fin 8 := ⟨i.val+4,by omega⟩
  let lo := f ∘ left
  let hi := f ∘ right
  have fi : Function.Injective f := fun _ _ h => mono.injective (congrArg (projection k) h)
  have left_inj : Function.Injective left := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin 8 => z.val) h)
  have li : Function.Injective lo := fi.comp left_inj
  have ri : Function.Injective hi := by
    intro i j h
    have h' := congrArg Fin.val (fi h)
    change i.val+4=j.val+4 at h'
    exact Fin.ext (by omega)
  have sep (i j : Fin 4) : projection k (lo i) < projection k (hi j) := by
    apply mono
    change i.val<j.val+4
    omega
  have cover (z : Plane) (hz : z∈A) : (∃ i,lo i=z) ∨ (∃ j,hi j=z) := by
    obtain ⟨i,hi'⟩ := allSites z hz
    by_cases h : i.val<4
    · left
      exact ⟨⟨i.val,h⟩,hi'⟩
    · right
      let j : Fin 4 := ⟨i.val-4,by omega⟩
      have eq : right j=i := Fin.ext (by change (i.val-4)+4=i.val; omega)
      exact ⟨j,(congrArg f eq).trans hi'⟩
  have disj (i j : Fin 4) : lo i≠hi j := fun h => (ne_of_lt (sep i j)) (congrArg _ h)
  by_cases good : ∀ i j : Fin 4, i≠j → sqDist (lo i) (lo j)<D
  · exact ⟨lo,hi,li,ri,fun i => mem _,fun i => mem _,disj,cover,good⟩
  · push Not at good
    obtain ⟨i,j,ne,lb⟩ := good
    have eq : sqDist (lo i) (lo j)=D := le_antisymm (bound _ (mem _) _ (mem _)) lb
    refine ⟨hi,lo,ri,li,fun i => mem _,fun i => mem _,fun i j => (disj j i).symm,
      fun z hz => (cover z hz).symm,?_⟩
    intro s t _
    rw [← eq]
    apply separated_pair_shorter k _ _ _ _ (li.ne ne) (sep i s) (sep i t) (sep j s) (sep j t)
    all_goals rw [eq]; exact bound _ (mem _) _ (mem _)

end Erdos132.DiameterSeparation
end

-- EightThreeDistances
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Erdos132.Seven Finset

/- A set of eight arbitrary sites in the plane cannot have all its
positive squared distances among three prescribed positive values. -/
theorem eight_three_distances_impossible (A : Finset Plane) (hcard : A.card=8)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (distances : ∀ z ∈ A, ∀ w ∈ A, z≠w →
      sqDist z w=a ∨ sqDist z w=b ∨ sqDist z w=D) : False := by
  have bound (z : Plane) (hz : z∈A) (w : Plane) (hw : w∈A) : sqDist z w≤D := by
    by_cases eq : z=w
    · subst w
      simp only [sqDist,dist_self,zero_pow (by decide : (2:ℕ)≠0)]
      linarith
    · rcases distances _ hz _ hw eq with h|h|h <;> linarith
  obtain ⟨q,p,qi,pi,qm,pm,apart,_,avoid⟩ := eight_diameter_split A hcard D bound
  apply four_anchor_eight_impossible q p (a:=a) (x:=b/a) (y:=D/a) ha
    ((one_lt_div ha).mpr hab) ((div_lt_div_iff_of_pos_right ha).mpr hbD) pi
  · intro i j ij
    rw [mul_div_cancel₀ _ ha.ne']
    rcases distances _ (qm i) _ (qm j) (qi.ne ij) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((ne_of_lt (avoid i j ij)) h).elim
  · intro i j
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
    exact distances _ (qm j) _ (pm i) (apart j i)
  · intro i j ij
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
    exact distances _ (pm i) _ (pm j) (pi.ne ij)

end Erdos132.DiameterSeparation
end

-- IncidenceBudget
section
namespace Erdos132.IncidenceBudget
open Finset

variable {ι α : Type*} [DecidableEq α]

/- The excess incidence count is at most the sum of the pairwise overlap budgets.
The index type allows several sets to be tracked independently. -/
theorem sum_card_le_union_add (I : Finset ι) (B : ι → Finset α) (r : ℕ)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ r) :
    ∑ i ∈ I, (B i).card ≤ (I.biUnion B).card + r * I.card.choose 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ r := by
      intro i hi j hj
      exact overlap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have haI : ∀ i ∈ I, (B a ∩ B i).card ≤ r := by
      intro i hi
      exact overlap a (mem_insert_self ..) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have inter_bound : (B a ∩ I.biUnion B).card ≤ r * I.card := by
      rw [Finset.inter_biUnion]
      calc
        _ ≤ ∑ i ∈ I, (B a ∩ B i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, r := Finset.sum_le_sum haI
        _ = _ := by simp [Nat.mul_comm]
    have union_id := card_union_add_card_inter (B a) (I.biUnion B)
    have old := ih hI
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha,
      Nat.choose_succ_succ' I.card 1, Nat.choose_one_right, Nat.mul_add]
    change _ ≤ (B a ∪ I.biUnion B).card + (r * I.card + r * I.card.choose 2)
    omega

/- In particular, if distinct sets meet in at most two points, their total
incidence count costs at most two extra incidences per unordered pair of indices. -/
theorem sum_card_le_ambient_add_twice_choose (A : Finset α) (I : Finset ι)
    (B : ι → Finset α) (sub : ∀ i ∈ I, B i ⊆ A)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ 2) :
    ∑ i ∈ I, (B i).card ≤ A.card + 2 * I.card.choose 2 := by
  apply (sum_card_le_union_add I B 2 overlap).trans
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.biUnion_subset.mpr sub)) _

end Erdos132.IncidenceBudget
end

-- CircleIncidence
section
namespace Erdos132.CircleIncidence
open Finset EuclideanGeometry
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def sitesOn (A : Finset Plane) (C : Sphere Plane) : Finset Plane :=
  A.filter fun x => x ∈ C

/- Two distinct bundled circles share at most two sites; concentric circles
with different radii are also allowed. -/
theorem overlap_le_two (A : Finset Plane) {C D : Sphere Plane} (hne : C ≠ D) :
    (sitesOn A C ∩ sitesOn A D).card ≤ 2 := by
  classical
  let F := sitesOn A C ∩ sitesOn A D
  change F.card ≤ 2
  by_cases h : F.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have onBoth {p : Plane} (hp : p ∈ F) : p ∈ C ∧ p ∈ D := by
    obtain ⟨hC,hD⟩ := mem_inter.mp hp
    exact ⟨(mem_filter.mp hC).2,(mem_filter.mp hD).2⟩
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  apply (card_le_card (t := {p,q}) ?_).trans card_le_two
  intro y hy
  simpa only [mem_insert, mem_singleton] using
    (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hdim hne hpq
      (onBoth hp).1 (onBoth hq).1 (onBoth hy).1
      (onBoth hp).2 (onBoth hq).2 (onBoth hy).2)

/- The planar point–circle incidence estimate applies to circles with
varying centers and radii, including concentric circles. -/
theorem total_incidence_le (A : Finset Plane) (circles : Finset (Sphere Plane)) :
    ∑ C ∈ circles, (sitesOn A C).card ≤ A.card + 2 * circles.card.choose 2 := by
  apply IncidenceBudget.sum_card_le_ambient_add_twice_choose A circles (sitesOn A)
  · exact fun _ _ => filter_subset _ _
  · exact fun _ _ _ _ h => overlap_le_two A h

/- Indexed circle families need only be distinct on the finite index set. -/
theorem total_indexed_incidence_le {ι : Type*} (A : Finset Plane) (I : Finset ι)
    (C : ι → Sphere Plane) (distinct : Set.InjOn C (I : Set ι)) :
    ∑ i ∈ I, (sitesOn A (C i)).card ≤ A.card + 2 * I.card.choose 2 := by
  apply IncidenceBudget.sum_card_le_ambient_add_twice_choose A I (fun i => sitesOn A (C i))
  · exact fun _ _ => filter_subset _ _
  · exact fun _ hi _ hj hij => overlap_le_two A (fun h => hij (distinct hi hj h))

end Erdos132.CircleIncidence
end

-- DistanceRows
section
namespace Erdos132.DistanceRows
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped BigOperators

/- Write a row of the squared-distance matrix in terms of the first
and second coordinate moments of the common finite set. -/
theorem row_sum (A : Finset Plane) (p : Plane) :
    (∑ z ∈ A, sqDist p z) =
      (A.card : ℝ) * (p 0 ^ 2 + p 1 ^ 2) -
      2 * p 0 * (∑ z ∈ A, z 0) - 2 * p 1 * (∑ z ∈ A, z 1) +
      ∑ z ∈ A, (z 0 ^ 2 + z 1 ^ 2) := by
  calc
    _ = ∑ z ∈ A, ((p 0 ^ 2 + p 1 ^ 2) -
        2 * p 0 * z 0 - 2 * p 1 * z 1 + (z 0 ^ 2 + z 1 ^ 2)) := by
      apply sum_congr rfl
      intro z _
      rw [sqDist_coords]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

/- Equal sums of squared distances put all sites on the circle about
their centroid. The circle may have radius zero for a singleton. -/
theorem on_circle_of_constant_rows (A : Finset Plane) (hA : A.Nonempty)
    (rows : ∀ p ∈ A, ∀ q ∈ A, (∑ z ∈ A, sqDist p z) = ∑ z ∈ A, sqDist q z) :
    ∃ C : Sphere Plane, ∀ p ∈ A, p ∈ C := by
  obtain ⟨q,hq⟩ := hA
  let n : ℝ := A.card
  have hn : 0 < n := by
    change 0 < (A.card : ℝ)
    exact_mod_cast (card_pos.mpr (show A.Nonempty from ⟨q,hq⟩))
  let c : Plane := WithLp.toLp 2 (fun i : Fin 2 => (∑ z ∈ A, z i) / n)
  have moments (i : Fin 2) : (∑ z ∈ A, z i) = n * c i := by
    change (∑ z ∈ A, z i) = n * ((∑ z ∈ A, z i) / n)
    field_simp
  refine ⟨⟨c, dist q c⟩, ?_⟩
  intro p hp
  change dist p c = dist q c
  have h := rows p hp q hq
  rw [row_sum A p, row_sum A q, moments 0, moments 1] at h
  change n * _ - _ - _ + _ = n * _ - _ - _ + _ at h
  have delta : n * (sqDist p c - sqDist q c) = 0 := by
    rw [sqDist_coords, sqDist_coords]
    linear_combination h
  have equal := (mul_eq_zero.mp delta).resolve_left hn.ne'
  unfold sqDist at equal
  exact (sq_eq_sq₀ (show 0 ≤ dist p c from dist_nonneg)
    (show 0 ≤ dist q c from dist_nonneg)).mp (sub_eq_zero.mp equal)

/- Two circles containing the same three distinct sites coincide. -/
theorem circle_eq_of_common_set (A : Finset Plane) (hA : 3 ≤ A.card)
    (C D : Sphere Plane) (hC : ∀ p ∈ A, p ∈ C) (hD : ∀ p ∈ A, p ∈ D) : C = D := by
  classical
  by_contra ne
  have overlap := Erdos132.CircleIncidence.overlap_le_two A ne
  have sub : A ⊆ Erdos132.CircleIncidence.sitesOn A C ∩
      Erdos132.CircleIncidence.sitesOn A D := by
    exact fun p hp => mem_inter.mpr
      ⟨mem_filter.mpr ⟨hp,hC p hp⟩,mem_filter.mpr ⟨hp,hD p hp⟩⟩
  have := card_le_card sub
  omega

end Erdos132.DistanceRows
end

-- SevenSpanningRows
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped Classical

set_option maxHeartbeats 1200000 in
/- Seven sites at three distances, all incident to diameters, see two
partners at each distance. Their squared-distance row sums are constant. -/
theorem seven_spanning_row_profile (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D)
    (diam : ∀ x ∈ A, ∃ y ∈ A, dist x y=D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    ∀ x ∈ A, (A.filter (fun y => dist x y=a)).card=2 ∧
      (A.filter (fun y => dist x y=b)).card=2 ∧ (A.filter (fun y => dist x y=D)).card=2 ∧
      (∑ y ∈ A, sqDist x y)=2*(a^2+b^2+D^2) := by
  classical
  let row (x : Plane) (s : ℝ) := A.filter (fun y => dist x y=s)
  have hD := (ha.trans hab).trans hbD
  have abD := hab.trans hbD
  have small (x : Plane) (hx : x∈A) (s : ℝ) (hs : s<D) : (row x s).card≤2 := by
    obtain ⟨z,hz,hxz⟩ := diam x hx
    have sup := Erdos132.DiameterArc.support_chart_of_diameter A x z D hD hxz (fun y hy => upper y hy z hz)
    apply le_trans _ (Erdos132.DiameterArc.diameter_fiber_of_support_chart A x s D hs upper sup)
    apply card_le_card
    intro y hy
    have h := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.1,h.2,diam _ h.1⟩
  have disj (x : Plane) (r s : ℝ) (ne : r≠s) : Disjoint (row x r) (row x s) := by
    exact disjoint_left.mpr (fun _ hr hs => ne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2))
  have partition (x : Plane) (hx : x∈A) : A.erase x=row x a ∪ row x b ∪ row x D := by
    ext y
    simp only [row,mem_erase,mem_union,mem_filter]
    constructor
    · rintro ⟨hyx,hy⟩
      rcases spec x hx y hy hyx.symm with h|h|h
      · exact Or.inl (Or.inl ⟨hy,h⟩)
      · exact Or.inl (Or.inr ⟨hy,h⟩)
      · exact Or.inr ⟨hy,h⟩
    · rintro ((⟨hy,h⟩|⟨hy,h⟩)|⟨hy,h⟩) <;> refine ⟨?_,hy⟩ <;> rintro rfl <;>
        rw [dist_self] at h <;> linarith
  have split (x : Plane) (hx : x∈A) : (row x a).card+(row x b).card+(row x D).card=6 := by
    have h := congrArg Finset.card (partition x hx)
    rw [card_erase_of_mem hx,hn,card_union_of_disjoint
      (disjoint_union_left.mpr ⟨disj x a D abD.ne,disj x b D hbD.ne⟩),
      card_union_of_disjoint (disj x a b hab.ne)] at h
    exact h.symm
  have lower (x : Plane) (hx : x∈A) : 2≤(row x D).card := by
    have h₁ := small x hx a abD
    have h₂ := small x hx b hbD
    have h₃ := split x hx
    omega
  let E := A.offDiag.filter (fun p => dist p.1 p.2=D)
  have total : (∑ x ∈ A, (row x D).card) ≤ 14 := calc
    _ ≤ ∑ x ∈ A, (E.filter (fun p => p.1=x)).card := by
      apply sum_le_sum
      intro x hx
      apply card_le_card_of_injOn (fun y : Plane => (x,y))
      · intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        have hxy : x≠y := by rintro rfl; rw [dist_self] at he; linarith
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,he⟩,rfl⟩
      · intro y _ z _ he
        exact congrArg Prod.snd he
    _ = E.card := (card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)).symm
    _ ≤ 14 := by simpa only [hn] using Erdos132.DiameterArc.diameter_edges A D hD upper
  have rowWeight (x : Plane) (s : ℝ) :
      (∑ y ∈ row x s, sqDist x y)=((row x s).card : ℝ)*s^2 := calc
    _ = ∑ _y ∈ row x s, s^2 := by
      apply sum_congr rfl
      intro y hy
      rw [sqDist,(mem_filter.mp hy).2]
    _ = _ := by simp
  intro x hx
  have others : 12 ≤ ∑ y ∈ A.erase x, (row y D).card := calc
    12 = ∑ _y ∈ A.erase x, 2 := by simp [card_erase_of_mem hx,hn]
    _ ≤ _ := sum_le_sum (fun y hy => lower y (mem_of_mem_erase hy))
  have eraseTotal := sum_erase_add A (fun y => (row y D).card) hx
  have hL := lower x hx
  have hC : (row x D).card=2 := by omega
  have hA := small x hx a abD
  have hB := small x hx b hbD
  have hS := split x hx
  have hra : (row x a).card=2 := by omega
  have hrb : (row x b).card=2 := by omega
  refine ⟨hra,hrb,hC,?_⟩
  rw [← sum_erase_add A (fun y => sqDist x y) hx,partition x hx,
    sum_union (disjoint_union_left.mpr ⟨disj x a D abD.ne,disj x b D hbD.ne⟩),
    sum_union (disj x a b hab.ne),rowWeight,rowWeight,rowWeight,hra,hrb,hC]
  simp [sqDist] <;> ring

/- A diameter-spanning seven-site set with three distances is concyclic. -/
theorem seven_spanning_circle (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) (diam : ∀ x ∈ A, ∃ y ∈ A, dist x y=D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    ∃ C : Sphere Plane, ∀ x ∈ A, x∈C := by
  have rows := seven_spanning_row_profile A hn ha hab hbD upper diam spec
  apply Erdos132.DistanceRows.on_circle_of_constant_rows A (card_pos.mp (by omega))
  intro p hp q hq
  exact (rows p hp).2.2.2.trans (rows q hq).2.2.2.symm

end Erdos132.DiameterSeparation
end

-- SevenCenteredTwelve
section
namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

private def centeredShort (i j k : Fin 3) : Fin 21 → Bool :=
  ![true,true,true,true,true,true,false,false,
    decide (i≠0),decide (j≠0),decide (k≠0),false,
    decide (i≠1),decide (j≠1),decide (k≠1),
    decide (i≠2),decide (j≠2),decide (k≠2),false,false,false]

set_option maxRecDepth 4096 in
private theorem centered_short_count :
    ∀ i j k : Fin 3, (univ.filter (fun e : Fin 21 => centeredShort i j k e=true)).card=12 := by
  decide

set_option maxHeartbeats 1200000 in
/- Six center spokes and two further short edges to each of the three
extensions give twelve distinct unordered pairs at the shortest length. -/
theorem centered_seven_short (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (h01 : sqDist (p 0) (p 1)=a) (h02 : sqDist (p 0) (p 2)=a) (h03 : sqDist (p 0) (p 3)=a)
    (h12 : sqDist (p 1) (p 2)=3*a) (h13 : sqDist (p 1) (p 3)=3*a)
    (h23 : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    12 ≤ pairMultiplicity A (Real.sqrt a) := by
  classical
  have get (i j : Fin 7) (ne : i≠j) : sqDist (p i) (p j)/a=1 ∨
      sqDist (p i) (p j)/a=3 ∨ sqDist (p i) (p j)/a=y := by
    rcases lengths i j ne with h|h|h
    · exact Or.inl (by rw [h,div_self ha.ne'])
    · exact Or.inr (Or.inl (by rw [h,mul_div_cancel_right₀ _ ha.ne']))
    · exact Or.inr (Or.inr (by rw [h,mul_comm a y,mul_div_cancel_right₀ _ ha.ne']))
  have unit {z w : Plane} (h : sqDist z w/a=1) : sqDist z w=a := by
    simpa only [one_mul] using (div_eq_iff ha.ne').mp h
  have classify (n : Fin 7) (h0 : 0≠n) (h1 : 1≠n) (h2 : 2≠n) (h3 : 3≠n) :
      ∃ i : Fin 3, sqDist (p 0) (p n)=a ∧ (i≠0 → sqDist (p 1) (p n)=a) ∧
        (i≠1 → sqDist (p 2) (p n)=a) ∧ (i≠2 → sqDist (p 3) (p n)=a) := by
    have hm := scaled_centered_triangle_moments (p 0) (p 1) (p 2) (p 3) (p n) ha
      h01 h02 h03 h12 h13 h23
    obtain ⟨hc,_,hh⟩ := centered_triangle_code y _ _ _ _ hy
      (get 0 n h0) (get 1 n h1) (get 2 n h2) (get 3 n h3) hm.1 hm.2
    rcases hh with ⟨x,z,_⟩|⟨x,_,w⟩|⟨_,z,w⟩
    · exact ⟨2,unit hc,fun _ => unit x,fun _ => unit z,fun bad => (bad rfl).elim⟩
    · exact ⟨1,unit hc,fun _ => unit x,fun bad => (bad rfl).elim,fun _ => unit w⟩
    · exact ⟨0,unit hc,fun bad => (bad rfl).elim,fun _ => unit z,fun _ => unit w⟩
  obtain ⟨i,c4,u4,v4,w4⟩ := classify 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨j,c5,u5,v5,w5⟩ := classify 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨k,c6,u6,v6,w6⟩ := classify 6 (by decide) (by decide) (by decide) (by decide)
  have realdist {x z : Plane} (h : sqDist x z=a) : dist x z=Real.sqrt a := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt h
  rw [SevenBridge.pairMultiplicity_eq_edge_count A p hp hr,← centered_short_count i j k]
  apply card_le_card
  intro e he
  have h := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _,realdist ?_⟩
  fin_cases e <;> first
    | exact h01 | exact h02 | exact h03 | exact c4 | exact c5 | exact c6
    | exact u4 (of_decide_eq_true h) | exact u5 (of_decide_eq_true h) | exact u6 (of_decide_eq_true h)
    | exact v4 (of_decide_eq_true h) | exact v5 (of_decide_eq_true h) | exact v6 (of_decide_eq_true h)
    | exact w4 (of_decide_eq_true h) | exact w5 (of_decide_eq_true h) | exact w6 (of_decide_eq_true h)
    | exact (Bool.noConfusion h)

end Erdos132.Seven
end

-- SevenAnchorTwelve
section
namespace Erdos132.Seven
open Finset Erdos132.PlanarGram Erdos132.FiveColors
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

set_option maxHeartbeats 1400000 in
/- Any seven-site three-distance configuration with four sites avoiding the
largest distance realizes its shortest distance at least twelve times. -/
theorem four_anchor_seven_short (A : Finset Plane) (hn : A.card=7)
    (q : Fin 4 → Plane) (qi : Function.Injective q) (qmem : ∀ i, q i∈A)
    {s x y : ℝ} (hs : 0<s) (hx : 1<x) (hy : x<y)
    (anchor : ∀ i k, i≠k → sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=s*x)
    (sqLengths : ∀ u v, u∈A → v∈A → u≠v →
      sqDist u v=s ∨ sqDist u v=s*x ∨ sqDist u v=s*y) :
    12≤pairMultiplicity A (Real.sqrt s) := by
  classical
  obtain ⟨E,Ecard,p,pi,pr,disj,cover⟩ := seven_anchor_partition A hn q qi qmem
  have pmem (i : Fin 3) : p i∈A := (cover _).mpr (Or.inr ⟨i,rfl⟩)
  have cross (i : Fin 3) (k : Fin 4) :=
    sqLengths (q k) (p i) (qmem k) (pmem i) (disj k i)
  have inside (i k : Fin 3) (ne : i≠k) :=
    sqLengths (p i) (p k) (pmem i) (pmem k) (pi.ne ne)
  let lab (i k : Fin 4) : Bool := decide (sqDist (q i) (q k)≠s)
  have labels (i k : Fin 4) (ne : i≠k) :
      sqDist (q i) (q k)=s*weight (lab i k) x := by
    rcases anchor i k ne with h|h
    · simp [lab,h,weight]
    · have hne : sqDist (q i) (q k)≠s := by rw [h]; nlinarith
      simp [lab,hne,weight,h]
  rcases four_anchor_ratios q lab hs hx labels with h2|h3|hr|hg
  · exfalso
    have h2y : 2<y := h2 ▸ hy
    apply ratio_two_seven_impossible q p hs h2y pi
    · intro i k ne
      simpa [h2,mul_comm] using anchor i k ne
    · intro i k
      have h := cross i k
      simpa only [sqDist,dist_comm (q k) (p i),h2,mul_comm s 2] using h
    · intro i k ne
      rcases inside i k ne with h|h|h <;> nlinarith
  · have h3y : 3<y := h3 ▸ hy
    have a3 (i k : Fin 4) (ne : i≠k) :
        sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=3*s := by
      simpa [h3,mul_comm] using anchor i k ne
    obtain ⟨σ,si,h01,h02,h03,h23,pattern⟩ := reindex_ratio_three q hs a3
    let Q := q ∘ σ
    have Qi := qi.comp si
    have Qm (i : Fin 4) : Q i∈A := qmem _
    have Qdisj (i : Fin 4) (j : Fin 3) : Q i≠p j := disj _ _
    have σsurj : Function.Surjective σ := Finite.surjective_of_injective si
    have Qcover (z : Plane) : z∈A ↔ (∃ i, Q i=z) ∨ (∃ i, p i=z) := by
      rw [cover]
      constructor
      · rintro (⟨i,hi⟩|h)
        · obtain ⟨j,hj⟩ := σsurj i
          exact Or.inl ⟨j,by change q (σ j)=z; rwa [hj]⟩
        · exact Or.inr h
      · rintro (⟨i,hi⟩|h)
        · exact Or.inl ⟨σ i,hi⟩
        · exact Or.inr h
    let F : Fin 7 → Plane := Fin.append Q p
    have Fi : Function.Injective F := seven_join_injective Q p Qi pi Qdisj
    have Fr (z : Plane) : z∈A ↔ ∃ i, F i=z :=
      (Qcover z).trans (seven_join_range Q p z).symm
    have Fm (i : Fin 7) : F i∈A := (Fr _).mpr ⟨i,rfl⟩
    have Fl (i k : Fin 7) (ne : i≠k) :
        sqDist (F i) (F k)=s ∨ sqDist (F i) (F k)=3*s ∨ sqDist (F i) (F k)=s*y := by
      simpa [h3,mul_comm s 3] using sqLengths _ _ (Fm i) (Fm k) (Fi.ne ne)
    rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
    · exact (rhombus_seven_counts A F Fi Fr hs h3y h01 h02 h12 h03 h13 h23 Fl).1.ge
    · exact centered_seven_short A F Fi Fr hs h3y h01 h02 h03 h12 h13 h23 Fl
  · exfalso
    apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    left
    have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    rw [hr]
    nlinarith
  · exfalso
    apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    right
    have h := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
end

-- SixRamsey
section
namespace Erdos132.DiameterSeparation

private def fiveColors (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private theorem triple_agrees (f : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i≠j ∧ i≠k ∧ j≠k ∧ f i=f j ∧ f i=f k := by
  have tab : ∀ a b c d e : Bool, ∃ i j k : Fin 5,
      i≠j ∧ i≠k ∧ j≠k ∧ fiveColors a b c d e i = fiveColors a b c d e j ∧
        fiveColors a b c d e i = fiveColors a b c d e k := by decide
  have lookup : ∀ i : Fin 5, fiveColors (f 0) (f 1) (f 2) (f 3) (f 4) i=f i := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  obtain ⟨i,j,k,ij,ik,jk,h₁,h₂⟩ := tab (f 0) (f 1) (f 2) (f 3) (f 4)
  exact ⟨i,j,k,ij,ik,jk,((lookup i).symm.trans h₁).trans (lookup j),
    ((lookup i).symm.trans h₂).trans (lookup k)⟩

/- The six-vertex Ramsey lemma in a form that accepts any of the three
forward adjacencies on a triple. Symmetry of the input relation is unnecessary. -/
theorem ramsey_six (E : Fin 6 → Fin 6 → Prop) [DecidableRel E] :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧
      ((E i j ∧ E i k ∧ E j k) ∨ (¬E i j ∧ ¬E i k ∧ ¬E j k)) := by
  let f (i : Fin 5) := decide (E 0 i.succ)
  obtain ⟨a,b,c,ab,ac,bc,hb,hc⟩ := triple_agrees f
  have ab' : a.succ≠b.succ := fun h => ab (Fin.succ_inj.mp h)
  have ac' : a.succ≠c.succ := fun h => ac (Fin.succ_inj.mp h)
  have bc' : b.succ≠c.succ := fun h => bc (Fin.succ_inj.mp h)
  have left (i : Fin 5) : (0 : Fin 6)≠i.succ := (Fin.succ_ne_zero i).symm
  by_cases h0 : E 0 a.succ
  · have fa : f a=true := decide_eq_true h0
    have hB : E 0 b.succ := of_decide_eq_true (hb.symm.trans fa)
    have hC : E 0 c.succ := of_decide_eq_true (hc.symm.trans fa)
    by_cases h1 : E a.succ b.succ
    · exact ⟨0,_,_,left a,left b,ab',Or.inl ⟨h0,hB,h1⟩⟩
    by_cases h2 : E a.succ c.succ
    · exact ⟨0,_,_,left a,left c,ac',Or.inl ⟨h0,hC,h2⟩⟩
    by_cases h3 : E b.succ c.succ
    · exact ⟨0,_,_,left b,left c,bc',Or.inl ⟨hB,hC,h3⟩⟩
    exact ⟨_,_,_,ab',ac',bc',Or.inr ⟨h1,h2,h3⟩⟩
  · have fa : f a=false := decide_eq_false h0
    have hB : ¬ E 0 b.succ := of_decide_eq_false (hb.symm.trans fa)
    have hC : ¬ E 0 c.succ := of_decide_eq_false (hc.symm.trans fa)
    by_cases h1 : E a.succ b.succ
    · by_cases h2 : E a.succ c.succ
      · by_cases h3 : E b.succ c.succ
        · exact ⟨_,_,_,ab',ac',bc',Or.inl ⟨h1,h2,h3⟩⟩
        · exact ⟨0,_,_,left b,left c,bc',Or.inr ⟨hB,hC,h3⟩⟩
      · exact ⟨0,_,_,left a,left c,ac',Or.inr ⟨h0,hC,h2⟩⟩
    · exact ⟨0,_,_,left a,left b,ab',Or.inr ⟨h0,hB,h1⟩⟩

end Erdos132.DiameterSeparation
end

-- SixRamseyComplement
section
namespace Erdos132.DiameterSeparation

/- Three distinct indices among six leave another three distinct indices. -/
private theorem complement_three :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k → ∃ a b c : Fin 6,
      a≠b ∧ a≠c ∧ b≠c ∧
      (a≠i ∧ a≠j ∧ a≠k) ∧ (b≠i ∧ b≠j ∧ b≠k) ∧ (c≠i ∧ c≠j ∧ c≠k) := by
  decide

/- If no edge is disjoint from a triangle, six vertices contain an
independent triple. For a seven-site diameter graph with an isolated
vertex, the triple together with the isolated site gives four anchors. -/
theorem independent_triple_of_triangle_hits_edges (E : Fin 6 → Fin 6 → Prop) [DecidableRel E]
    (hits : ∀ i j k a b : Fin 6, i≠j → i≠k → j≠k →
      E i j → E i k → E j k → a≠b →
      (a≠i ∧ a≠j ∧ a≠k) → (b≠i ∧ b≠j ∧ b≠k) → ¬ E a b) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧ ¬E i j ∧ ¬E i k ∧ ¬E j k := by
  obtain ⟨i,j,k,ij,ik,jk,tri|ind⟩ := ramsey_six E
  · obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := complement_three i j k ij ik jk
    obtain ⟨t₁,t₂,t₃⟩ := tri
    have h := fun a b => hits i j k a b ij ik jk t₁ t₂ t₃
    exact ⟨a,b,c,ab,ac,bc,h _ _ ab ha hb,h _ _ ac ha hc,h _ _ bc hb hc⟩
  · exact ⟨i,j,k,ij,ik,jk,ind⟩

end Erdos132.DiameterSeparation
end

-- SevenIsolatedAnchors
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset

private theorem sqDist_flip (a b : Plane) : sqDist a b=sqDist b a := by
  simp only [sqDist,dist_comm a b]

/- Any six sites have three whose mutual distances are strictly below a common
upper bound. A diameter triangle, if present, rules out all edges in its complement. -/
theorem six_diameter_independent (A : Finset Plane) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y≤D)
    (p : Fin 6 → Plane) (pi : Function.Injective p) (pm : ∀ i, p i∈A) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧
      sqDist (p i) (p j)<D ∧ sqDist (p i) (p k)<D ∧ sqDist (p j) (p k)<D := by
  classical
  let E (i j : Fin 6) := sqDist (p i) (p j)=D
  have hits (i j k a b : Fin 6) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (u : E i j) (v : E i k) (w : E j k) (ab : a≠b)
      (ha : a≠i ∧ a≠j ∧ a≠k) (hb : b≠i ∧ b≠j ∧ b≠k) : ¬E a b := by
    intro hab
    let t : Fin 3 → Plane := ![p i,p j,p k]
    refine no_diameter_triangle_outside_edge A D bound (p a) (p b) t
      (pm _) (pm _) ?_ (pi.ne ab) hab ?_ ?_ ?_
    · intro r
      fin_cases r <;> exact pm _
    · intro r
      fin_cases r
      · exact pi.ne ha.1
      · exact pi.ne ha.2.1
      · exact pi.ne ha.2.2
    · intro r
      fin_cases r
      · exact pi.ne hb.1
      · exact pi.ne hb.2.1
      · exact pi.ne hb.2.2
    · intro r s rs
      fin_cases r <;> fin_cases s <;> first
        | exact (rs rfl).elim | exact u | exact v | exact w
        | exact (sqDist_flip _ _).trans u | exact (sqDist_flip _ _).trans v
        | exact (sqDist_flip _ _).trans w
  obtain ⟨i,j,k,ij,ik,jk,u,v,w⟩ := independent_triple_of_triangle_hits_edges E hits
  exact ⟨i,j,k,ij,ik,jk,lt_of_le_of_ne (bound _ (pm _) _ (pm _)) u,
    lt_of_le_of_ne (bound _ (pm _) _ (pm _)) v,lt_of_le_of_ne (bound _ (pm _) _ (pm _)) w⟩

/- An isolated site in a seven-site diameter graph belongs to a set of four
sites without a diametral pair. The other three sites are distinct and are
chosen from the six remaining sites. -/
theorem seven_isolated_anchors (A : Finset Plane) (hcard : A.card=7) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y≤D) (o : Plane) (ho : o∈A)
    (iso : ∀ z ∈ A, z≠o → sqDist o z<D) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x≠o ∧ y≠o ∧ z≠o ∧ x≠y ∧ x≠z ∧ y≠z ∧
      sqDist o x<D ∧ sqDist o y<D ∧ sqDist o z<D ∧
      sqDist x y<D ∧ sqDist x z<D ∧ sqDist y z<D := by
  classical
  have h6 : (A.erase o).card=6 := by rw [card_erase_of_mem ho,hcard]
  let e := Finset.equivFinOfCardEq h6
  let p (i : Fin 6) : Plane := (e.symm i).val
  have inErase (i : Fin 6) : p i∈A.erase o := (e.symm i).property
  have pm (i : Fin 6) : p i∈A := (mem_erase.mp (inErase i)).2
  have other (i : Fin 6) : p i≠o := (mem_erase.mp (inErase i)).1
  have pi : Function.Injective p := fun _ _ h => e.symm.injective (Subtype.ext h)
  obtain ⟨i,j,k,ij,ik,jk,xy,xz,yz⟩ := six_diameter_independent A D bound p pi pm
  exact ⟨p i,pm _,p j,pm _,p k,pm _,other _,other _,other _,pi.ne ij,pi.ne ik,pi.ne jk,
    iso _ (pm _) (other _),iso _ (pm _) (other _),iso _ (pm _) (other _),xy,xz,yz⟩

end Erdos132.DiameterSeparation
end

-- SevenCircleOrTwelve
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Erdos132.Seven Finset EuclideanGeometry
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

set_option maxHeartbeats 1200000 in
/- Seven planar sites using three specified distances either lie on a circle,
or their shortest distance occurs at least twelve times. -/
theorem seven_circle_or_twelve (A : Finset Plane) (hn : A.card=7)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=a ∨ dist x y=b ∨ dist x y=D) :
    (∃ C : Sphere Plane, ∀ x ∈ A, x∈C) ∨ 12≤pairMultiplicity A a := by
  classical
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤D := by
    by_cases h : x=y
    · rw [h,dist_self]
      linarith
    · rcases spec x hx y hy h with v|v|v <;> linarith
  by_cases span : ∀ x ∈ A, ∃ y ∈ A, dist x y=D
  · exact Or.inl (seven_spanning_circle A hn ha hab hbD upper span spec)
  right
  push_neg at span
  obtain ⟨o,ho,isolated⟩ := span
  have upperSq (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : sqDist x y≤D^2 :=
    pow_le_pow_left₀ dist_nonneg (upper x hx y hy) 2
  have iso (z : Plane) (hz : z∈A) (_ : z≠o) : sqDist o z<D^2 :=
    pow_lt_pow_left₀ (lt_of_le_of_ne (upper o ho z hz) (isolated z hz)) dist_nonneg (by decide)
  obtain ⟨x,hx,y,hy,z,hz,xo,yo,zo,xy,xz,yz,ox',oy',oz',xy',xz',yz'⟩ :=
    seven_isolated_anchors A hn (D^2) upperSq o ho iso
  let q : Fin 4 → Plane := ![o,x,y,z]
  have qi : Function.Injective q := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (xo he).elim | exact (yo he).elim | exact (zo he).elim
      | exact (xy he).elim | exact (xz he).elim | exact (yz he).elim
      | exact (xo he.symm).elim | exact (yo he.symm).elim | exact (zo he.symm).elim
      | exact (xy he.symm).elim | exact (xz he.symm).elim | exact (yz he.symm).elim
  have qm (i : Fin 4) : q i∈A := by fin_cases i <;> first | exact ho | exact hx | exact hy | exact hz
  have flip {p r : Plane} (h : sqDist p r<D^2) : sqDist r p<D^2 := by
    simpa only [sqDist,dist_comm r p] using h
  have avoid (i j : Fin 4) (ne : i≠j) : sqDist (q i) (q j)<D^2 := by
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim | exact ox' | exact oy' | exact oz' | exact xy' | exact xz' | exact yz'
      | exact flip ox' | exact flip oy' | exact flip oz' | exact flip xy' | exact flip xz' | exact flip yz'
  let s := a^2
  let t := b^2/s
  let u := D^2/s
  have hs : 0<s := sq_pos_of_pos ha
  have ht : 1<t := by
    apply (lt_div_iff₀ hs).mpr
    change 1*a^2<b^2
    nlinarith
  have hu : t<u := by
    apply (div_lt_div_iff_of_pos_right hs).mpr
    nlinarith
  have eb : s*t=b^2 := by dsimp [t]; field_simp
  have ed : s*u=D^2 := by dsimp [u]; field_simp
  have lengths (p r : Plane) (hp : p∈A) (hr : r∈A) (ne : p≠r) :
      sqDist p r=s ∨ sqDist p r=s*t ∨ sqDist p r=s*u := by
    rw [eb,ed]
    rcases spec p hp r hr ne with h|h|h
    · exact Or.inl (congrArg (fun w : ℝ => w^2) h)
    · exact Or.inr (Or.inl (congrArg (fun w : ℝ => w^2) h))
    · exact Or.inr (Or.inr (congrArg (fun w : ℝ => w^2) h))
  have aSmall (i j : Fin 4) (ne : i≠j) : sqDist (q i) (q j)=s ∨ sqDist (q i) (q j)=s*t := by
    rcases lengths _ _ (qm i) (qm j) (qi.ne ne) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((avoid i j ne).ne (h.trans ed)).elim
  have h := four_anchor_seven_short A hn q qi qm hs ht hu aSmall lengths
  simpa only [s,Real.sqrt_sq ha.le] using h

end Erdos132.DiameterSeparation
end

-- CircleMultiplicity
section
namespace Erdos132.CircleMultiplicity
open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/- Every chord length of a finite planar circle has at most two partners
at each site and hence at most as many unordered pairs as sites. -/
theorem multiplicity_le_card (A : Finset Plane) (C : Sphere Plane)
    (onC : ∀ x ∈ A, x ∈ C) (d : ℝ) : pairMultiplicity A d ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  by_cases hsmall : A.card ≤ 1
  · have empty : A.offDiag = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      exact hxy (card_le_one.mp hsmall _ hx _ hy)
    simp [pairMultiplicity, empty]
  have away (x : Plane) (hx : x ∈ A) : x ≠ C.center := by
    intro he
    have zero : C.radius = 0 := by simpa only [he, dist_self] using (mem_sphere.mp (onC x hx)).symm
    have unique (y : Plane) (hy : y ∈ A) : y = C.center :=
      dist_eq_zero.mp ((mem_sphere.mp (onC y hy)).trans zero)
    exact hsmall (card_le_one.mpr (fun _ ha _ hb => (unique _ ha).trans (unique _ hb).symm))
  have pairs : E.card ≤ 2*A.card := calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1=x)).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ _ ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      let D : Sphere Plane := ⟨x,d⟩
      have ne : C ≠ D := fun h => away x hx (congrArg Sphere.center h).symm
      apply le_trans _ (overlap_le_two A ne)
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨he,hx'⟩ := mem_filter.mp hp
        obtain ⟨hpA,hd⟩ := mem_filter.mp he
        have hy := (mem_offDiag.mp hpA).2.1
        have hyD : p.2 ∈ D := by
          change dist p.2 x = d
          rw [← hx',dist_comm]
          exact hd
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨hy,onC _ hy⟩,mem_filter.mpr ⟨hy,hyD⟩⟩
      · intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    _ = 2*A.card := by simp [Nat.mul_comm]
  exact Nat.div_le_of_le_mul pairs

/- All positive distances in a concyclic planar configuration are rare. -/
theorem rare_eq_realized (A : Finset Plane) (C : Sphere Plane) (onC : ∀ p ∈ A, p ∈ C) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Subset.antisymm (filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,multiplicity_le_card A C onC d⟩

end Erdos132.CircleMultiplicity
end

-- EightEndpointDeletions
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

theorem multiplicity_mono {A B : Finset Plane} (h : A⊆B) (d : ℝ) :
    pairMultiplicity A d ≤ pairMultiplicity B d := by
  unfold pairMultiplicity
  apply Nat.div_le_div_right
  apply card_le_card
  intro p hp
  obtain ⟨hpair,he⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hpair
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h h1,h h2,ne⟩,he⟩

/- An unordered distance class with multiplicity one has exactly one edge.
Four directed pairs would already force multiplicity at least two. -/
theorem unique_pair (A : Finset Plane) {d : ℝ} (h : pairMultiplicity A d=1)
    (o u : Plane) (ho : o∈A) (hu : u∈A) (ne : o≠u) (edge : dist o u=d)
    (x y : Plane) (hx : x∈A) (hy : y∈A) (xy : x≠y) (he : dist x y=d) :
    (x=o ∧ y=u) ∨ (x=u ∧ y=o) := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have used (p q : Plane) (hp : p∈A) (hq : q∈A) (pq : p≠q) (v : dist p q=d) :
      (p,q)∈E := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,pq⟩,v⟩
  by_contra bad
  have A1 : (o,u)≠(u,o) := fun h => ne (congrArg Prod.fst h)
  have A2 : (o,u)≠(x,y) := fun h => bad (Or.inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩)
  have A3 : (o,u)≠(y,x) := fun h => bad (Or.inr ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩)
  have B2 : (u,o)≠(x,y) := fun h => bad (Or.inr ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩)
  have B3 : (u,o)≠(y,x) := fun h => bad (Or.inl ⟨(congrArg Prod.snd h).symm,(congrArg Prod.fst h).symm⟩)
  have C3 : (x,y)≠(y,x) := fun h => xy (congrArg Prod.fst h)
  let F : Finset (Plane×Plane) := {(o,u),(u,o),(x,y),(y,x)}
  have c : F.card=4 := by simp [F,A1,A2,A3,B2,B3,C3]
  have sub : F⊆E := by
    intro p hp
    simp only [F,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact used _ _ ho hu ne edge
    · exact used _ _ hu ho ne.symm ((dist_comm _ _).trans edge)
    · exact used _ _ hx hy xy he
    · exact used _ _ hy hx xy.symm ((dist_comm _ _).trans he)
  have le := card_le_card sub
  change E.card/2=1 at h
  omega

/- A saturated four-distance spectrum at eight sites is impossible.
Deleting either endpoint of its unique largest edge gives two seven-site
sets on circles. Six shared sites determine their common circle. -/
theorem eight_saturated_impossible (A : Finset Plane) (hn : A.card=8)
    {a b c D : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hcD : c<D)
    (spec : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      dist x y=a ∨ dist x y=b ∨ dist x y=c ∨ dist x y=D)
    (short : pairMultiplicity A a=9) (single : pairMultiplicity A D=1)
    (attain : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ dist x y=D) : False := by
  classical
  obtain ⟨o,ho,u,hu,ou,edge⟩ := attain
  have cut (v : Plane) (hv : v∈A) (hend : v=o ∨ v=u) :
      ∃ C : Sphere Plane, ∀ x ∈ A.erase v, x∈C := by
    have n7 : (A.erase v).card=7 := by rw [card_erase_of_mem hv,hn]
    have spec7 (x : Plane) (hx : x∈A.erase v) (y : Plane) (hy : y∈A.erase v) (ne : x≠y) :
        dist x y=a ∨ dist x y=b ∨ dist x y=c := by
      obtain ⟨xv,xA⟩ := mem_erase.mp hx
      obtain ⟨yv,yA⟩ := mem_erase.mp hy
      rcases spec x xA y yA ne with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · obtain h' := unique_pair A single o u ho hu ou edge x y xA yA ne h
        rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hend with rfl|rfl <;> contradiction
    rcases seven_circle_or_twelve _ n7 ha hab hbc spec7 with h|h
    · exact h
    · have lower := h.trans (multiplicity_mono (erase_subset v A) a)
      omega
  obtain ⟨C,hC⟩ := cut o ho (Or.inl rfl)
  obtain ⟨K,hK⟩ := cut u hu (Or.inr rfl)
  let I := (A.erase o).erase u
  have urem : u∈A.erase o := mem_erase.mpr ⟨ou.symm,hu⟩
  have Ic : I.card=6 := by
    change ((A.erase o).erase u).card=6
    rw [card_erase_of_mem urem,card_erase_of_mem ho,hn]
  have CK : C=K := by
    apply Erdos132.DistanceRows.circle_eq_of_common_set I (by omega)
    · intro x hx
      exact hC _ (mem_of_mem_erase hx)
    · intro x hx
      obtain ⟨xu,xo⟩ := mem_erase.mp hx
      exact hK _ (mem_erase.mpr ⟨xu,mem_of_mem_erase xo⟩)
  have onC (x : Plane) (hx : x∈A) : x∈C := by
    by_cases h : x=o
    · subst x
      rw [CK]
      exact hK _ (mem_erase.mpr ⟨ou,ho⟩)
    · exact hC _ (mem_erase.mpr ⟨h,hx⟩)
  have le := Erdos132.CircleMultiplicity.multiplicity_le_card A C onC a
  omega

end Erdos132.DiameterSeparation
end

-- SaturatedEven
section
namespace Erdos132.FrequencyBudget
open Finset
open scoped Classical
open OMA.S_erdos_132
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- If the frequent-distance lower bounds exhaust the ordered-pair budget
except for two directed copies of the rare edge, then the unique rare
distance occurs once, and every other realized length occurs n+1 times.
The budget hypothesis is an equality, so this does not assume a parity
theorem for the off-diagonal fibers. -/
theorem saturated_counts (A : Finset Plane) (d : ℝ)
    (hd : d∈rareDistances A) (hr : (rareDistances A).card≤1)
    (budget : 2*(A.card+1)*((A.offDiag.image (fun p => dist p.1 p.2)).card-1)+2
      = A.card*(A.card-1)) :
    pairMultiplicity A d=1 ∧
      ∀ t∈A.offDiag.image (fun p => dist p.1 p.2), t≠d →
        pairMultiplicity A t=A.card+1 := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.erase d
  let c := fun t : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2=t)).card
  have hdD : d∈D := (mem_filter.mp hd).1
  have rare_eq : rareDistances A={d} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hd)
    simpa using hr
  have hFc : F.card = D.card-1 := card_erase_of_mem hdD
  have hbudget : 2*(A.card+1)*F.card+2=A.card*(A.card-1) := by
    rw [hFc]
    exact budget
  have hDsum : (∑ t∈D, c t)=A.card*(A.card-1) := by
    calc
      _ = A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _ = A.card*(A.card-1) := by rw [offDiag_card, Nat.mul_sub]; simp
  have hsum : (∑ t∈F, c t)+c d=A.card*(A.card-1) := by
    rw [show F=D.erase d by rfl, sum_erase_add _ _ hdD, hDsum]
  have hd2 : 2≤c d := by
    have h := Erdos132.CollinearRare.realized_pos hdD
    change 0<c d/2 at h
    omega
  have lower (t : ℝ) (ht : t∈F) : 2*(A.card+1)≤c t := by
    by_contra! bad
    have hpos := Erdos132.CollinearRare.realized_pos (mem_erase.mp ht).2
    have hle : pairMultiplicity A t≤A.card := by
      change c t/2≤A.card
      omega
    have rare : t∈rareDistances A := mem_filter.mpr ⟨(mem_erase.mp ht).2,hpos,hle⟩
    rw [rare_eq,mem_singleton] at rare
    exact (mem_erase.mp ht).1 rare
  have hsumLower : 2*(A.card+1)*F.card≤∑ t∈F, c t := by
    calc
      _ = ∑ _t∈F, 2*(A.card+1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun t ht => lower t ht)
  have hdeq : c d=2 := by omega
  have hFeq : (∑ t∈F, c t)=2*(A.card+1)*F.card := by omega
  constructor
  · change c d/2=1
    omega
  · intro t ht ne
    have htF : t∈F := mem_erase.mpr ⟨ne,ht⟩
    have hrest : 2*(A.card+1)*(F.erase t).card≤∑ u∈F.erase t, c u := by
      calc
        _ = ∑ _u∈F.erase t, 2*(A.card+1) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun u hu => lower u (mem_of_mem_erase hu))
    have hc : (F.erase t).card+1=F.card := by
      rw [card_erase_of_mem htF]
      have := card_pos.mpr ⟨t,htF⟩
      omega
    have hm : 2*(A.card+1)*(F.erase t).card+2*(A.card+1)=2*(A.card+1)*F.card := by
      calc
        _ = 2*(A.card+1)*((F.erase t).card+1) := by ring
        _ = _ := by rw [hc]
    have htSum := sum_erase_add F c htF
    have hlow := lower t htF
    have htEq : c t=2*(A.card+1) := by omega
    change c t/2=A.card+1
    omega

/- For an even set at the maximum possible spectrum size under failure,
the budget is saturated. Every non-diameter length is exactly n+1
provided the diameter is known rare. -/
theorem even_saturated_counts (A : Finset Plane) (m : ℕ) (hm : 1 ≤ m)
    (hn : A.card=2*m)
    (hD : (A.offDiag.image (fun p => dist p.1 p.2)).card=m)
    (d : ℝ) (hd : d∈rareDistances A) (hr : (rareDistances A).card≤1) :
    pairMultiplicity A d=1 ∧
      ∀ t∈A.offDiag.image (fun p => dist p.1 p.2), t≠d →
        pairMultiplicity A t=A.card+1 := by
  apply saturated_counts A d hd hr
  rw [hn,hD]
  cases m with
  | zero => omega
  | succ k =>
    have h : 2*(k+1)-1=2*k+1 := by omega
    change 2*(2*(k+1)+1)*((k+1)-1)+2=2*(k+1)*(2*(k+1)-1)
    rw [h, Nat.add_sub_cancel]
    ring

end Erdos132.FrequencyBudget
end

-- EightMain
section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem pad_positive (J : Finset ℝ) (positive : ∀ r ∈ J, 0<r)
    (n : ℕ) (le : J.card≤n) :
    ∃ T : Finset ℝ, J⊆T ∧ T.card=n ∧ ∀ r ∈ T, 0<r := by
  classical
  induction n with
  | zero => exact ⟨J,Subset.rfl,by omega,positive⟩
  | succ n ih =>
    by_cases full : J.card=n+1
    · exact ⟨J,Subset.rfl,full,positive⟩
    · obtain ⟨T,sub,cardT,posT⟩ := ih (by omega)
      let U := insert (0:ℝ) T
      have hU : U.Nonempty := insert_nonempty _ _
      let M := U.max' hU
      have nonneg : 0≤M := le_max' U _ (mem_insert_self _ _)
      have new : M+1∉T := by
        intro h
        have b : M+1≤M := le_max' U _ (mem_insert_of_mem h)
        linarith
      refine ⟨insert (M+1) T,fun _ h => mem_insert_of_mem (sub h),?_,?_⟩
      · rw [card_insert_of_notMem new,cardT]
      · intro r hr
        rcases mem_insert.mp hr with h|h
        · rw [h]
          linarith
        · exact posT _ h

set_option maxHeartbeats 1200000 in
/- Every set of exactly eight points in the Euclidean plane determines at
least two distances counted as rare by the upstream definition. -/
theorem two_rare_of_card_eight (A : Finset Plane) (hn : A.card=8) :
    2≤(rareDistances A).card := by
  classical
  by_contra! fail
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  have positive (r : ℝ) (hr : r∈J) : 0<r := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hr
    exact dist_pos.mpr (mem_offDiag.mp h).2.2
  have realized (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      dist x y∈J := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have lim := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change J.card < (rareDistances A).card + A.card/2 at lim
  by_cases three : J.card≤3
  · obtain ⟨T,sub,c,posT⟩ := pad_positive J positive 3 three
    let e := T.orderIsoOfFin c
    let r (i : Fin 3) : ℝ := (e i).val
    have pos (i : Fin 3) : 0<r i := posT _ (e i).property
    have inc (i j : Fin 3) (h : i<j) : r i<r j := e.strictMono h
    apply eight_three_distances_impossible A hn (sq_pos_of_pos (pos 0))
      (pow_lt_pow_left₀ (inc 0 1 (by decide)) (pos 0).le (by decide : (2:ℕ)≠0))
      (pow_lt_pow_left₀ (inc 1 2 (by decide)) (pos 1).le (by decide : (2:ℕ)≠0))
    intro x hx y hy ne
    obtain ⟨i,hi⟩ := e.surjective ⟨dist x y,sub (realized x hx y hy ne)⟩
    have eq : sqDist x y=(r i)^2 :=
      congrArg (fun t : ℝ => t^2) (congrArg Subtype.val hi).symm
    fin_cases i <;> first | exact Or.inl eq | exact Or.inr (Or.inl eq) | exact Or.inr (Or.inr eq)
  · have four : J.card=4 := by omega
    let e := J.orderIsoOfFin four
    let r (i : Fin 4) : ℝ := (e i).val
    have pos (i : Fin 4) : 0<r i := positive _ (e i).property
    have inc (i j : Fin 4) (h : i<j) : r i<r j := e.strictMono h
    have len (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
        dist x y=r 0 ∨ dist x y=r 1 ∨ dist x y=r 2 ∨ dist x y=r 3 := by
      obtain ⟨i,hi⟩ := e.surjective ⟨dist x y,realized x hx y hy ne⟩
      have eq : dist x y=r i := (congrArg Subtype.val hi).symm
      fin_cases i <;> first | exact Or.inl eq | exact Or.inr (Or.inl eq)
                            | exact Or.inr (Or.inr (Or.inl eq)) | exact Or.inr (Or.inr (Or.inr eq))
    have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤r 3 := by
      by_cases h : x=y
      · rw [h,dist_self]
        exact (pos 3).le
      · rcases len x hx y hy h with v|v|v|v <;> rw [v] <;> first
          | exact le_rfl | exact (inc _ _ (by decide)).le
    have hd : r 3∈rareDistances A :=
      mem_filter.mpr ⟨(e 3).property,Erdos132.CollinearRare.realized_pos (e 3).property,
        Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A _ (pos 3) upper)⟩
    obtain ⟨single,counts⟩ := Erdos132.FrequencyBudget.even_saturated_counts A 4 (by decide)
      (by omega) four (r 3) hd (by omega)
    have short := counts (r 0) (e 0).property (inc 0 3 (by decide)).ne
    rw [hn] at short
    apply eight_saturated_impossible A hn (pos 0) (inc 0 1 (by decide))
      (inc 1 2 (by decide)) (inc 2 3 (by decide)) len short single
    obtain ⟨⟨x,y⟩,hpair,eq⟩ := mem_image.mp (show r 3∈J from (e 3).property)
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hpair
    exact ⟨x,hx,y,hy,ne,eq⟩

end Erdos132.DiameterSeparation
end

-- SmallCardinalities
section
namespace Erdos132.SmallCardinalities

/- The finite assertion of Erdős 132 holds from its starting cardinality
through eight, for arbitrary configurations in the Euclidean plane. -/
theorem five_through_eight (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (at_least : 5 ≤ A.card) (at_most : A.card ≤ 8) :
    2 ≤ (OMA.S_erdos_132.rareDistances A).card := by
  have sizes : A.card=5 ∨ A.card=6 ∨ A.card=7 ∨ A.card=8 := by omega
  rcases sizes with h|h|h|h
  · exact Erdos132.FiveSites.two_rare_of_card_five A h
  · exact Erdos132.SixSites.two_rare_of_card_six A h
  · exact Erdos132.Seven.two_rare_of_card_seven A h
  · exact Erdos132.DiameterSeparation.two_rare_of_card_eight A h

end Erdos132.SmallCardinalities
end

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H4_R1.H1 := by
  intro A hlo hhi _
  exact Erdos132.SmallCardinalities.five_through_eight A hlo hhi
