import CappedSparseCircleStar
import CappedMeasuredMirrors
import CappedPhysicalChordMask
import CappedHeptagonMoments
import CappedHexUnitCount

noncomputable section
namespace Erdos132.CappedStar.SparseProjection
open Erdos132
open Finset
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)

private theorem digit_eq (c : Kind) (w : Nat) : CappedAxisWords.digit (chart c) w = digit c w := by
  cases c <;> rfl

private theorem active_of_eligible (c : Kind) (w : Nat) (h : eligible c w = true) :
    CappedAxisWords.active (chart c) w = true := by
  let d := (List.range 7).map (digit c w)
  have hh : 4 ∈ d.toFinset ∧ (c = .hex ∨ 4 ≤ d.toFinset.card) := of_decide_eq_true h
  have same : d.eraseDups.toFinset = d.toFinset := by ext k; simp
  have card : d.toFinset.card ≤ d.eraseDups.length := by
    rw [←same]
    exact List.toFinset_card_le
  have disj : chart c = .hex ∨ 4 ≤ d.eraseDups.length := by
    rcases hh.2 with hex | many
    · subst c
      exact Or.inl rfl
    · exact Or.inr (many.trans card)
  rw [CappedAxisWords.active,digit_eq]
  change (d.eraseDups.contains 4 && (decide (chart c = .hex) || decide (4 ≤ d.eraseDups.length))) = true
  rw [Bool.and_eq_true]
  constructor
  · exact List.contains_iff_mem.mpr (List.mem_eraseDups.mpr (List.mem_toFinset.mp hh.1))
  · rcases disj with hex | many
    · simp [hex]
    · simp [many]

private theorem label_injective {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R) (i j : Nat) (hi : i ≤ 4) (hj : j ≤ 4) (eq : R i = R j) : i = j := by
  rcases lt_or_eq_of_le hi with il | rfl
  · rcases lt_or_eq_of_le hj with jl | rfl
    · have h : (⟨i,il⟩ : Fin 4) = ⟨j,jl⟩ := ctx.injective eq
      exact congrArg Fin.val h
    · exact False.elim ((ctx.top i il).ne eq)
  · rcases lt_or_eq_of_le hj with jl | rfl
    · exact False.elim ((ctx.top j jl).ne eq.symm)
    · rfl

/-- The reflection proof has exactly the hypotheses of the original measured
observer exclusion, including the hypothetical hex observer with no unit spoke. -/
theorem reject_observer_by_reflection (c : Kind) {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) (model c) i j).val)^2)
    (z : Plane) (h : Fin 7 → Nat) (hi : ∀ i, h i ≤ 4) (lo : ∀ i,offset c ≤ h i)
    (used : 4 ∈ Finset.univ.image h) (many : c = .hex ∨ 4 ≤ (Finset.univ.image h).card)
    (measured : ∀ i, dist z (x (reorder c i).val) = R (h i)) : False := by
  classical
  let P := fun i : Fin 7 => x (reorder c i).val
  let t := rootParameter c R
  let s := (R 0)^2
  let X := (R 3)^2/s
  let Y := (R 4)^2/s
  let w := encode c h
  obtain ⟨root,oldHue⟩ := old_scale c ctx table
  have width : radix c + offset c = 5 := by cases c <;> rfl
  obtain ⟨bound,digits⟩ := encode_bounds c h (fun i => ⟨lo i,by rw [width]; have := hi i; omega⟩)
  have palette := hues_of_code c w h digits
  have active : eligible c w = true := by
    apply decide_eq_true
    change 4 ∈ hues c w ∧ (c=.hex ∨ 4 ≤ (hues c w).card)
    rw [palette]
    exact ⟨used,many⟩
  have distinct : Function.Injective P := by
    intro i j eq
    have r : reorder c i = reorder c j := by
      apply Fin.ext
      by_contra mismatch
      exact ctx.distinct _ (reorder c i).isLt _ (reorder c j).isLt mismatch eq
    simpa only [reorder_twice] using congrArg (reorder c) r
  have colors (i j : Fin 7) : h i = h j ↔ sqDist z (P i) = sqDist z (P j) := by
    change h i = h j ↔ (dist z (x (reorder c i).val))^2 = (dist z (x (reorder c j).val))^2
    rw [measured i,measured j]
    constructor
    · intro eq; rw [eq]
    · intro eq
      exact label_injective ctx _ _ (hi i) (hi j)
        ((sq_eq_sq₀ (ctx.nonneg _ (hi i)) (ctx.nonneg _ (hi j))).mp eq)
  obtain ⟨o,noncentral,circle⟩ : ∃ o : Plane, z ≠ o ∧ ∀ i j : Fin 7,
      (chart c = .hex → i.val ≠ 0) → (chart c = .hex → j.val ≠ 0) →
      sqDist o (P i) = sqDist o (P j) := by
    cases c with
    | hex =>
      refine ⟨x 0,?_,?_⟩
      · intro eq
        have m := measured (0 : Fin 7)
        change dist z (x 0) = R (h 0) at m
        rw [eq,dist_self] at m
        rcases lt_or_eq_of_le (hi 0) with small | top
        · exact (ctx.positive _ small).ne' m.symm
        · rw [top] at m
          exact ((ctx.positive 0 (by decide)).trans (ctx.top 0 (by decide))).ne' m.symm
      · intro i j ai bj
        have nz (a : Fin 7) (ha : a.val ≠ 0) : reorder .hex a ≠ 0 := by
          intro eq
          have back := congrArg (reorder .hex) eq
          rw [reorder_twice] at back
          exact ha (congrArg Fin.val back)
        exact (CappedEleven.hex_center_radius table (reorder .hex i) (nz i (ai rfl))).trans
          (CappedEleven.hex_center_radius table (reorder .hex j) (nz j (bj rfl))).symm
    | hept =>
      obtain ⟨o,equal⟩ := CappedEleven.hept_center_reindexed ctx table (reorder .hept)
      refine ⟨o,?_,fun i j _ _ => equal i j⟩
      intro eq
      have one (i : Fin 7) : h i = h 0 := (colors i 0).mpr (by rw [eq]; exact equal i 0)
      have sub : Finset.univ.image h ⊆ {h 0} := by
        intro k hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_singleton.mpr (one i)
      have upper := Finset.card_le_card sub
      rw [Finset.card_singleton] at upper
      have lower := many.resolve_left (by decide : Kind.hept ≠ .hex)
      omega
  have maskShape : chart c = sparseShape c := by cases c <;> rfl
  have mirror : CappedAxisWords.Mirrors (chart c) w := by
    apply CappedAxisWords.mirrors_of_measured (chart c) w P o z noncentral distinct circle
    · intro i j
      rw [digit_eq,digits i,digits j]
      exact colors i j
    · intro i j k l
      rw [maskShape]
      exact parallel_iff_measured c ctx table i j k l
  have pos : 0 < s := ctx.square_positive 0
  have newPos : 0 < (R 3)^2 := ctx.square_positive 3
  have topPos : 0 < R 4 := (ctx.positive 0 (by decide)).trans (ctx.top 0 (by decide))
  have uniqX : (R 3)^2 ≠ (R 0)^2 := ctx.square_injective.ne (show (3 : Fin 4) ≠ 0 by decide)
  have uniqY : (R 4)^2 ≠ (R 0)^2 := by
    intro eq
    exact (ctx.top 0 (by decide)).ne ((sq_eq_sq₀ topPos.le (ctx.nonneg 0 (by decide))).mp eq).symm
  have x1 : X ≠ 1 := fun eq => uniqX (by simpa [s] using (div_eq_iff pos.ne').mp eq)
  have y1 : Y ≠ 1 := fun eq => uniqY (by simpa [s] using (div_eq_iff pos.ne').mp eq)
  have b : w < CappedAxisWords.radix (chart c)^7 := by
    have eq : CappedAxisWords.radix (chart c) = radix c := by cases c <;> rfl
    rw [eq]; exact bound
  apply no_circular_star c w t X Y s P z root (irreducible c) b (active_of_eligible c w active)
    mirror (div_ne_zero newPos.ne' pos.ne') (div_ne_zero (pow_ne_zero _ topPos.ne') pos.ne')
    x1 y1 (old_pairs c ctx table)
  intro i
  rw [sqDist,measured i]
  unfold value
  rw [digits i]
  have lim := hi i
  have choice : h i=0 ∨ h i=1 ∨ h i=2 ∨ h i=3 ∨ h i=4 := by omega
  rcases choice with e|e|e|e|e
  · rw [e]; simpa only [lconst] using oldHue 0
  · rw [e]; simpa only [lconst] using oldHue 1
  · rw [e]; simpa only [lconst] using oldHue 2
  · rw [e]; exact lxval t X Y
  · rw [e]; exact lyval t X Y

end Erdos132.CappedStar.SparseProjection
#print axioms Erdos132.CappedStar.SparseProjection.reject_observer_by_reflection
