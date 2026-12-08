import CappedObserverInputs
import CappedHeptagonMoments
import CappedHexUnitCount
import CappedCoordinateChartExclusion
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Basic

noncomputable section
namespace Erdos132.CappedStar.CoordinateProjection
open Erdos132
open Finset
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)

def chart : Kind → CappedSparseRows.Shape | .hex => .hex | .hept => .hept

def rawLin {m : Modulus} (v : Lin m) : CappedSparseRows.Linear :=
  ⟨(v 0).val,(v 1).val,(v 2).val⟩

private theorem wc (c : Kind) : CappedSparseRows.word (chart c) = model c := by cases c <;> rfl

private theorem pc (c : Kind) (i : Nat) : CappedSparseRows.perm (chart c) i = permute c i := by
  cases c <;> rfl

private theorem old_raw (c : Kind) (i : Nat) : (old c i).val = CappedSparseRows.old (chart c) i := by
  cases c <;> cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem base_raw (c : Kind) (i j : Nat) :
    (base c i j).val = CappedSparseRows.edge (chart c) i j := by
  simp only [base,CappedSparseRows.edge,pc,wc]
  split <;> first | rfl | exact old_raw _ _

private theorem digit_star (c : Kind) (w i : Nat) :
    CappedSparseRows.star (chart c) w i =
      match digit c w i with
      | 3 => CappedSparseRows.linX
      | 4 => CappedSparseRows.linY
      | k => CappedSparseRows.con (CappedSparseRows.old (chart c) k) := by
  cases c <;> rfl

private theorem value_raw (c : Kind) (w i : Nat) :
    rawLin (value c w i) = CappedSparseRows.star (chart c) w i := by
  rw [digit_star]
  unfold value
  split <;> first | rfl | exact congrArg CappedSparseRows.con (old_raw _ _)

private theorem field_eval (t : ℝ) (v : V) :
    FourCoefficient.Scalar.eval v t = FourCoefficient.eval v t := rfl

private theorem field_equation (c : Kind) (t : ℝ) :
    FourCoefficient.Scalar.equation (CappedSparseRows.modulus (chart c)) t =
      FourCoefficient.equation (modulus c) t := by cases c <;> rfl

private theorem observer_value {m : Modulus} (a : Lin m) (t X Y : ℝ) :
    CappedSparseRows.Scalar.linearValue t X Y (rawLin a) = lval t X Y a := rfl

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
theorem reject_observer_by_coordinates (c : Kind) {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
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
  apply CappedAxisWords.no_measured_coordinate_chart (fun (p : Plane) (i : Fin 2) => p i)
    sqDist (fun p q h => by ext i; exact h i) PlanarGram.sqDist_coords
    (chart c) w b (active_of_eligible c w active) P o z noncentral distinct circle
    ?_ t s X Y pos.ne' ?_ ?_ ?_ (div_ne_zero newPos.ne' pos.ne')
    (div_ne_zero (pow_ne_zero _ topPos.ne') pos.ne') x1 y1
  · intro i j
    rw [digit_eq,digits i,digits j]
    exact colors i j
  · simpa only [field_equation] using root
  · intro i j
    rw [←base_raw,field_eval]
    exact old_pairs c ctx table i j
  · intro i
    rw [←value_raw,observer_value]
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

end Erdos132.CappedStar.CoordinateProjection
#print axioms Erdos132.CappedStar.CoordinateProjection.reject_observer_by_coordinates
