import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max

/-!
# Geometric density-preserving concentration into one actual deficit bin

Standalone assembly of frozen helper bodies. The final theorem concerns a finite
perpendicular-pin unit-circle family; the unrestricted Erdos 104 target remains open.
See pin-concentration-provenance.json for dependency hashes and exact copied ranges.
-/


/-!
# Separated perpendicular pins: a concrete unit-circle bound

Standalone assembly of frozen W15 pin-window algebra and counting helpers,
followed by the Euclidean geometric bridge. See separated-pins-provenance.json.
This is a restricted theorem; the full Erdős 104 target remains open.
-/

/-!
# Positive-coordinate windows for perpendicular pins

These algebraic lemmas support the separated-window charging argument in
`math-research.md`. The pin is `(0,h)`, the two blue points are `(x,0)` and
`(y,0)`, and a unit circle has center `(u,v)`.

This file proves restricted helper statements, not Erdős Problem 104.
-/

namespace W15PinAnnuli

/-- Eliminate a unit-circle center from two horizontal contacts and a pin.
Only the two horizontal contacts need to be distinct for this identity. -/
theorem perpendicular_pin_relation {x y h u v : ℝ} (hxy : x ≠ y)
    (hx : (x - u) ^ 2 + v ^ 2 = 1)
    (hy : (y - u) ^ 2 + v ^ 2 = 1)
    (hp : u ^ 2 + (h - v) ^ 2 = 1) :
    (x ^ 2 + h ^ 2) * (y ^ 2 + h ^ 2) = 4 * h ^ 2 := by
  have hprod : (x - y) * (x + y - 2 * u) = 0 := by
    nlinarith [hx, hy]
  have hmid : x + y - 2 * u = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxy)
  have hu : 2 * u = x + y := by linarith
  have hxu : 2 * x * u = x * (x + y) := by rw [← hu]; ring
  have hv : 2 * h * v = h ^ 2 + x * y := by
    nlinarith [hx, hp, hxu]
  have hfirst : h * (x + y) = 2 * h * u := by rw [← hu]; ring
  have hsecond : h ^ 2 - x * y = 2 * h * (h - v) := by nlinarith [hv]
  calc
    (x ^ 2 + h ^ 2) * (y ^ 2 + h ^ 2) =
        (h * (x + y)) ^ 2 + (h ^ 2 - x * y) ^ 2 := by ring
    _ = (2 * h * u) ^ 2 + (2 * h * (h - v)) ^ 2 := by
      rw [hfirst, hsecond]
    _ = 4 * h ^ 2 * (u ^ 2 + (h - v) ^ 2) := by ring
    _ = 4 * h ^ 2 := by rw [hp]; ring

/-- Nonnegative solutions of the pin relation lie in its physical domain. -/
theorem relation_upper_bounds {Y s t : ℝ} (hY : 0 < Y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hrel : (s + Y) * (t + Y) = 4 * Y) :
    s ≤ 4 - Y ∧ t ≤ 4 - Y := by
  constructor
  · by_contra h
    have hgap : 0 < s + Y - 4 := by linarith
    have hpos := mul_pos hgap hY
    have hnonneg := mul_nonneg ht (show 0 ≤ s + Y by linarith)
    nlinarith [hrel, hpos, hnonneg]
  · by_contra h
    have hgap : 0 < t + Y - 4 := by linarith
    have hpos := mul_pos hgap hY
    have hnonneg := mul_nonneg hs (show 0 ≤ t + Y by linarith)
    nlinarith [hrel, hpos, hnonneg]

/-- At least one squared horizontal coordinate reaches the positive fixed point. -/
theorem fixed_point_le_max {h s t : ℝ} (hh : 0 < h)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2) :
    h * (2 - h) ≤ max s t := by
  by_contra hmax
  have hm : max s t < h * (2 - h) := lt_of_not_ge hmax
  have hsl : s < h * (2 - h) := lt_of_le_of_lt (le_max_left _ _) hm
  have htl : t < h * (2 - h) := lt_of_le_of_lt (le_max_right _ _) hm
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hsp : 0 < s + h ^ 2 := by linarith
  have htp : 0 < t + h ^ 2 := by linarith
  have hsa : s + h ^ 2 < 2 * h := by nlinarith [hsl]
  have hta : t + h ^ 2 < 2 * h := by nlinarith [htl]
  have hp1 := mul_lt_mul_of_pos_left hta hsp
  have hp2 := mul_lt_mul_of_pos_right hsa (show 0 < 2 * h by linarith)
  nlinarith [hrel, hp1, hp2]

/-- On heights `[1,2)`, the fixed point is at least one third of the domain end. -/
theorem one_third_deficit_le_fixed_point {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    (4 - h ^ 2) / 3 ≤ h * (2 - h) := by
  have hprod := mul_nonneg (show 0 ≤ h - 1 by linarith)
    (show 0 ≤ 2 - h by linarith)
  nlinarith [hprod]

/-- The physical domain has positive length for the heights used here. -/
theorem deficit_pos {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    0 < 4 - h ^ 2 := by
  have hprod := mul_pos (show 0 < 2 - h by linarith)
    (show 0 < 2 + h by linarith)
  nlinarith [hprod]

/-- A threshold strictly below the fixed point leaves a contact in `(a,4-h²]`.
These windows are disjoint for a separated sequence of pins. -/
theorem separated_window_contact {h s t a : ℝ} (hlo : 1 ≤ h)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2)
    (ha : a < h * (2 - h)) :
    (a < s ∧ s ≤ 4 - h ^ 2) ∨ (a < t ∧ t ≤ 4 - h ^ 2) := by
  have hh : 0 < h := by linarith
  obtain ⟨hsu, htu⟩ := relation_upper_bounds (sq_pos_of_pos hh) hs ht hrel
  have hm := fixed_point_le_max hh hs ht hrel
  rcases le_max_iff.mp hm with hqs | hqt
  · exact Or.inl ⟨lt_of_lt_of_le ha hqs, hsu⟩
  · exact Or.inr ⟨lt_of_lt_of_le ha hqt, htu⟩

/-- A factor-four gap in deficits suffices for the separated-window hypothesis. -/
theorem quarter_deficit_window_contact {h s t a : ℝ} (hlo : 1 ≤ h)
    (hhi : h < 2) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hrel : (s + h ^ 2) * (t + h ^ 2) = 4 * h ^ 2)
    (ha : a ≤ (4 - h ^ 2) / 4) :
    (a < s ∧ s ≤ 4 - h ^ 2) ∨ (a < t ∧ t ≤ 4 - h ^ 2) := by
  have hpos := deficit_pos hlo hhi
  have hthird := one_third_deficit_le_fixed_point hlo hhi
  apply separated_window_contact hlo hs ht hrel
  nlinarith [ha, hpos, hthird]

end W15PinAnnuli

/-!
# Finite counting by disjoint pin windows

A finite family consists of pairs `(pin, circle)`. Every pair has a blue
witness in its pin's window. Disjoint windows identify the pin of every
witness fiber; a bound on its fixed-pin multiplicity then bounds the fiber.

The types and relations are abstract. Geometry, the existence of witnesses,
and the fixed-pin multiplicity are explicit hypotheses. These counting
lemmas do not assert the unrestricted Erdős 104 conjecture.
-/

namespace W15PinWindowCounting

open scoped BigOperators

variable {Pin Circle Blue Color : Type*}

open scoped Classical in
/-- A supplied charge map reduces disjoint-window counting to bounded fibers. -/
theorem card_le_of_window_charge
    (F : Finset (Pin × Circle)) (B : Finset Blue) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (charge : Pin × Circle → Blue)
    (hcharge : ∀ e ∈ F, charge e ∈ B ∧ window e.1 (charge e) ∧ witness e (charge e))
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * B.card := by
  classical
  have hfiber : ∀ b ∈ B, (F.filter fun e => charge e = b).card ≤ k := by
    intro b _hb
    by_cases hne : (F.filter fun e => charge e = b).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨he₀F, he₀b⟩ := Finset.mem_filter.mp he₀
      have hw₀ : window e₀.1 b := by
        simpa only [he₀b] using (hcharge e₀ he₀F).2.1
      have hsubset : (F.filter fun e => charge e = b) ⊆
          F.filter fun e => e.1 = e₀.1 ∧ witness e b := by
        intro e he
        obtain ⟨heF, heb⟩ := Finset.mem_filter.mp he
        have hw : window e.1 b := by
          simpa only [heb] using (hcharge e heF).2.1
        have hr : witness e b := by
          simpa only [heb] using (hcharge e heF).2.2
        exact Finset.mem_filter.mpr ⟨heF, hdisjoint e heF e₀ he₀F b hw hw₀, hr⟩
      exact (Finset.card_le_card hsubset).trans (hmultiplicity e₀.1 b)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Nat.zero_le _
  calc
    F.card = ∑ b ∈ B, (F.filter fun e => charge e = b).card :=
      Finset.card_eq_sum_card_fiberwise fun e he => (hcharge e he).1
    _ ≤ ∑ _b ∈ B, k := Finset.sum_le_sum hfiber
    _ = k * B.card := by simp [Nat.mul_comm]

open scoped Classical in
/-- Witness existence suffices: choose charges only after handling an empty family. -/
theorem card_le_of_disjoint_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * B.card := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨b₀, _hb₀⟩ := hexists e₀ he₀
    let charge : Pin × Circle → Blue := fun e =>
      if he : e ∈ F then Classical.choose (hexists e he) else b₀
    apply card_le_of_window_charge F B k window witness charge
    · intro e he
      simpa only [charge, dif_pos he] using Classical.choose_spec (hexists e he)
    · exact hdisjoint
    · exact hmultiplicity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Nat.zero_le _

open scoped Classical in
/-- The two-circle multiplicity specialization of disjoint-window charging. -/
theorem card_le_two_mul_card_of_disjoint_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ 2) :
    F.card ≤ 2 * B.card :=
  card_le_of_disjoint_windows F B 2 window witness hexists hdisjoint hmultiplicity

open scoped Classical in
/-- Sum the charging bound when windows are disjoint within each color class. -/
theorem card_le_of_colored_windows
    (F : Finset (Pin × Circle)) (B : Finset Blue) (C : Finset Color) (k : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (color : Pin → Color)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ k) :
    F.card ≤ k * C.card * B.card := by
  classical
  have hclass : ∀ c ∈ C, (F.filter fun e => color e.1 = c).card ≤ k * B.card := by
    intro c _hc
    apply card_le_of_disjoint_windows (F.filter fun e => color e.1 = c) B k window witness
    · intro e he
      exact hexists e (Finset.mem_filter.mp he).1
    · intro e he e' he' b hw hw'
      obtain ⟨heF, hec⟩ := Finset.mem_filter.mp he
      obtain ⟨he'F, he'c⟩ := Finset.mem_filter.mp he'
      exact hdisjoint e heF e' he'F (hec.trans he'c.symm) b hw hw'
    · intro i b
      apply (Finset.card_le_card ?_).trans (hmultiplicity i b)
      intro e he
      obtain ⟨heclass, heib⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heclass).1, heib⟩
  calc
    F.card = ∑ c ∈ C, (F.filter fun e => color e.1 = c).card :=
      Finset.card_eq_sum_card_fiberwise hcolors
    _ ≤ ∑ _c ∈ C, k * B.card := Finset.sum_le_sum hclass
    _ = k * C.card * B.card := by simp [Nat.mul_comm, Nat.mul_left_comm]

open scoped Classical in
/-- At most `2*M` classes with multiplicity two give the budget `4*M*|B|`. -/
theorem card_le_four_mul_of_two_mul_colors
    (F : Finset (Pin × Circle)) (B : Finset Blue) (C : Finset Color) (M : ℕ)
    (window : Pin → Blue → Prop) (witness : Pin × Circle → Blue → Prop)
    (color : Pin → Color)
    (hexists : ∀ e ∈ F, ∃ b ∈ B, window e.1 b ∧ witness e b)
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hdisjoint : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → ∀ b,
      window e.1 b → window e'.1 b → e.1 = e'.1)
    (hmultiplicity : ∀ i b, (F.filter fun e => e.1 = i ∧ witness e b).card ≤ 2)
    (hC : C.card ≤ 2 * M) :
    F.card ≤ 4 * M * B.card := by
  calc
    F.card ≤ 2 * C.card * B.card :=
      card_le_of_colored_windows F B C 2 window witness color hexists hcolors
        hdisjoint hmultiplicity
    _ ≤ 2 * (2 * M) * B.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
    _ = 4 * M * B.card := by simp [← Nat.mul_assoc]

end W15PinWindowCounting

namespace W15SeparatedPins

open EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Circle := Sphere Plane

def bluePoint (x : ℝ) : Plane := !₂[x, 0]
def pinPoint (h : ℝ) : Plane := !₂[0, h]

/-- The ordinary coordinate expression for squared distance in this plane. -/
theorem dist_sq_coordinates (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A blue-axis contact supplies the first equation of the verified pin identity. -/
theorem blue_contact_equation {s : Circle} {x : ℝ}
    (hr : s.radius = 1) (hx : bluePoint x ∈ s) :
    (x - s.center 0) ^ 2 + (s.center 1) ^ 2 = 1 := by
  have hd : dist (bluePoint x) s.center ^ 2 = 1 := by
    rw [mem_sphere.mp hx, hr]
    simp
  rw [dist_sq_coordinates] at hd
  change (x - s.center 0) ^ 2 + (0 - s.center 1) ^ 2 = 1 at hd
  simpa only [zero_sub, neg_sq] using hd

/-- A perpendicular pin contact supplies the third equation of the pin identity. -/
theorem pin_contact_equation {s : Circle} {h : ℝ}
    (hr : s.radius = 1) (hh : pinPoint h ∈ s) :
    (s.center 0) ^ 2 + (h - s.center 1) ^ 2 = 1 := by
  have hd : dist (pinPoint h) s.center ^ 2 = 1 := by
    rw [mem_sphere.mp hh, hr]
    simp
  rw [dist_sq_coordinates] at hd
  change (0 - s.center 0) ^ 2 + (h - s.center 1) ^ 2 = 1 at hd
  simpa only [zero_sub, neg_sq] using hd

/-- A positive-height pin differs from every blue-axis point. -/
theorem pin_ne_blue {h x : ℝ} (hh : 0 < h) : pinPoint h ≠ bluePoint x := by
  intro heq
  have hy := congrArg (fun p : Plane => p 1) heq
  change h = 0 at hy
  linarith

/-- Centers of unit circles through a point lie on its dual unit circle. -/
theorem center_mem_dual {s : Circle} {p : Plane}
    (hr : s.radius = 1) (hp : p ∈ s) : s.center ∈ (⟨p, 1⟩ : Circle) := by
  change dist s.center p = 1
  rw [dist_comm]
  exact (mem_sphere.mp hp).trans hr

/-- Apply Mathlib's two-sphere intersection theorem to the centers of three
unit circles through two fixed distinct points. -/
theorem third_unit_circle_eq_or_eq {p q : Plane} (hpq : p ≠ q)
    {s₁ s₂ s₃ : Circle} (h₁r : s₁.radius = 1) (h₂r : s₂.radius = 1)
    (h₃r : s₃.radius = 1) (h₁p : p ∈ s₁) (h₂p : p ∈ s₂) (h₃p : p ∈ s₃)
    (h₁q : q ∈ s₁) (h₂q : q ∈ s₂) (h₃q : q ∈ s₃) (hne : s₁ ≠ s₂) :
    s₃ = s₁ ∨ s₃ = s₂ := by
  have hdual : (⟨p, 1⟩ : Circle) ≠ (⟨q, 1⟩ : Circle) := by
    intro heq
    exact hpq (congrArg Sphere.center heq)
  have hcenters : s₁.center ≠ s₂.center := by
    intro heq
    exact hne (Sphere.ext heq (h₁r.trans h₂r.symm))
  have h := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := Plane) (P := Plane) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    hdual hcenters (center_mem_dual h₁r h₁p) (center_mem_dual h₂r h₂p)
    (center_mem_dual h₃r h₃p) (center_mem_dual h₁r h₁q)
    (center_mem_dual h₂r h₂q) (center_mem_dual h₃r h₃q)
  exact h.imp (fun hc => Sphere.ext hc (h₃r.trans h₁r.symm))
    (fun hc => Sphere.ext hc (h₃r.trans h₂r.symm))

open scoped Classical in
/-- The fixed-pin/blue multiplicity needed by the generic charging theorem. -/
theorem fixed_pin_blue_multiplicity (F : Finset (ℝ × Circle))
    (hheight : ∀ e ∈ F, 1 ≤ e.1)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2) (h x : ℝ) :
    (F.filter fun e => e.1 = h ∧ bluePoint x ∈ e.2).card ≤ 2 := by
  classical
  by_contra hcard
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hcard)
  obtain ⟨he₁F, he₁h, he₁x⟩ := Finset.mem_filter.mp he₁
  obtain ⟨he₂F, he₂h, he₂x⟩ := Finset.mem_filter.mp he₂
  obtain ⟨he₃F, he₃h, he₃x⟩ := Finset.mem_filter.mp he₃
  have hh : 1 ≤ h := by simpa only [he₁h] using hheight e₁ he₁F
  have hp₁ : pinPoint h ∈ e₁.2 := by simpa only [he₁h] using hpin e₁ he₁F
  have hp₂ : pinPoint h ∈ e₂.2 := by simpa only [he₂h] using hpin e₂ he₂F
  have hp₃ : pinPoint h ∈ e₃.2 := by simpa only [he₃h] using hpin e₃ he₃F
  have hne : e₁.2 ≠ e₂.2 := by
    intro heq
    exact h₁₂ (Prod.ext (he₁h.trans he₂h.symm) heq)
  have hor := third_unit_circle_eq_or_eq (pin_ne_blue (show 0 < h by linarith))
    (hunit e₁ he₁F) (hunit e₂ he₂F) (hunit e₃ he₃F)
    hp₁ hp₂ hp₃ he₁x he₂x he₃x hne
  rcases hor with hs₃₁ | hs₃₂
  · exact h₁₃ (Prod.ext (he₁h.trans he₃h.symm) hs₃₁.symm)
  · exact h₂₃ (Prod.ext (he₂h.trans he₃h.symm) hs₃₂.symm)

/-- Every counted circle has a blue contact in the pin's separated window. -/
theorem exists_blue_in_window (B : Finset ℝ) {h a : ℝ} {s : Circle}
    (hlo : 1 ≤ h) (hr : s.radius = 1) (hp : pinPoint h ∈ s)
    (hblue : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ bluePoint x ∈ s ∧ bluePoint y ∈ s)
    (ha : a < h * (2 - h)) :
    ∃ x ∈ B, (a < x ^ 2 ∧ x ^ 2 ≤ 4 - h ^ 2) ∧ bluePoint x ∈ s := by
  obtain ⟨x, hxB, y, hyB, hxy, hxs, hys⟩ := hblue
  have hrel := W15PinAnnuli.perpendicular_pin_relation hxy
    (blue_contact_equation hr hxs) (blue_contact_equation hr hys)
    (pin_contact_equation hr hp)
  have hw := W15PinAnnuli.separated_window_contact hlo
    (sq_nonneg x) (sq_nonneg y) hrel ha
  rcases hw with hx | hy
  · exact ⟨x, hxB, hx, hxs⟩
  · exact ⟨y, hyB, hy, hys⟩

/-- A concrete restricted unit-circle count for separated perpendicular pins.

The finite family counts pin-circle pairs. The real windows
`(lower h, 4-h²]` must be disjoint for distinct heights occurring in `F`,
and each lower endpoint is below `h(2-h)`. These are explicit separation
conditions, with no global planar reduction or bin-coloring assumption. -/
theorem separated_pin_circle_count (F : Finset (ℝ × Circle)) (B : Finset ℝ)
    (lower : ℝ → ℝ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hlower : ∀ e ∈ F, lower e.1 < e.1 * (2 - e.1))
    (hseparation : ∀ e ∈ F, ∀ e' ∈ F, ∀ r : ℝ,
      (lower e.1 < r ∧ r ≤ 4 - e.1 ^ 2) →
      (lower e'.1 < r ∧ r ≤ 4 - e'.1 ^ 2) → e.1 = e'.1) :
    F.card ≤ 2 * B.card := by
  classical
  apply W15PinWindowCounting.card_le_two_mul_card_of_disjoint_windows F B
    (fun h x => lower h < x ^ 2 ∧ x ^ 2 ≤ 4 - h ^ 2)
    (fun e x => bluePoint x ∈ e.2)
  · intro e he
    exact exists_blue_in_window B (hheight e he).1 (hunit e he) (hpin e he)
      (hblue e he) (hlower e he)
  · intro e he e' he' x hx hx'
    exact hseparation e he e' he' (x ^ 2) hx hx'
  · exact fixed_pin_blue_multiplicity F (fun e he => (hheight e he).1) hunit hpin

end W15SeparatedPins

namespace W15ColoredPins

open W15SeparatedPins

/-- The concrete geometric count when pin windows are disjoint within colors. -/
theorem colored_pin_circle_count {Color : Type*}
    (F : Finset (ℝ × Circle)) (B : Finset ℝ) (C : Finset Color) (M : ℕ)
    (lower : ℝ → ℝ) (color : ℝ → Color)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hlower : ∀ e ∈ F, lower e.1 < e.1 * (2 - e.1))
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hseparation : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → ∀ r : ℝ,
      (lower e.1 < r ∧ r ≤ 4 - e.1 ^ 2) →
      (lower e'.1 < r ∧ r ≤ 4 - e'.1 ^ 2) → e.1 = e'.1)
    (hC : C.card ≤ 2 * M) :
    F.card ≤ 4 * M * B.card := by
  classical
  apply W15PinWindowCounting.card_le_four_mul_of_two_mul_colors F B C M
    (fun h x => lower h < x ^ 2 ∧ x ^ 2 ≤ 4 - h ^ 2)
    (fun e x => bluePoint x ∈ e.2) color
  · intro e he
    exact exists_blue_in_window B (hheight e he).1 (hunit e he) (hpin e he)
      (hblue e he) (hlower e he)
  · exact hcolors
  · intro e he e' he' hc x hx hx'
    exact hseparation e he e' he' hc (x ^ 2) hx hx'
  · exact fixed_pin_blue_multiplicity F (fun e he => (hheight e he).1) hunit hpin
  · exact hC

/-- Deficits separated by a factor of four have disjoint fixed windows `(r/4,r]`. -/
theorem factor_four_colored_pin_circle_count {Color : Type*}
    (F : Finset (ℝ × Circle)) (B : Finset ℝ) (C : Finset Color) (M : ℕ)
    (color : ℝ → Color)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hcolors : ∀ e ∈ F, color e.1 ∈ C)
    (hgap : ∀ e ∈ F, ∀ e' ∈ F, color e.1 = color e'.1 → e.1 ≠ e'.1 →
      4 - e.1 ^ 2 ≤ (4 - e'.1 ^ 2) / 4 ∨
        4 - e'.1 ^ 2 ≤ (4 - e.1 ^ 2) / 4)
    (hC : C.card ≤ 2 * M) :
    F.card ≤ 4 * M * B.card := by
  apply colored_pin_circle_count F B C M (fun h => (4 - h ^ 2) / 4) color
    hheight hunit hpin hblue
  · intro e he
    have hpos := W15PinAnnuli.deficit_pos (hheight e he).1 (hheight e he).2
    have hthird := W15PinAnnuli.one_third_deficit_le_fixed_point
      (hheight e he).1 (hheight e he).2
    linarith
  · exact hcolors
  · intro e he e' he' hc r hr hr'
    by_contra hne
    rcases hgap e he e' he' hc hne with h | h <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
  · exact hC

/-- The real deficit bins have a strict lower endpoint and a closed upper endpoint. -/
def InDeficitBin (h : ℝ) (k : ℕ) : Prop :=
  3 * (1 / 4 : ℝ) ^ (k + 1) < 4 - h ^ 2 ∧
    4 - h ^ 2 ≤ 3 * (1 / 4 : ℝ) ^ k

theorem exists_deficit_bin {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    ∃ k : ℕ, InDeficitBin h k := by
  have hpos := W15PinAnnuli.deficit_pos hlo hhi
  have hle : (4 - h ^ 2) / 3 ≤ 1 := by nlinarith [sq_nonneg (h - 1)]
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < (4 - h ^ 2) / 3 by linarith) hle
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)
  refine ⟨k, ?_, ?_⟩ <;> nlinarith

noncomputable def deficitBin (h : ℝ) : ℕ :=
  if hh : 1 ≤ h ∧ h < 2 then Classical.choose (exists_deficit_bin hh.1 hh.2) else 0

theorem deficitBin_spec {h : ℝ} (hlo : 1 ≤ h) (hhi : h < 2) :
    InDeficitBin h (deficitBin h) := by
  rw [deficitBin, dif_pos ⟨hlo, hhi⟩]
  exact Classical.choose_spec (exists_deficit_bin hlo hhi)

/-- Two distinct bins of the same parity put their deficits more than a factor four apart. -/
theorem same_parity_bin_gap {h g : ℝ} {k l : ℕ}
    (hh : InDeficitBin h k) (hg : InDeficitBin g l)
    (hne : k ≠ l) (hpar : k % 2 = l % 2) :
    4 - h ^ 2 < (4 - g ^ 2) / 4 ∨ 4 - g ^ 2 < (4 - h ^ 2) / 4 := by
  have ordered_gap : ∀ {u v : ℝ} {i j : ℕ}, InDeficitBin u i → InDeficitBin v j →
      i + 2 ≤ j → 4 - v ^ 2 < (4 - u ^ 2) / 4 := by
    intro u v i j hu hv hij
    have hp : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ (i + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hs : (1 / 4 : ℝ) ^ (i + 2) = (1 / 4 : ℝ) ^ (i + 1) / 4 := by
      rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
      ring
    rw [hs] at hp
    have hu' := hu.1
    have hv' := hv.2
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (ordered_gap hh hg (by omega))
  · exact Or.inl (ordered_gap hg hh (by omega))

open scoped Classical in
private noncomputable def rankIn {α : Type*} (H : Finset α) (a : α) : ℕ :=
  if ha : a ∈ H then (H.equivFin ⟨a, ha⟩).val else 0

private theorem rankIn_lt {α : Type*} (H : Finset α) {a : α} (ha : a ∈ H) :
    rankIn H a < H.card := by
  classical
  rw [rankIn, dif_pos ha]
  exact (H.equivFin ⟨a, ha⟩).isLt

private theorem rankIn_injective {α : Type*} (H : Finset α) {a b : α}
    (ha : a ∈ H) (hb : b ∈ H) (heq : rankIn H a = rankIn H b) : a = b := by
  classical
  simp only [rankIn, dif_pos ha, dif_pos hb] at heq
  have hfin : H.equivFin ⟨a, ha⟩ = H.equivFin ⟨b, hb⟩ := Fin.ext heq
  exact congrArg Subtype.val (H.equivFin.injective hfin)

open scoped Classical in
/-- Finite bins of size at most `M` admit bounded ranks, including the case `M=0`. -/
theorem exists_bounded_bin_ranks {α : Type*} (H : Finset α) (bin : α → ℕ) (M : ℕ)
    (hcapacity : ∀ k, (H.filter fun a => bin a = k).card ≤ M) :
    ∃ rank : α → ℕ, (∀ a ∈ H, rank a < M) ∧
      (∀ a ∈ H, ∀ b ∈ H, bin a = bin b → rank a = rank b → a = b) := by
  classical
  let rank : α → ℕ := fun a => rankIn (H.filter fun b => bin b = bin a) a
  refine ⟨rank, ?_, ?_⟩
  · intro a ha
    change rankIn (H.filter fun b => bin b = bin a) a < M
    exact (rankIn_lt (H.filter fun b => bin b = bin a) (a := a)
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)).trans_le (hcapacity (bin a))
  · intro a ha b hb hbin hrank
    apply rankIn_injective (H.filter fun c => bin c = bin b)
      (Finset.mem_filter.mpr ⟨ha, hbin⟩) (Finset.mem_filter.mpr ⟨hb, rfl⟩)
    simpa only [rank, hbin] using hrank

open scoped Classical in
/-- Explicit bin ranks and parity give a concrete geometric `4*M*|B|` bound. -/
theorem bin_rank_pin_circle_count (F : Finset (ℝ × Circle)) (B : Finset ℝ) (M : ℕ)
    (bin rank : ℝ → ℕ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hbin : ∀ e ∈ F, InDeficitBin e.1 (bin e.1))
    (hrank : ∀ e ∈ F, rank e.1 < M)
    (hinj : ∀ e ∈ F, ∀ e' ∈ F,
      bin e.1 = bin e'.1 → rank e.1 = rank e'.1 → e.1 = e'.1) :
    F.card ≤ 4 * M * B.card := by
  classical
  let colors := (Finset.range 2).product (Finset.range M)
  let color : ℝ → ℕ × ℕ := fun h => (bin h % 2, rank h)
  apply factor_four_colored_pin_circle_count F B colors M color
    hheight hunit hpin hblue
  · intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      Finset.mem_range.mpr (hrank e he)⟩
  · intro e he e' he' hcolor hne
    have hpar : bin e.1 % 2 = bin e'.1 % 2 := congrArg Prod.fst hcolor
    have hr : rank e.1 = rank e'.1 := congrArg Prod.snd hcolor
    have hbn : bin e.1 ≠ bin e'.1 := fun hb => hne (hinj e he e' he' hb hr)
    exact (same_parity_bin_gap (hbin e he) (hbin e' he') hbn hpar).imp
      le_of_lt le_of_lt
  · simp [colors]

open scoped Classical in
/-- A concrete bin-occupancy theorem: each actual ratio-four deficit bin contains
at most `M` distinct active pin heights, so the pin-circle family has size at most
`4*M*|B|`. No coloring or ranking is assumed in this final statement. -/
theorem binned_pin_circle_count (F : Finset (ℝ × Circle)) (B : Finset ℝ) (M : ℕ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hcapacity : ∀ k : ℕ,
      ((F.image Prod.fst).filter fun h => InDeficitBin h k).card ≤ M) :
    F.card ≤ 4 * M * B.card := by
  classical
  let H := F.image Prod.fst
  have hbin : ∀ h ∈ H, InDeficitBin h (deficitBin h) := by
    intro h hh
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
    exact deficitBin_spec (hheight e he).1 (hheight e he).2
  have hcap : ∀ k, (H.filter fun h => deficitBin h = k).card ≤ M := by
    intro k
    apply (Finset.card_le_card ?_).trans (hcapacity k)
    intro h hh
    obtain ⟨hhH, hhk⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hhH, by simpa only [hhk] using hbin h hhH⟩
  obtain ⟨rank, hrank, hinj⟩ := exists_bounded_bin_ranks H deficitBin M hcap
  apply bin_rank_pin_circle_count F B M deficitBin rank hheight hunit hpin hblue
  · intro e he
    exact hbin e.1 (Finset.mem_image_of_mem _ he)
  · intro e he
    exact hrank e.1 (Finset.mem_image_of_mem _ he)
  · intro e he e' he' hb hr
    exact hinj e.1 (Finset.mem_image_of_mem _ he) e'.1 (Finset.mem_image_of_mem _ he') hb hr

end W15ColoredPins

#print axioms W15ColoredPins.colored_pin_circle_count
#print axioms W15ColoredPins.factor_four_colored_pin_circle_count
#print axioms W15ColoredPins.exists_deficit_bin
#print axioms W15ColoredPins.deficitBin_spec
#print axioms W15ColoredPins.same_parity_bin_gap
#print axioms W15ColoredPins.exists_bounded_bin_ranks
#print axioms W15ColoredPins.bin_rank_pin_circle_count
#print axioms W15ColoredPins.binned_pin_circle_count

namespace W15SinglePin

open W15SeparatedPins

open scoped Classical in
/-- For one pin, two blue contacts per circle and at most two circles per
pin-blue pair give the sharp double-counting bound `|circles| ≤ |B|`. -/
theorem fixed_pin_circle_count (F : Finset (ℝ × Circle)) (B : Finset ℝ) (h : ℝ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2) :
    (F.filter fun e => e.1 = h).card ≤ B.card := by
  classical
  let S := F.filter fun e => e.1 = h
  have hdouble : S.card * 2 ≤ B.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun e x => bluePoint x ∈ e.2)
    · intro e he
      obtain ⟨x, hx, y, hy, hxy, hxc, hyc⟩ := hblue e (Finset.mem_filter.mp he).1
      exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩,
        y, Finset.mem_filter.mpr ⟨hy, hyc⟩, hxy⟩
    · intro x _hx
      simpa only [Finset.bipartiteBelow, S, Finset.filter_filter] using
        fixed_pin_blue_multiplicity F hheight hunit hpin h x
  change S.card ≤ B.card
  omega

end W15SinglePin

#print axioms W15SinglePin.fixed_pin_circle_count


/-!
# A density-preserving extraction into one bin

This finite weighted argument isolates the concentration step for the
perpendicular-pin research. The bin-counting budget remains an explicit
hypothesis. It is not a geometric reduction of the unrestricted conjecture.
-/

namespace W15DensityPreservingBins

open scoped BigOperators

variable {ι : Type*}

open scoped Classical in
/-- If a bounded family has density delta, at least delta/2 of its
members have weight at least delta*N/2. -/
theorem good_filter_card_lower (A : Finset ι) (weight : ι → ℝ)
    {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hupper : ∀ i ∈ A, weight i ≤ N)
    (hdense : δ * (A.card : ℝ) * N ≤ ∑ i ∈ A, weight i) :
    δ * (A.card : ℝ) / 2 ≤
      ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ) := by
  classical
  have hbase : 0 ≤ δ * N / 2 := by positivity
  have hpoint : ∀ i ∈ A,
      weight i ≤ (if δ * N / 2 ≤ weight i then N else 0) + δ * N / 2 := by
    intro i hi
    by_cases hg : δ * N / 2 ≤ weight i
    · rw [if_pos hg]
      exact (hupper i hi).trans (le_add_of_nonneg_right hbase)
    · rw [if_neg hg, zero_add]
      exact le_of_lt (lt_of_not_ge hg)
  have hsum : (∑ i ∈ A, weight i) ≤
      ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ) * N +
        (A.card : ℝ) * (δ * N / 2) := by
    calc
      (∑ i ∈ A, weight i) ≤
          ∑ i ∈ A, ((if δ * N / 2 ≤ weight i then N else 0) + δ * N / 2) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
  exact le_of_mul_le_mul_left (by nlinarith :
    N * (δ * (A.card : ℝ) / 2) ≤
      N * ((A.filter fun i => δ * N / 2 ≤ weight i).card : ℝ)) hN

open scoped Classical in
/-- Every subset of the good members retains its pointwise density. -/
theorem good_subfamily_sum_lower (A S : Finset ι) (weight : ι → ℝ)
    {N δ : ℝ}
    (hS : S ⊆ A.filter fun i => δ * N / 2 ≤ weight i) :
    (δ / 2) * (S.card : ℝ) * N ≤ ∑ i ∈ S, weight i := by
  classical
  have hs := Finset.sum_le_sum (s := S) (f := fun _ => δ * N / 2)
    (g := weight) (fun i hi => (Finset.mem_filter.mp (hS hi)).2)
  simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hs

open scoped Classical in
/-- A subfamily-wise bound by four times the largest bin yields a single
bin of size at least delta^2*|A|/16 retaining density delta/2.

The existential bin budget is an explicit combinatorial input. It is
available when a geometric 4*M*N theorem is known and M is attained. -/
theorem exists_dense_bin_subfamily (A : Finset ι) (weight : ι → ℝ)
    (bin : ι → ℕ) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hupper : ∀ i ∈ A, weight i ≤ N)
    (hdense : δ * (A.card : ℝ) * N ≤ ∑ i ∈ A, weight i)
    (hbudget : ∀ S ⊆ A, ∃ k : ℕ,
      (∑ i ∈ S, weight i) ≤
        4 * ((S.filter fun i => bin i = k).card : ℝ) * N) :
    ∃ k : ℕ, ∃ S : Finset ι, S ⊆ A ∧ (∀ i ∈ S, bin i = k) ∧
      δ ^ 2 * (A.card : ℝ) / 16 ≤ (S.card : ℝ) ∧
      (δ / 2) * (S.card : ℝ) * N ≤ ∑ i ∈ S, weight i := by
  classical
  let G := A.filter fun i => δ * N / 2 ≤ weight i
  have hGA : G ⊆ A := Finset.filter_subset _ _
  have hgcard : δ * (A.card : ℝ) / 2 ≤ (G.card : ℝ) :=
    good_filter_card_lower A weight hN hδ hupper hdense
  have hgsum : (δ / 2) * (G.card : ℝ) * N ≤ ∑ i ∈ G, weight i :=
    good_subfamily_sum_lower A G weight (Finset.Subset.refl _)
  obtain ⟨k, hk⟩ := hbudget G hGA
  let S := G.filter fun i => bin i = k
  have hSG : S ⊆ G := Finset.filter_subset _ _
  have hbin : δ * (G.card : ℝ) / 2 ≤ 4 * (S.card : ℝ) :=
    le_of_mul_le_mul_left (by nlinarith :
      N * (δ * (G.card : ℝ) / 2) ≤ N * (4 * (S.card : ℝ))) hN
  have hscaled := mul_le_mul_of_nonneg_left hgcard hδ
  refine ⟨k, S, hSG.trans hGA, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · nlinarith
  · exact good_subfamily_sum_lower A S weight hSG

end W15DensityPreservingBins

#print axioms W15DensityPreservingBins.good_filter_card_lower
#print axioms W15DensityPreservingBins.good_subfamily_sum_lower
#print axioms W15DensityPreservingBins.exists_dense_bin_subfamily

/-! New assembly bridge follows. -/

namespace W15PinConcentration

open W15SeparatedPins W15ColoredPins
open scoped BigOperators

/-- Strict lower and closed upper endpoints make the actual deficit bin unique. -/
theorem inDeficitBin_unique {h : ℝ} {k l : ℕ}
    (hk : InDeficitBin h k) (hl : InDeficitBin h l) : k = l := by
  have no_lt : ∀ {i j : ℕ}, InDeficitBin h i → InDeficitBin h j → i < j → False := by
    intro i j hi hj hij
    have hp : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hij)
    have hlo := hi.1
    have hhi := hj.2
    nlinarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_lt hk hl hlt
  · exact no_lt hl hk hgt

/-- The chosen bin agrees with every actual bin containing an admissible height. -/
theorem inDeficitBin_iff_deficitBin_eq {h : ℝ} {k : ℕ}
    (hlo : 1 ≤ h) (hhi : h < 2) :
    InDeficitBin h k ↔ deficitBin h = k := by
  constructor
  · intro hk
    exact inDeficitBin_unique (deficitBin_spec hlo hhi) hk
  · intro hk
    simpa only [hk] using deficitBin_spec hlo hhi

open scoped Classical in
/-- A nonempty finite family has an occupied bin of maximal cardinality. -/
theorem exists_largest_occupied_bin {α : Type*} (S : Finset α) (bin : α → ℕ)
    (hS : S.Nonempty) :
    ∃ k ∈ S.image bin, ∀ j : ℕ,
      (S.filter fun a => bin a = j).card ≤ (S.filter fun a => bin a = k).card := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (S.image bin)
    (fun j => (S.filter fun a => bin a = j).card) (hS.image bin)
  refine ⟨k, hk, ?_⟩
  intro j
  by_cases hj : j ∈ S.image bin
  · exact hmax j hj
  · have hempty : (S.filter fun a => bin a = j) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨haS, haj⟩ := Finset.mem_filter.mp ha
      exact hj (Finset.mem_image.mpr ⟨a, haS, haj⟩)
    rw [hempty]
    exact Nat.zero_le _

open scoped Classical in
/-- The weight of retained pins is exactly the cardinality of the retained family. -/
theorem sum_pin_weights_eq_filter_card (F : Finset (ℝ × Circle)) (S : Finset ℝ) :
    (∑ h ∈ S, ((F.filter fun e => e.1 = h).card : ℝ)) =
      ((F.filter fun e => e.1 ∈ S).card : ℝ) := by
  classical
  have hfiber : ∀ h ∈ S,
      (F.filter fun e => e.1 ∈ S).filter (fun e => e.1 = h) =
        F.filter (fun e => e.1 = h) := by
    intro h hh
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨heF, _heS⟩, heh⟩
      exact ⟨heF, heh⟩
    · rintro ⟨heF, heh⟩
      exact ⟨⟨heF, by simpa only [heh] using hh⟩, heh⟩
  have hnat : (F.filter fun e => e.1 ∈ S).card =
      ∑ h ∈ S, (F.filter fun e => e.1 = h).card := by
    calc
      _ = ∑ h ∈ S, ((F.filter fun e => e.1 ∈ S).filter
          (fun e => e.1 = h)).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (fun _ he => (Finset.mem_filter.mp he).2)
      _ = _ := Finset.sum_congr rfl (fun h hh => congrArg Finset.card (hfiber h hh))
  simpa only [Nat.cast_sum] using (congrArg (fun n : ℕ => (n : ℝ)) hnat).symm

open scoped Classical in
/-- Every retained pin subfamily satisfies the weighted budget for some occupied
bin; the empty subfamily is treated separately. No coloring hypothesis remains. -/
theorem exists_pin_subfamily_bin_budget
    (F : Finset (ℝ × Circle)) (B S : Finset ℝ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2) :
    ∃ k : ℕ, (∑ h ∈ S, ((F.filter fun e => e.1 = h).card : ℝ)) ≤
      4 * ((S.filter fun h => deficitBin h = k).card : ℝ) * (B.card : ℝ) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨k, _hk, hmax⟩ := exists_largest_occupied_bin S deficitBin hS
    let G := F.filter fun e => e.1 ∈ S
    let M := (S.filter fun h => deficitBin h = k).card
    have hcapacity : ∀ j : ℕ,
        ((G.image Prod.fst).filter fun h => InDeficitBin h j).card ≤ M := by
      intro j
      have hsub : ((G.image Prod.fst).filter fun h => InDeficitBin h j) ⊆
          S.filter (fun h => deficitBin h = j) := by
        intro h hh
        obtain ⟨hhG, hhbin⟩ := Finset.mem_filter.mp hh
        obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp hhG
        have heF : e ∈ F := (Finset.mem_filter.mp heG).1
        have heS : e.1 ∈ S := (Finset.mem_filter.mp heG).2
        exact Finset.mem_filter.mpr ⟨heS,
          (inDeficitBin_iff_deficitBin_eq (hheight e heF).1 (hheight e heF).2).mp hhbin⟩
      exact (Finset.card_le_card hsub).trans (hmax j)
    have hgeom : G.card ≤ 4 * M * B.card :=
      binned_pin_circle_count G B M
        (fun e he => hheight e (Finset.mem_filter.mp he).1)
        (fun e he => hunit e (Finset.mem_filter.mp he).1)
        (fun e he => hpin e (Finset.mem_filter.mp he).1)
        (fun e he => hblue e (Finset.mem_filter.mp he).1)
        hcapacity
    refine ⟨k, ?_⟩
    rw [sum_pin_weights_eq_filter_card]
    exact_mod_cast hgeom
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    refine ⟨0, ?_⟩
    simp

open scoped Classical in
/-- A dense geometric pin-circle family retains positive density on many active
pins in one actual ratio-four deficit bin. This is a restricted concentration
theorem, not the unrestricted Erdos 104 little-o statement. -/
theorem exists_dense_actual_deficit_bin
    (F : Finset (ℝ × Circle)) (B : Finset ℝ) {δ : ℝ}
    (hB : B.Nonempty) (hδ : 0 < δ)
    (hheight : ∀ e ∈ F, 1 ≤ e.1 ∧ e.1 < 2)
    (hunit : ∀ e ∈ F, e.2.radius = 1)
    (hpin : ∀ e ∈ F, pinPoint e.1 ∈ e.2)
    (hblue : ∀ e ∈ F, ∃ x ∈ B, ∃ y ∈ B,
      x ≠ y ∧ bluePoint x ∈ e.2 ∧ bluePoint y ∈ e.2)
    (hdense : δ * ((F.image Prod.fst).card : ℝ) * (B.card : ℝ) ≤ (F.card : ℝ)) :
    ∃ k : ℕ, ∃ A : Finset ℝ,
      A ⊆ F.image Prod.fst ∧ (∀ h ∈ A, InDeficitBin h k) ∧
      δ ^ 2 * ((F.image Prod.fst).card : ℝ) / 16 ≤ (A.card : ℝ) ∧
      (δ / 2) * (A.card : ℝ) * (B.card : ℝ) ≤
        ((F.filter fun e => e.1 ∈ A).card : ℝ) := by
  classical
  let H := F.image Prod.fst
  let weight : ℝ → ℝ := fun h => ((F.filter fun e => e.1 = h).card : ℝ)
  have hN : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hupper : ∀ h ∈ H, weight h ≤ (B.card : ℝ) := by
    intro h _hh
    have hc := W15SinglePin.fixed_pin_circle_count F B h
      (fun e he => (hheight e he).1) hunit hpin hblue
    exact_mod_cast hc
  have htotal : (∑ h ∈ H, weight h) = (F.card : ℝ) := by
    have hnat : F.card = ∑ h ∈ H, (F.filter fun e => e.1 = h).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (fun _ he => Finset.mem_image_of_mem _ he)
    simpa only [weight, Nat.cast_sum] using
      (congrArg (fun n : ℕ => (n : ℝ)) hnat).symm
  have hdense' : δ * (H.card : ℝ) * (B.card : ℝ) ≤ ∑ h ∈ H, weight h := by
    rw [htotal]
    exact hdense
  have hbudget : ∀ S ⊆ H, ∃ k : ℕ,
      (∑ h ∈ S, weight h) ≤
        4 * ((S.filter fun h => deficitBin h = k).card : ℝ) * (B.card : ℝ) := by
    intro S _hS
    exact exists_pin_subfamily_bin_budget F B S hheight hunit hpin hblue
  obtain ⟨k, A, hAH, hbin, hlarge, hretained⟩ :=
    W15DensityPreservingBins.exists_dense_bin_subfamily H weight deficitBin
      hN hδ.le hupper hdense' hbudget
  refine ⟨k, A, hAH, ?_, hlarge, ?_⟩
  · intro h hh
    obtain ⟨e, heF, heh⟩ := Finset.mem_image.mp (hAH hh)
    have hhgt : 1 ≤ h ∧ h < 2 := by simpa only [heh] using hheight e heF
    exact (inDeficitBin_iff_deficitBin_eq hhgt.1 hhgt.2).mpr (hbin h hh)
  · rw [← sum_pin_weights_eq_filter_card F A]
    exact hretained

end W15PinConcentration

#print axioms W15PinConcentration.inDeficitBin_unique
#print axioms W15PinConcentration.inDeficitBin_iff_deficitBin_eq
#print axioms W15PinConcentration.exists_largest_occupied_bin
#print axioms W15PinConcentration.sum_pin_weights_eq_filter_card
#print axioms W15PinConcentration.exists_pin_subfamily_bin_budget
#print axioms W15PinConcentration.exists_dense_actual_deficit_bin

#print axioms W15PinAnnuli.perpendicular_pin_relation
#print axioms W15PinAnnuli.relation_upper_bounds
#print axioms W15PinAnnuli.fixed_point_le_max
#print axioms W15PinAnnuli.one_third_deficit_le_fixed_point
#print axioms W15PinAnnuli.deficit_pos
#print axioms W15PinAnnuli.separated_window_contact
#print axioms W15PinAnnuli.quarter_deficit_window_contact
#print axioms W15PinWindowCounting.card_le_of_window_charge
#print axioms W15PinWindowCounting.card_le_of_disjoint_windows
#print axioms W15PinWindowCounting.card_le_two_mul_card_of_disjoint_windows
#print axioms W15PinWindowCounting.card_le_of_colored_windows
#print axioms W15PinWindowCounting.card_le_four_mul_of_two_mul_colors
#print axioms W15SeparatedPins.dist_sq_coordinates
#print axioms W15SeparatedPins.blue_contact_equation
#print axioms W15SeparatedPins.pin_contact_equation
#print axioms W15SeparatedPins.pin_ne_blue
#print axioms W15SeparatedPins.center_mem_dual
#print axioms W15SeparatedPins.third_unit_circle_eq_or_eq
#print axioms W15SeparatedPins.fixed_pin_blue_multiplicity
#print axioms W15SeparatedPins.exists_blue_in_window
#print axioms W15SeparatedPins.separated_pin_circle_count
#print axioms W15ColoredPins.colored_pin_circle_count
#print axioms W15ColoredPins.factor_four_colored_pin_circle_count
#print axioms W15ColoredPins.exists_deficit_bin
#print axioms W15ColoredPins.deficitBin_spec
#print axioms W15ColoredPins.same_parity_bin_gap
#print axioms W15ColoredPins.exists_bounded_bin_ranks
#print axioms W15ColoredPins.bin_rank_pin_circle_count
#print axioms W15ColoredPins.binned_pin_circle_count
#print axioms W15SinglePin.fixed_pin_circle_count
#print axioms W15DensityPreservingBins.good_filter_card_lower
#print axioms W15DensityPreservingBins.good_subfamily_sum_lower
#print axioms W15DensityPreservingBins.exists_dense_bin_subfamily
#print axioms W15PinConcentration.inDeficitBin_unique
#print axioms W15PinConcentration.inDeficitBin_iff_deficitBin_eq
#print axioms W15PinConcentration.exists_largest_occupied_bin
#print axioms W15PinConcentration.sum_pin_weights_eq_filter_card
#print axioms W15PinConcentration.exists_pin_subfamily_bin_budget
#print axioms W15PinConcentration.exists_dense_actual_deficit_bin
