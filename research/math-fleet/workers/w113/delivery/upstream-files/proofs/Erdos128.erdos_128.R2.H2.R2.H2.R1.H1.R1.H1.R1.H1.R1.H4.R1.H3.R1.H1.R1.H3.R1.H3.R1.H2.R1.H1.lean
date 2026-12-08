import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9031 := AffineClosure.negative t8835 l8835
def l9031 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t9032 := AffineClosure.positive t9031 l9031
def l9032 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t9232 := AffineClosure.negative t9032 l9032
def l9232 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9233 := AffineClosure.positive t9232 l9232
def l9233 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9234 := AffineClosure.positive t9233 l9233
def l9234 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t9274 := AffineClosure.negative t9234 l9234
def l9274 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t9275 := AffineClosure.positive t9274 l9274
def l9275 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,1,1]
def t9276 := AffineClosure.positive t9275 l9275
def l9276 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t9277 := AffineClosure.positive t9276 l9276
def l9277 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,1,1,-1,-1,-1]
def t9278 := AffineClosure.positive t9277 l9277
def l9278 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t9279 := AffineClosure.positive t9278 l9278
def t9280 := AffineClosure.negative t9278 l9278
def l9280 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9281 := AffineClosure.positive t9280 l9280
def l9281 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t9282 := AffineClosure.positive t9281 l9281
def l9282 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9283 := AffineClosure.positive t9282 l9282
def t9284 := AffineClosure.negative t9282 l9282
def t9285 := AffineClosure.negative t9281 l9281
def t9286 := AffineClosure.negative t9280 l9280
def l9286 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t9287 := AffineClosure.positive t9286 l9286
def t9288 := AffineClosure.negative t9286 l9286
def l9288 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9289 := AffineClosure.positive t9288 l9288
def l9289 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9290 := AffineClosure.positive t9289 l9289
def l9290 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9291 := AffineClosure.positive t9290 l9290
def t9292 := AffineClosure.negative t9290 l9290
def l9292 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9293 := AffineClosure.positive t9292 l9292
def t9294 := AffineClosure.negative t9292 l9292
def l9294 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t9295 := AffineClosure.positive t9294 l9294
def t9296 := AffineClosure.negative t9294 l9294
def l9296 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9297 := AffineClosure.positive t9296 l9296
def t9298 := AffineClosure.negative t9296 l9296
def t9299 := AffineClosure.negative t9289 l9289
def t9300 := AffineClosure.negative t9288 l9288
def t9301 := AffineClosure.negative t9277 l9277
def l9301 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9302 := AffineClosure.positive t9301 l9301
def t9303 := AffineClosure.negative t9301 l9301
def t9304 := AffineClosure.negative t9276 l9276
def l9304 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,-1,1,-1,-1]
def t9305 := AffineClosure.positive t9304 l9304
def l9305 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9306 := AffineClosure.positive t9305 l9305
def l9306 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9307 := AffineClosure.positive t9306 l9306
def t9308 := AffineClosure.negative t9306 l9306
def l9308 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9309 := AffineClosure.positive t9308 l9308
def l9309 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9310 := AffineClosure.positive t9309 l9309
def l9310 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9311 := AffineClosure.positive t9310 l9310
def t9312 := AffineClosure.negative t9310 l9310
def t9313 := AffineClosure.negative t9309 l9309
def t9314 := AffineClosure.negative t9308 l9308
def t9315 := AffineClosure.negative t9305 l9305
def t9316 := AffineClosure.negative t9304 l9304
def l9316 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9317 := AffineClosure.positive t9316 l9316
def t9318 := AffineClosure.negative t9316 l9316
def t9319 := AffineClosure.negative t9275 l9275
def l9319 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9320 := AffineClosure.positive t9319 l9319
def l9320 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9321 := AffineClosure.positive t9320 l9320
def l9321 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t9322 := AffineClosure.positive t9321 l9321
def l9322 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9323 := AffineClosure.positive t9322 l9322
def t9324 := AffineClosure.negative t9322 l9322
def t9325 := AffineClosure.negative t9321 l9321
def l9325 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9326 := AffineClosure.positive t9325 l9325
def l9326 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9327 := AffineClosure.positive t9326 l9326
def t9328 := AffineClosure.negative t9326 l9326
def t9329 := AffineClosure.negative t9325 l9325
def l9329 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t9330 := AffineClosure.positive t9329 l9329
def t9331 := AffineClosure.negative t9329 l9329
def l9331 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9332 := AffineClosure.positive t9331 l9331
def t9333 := AffineClosure.negative t9331 l9331
def t9334 := AffineClosure.negative t9320 l9320
def l9334 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9335 := AffineClosure.positive t9334 l9334
def l9335 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9336 := AffineClosure.positive t9335 l9335
def l9336 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9337 := AffineClosure.positive t9336 l9336
def l9337 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,-1,1]
def t9338 := AffineClosure.positive t9337 l9337
def t9339 := AffineClosure.negative t9337 l9337
def l9339 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t9340 := AffineClosure.positive t9339 l9339
def l9340 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9341 := AffineClosure.positive t9340 l9340
def t9342 := AffineClosure.negative t9340 l9340
def t9343 := AffineClosure.negative t9339 l9339
def t9344 := AffineClosure.negative t9336 l9336
def t9345 := AffineClosure.negative t9335 l9335
def l9345 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t9346 := AffineClosure.positive t9345 l9345
def l9346 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t9347 := AffineClosure.positive t9346 l9346
def t9348 := AffineClosure.negative t9346 l9346
def t9349 := AffineClosure.negative t9345 l9345
def t9350 := AffineClosure.negative t9334 l9334
def l9350 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t9351 := AffineClosure.positive t9350 l9350
def l9351 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9352 := AffineClosure.positive t9351 l9351
def l9352 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9353 := AffineClosure.positive t9352 l9352
def l9353 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9354 := AffineClosure.positive t9353 l9353
def t9355 := AffineClosure.negative t9353 l9353
def t9356 := AffineClosure.negative t9352 l9352
def l9356 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9357 := AffineClosure.positive t9356 l9356
def t9358 := AffineClosure.negative t9356 l9356
def t9359 := AffineClosure.negative t9351 l9351
def t9360 := AffineClosure.negative t9350 l9350
def l9360 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9361 := AffineClosure.positive t9360 l9360
def l9361 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9362 := AffineClosure.positive t9361 l9361
def l9362 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9363 := AffineClosure.positive t9362 l9362
def t9364 := AffineClosure.negative t9362 l9362
def t9365 := AffineClosure.negative t9361 l9361
def t9366 := AffineClosure.negative t9360 l9360
def l9366 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9367 := AffineClosure.positive t9366 l9366
def l9367 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9368 := AffineClosure.positive t9367 l9367
def l9368 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9369 := AffineClosure.positive t9368 l9368
def t9370 := AffineClosure.negative t9368 l9368
def t9371 := AffineClosure.negative t9367 l9367
def t9372 := AffineClosure.negative t9366 l9366
def l9372 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9373 := AffineClosure.positive t9372 l9372
def t9374 := AffineClosure.negative t9372 l9372
def t9375 := AffineClosure.negative t9319 l9319
def l9375 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9376 := AffineClosure.positive t9375 l9375
def t9377 := AffineClosure.negative t9375 l9375
def l9377 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9378 := AffineClosure.positive t9377 l9377
def l9378 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9379 := AffineClosure.positive t9378 l9378
def t9380 := AffineClosure.negative t9378 l9378
def t9381 := AffineClosure.negative t9377 l9377
def l9381 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t9382 := AffineClosure.positive t9381 l9381
def l9382 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9383 := AffineClosure.positive t9382 l9382
def l9383 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9384 := AffineClosure.positive t9383 l9383
def t9385 := AffineClosure.negative t9383 l9383
def l9385 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9386 := AffineClosure.positive t9385 l9385
def t9387 := AffineClosure.negative t9385 l9385
def t9388 := AffineClosure.negative t9382 l9382
def t9389 := AffineClosure.negative t9381 l9381
end W113Vega13.C00

namespace W113Vega13.C00.N9279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21d6b,0x1021010100111,[.raw 2 0x1f777d5 19 0x5330a240a22021d04160215020e0f0f013902]⟩,⟨2,17896,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390222020206]⟩,⟨2,0x26ad0,0x110101021000,[.raw 2 0x35ddf7f 19 0x139020a3305320a24021d041a021502130f0f]⟩,⟨2,0x288de,0x120101011000,[.raw 2 0x37ddd7f 19 0x1390205330a240a22021d04160215020e0f0f]⟩,⟨2,739,0x110101021001,[.raw 2 0x35ddf7d 10 0x1390200040133020104]⟩,⟨2,0x35d8b,0x110020001111,[.raw 2 0x35fff55 23 0x132020a39053505340a330a31052b0a24061904180f13]⟩,⟨2,75177,0x120100111100,[.raw 2 0x37df55f 10 0x1390222020206012b02]⟩,⟨2,47876,0x110101021011,[.raw 2 0x35ddf75 35 0x1cd392d375032143101962c012901b424142366210a1e1c1c32192a1303a91b013302]⟩,⟨2,81941,0x110121001011,[.raw 2 0x35ddf75 25 0xa3905350a320a31052c0a24021f021e041902171415013302]⟩,⟨2,2601,0x1001010120111,[.raw 2 0x1f777d5 19 0xa3305320a24021d041a021502130f0f013902]⟩,⟨2,61741,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa3905350531052c0a22041906180f0f012e02]⟩,⟨2,28345,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9279.length) := [(11306,0,0),(22524,0,1),(21690,0,2),(21466,0,3),(21835,0,4),(22616,0,5),(21855,0,6),(22086,0,7),(21794,0,8),(21776,0,9),(21380,0,10),(21666,0,11),(21901,0,12),(27687,0,19),(0x2de04,0,25),(0x29257,0,44),(0x294377,0,54),(0xb4fef,0,57),(10817,1,1),(21348,1,2),(22130,1,3),(22325,1,4),(22608,1,5),(21660,1,6),(21486,1,7),(22135,1,8),(22135,1,9),(21515,1,10),(21816,1,11),(21562,1,12),(11029,2,2),(21867,2,3),(22142,2,4),(21846,2,5),(22513,2,6),(21558,2,7),(21999,2,8),(21986,2,9),(22061,2,10),(21953,2,11),(22187,2,12),(0xeadcb,2,35),(0x2d9476,2,36),(0x1b16ec,2,43),(0xbeafd,2,51),(0x3569c5,2,54),(11095,3,3),(22424,3,4),(21494,3,5),(21437,3,6),(21811,3,7),(22199,3,8),(22231,3,9),(21703,3,10),(22127,3,11),(21582,3,12),(0x289b79,3,34),(0x3bcde1,3,49),(0xacc0f6,3,51),(0x623c99,3,57),(10346,4,4),(21433,4,5),(21145,4,6),(22852,4,7),(21582,4,8),(21545,4,9),(22748,4,10),(22081,4,11),(21746,4,12),(11380,5,5),(21912,5,6),(22097,5,7),(21747,5,8),(21676,5,9),(21437,5,10),(21820,5,11),(22207,5,12),(11459,6,6),(22121,6,7),(21474,6,8),(21533,6,9),(22461,6,10),(21797,6,11),(22829,6,12),(0x123292,6,49),(0x129ca4,6,51),(10742,7,7),(22148,7,8),(22146,7,9),(21555,7,10),(21699,7,11),(21541,7,12),(10932,8,8),(21947,8,9),(22080,8,10),(22062,8,11),(21902,8,12),(10954,9,9),(22110,9,10),(22112,9,11),(21865,9,12),(10933,10,10),(21855,10,11),(21925,10,12),(11046,11,11),(21989,11,12),(11346,12,12),(0x1be547,12,54),(0xf6188,12,56),(22588,13,49),(0x69802,14,49),(0x1b97b,14,54),(0x199ac,15,49),(0x2b3e4,16,49),(0x6be18,17,34),(0x6e9f1,17,36),(0x59cec,17,51),(0x20929,18,29),(0x256e7,18,34),(0x3a5d9,18,44),(0x187ef,18,49),(53359,18,50),(0x4d19e,21,36),(0x613ca,21,49),(0xb9269,23,36),(0x38b4d,24,36),(99316,24,43),(22323,24,44),(88583,28,49),(0x4a36b,31,34),(0x189c9,31,35),(0x67e18,31,49),(0xa89b4,33,49),(0x3d30d,33,53),(0x652ee,33,54),(0xfb92b,33,57),(0xc33ba,35,49),(0xd659f,35,53),(0x7e9d8,35,54),(13452,36,38),(0x54b47,36,43),(41965,36,48),(0x11b6bc,36,51),(0x215c4a,36,52),(0x121efe,36,56),(0x2968b7,36,57),(32520,39,52),(0x60e9d,43,43),(63299,43,52),(41310,43,56),(0xacfa8,44,44),(91078,44,50),(0xa2723,44,52),(0x1bae8d,44,53),(19673,48,49),(0x9fa82,50,54),(0x153871,50,57),(0x1870cc,51,52),(0xb459f,51,56),(0x349d0,52,52),(0x83efc,52,53),(0x778ac,52,57),(0x96cff,53,55),(90317,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38447,![4,-1,1,0,2,-3,-1,0,-2,-2,-1,4,1]),(1000,![19,-40,-15,26,-16,17,-3,-9,-1,-1,22,0,-6]),(1090,![2,-11,14,-21,-12,9,40,-5,-9,-9,6,-4,30]),(277,![37,21,-15,-13,-8,40,-8,3,-5,-5,-24,-9,-1]),(170,![17,-12,-10,-25,21,-20,15,33,-21,-21,21,-40,-40]),(640,![0,18,11,6,-40,-8,-15,26,-12,-12,19,4,6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9279

namespace W113Vega13.C00.N9283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x459d531c3d6b6e4221dbe,0x1001010200111,[.raw 2 0x1f77fd5 21 0x139020f3a0a310530142414230620021f021d1411]⟩,⟨2,0xc98fb11d9e74d6785bf2,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053c0a330531052b0a24082002130f0f]⟩,⟨2,0x41debb2482258005cdab4,0x1001010121000,[.raw 2 0x1f7777f 23 0x13a02053c0a33142408210220041d02150213020e1913]⟩,⟨2,0x1bec4b6163310eff06cfc,0x1001020111000,[.raw 2 0x1f7f57f 41 0x13a0202de3c01af3b05ee3801af3502de2f05ee2e352a072802de2402ac21462001a01f5a0f14a81b]⟩,⟨2,0x335300376001b1ae6756,0x1002010111000,[.raw 2 0x1ff757f 8 0x13a020131020204]⟩,⟨2,0x27b786bc36e25eb07bd4e,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c06053c053014240a230221061d0219140f]⟩,⟨2,0x433ace041d378d7e97b6,0x110121001011,[.raw 2 0x35ddf75 21 0xf3a05320f31053014240a23081f02191411013302]⟩,⟨2,0x42b2430fd96cd7ad2abb4,0x210010000111,[.raw 2 0x3df7fd5 27 0x13c021e3a053805360f3001270420021e061d06130e120a115017]⟩,⟨2,0x18ab0d2fc1f6df27c380e,0x110020000111,[.raw 2 0x35fffd5 36 0x13c0202933a01c838029330162703261e2150201e1e1e1d018c19018c1801fa17099719]⟩,⟨2,0x4b5bb4bcbd93462c6f9e8,0x110101020011,[.raw 2 0x35ddff5 21 0x53c053014240a230221061d0219140f0133020304]⟩,⟨2,0x1ae5d70bf8eff373cc49c,0x110101211000,[.raw 2 0x35ddd7f 21 0xf3a0a310530142414230620021f021d1411013902]⟩,⟨2,0x18170103d7441c6a1a946,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x116b7edc58f854a9f176,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013a02]⟩,⟨2,0x1820685a1faf4f819c88e,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9283.length) := [(0x28842dd7eb77d38feb460,13,49),(0x48f24306853a50598884,13,60),(0x622630344965914685eee,14,44),(0x526f85a773b768262409c,14,54),(0xfbb6f31b691ad3657c0,16,49),(0x2ed42a92ce6dafa982af0,16,60),(0x555bcf1b1a29cf7fcb828,17,19),(0x553e3acf15cdebf9e338,17,34),(0xec828f46d1b9c32a89184,17,36),(0x1c7792d7f3c4671f7d086,17,48),(0x958c31232846c9de3f0c4,17,51),(0x2280cf1a8595d4f5414a2,17,54),(0x619a3040f052fb7693c98,18,34),(0x24d936518e233536fbd2c,18,35),(0x454d4faa90cc0bbd722d8,18,44),(0x28c47c8f40b123086dd10,18,48),(0x10d0efcd8ebf7965c866,18,51),(0x581a991367d351db6c2e6,19,44),(0xc86050aa25bc789dd05e,20,49),(0xc8dbfb01733f19a37088,20,54),(0xb55b01db94e15710ba24,21,25),(0xc36f91450e06d42ff934,21,43),(0x4c87749794ce751c54798,21,49),(0x1d0154a169269d18cc6d4,22,25),(0x19e7b02048761394bdd6ec,22,36),(0x625474a8a36ba1a892a22,22,54),(0x7b80c5360a479e53c2278,23,35),(0xa389d3f0a637715f222a4,24,36),(0xb09c92f69fb26bc57f94,24,51),(0x6f2ddc48eb9617fd05b0,24,53),(0x4afd41f5cce835008d0c6,24,58),(0x7330f0e50b5c9a68cb00,25,26),(0x2ad551ec05e0aa9203672,25,51),(0x37c753a678d75735b68c0,25,57),(0x8d1f4084da42efa79332,25,59),(0x5b39caac18dad1d649906,26,54),(0x56efd801a75fd05eb2cfe,26,58),(0x546d19ed56e742856aff8,26,60),(0xa9c75c2c46ed6a9ab0a4,29,29),(0x114e312e2526118fc6a2,30,59),(0x12913521744f8643656f1c,31,36),(0x2897dc0f584569c332688,31,43),(0x275098a45eb7ea0a6e2de,31,44),(0x15f7e9ba923ececad20f2,31,60),(0x5d7cd56fc9a6eeaf23f5e,32,52),(0x1738f573123c8a51fa9578,33,35),(0x9c266ae57a956d7b78f44,33,36),(0xf304dfe7be6ebd42aac0c,33,48),(0x7761b45419e0a7a11e01c,33,49),(0x710afb10c4b57870acf40,33,54),(0x9866b0df073428ff0e4,35,40),(0x13f80d32f79b7a6fd9012,36,38),(0x129341398ece39cf5b797,38,52),(0x9de8f846029b4d65f3f,38,58),(0x1d866c376c316e676233,39,48),(0x58255c82ce03fe5a5a0,39,49),(0x1249d035e8d5fd5ed1bec,39,51),(0xe5d4ce715da10563a9e0,39,52),(0x450e6d2778c4e198848b,39,59),(0x64bb016a4d74ac9db56c,39,60),(0xb940fc4c5d06ffa81d5,40,52),(0x1fe7cd5872eddc010c680,40,58),(0x27601cd95092dcb0033c,40,59),(0x9a6c8387200105a2a47f,40,60),(0xc94ea15125630c85902f,41,49),(0x7292deca2ca75f31386c,41,52),(0x8512a1c20cd60a6524f7,41,60),(0xcc47bed4f7da67627690,42,44),(0x9fdd8c7d63006dbcc18a,42,49),(0x888e91631168aea73500,42,58),(0x2bdcfe929d625519277b,44,44),(0x3fdc96a1872dfa93ef4a1,48,49),(0x14895744fd08c7bcf0168,48,52),(0x48348908498858b705efc,50,60),(0x31c1da96bddbf378241ed,51,53),(0x58391bad2efedc1cafdf9,51,56),(0x11b235f11a9a3e68377f8,54,55),(0xf3ccb7d746da60b0ac7ce,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9283

namespace W113Vega13.C00.N9284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3d845,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a0205390533052e0a2404210220041d0a0c0f11]⟩,⟨2,0x22e8f,0x1001020111000,[.raw 2 0x1f7f57f 22 0x13a0219383c2e022a46240a210a1f0e1b0a0f019111]⟩,⟨2,0x1978e,0x1001010200111,[.raw 2 0x1f77fd5 21 0x139020f3a0a310530142414230620021f021d1411]⟩,⟨2,0x28fa3,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013c02]⟩,⟨2,20539,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a33053114240a230620021d020e0f0f]⟩,⟨2,0x44962,0x110101211000,[.raw 2 0x35ddd7f 21 0xf3a0a310530142414230620021f021d1411013902]⟩,⟨2,5954,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,25437,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9284.length) := [(521,0,0),(1167,0,1),(958,0,2),(1078,0,3),(434,0,4),(1229,0,5),(1718,0,6),(1869,0,7),(1221,0,8),(957,0,9),(1229,0,10),(766,0,11),(1253,0,12),(0x20326d,0,49),(589,1,1),(891,1,2),(1257,1,3),(383,1,4),(1286,1,5),(1649,1,6),(1808,1,7),(1277,1,8),(823,1,9),(1290,1,10),(801,1,11),(1166,1,12),(530,2,2),(1422,2,3),(1188,2,4),(1222,2,5),(1425,2,6),(1007,2,7),(1116,2,8),(1052,2,9),(1489,2,10),(1308,2,11),(895,2,12),(302,3,3),(1174,3,4),(1083,3,5),(1050,3,6),(1415,3,7),(1227,3,8),(1439,3,9),(895,3,10),(1058,3,11),(1293,3,12),(0x28d343,3,34),(0x362e0d,3,36),(0x2c91d2,3,48),(648,4,4),(1247,4,5),(1776,4,6),(1145,4,7),(986,4,8),(1306,4,9),(1721,4,10),(1262,4,11),(607,4,12),(544,5,5),(1052,5,6),(1114,5,7),(1166,5,8),(1257,5,9),(1046,5,10),(1250,5,11),(1350,5,12),(139,6,6),(593,6,7),(1182,6,8),(1363,6,9),(737,6,10),(1335,6,11),(1345,6,12),(0x44af6,6,48),(519,7,7),(1271,7,8),(1005,7,9),(768,7,10),(1153,7,11),(1716,7,12),(572,8,8),(1069,8,9),(1123,8,10),(1097,8,11),(1282,8,12),(549,9,9),(1427,9,10),(1303,9,11),(942,9,12),(465,10,10),(1371,10,11),(1206,10,12),(0x1f245,10,49),(603,11,11),(817,11,12),(553,12,12),(0x19523,14,36),(0x2c0d6,14,44),(0x61337,17,34),(0xd0a80,17,36),(0x6c912,17,48),(0x8e07b,18,36),(15095,18,48),(0x239ba,18,49),(0x4a385,18,58),(16188,20,54),(0x38c58,21,49),(18178,23,49),(0x40a72,24,54),(97821,25,49),(0x40192,29,44),(0x918f1,29,48),(0xf1a03,29,49),(0x24cc7,29,52),(0x4092a,29,53),(0x6ee1d,29,54),(24202,29,59),(0xa81a4,29,60),(0x8dcd9,31,34),(0x1f3ae,32,48),(0xacf6c,32,49),(0x495ff,32,58),(0x56002,33,54),(0x9e5fc,34,50),(0x72500,35,48),(0x154bfe,35,52),(0x167dc5,35,53),(0x11c37f,35,55),(0x566ef,35,59),(0x2d83c5,36,44),(0x77c97,36,52),(0x6cb5c,36,54),(0x1d38f0,36,59),(0x1a0ada,36,60),(40912,39,53),(3479,40,49),(68152,40,58),(0xb5881,43,49),(0x11e078,43,58),(0x1d51d,43,59),(0x61a24,44,44),(48899,44,50),(0x71114,44,51),(0x35597,44,53),(0xebc9d,44,54),(0x1ddf4,44,57),(36338,44,59),(0x138095,46,48),(0x458c2,46,60),(0xa19a4,47,52),(0x5f073,47,60),(0x4f53a,48,48),(0x1e045b,48,52),(0x5a7de,48,58),(0xb263e,49,51),(0x87c4f,49,59),(0x7d03f,50,60),(0x193ca,51,54),(0xbb3fb,51,55),(0x315eb,51,58),(0x306894,51,60),(0x702f4,54,56),(0x6c036,54,57),(0x207f7,54,59),(0x19c20,54,60),(0x1f506,58,58),(0x80610,58,59),(9575,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(501,![28,27,9,5,33,-11,-40,-38,-1,7,-19,18,22]),(74,![39,36,-15,-2,-40,5,-15,36,13,-18,-22,-30,19]),(904,![19,15,-12,3,40,-10,-5,-30,-21,-12,-20,29,15]),(863,![28,30,14,-40,-2,-1,-37,19,12,14,-32,-20,5]),(418,![40,11,-29,39,-15,18,-22,1,6,-29,7,-16,-17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9284

namespace W113Vega13.C00.N9285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xadece35,0x1001010121000,[.raw 2 0x1f7777f 21 0x13a0205390533052e0a2404210220041d0a0c0f11]⟩,⟨2,0xcbef61f,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13902053b0f3a0a310530052e052c1e240a230820021c1915]⟩,⟨2,0xe3e4eb,0x1001020111000,[.raw 2 0x1f7f57f 22 0x13a0219383c2e022a46240a210a1f0e1b0a0f019111]⟩,⟨2,0x715c972,0x110101211000,[.raw 2 0x35ddd7f 25 0x53b0f3a0a310530052e052c1e240a230820021c1915013902]⟩,⟨2,0x3a367,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a33053114240a230620021d020e0f0f]⟩,⟨2,0x13f2806,0x110101020111,[.raw 2 0x35ddfd5 21 0x5390533052e0a2404210220041d0a0c0f11013a02]⟩,⟨2,0x9b70a19,0x110020001111,[.raw 2 0x35fff55 14 0x13202013a01330131022402060a]⟩,⟨2,0x5fd14b7,0x111021000011,[.raw 2 0x357dff5 14 0x13a0131012e0601330224020306]⟩,⟨2,0x1491113,0x110121000111,[.raw 2 0x35ddfd5 22 0x19383c2e022a46240a210a1f0e1b0a0f019111013a02]⟩,⟨2,0x6567538,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩,⟨2,0x36ce6c7,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1340133012c022408013b020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9285.length) := [(0x57266,0,0),(0xae840,0,1),(0xae895,0,2),(0xae7c9,0,3),(0xae67f,0,4),(0xae6eb,0,5),(0xae727,0,6),(0xae79f,0,7),(0xaeadd,0,8),(0xae680,0,9),(0xae9ee,0,10),(0xae39a,0,11),(0xae620,0,12),(0xb4a0311a,0,36),(0x7d4f92e4,0,44),(0x323b532,0,48),(0x1a80be45,0,54),(0x7a62ebf8,0,59),(0x5708b,1,1),(0xae1ad,1,2),(0xae7b5,1,3),(0xae783,1,4),(0xae8cf,1,5),(0xae9d9,1,6),(0xaea0f,1,7),(0xae8d9,1,8),(0xae62a,1,9),(0xaea0a,1,10),(0xae3c4,1,11),(0xae490,1,12),(0x56fb7,2,2),(0xae6ea,2,3),(0xaea28,2,4),(0xae808,2,5),(0xaea98,2,6),(0xae8f0,2,7),(0xae9ea,2,8),(0xae77d,2,9),(0xae755,2,10),(0xae379,2,11),(0xae7ff,2,12),(0x8d73ea03,2,36),(0x1d634ad5,2,59),(0x572f9,3,3),(0xae778,3,4),(0xae7e4,3,5),(0xae834,3,6),(0xae7fe,3,7),(0xae895,3,8),(0xae5ae,3,9),(0xae82d,3,10),(0xae495,3,11),(0xae753,3,12),(0xf15d84f5,3,51),(0x572d6,4,4),(0xae829,4,5),(0xae709,4,6),(0xae74c,4,7),(0xae3ce,4,8),(0xae895,4,9),(0xae8b5,4,10),(0xae8dd,4,11),(0xae541,4,12),(0x572d2,5,5),(0xae683,5,6),(0xae6be,5,7),(0xae763,5,8),(0xae7ab,5,9),(0xae59f,5,10),(0xae9bd,5,11),(0xae8e2,5,12),(0x572d3,6,6),(0xae57c,6,7),(0xae450,6,8),(0xae99c,6,9),(0xae507,6,10),(0xaec17,6,11),(0xae8bc,6,12),(0x6450102,6,48),(0x35a406d1,6,49),(0x572f1,7,7),(0xae900,7,8),(0xae6cd,7,9),(0xae5af,7,10),(0xae8f7,7,11),(0xae915,7,12),(0x57521,8,8),(0xae09a,8,9),(0xae825,8,10),(0xae8b3,8,11),(0xae57c,8,12),(0x575d9,9,9),(0xae6e0,9,10),(0xae9ce,9,11),(0xae779,9,12),(0x5714b,10,10),(0xaec4c,10,11),(0xaeb44,10,12),(0x56eb4,11,11),(0xae52c,11,12),(0x5718e,12,12),(0x15dcb449,12,44),(0x1635e05a,14,44),(0xc11b855,14,59),(0x472eaf03,17,36),(0x109cf526,17,51),(0x120563d1,17,59),(0x6afd806,18,44),(0x3d64b2f,18,48),(0x171fdda8,18,49),(0x18d93d6f,22,36),(0xbcfe412,24,35),(0x3569c5d6,24,36),(0x2b8a9cf,24,59),(0x436659b,25,44),(0x36eb5a,25,49),(0x416e7c8,27,59),(0x159dfd2e,29,36),(0x7243441,29,43),(0x896933c,29,54),(0x171cde67,31,34),(0xc176d2,31,59),(0x2b80e8bb,32,48),(0x180d8a6e,33,49),(0x12840fdd,33,54),(0x2bac94b4,34,50),(0x3372a5b,34,53),(0x565bdb5,34,56),(0x15ab9113,35,49),(0x251a054a,35,53),(0x541e14dc,36,44),(0x28b35393,36,49),(0x5b2c9fcb,36,51),(0x814a2afb,36,57),(0xf9452c7,43,55),(0x12a8b2f8,44,44),(0x1aa4d0a,44,50),(0x18e439f9,44,51),(0x56b3dc73,44,53),(0x364b5206,44,56),(0x21a27734,44,57),(0x6c40fd1,45,48),(0x80287ae,46,48),(0x7a72b01,46,49),(0x38afe3f5,47,52),(0x4abe0eb,48,48),(0x4ca86298,48,50),(0x13e62604,48,52),(0x8d5de67,49,50),(0x5cc4068,49,59),(0xd3a5985,50,52),(0x2695ab64,50,54),(0x205e59f,50,59),(0xeb58b9,51,54),(0x211139ac,51,55),(0x1051fcfa,51,56),(0x5332047f,51,57),(0x1283c5c3,52,52),(0x7773d1f,52,53),(0x3afb7e8d,52,58),(0x4de8b0e,56,59),(0x29f241e8,57,59),(0x33e770f6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbc147,![15,34,16,2,10,-16,-16,-21,1,1,-40,35,38]),(0xbed6a,![40,-29,-28,9,-5,22,-4,1,-11,-8,-13,22,-2]),(0x49e6e,![20,6,-20,-33,21,4,28,-2,7,-9,-12,-40,29]),(0x62731,![16,11,7,7,-15,0,-17,7,37,-40,5,-10,-5]),(0x3b4af,![25,-21,-15,1,3,-15,5,19,-27,-17,-14,40,-3]),(0x5b68a,![24,23,8,-18,13,-9,12,-16,0,-4,-31,-7,40]),(0x15d41e,![8,24,40,-5,-22,5,-12,-1,-16,-16,7,12,-11]),(0x4e8f41,![4,1,-2,-2,-1,3,-4,3,3,0,-4,-3,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9285

namespace W113Vega13.C00.N9287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30352eda9f6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x15b86130f492,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x95929014b0a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0xfdab3a9f7ca,0x1021010001011,[.raw 2 0x1f77f75 28 0x12c024b3a01af331930192e032a022901962464237820281d02c515]⟩,⟨2,0x6762f06a83c,0x110020001111,[.raw 2 0x35fff55 16 0x13202013b013801330131013002230c]⟩,⟨2,0x7142fb4d530,0x1000210111100,[.raw 2 0x1ff755f 23 0x53b05330532053014240220021a021904181413013102]⟩,⟨2,0x333fbf1566a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1060536e73a,0x1000120101100,[.raw 2 0x1fdf75f 16 0x13b020138013301320131013002230c]⟩,⟨2,0x84e15eec96a,0x1000110201100,[.raw 2 0x1fd7f5f 17 0x13b0205371423041d021c0215020d0f0d]⟩,⟨2,0x19e174da92,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩,⟨2,0x21b4d8a7fd6,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x391f246ca8,0x111001210011,[.raw 2 0x357ddf5 17 0x5371423041d021c0215020d0f0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9287.length) := [(0x1763471e4a9fe,3,48),(0x28071ff5d5f4,13,44),(0x158e4a87bc64,14,44),(0x1268ffffe414,14,50),(0x9e54603c28c,14,54),(0x2715ed4912c,15,44),(0xddac13c2ec8,17,25),(0x23aa99c4c428,17,29),(0xc126dbaab2c,17,43),(0x2a7080f5bca,17,46),(0x12cb7a82d77a,17,48),(0x1d347886ba5e,17,50),(0x49e512bc9670,17,51),(0x1da506ad29ba,17,54),(0x3083d6b55628,17,59),(0xabd111f328,18,18),(0x3974bb237bc,18,35),(0x4b66ee32000,18,45),(0xabc18f36bda,18,48),(0x1a9c0dcabb6,18,54),(0xa33b6841e96,19,44),(0x1229524e892c,22,29),(0x2402f4a82aee,22,59),(0x5d663cc6d90,23,35),(0x10268cafd8,24,29),(0xa96afe5338c,25,43),(0x67735d9ca94,25,57),(0x2d5107c57d0,25,58),(0xd50d15641ac,26,29),(0xa08512a0fcd4,26,35),(0x13caa1c1726a,26,44),(0x190a11c2eca8,26,48),(0x282bb493998e,26,51),(0x14c4a4dd8970,26,54),(0x2ed12ff9c840,26,59),(0x2f2c61cd606,27,44),(0x24bf0a3a9b0,27,59),(0xb01d990550c,28,59),(0x16808c363d0,29,29),(0x92d5af57e64,29,32),(0x2421fc30374c,29,33),(0x24384addecb6,29,51),(0x158aae39dcc8,29,55),(0x2763ceedf748,30,35),(0x32c829e49c,31,35),(0x214432e3e6b6,31,59),(0x231c8f4675c,32,55),(0x96a01b306900,33,35),(0x174b1ee3a24e,33,48),(0x268aca5f886,33,54),(0x4a333938645c,33,59),(0x934c22de330,35,38),(0x68456f5b456,35,40),(0x6550172a7d4,35,41),(0x2a81ac2602c0,35,55),(0x3101ce595ea6,36,58),(0x3b6f6118c64,38,59),(0x10c140164bf,39,51),(0x1ca99e43275,39,59),(0x4eb36058ef,40,49),(0xa8057e1d1c,42,59),(0x24b2ae0ed6fe,43,43),(0x803db08948ec,44,51),(0x155ae8a23d81,44,53),(0x2a1f3858666a,44,55),(0x47b6f6106d29,45,49),(0xbd18dc05273,45,54),(0x1bc5bc56539f,46,49),(0xf48f9f7d8c9,46,54),(0x394b743f6319,47,52),(0x6f1019354b78,49,49),(0x557cb00246cb,49,51),(0x29ee4b24a28f,49,56),(0x19ff61f5f58,50,50),(0x13c65751599c,50,52),(0xff9efe7ffba,50,54),(0x21dc66fd1583,51,55),(0x1173fd35ccee,51,56),(0x60de52520ea9,54,58),(0x721a0014cb1b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9287

namespace W113Vega13.C00.N9291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,75653,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x2e159,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,20405,0x1001010121100,[.raw 2 0x1f7775f 10 0x133020304013b022404]⟩,⟨2,0x1a001,0x111021000011,[.raw 2 0x357dff5 31 0x13e0131012d06053d053c0a360f3305300a2d3c240221042002190c183217]⟩,⟨2,0x42c20,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,99080,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x2f000,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02193e01e13a02c5331930032a0629012801c82401962301dc20321d04d817]⟩,⟨2,43652,0x2001010100111,[.raw 2 0x3f777d5 6 0x13902013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9291.length) := [(3654,0,0),(5401,0,1),(5888,0,2),(7448,0,3),(6804,0,4),(6949,0,5),(7130,0,6),(7723,0,7),(6448,0,8),(6290,0,9),(6527,0,10),(7396,0,11),(6692,0,12),(3444,1,1),(6969,1,2),(7627,1,3),(6563,1,4),(7346,1,5),(6622,1,6),(6156,1,7),(6792,1,8),(7047,1,9),(7306,1,10),(6123,1,11),(7037,1,12),(3384,2,2),(7088,2,3),(6614,2,4),(7026,2,5),(6875,2,6),(6519,2,7),(6340,2,8),(7384,2,9),(7303,2,10),(6140,2,11),(6648,2,12),(2644,3,3),(6590,3,4),(6178,3,5),(6796,3,6),(6843,3,7),(6703,3,8),(7488,3,9),(6559,3,10),(6634,3,11),(6560,3,12),(0x1fa9b2,3,35),(3081,4,4),(6958,4,5),(6968,4,6),(7209,4,7),(6521,4,8),(7460,4,9),(6747,4,10),(6670,4,11),(6824,4,12),(3207,5,5),(6673,5,6),(6504,5,7),(6820,5,8),(6877,5,9),(6774,5,10),(6666,5,11),(6598,5,12),(3315,6,6),(6748,6,7),(7178,6,8),(6050,6,9),(6390,6,10),(7134,6,11),(6960,6,12),(3575,7,7),(7098,7,8),(5707,7,9),(6218,7,10),(7569,7,11),(6767,7,12),(2949,8,8),(7772,8,9),(7256,8,10),(6271,8,11),(6369,8,12),(2665,9,9),(6647,9,10),(6948,9,11),(7230,9,12),(0x1ac923,9,62),(3334,10,10),(6639,10,11),(7043,10,12),(3548,11,11),(6474,11,12),(3238,12,12),(0x3849e,17,34),(86738,17,62),(0x1ca49,18,34),(34800,18,36),(0x75c4f,18,44),(87677,18,48),(0x423c9,18,49),(0x36283,18,62),(0x5420b,23,35),(0x1cdf5,24,35),(0x46533,24,61),(0x23cf3,25,44),(0x3121d,25,61),(0x235d2,26,62),(13859,32,48),(32539,32,52),(0x195a7d,34,51),(0x116b89,34,52),(0xf9370,34,58),(0x1fdddd,34,60),(0x509e33,35,36),(0x12c748,35,44),(0x3f735b,35,45),(0xd429f,35,52),(0x145e64,35,53),(0x1e5e04,35,54),(0x1099be,35,56),(0x60309,35,60),(0x1caf94,35,62),(0x65a4b,36,48),(0xa6c2b,36,50),(0x1e3423,36,51),(0x4e9fac,36,52),(0x49e0c,36,53),(0xc62a2,36,61),(575,39,61),(0xa5059,44,51),(0xd7a14,44,53),(0x5f840,44,54),(0x1643d3,44,61),(0xbe5e9,45,49),(0x56955,48,50),(0x61ada,48,53),(0xcc7c7,48,54),(0x18c0c8,48,60),(0x42bf1,49,50),(11420,49,53),(0x6d389,49,60),(0x11f9ac,49,62),(0x8fed8,50,58),(0xaf1a5,50,62),(0xdfbb7,51,52),(0x1aefbf,51,54),(0x27610,51,55),(45282,51,57),(0x4d581,51,60),(0x6e355,51,61),(0x4d631,52,54),(97699,52,55),(0x404fb,53,55),(0x30be7,54,54),(0x3c16a,54,61),(0x39659,55,58),(55736,55,61),(11561,55,62),(71024,57,57),(0x21997,57,61),(0x79422,57,62),(0xa055a,58,58),(0x61fff,58,60),(0x5d8cd,58,62),(0x93bf7,59,62),(0x12c4d4,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36,![40,-34,-26,-2,5,-8,13,35,-10,-15,-15,27,-9]),(645,![6,5,4,-2,40,-12,-34,-14,-9,-9,13,14,-27]),(18507,![4,2,3,-4,-2,-2,-2,1,3,1,-3,0,0]),(62237,![4,0,-4,1,0,-1,3,1,-1,-1,-3,3,3]),(51045,![1,0,-2,0,4,-2,0,0,-2,-1,2,0,-3]),(962,![7,2,-15,3,40,-18,2,-5,-24,-13,17,2,-31]),(1365,![23,27,14,-40,3,-19,-6,-5,8,6,-10,2,-3]),(797,![1,-2,-14,-14,-17,0,17,20,-27,40,9,-12,-11])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9291

namespace W113Vega13.C00.N9293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xed2031032b58b5ac3acddc,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x6e77e299112485a0e28be0,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c02193f4b3a0196331930032a02296424322378201e1d0a1902ac17]⟩,⟨2,0xa8ace835d8c5f8a21c1cd6,0x1001010121100,[.raw 2 0x1f7775f 21 0x133020304053f053014240a230221061d0219140f]⟩,⟨2,0x140f5ffb28d2939d1442bd2,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3f053e0537053305310530052c0a22082002181415]⟩,⟨2,0xe9c7e1de578816c392a45c,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x12934c095f38773391d45a4,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,0x78dc43bf7634c6dcc659c8,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c06053f053014240a230221061d0219140f]⟩,⟨2,0x11369c56f264ab98b278ba0,0x110101020011,[.raw 2 0x35ddff5 21 0x53f053014240a230221061d0219140f0133020304]⟩,⟨2,0x18f22d2c851e2b7bd3ae210,0x110010000112,[.raw 2 0x35f7fd7 8 0x13f02013e020604]⟩,⟨2,0xb149f1e759194811fde0a4,0x1001010210011,[.raw 2 0x1f77df5 32 0x2d3f283e1e370a3628330530282c01290a241e22081d2819041801871b013402]⟩,⟨2,0x79764cf09c6407cbf26d90,0x120100111100,[.raw 2 0x37df55f 25 0xa3f053e0537053305310530052c0a22082002181415012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9293.length) := [(0x118f08b24118cd55cefc9c6,14,43),(0x1f0b20067cb8eba8cd47b66,14,44),(0x221bc6d5882e93a6acef782,14,49),(0xceb2c4c6391795d14bce80,14,54),(0x1b5eb08da3d2e59ab878ac,16,60),(0x6b617bbb453bd86bffca88,17,25),(0x25c26e19752f2a3886fa44,17,36),(0x10bc67845a2ab1e2dc0302,17,39),(0x213446882255e7aac2f79d6,17,49),(0x1f06d5e936be3ce5421c5fa,17,54),(0x1a325207048e439f31289d2,17,63),(0x1559ce1780bf6a09cbc1574,18,48),(0x4350af174ef19ce2aa18c8,19,49),(0x171ced28208def07f12ed4e,19,54),(0x1fe553d99c09bb2d966034,20,52),(0x70662ac47f9773076c901a,20,53),(0x7694e74030e7f4ebc647c0,20,60),(0x69597f05921de69a4ade0e,20,63),(0x72c621fd6bd7d048f4c0c2,21,63),(0x2ead1d12cc93cb5efe6bb54,22,36),(0x870975dfc486c5e3f9a33c,22,54),(0x3c32934875ac59ca0ceeb50,22,63),(0x41fc4529bf7cc32ea950800,23,35),(0x1c46bccbe6d7a7656d941b4,23,44),(0x12851e8bae0bb718f6b102,24,39),(0x29d2472b934b0f4c5e088de,24,51),(0x16df6569c25d7021e0a7f74,24,52),(0x29ae099ebc1431508097ffc,25,35),(0x20f95c03fd5b79551505c9c,25,44),(0xaae2c6ea9adaf68b494594,25,49),(0x14f083da0e7bc789b48303e,25,59),(0x8e24d28b0faab5e3ad396e,25,60),(0x2b0ea4a49e0bc7a74699dd6,25,62),(0x29f5250a8afa2f2d011a370,26,35),(0x106849799db292a98e1c466,26,54),(0x15bed5052b2f37823029b6,27,51),(0x16b95103dbc008c0bb137b4,29,29),(0x328fd933b6ece1d2d59f48c,29,60),(0x3c1157435bf49d430d1e43a,30,52),(0x356aed4ffd3c28c6a1ec9f8,31,35),(0x108adf3552341e7567c7200,31,48),(0xc56555474a3949d08ee02c,32,32),(0x1aea3f833e64a9bc0292130,32,36),(0xc014755abb7a67159bcec,32,55),(0xcb8639f18e378cc6b22618,32,60),(0x106642a5a136f269a2d8330,32,63),(0x1252654d29072bdea875680,33,48),(0x516f4a2e06dce4d0fd9836c,33,63),(0x3bebf975eb5e27e7dc943a,35,40),(0x7356ef4bd828c5e1e26ba68,35,55),(0xbba0a58bb42718860d24dc8,36,52),(0xd3f8b267c2eac38f6469b,38,49),(0x413939f106233ea8577bc7,39,43),(0x19d8dc7757a76e26485c3f,39,49),(0x2ad42448a61cf041a6401c,39,51),(0x76f41e8c991f73c377bea,39,53),(0x158c56e6babd6ad0f341c,39,58),(0x2263ac992b3d019590f7ce,39,61),(0x276381bac3f9757fe86a56,39,62),(0x361a0b66cd51894004ac14,40,44),(0x124844652ccdd188a36e18,40,55),(0x39abc61ff0c747088bd86e,40,62),(0x26f620850a614b09c18bfd,41,52),(0x1853f30fc87caf4d59ecd6,41,60),(0x8ae0d40e7596972723f3f,42,49),(0x2900ede6bda40b97c637a,42,51),(0x3efee69d37036848f8f6568,43,57),(0xebfa495053f376fcfefaf7,43,61),(0x61cd06e849d6c538a12a43,44,48),(0x1154ac4931d7849b728c42d,44,60),(0x9b78ab619d48dd4d573b18,44,61),(0x111ee378fc8b429185498f,47,58),(0x32b69cea12b1275e0b239,48,49),(0x6f5bae3fe2d9b5bf2524ad,48,55),(0x2101256661a9654500c5ec8,48,60),(0x56799d4278b0d16001b9eb3,48,62),(0x8b1d64526d4df23af622efa,51,53),(0x74b6f49d1cf49dbad7dcfa1,51,63),(0x42a5638e1544f099bb7f0e3,54,59),(0x9d03164808293d11272ed79,54,61),(0x28448a128b7a9ba7e7e1db3,58,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9293

namespace W113Vega13.C00.N9295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x63638c344ec0b68f236fc2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x4205c2f551634748c94498,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d0201400134012f022208]⟩,⟨2,0x8c906129066329a1f02d28,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x7a7eb30aa0f1cf85c1d94,0x1001010121100,[.raw 2 0x1f7775f 29 0x1330203042340053328320a30052e012978241e230c201c1d02196417]⟩,⟨2,0x104924d9cbcbe39e6919132,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x6804d10d73932f5e3725e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x85a85c99f2ac0b7fb44b40,0x1000110121100,[.raw 2 0x1fd775f 23 0x540053c05360533052d1e2402200618020f1913013b02]⟩,⟨2,0x60171e438af5e1ddf7f206,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x14b99712f3293ea61767e2a,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,0x180ea913ba422faec997288,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013f02]⟩,⟨2,0x50a3253cac0acbd5414242,0x111001000211,[.raw 2 0x357dff5 31 0x14001340133013201310a0540053c05360533052d1e2402200618020f1913]⟩,⟨2,0x5d7dc5df221f73b7cd0c2e,0x110010001112,[.raw 2 0x35f7f57 16 0x132020140013401330131012d02240c]⟩,⟨2,0x1709858fc10adf39d591a4c,0x2001001010011,[.raw 2 0x3f7ddf5 39 0x14002048d3504a6340196334b3219316430192f048d2c132a012801962401962202d40f0bf51b]⟩,⟨2,0x2652d4102937d649d39a50,0x2010110101100,[.raw 2 0x3dd775f 14 0x1340133012c0224080140020b04]⟩,⟨2,0x52a19c7ba3dfdad13b6318,0x1021010001011,[.raw 2 0x1f77f75 28 0x12c024b3a01af331930192e032a022901962464237820281d02c515]⟩,⟨2,0x1a0fe36b31be6e7010f3b4,0x110010001121,[.raw 2 0x35f7f5d 12 0x132020140013f012f022208]⟩,⟨2,0xcf2a18301decc53da94eb2,0x111001020011,[.raw 2 0x357dff5 23 0x13b020540053c05360533052d1e2402200618020f1913]⟩,⟨2,0x1900877d4c2f7d3fef7b38,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13e02012f02]⟩,⟨2,0x4679c7f8f55ca3ef24bfc8,0x110101020011,[.raw 2 0x35ddff5 29 0x2340053328320a30052e012978241e230c201c1d021964170133020304]⟩,⟨2,0x413da9f4cf993a780d55c6,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9295.length) := [(0xafffa298929c49f6af3872,13,52),(0x44817303c69a91eea87c2ce,13,64),(0x3ed2d32a24ade79b6d529e6,14,50),(0x18e5763551a8d062e13d9ec,15,34),(0x58a17d2e8df83bf462bf400,15,50),(0x584c588e6870e548bb74a6,15,62),(0x1b30f235827813e70e56550,16,52),(0x3d906995089d72fbbdb58da,16,53),(0xd2f957eae11dbb956d6474,16,62),(0x145a7a02f71689ffecf6aa8,16,64),(0x98550328ff794555c614e8,17,54),(0x485ad91df0c73ea46a061e,17,64),(0x16073211b3db0b3b70d052e,18,48),(0x3a79b681b37581ddaf5d3f8,18,64),(0x413f6137e0a3bb9e06c96dc,19,34),(0x5fbb9962180138d9870b8a,19,53),(0x10100c55f0319cf964f8216,20,44),(0x28754e92cb0381db8436c16,21,50),(0x8720ce5bfd9614e80a47be,21,53),(0x1d6db3ad40b574f458b3652,22,54),(0x6900e4203c56666cc03d484,23,35),(0x61213796a77c25719dceec,23,51),(0xe00396c3964e96a2525ce0,24,35),(0x12a2ad4e60542e69583942,24,40),(0x2dc451ff6e87afa3ae05678,24,51),(0xb8861beb2b17378c8dbcc8,26,34),(0x20f16ee0c3ac2c9a206af50,26,35),(0x5856660206426b1630b016,26,51),(0x16ec9076931a736252a2d34,27,49),(0x8f0aa92d076f627eb9aa6,29,49),(0x3d2a8d962d614113db5246e,29,52),(0x270359465a70a9a2635f228,31,35),(0x2efd75238e9d04606ca8a90,32,48),(0x37f2af81bb61215fc6ccd98,33,35),(0xce98b69a5e7c2b58bce07a,34,38),(0x4e7d005e21cb794adda426,34,41),(0x43020258bc4b11768033c0,35,39),(0x7ad51f65946b795f089ca4,35,41),(0xb08ad97561822faf11ca24,36,40),(0x9f71369411ba621bbe619c,36,42),(0x435a15cb45783eb8200852,38,51),(0x2d55852c646c750ca4f16a,38,64),(0xdc91d4019f380cd6124da,39,44),(0x29c931ede4ca74a56904cc,39,51),(0x766f45b896316d6eb0e5ff,39,52),(0x100182bf947e1e05653905,39,53),(0x31b10f505e1c63f6a27b4,39,57),(0x2733b6768cedd42976ac3d,39,60),(0x666805b2f4af930dc95d39,39,64),(0x429c146a654c5b6ce7505a,40,45),(0x12447c0e03324cf4cd7bbe,40,60),(0xa1e2824b5d6ee97b7d635f,41,44),(0x758f15a3f7bf7e98af6c84,41,49),(0x366b6a7d64daf512c09a26,41,50),(0x8077a2b493c02443264871,41,51),(0xe6dc2e7e07e4e377f70307,41,52),(0x931e57d5452d4ceb415fe2,41,64),(0x266710ef296189170ebd5d,42,47),(0x2d950658e9f4c0a38cdb4,42,50),(0x5a5e781c8cfeb205237949,42,51),(0x4f4e364ab550ff272f68a,42,56),(0x18370d2488050f809fc6f6,42,64),(0x8caa6be85edb27df3456a8,43,56),(0xc652e31d73fa944ab4718b,43,60),(0x15a30ab2d7ab0031babdde6,46,46),(0x22be43bedb7677dda51012d,47,60),(0xac874f07dc4fbfd65ccc84,48,48),(0x1ece3877d0780916fff7ab2,48,50),(0x2603776b35379ebf43680a0,48,62),(0x62a8d4cfd248abfbf414700,49,56),(0x1b7bc407653070a10668aaa,52,55),(0x2150319db631e1a540ebc31,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9295

namespace W113Vega13.C00.N9297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x101b7a4e2f58747e7b28b03c0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x1cb9e49c08ba9e468a32d3d4,0x1001010111200,[.raw 2 0x1f7757f 10 0x13f0133013206013a02]⟩,⟨2,0x12a8490299b3530bdf8c174f4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x14e51da2667b2e2580cbcfa4,0x1001010121100,[.raw 2 0x1f7775f 12 0x13f0133013206013b022404]⟩,⟨2,0x17288fde01a077168ebf4e5c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x141020b04013f02]⟩,⟨2,0x1a46b52c190a912a51fed9b8e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013f02]⟩,⟨2,0x1d77142abdde0a4a676757ec,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x5913c986b56a6ad9e64f7d44,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013f02]⟩,⟨2,0x1f4289e89edb910f58787f70e,0x1020010000111,[.raw 2 0x1ff7fd5 10 0x141020140013f013b06]⟩,⟨2,0x1c678c93faa2fa512933224c4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x14102013f020b04]⟩,⟨2,0xb3329f6b1aa442ee59cf070e,0x1000210111100,[.raw 2 0x1ff755f 27 0x541053c0a360a3305300a2d32240221042002190c182d17013102]⟩,⟨2,0x138cd6c87c76598655b370ba4,0x110101000211,[.raw 2 0x35ddff5 10 0x13a02013f0133013206]⟩,⟨2,0x235fad626464ddf31ccd0ef0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xa6a793a80b03d6cbabd7ad3a,0x1021010001011,[.raw 2 0x1f77f75 28 0x12c024b3a01af331930192e032a022901962464237820281d02c515]⟩,⟨2,0x2990a76f1e716091d7300a39a,0x1000110121100,[.raw 2 0x1fd775f 27 0x541053c0a360a3305300a2d32240221042002190c182d17013b02]⟩,⟨2,0x2a75b3df5085d53e3e156fe1c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1410140013f06013b02]⟩,⟨2,0xd1f4a49c87ab4e2527b96ad4,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13e02012f02]⟩,⟨2,0x2a343e716aef86cbf838b1cc4,0x110101020011,[.raw 2 0x35ddff5 12 0x13b022404013f0133013206]⟩,⟨2,0x9072bb3676933216b1fb9aae,0x1001010210011,[.raw 2 0x1f77df5 19 0x5410536052d0a22041d041902180f0f013402]⟩,⟨2,0x1315916a93f48fd0ad129e2c,0x121001010011,[.raw 2 0x377ddf5 10 0x13b0201410140013f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9297.length) := [(0x62f2d98efd59dca1597badd0,13,50),(0x319d6a15e7bc91276d5dc67f2,13,54),(0xd19a75bffd18b7efb7140a84,13,60),(0x6290522354641ceface226ac2,13,65),(0x3f03a10329ab9630b68fd1c4a,14,54),(0x50b26e14d26778513f0d5d04,16,54),(0x41d5e710f2c28be8aca9f6286,16,65),(0x11281b03801025c4c088de60,17,25),(0xe61f8a14b540ba59b309ca10,17,36),(0x2cae9ce94c9144b843923c30e,17,48),(0x158e88e6a689331caf01b8590,17,54),(0x22f572aeccd0eb05fe40f9598,18,25),(0x58e0495f6f481101756b5d46c,18,48),(0x3223348eeba01274358106612,18,51),(0x1580d433bded093d94c2fbb08,18,54),(0xd9cbf317db2b9c2793ea5fc4,19,54),(0x56930f7545a061e8b4adc4a44,20,35),(0x11611ff84770c7ed5fb659b1a,21,44),(0x8cf7142c228e3951967b35fcc,23,35),(0x8f7666157e5755d80c8f99a,24,39),(0x609abe42bf7630c7cf22d8678,24,51),(0x3027214bcd542b52f85cb9664,24,52),(0x2cd9feb076594105ed442ff64,24,64),(0x3bbab5bdf543c71290c6632a8,25,44),(0xbe9da2bfa09cbe66cd93c3b4,26,48),(0x7fc119e93cdeb4c0c6c3b4280,26,54),(0x39ffd2b055cd5d709b190ea08,27,51),(0x2b3fa9dd7ec515bca1d991540,28,44),(0x30af3e8b199118c7719950ad8,29,29),(0xb3ed5d2d4569eb896187a2678,29,49),(0x179d93a8d8bfa150f90f8c71a,29,55),(0x2a618cf7f8f9433adc46be264,30,52),(0x48395da20975cacc59c54f5a4,31,35),(0x1316163544f7e8a07b06d2dc8,31,44),(0x2b62aeb2018810814b4037af6,32,44),(0x5860d080d131ed0ab215a86a2,32,55),(0xb2cd9b5bcc1a53f92126d9d30,33,35),(0x2cfc2cb84f31d9ce85cde9716,33,44),(0x23a4a0bd8dc77f829eb78268,33,54),(0x50a6e5b409d41898eab0fb88,35,40),(0x1a0087833a9e1b902ba74621e,35,41),(0x46309d5ede8f6dfa99ef0654,36,39),(0x6755c395255040f706db460,39,49),(0x6e662ca27be9cbce3c448f5,39,52),(0x616d49553fc43d496e910ec2,39,53),(0x25a03c7455c50f9f154a2bd5,39,55),(0xe74e3e09324d6f93eebe4fd,39,56),(0x7723c5faed1d38dd0c5dec2d,39,57),(0x6509c86a9b6f8a3d89e0ad18,40,50),(0xbfc5c848b9dc8bbe5105163,40,60),(0x5a2d87d75055377df204751b,40,62),(0x25dd15b99f0435b606784950,41,50),(0x4c8eb3b0e3d30118b8a6c6c5,41,52),(0x82ab9ff257910cf4032b4fb4,41,60),(0x597b235673c9124933341556,42,51),(0x3a96a54cdd942259a7285a52f,44,46),(0x26b109e53afdf00502d2102ec,44,60),(0x19823a10dedb55c79ca8ed032a,47,52),(0xfa34df72a2d919ca0a69f21bb,47,60),(0x27bf778917e8d5558dac328f,48,50),(0x1ef7de48b7ff8ab7f8845fa87,48,55),(0x1adb939c22690e6aa5961c348,48,57),(0x24ae2b554da657b87040a77d5,48,58),(0x828dcf2e85e269fea817ced17,48,60),(0x296aa0c021ea72d7b0091d303,48,62),(0x1cdf3fc272e39151e05220da9,51,56),(0x3e8150e26050201a18cb08487,52,64),(0x57bcf323065323cedab5eaf4,54,54),(0x6efed85eccbe2a741cea898c,54,61),(0x24a94bcc906284e963ec63bef,55,59),(0x5666653c69e0c59d4d5c0c656,61,65),(0x2e49f5c16c7cd8a53f2418c41,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9297

namespace W113Vega13.C00.N9298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10569069f7fe586aaa,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0xc04011d81bfe53912,0x1001010111200,[.raw 2 0x1f7757f 10 0x13f0133013206013a02]⟩,⟨2,0xb00b9f47fe474ccae,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13d02014102]⟩,⟨2,0x71f34a6cb1a62cfd6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a0133012c06014102]⟩,⟨2,0xfa056d3e3ec362bc,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d020141013a013306]⟩,⟨2,0x2ed82fdd500e003f4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013f02]⟩,⟨2,0x11bacfea0ae199ebba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013f02]⟩,⟨2,0x14d81f0673426aa88,0x110010001211,[.raw 2 0x35f7f75 10 0x13202013f013a013306]⟩,⟨2,0x1417792d54bc65334,0x110020001111,[.raw 2 0x35fff55 12 0x1320201410133012b022408]⟩,⟨2,0x331af2bcf2240ce7a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x19dfeea8be6d9128d8,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,0x2fc48b29dd8cbf95e,0x100120111100,[.raw 2 0x37df55f 12 0x14101330132022408012b02]⟩,⟨2,0x11915cc5e005818c8e,0x110101020011,[.raw 2 0x35ddff5 12 0x13b022404013f0133013206]⟩,⟨2,0x43a9b741ca07245b8,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201340133012c022408]⟩,⟨2,0x2a118954450ca0d14,0x1011021000011,[.raw 2 0x1d7dff5 12 0x12b02014101330132022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9298.length) := [(0x1840394f6679c48cfc,15,35),(0x125a0052ec70e7c86,15,50),(0x22f500aa6821e6f608,16,35),(0x1521282220299df0e8,17,48),(0x2a17edcfbeb79b9a90,17,51),(0x1e8cbba5b5ba1e59e8,17,54),(0x27e6f972e518a1310,18,35),(0xd7acf9756bf8f95da,18,48),(0x17a2b29080c2ed0c48,19,54),(0x1befa8035b477943bc,20,34),(0x12ab665edc40be3c88,22,34),(0x1fbe5c8db907bbc0dc,22,36),(0x96fa696112c8e7ce8,22,51),(0x6d366d0048f90d4168,23,35),(0x2192a03b48c60e8ab4,23,44),(0x127a9085f22df8984c,24,35),(0x116d029e4701c314ac,25,44),(0xd24642107cf6562fa,25,50),(0x1290427e2532d24334,25,52),(0x11f5c0dee80cb01800,25,53),(0x2188c82b1656e8a08,25,60),(0x2057b68887998da7c,25,61),(0x5f19cf0e1ac2522104,26,35),(0x3e4a77cec06872f626,27,51),(0xdfd3a0d9a0c25c1a4,29,29),(0x409f3758a55a405fc8,29,50),(0x3081a86aa71b45f452,29,58),(0x3da63c032dc905b62,29,59),(0x2b24f93816a4a500a,30,44),(0x40b7215c1a2e2e32dc,31,35),(0x2d3c908fcc7de9f952,31,44),(0x2279e8346ecfd09e44,32,44),(0xa8be2bd252d3e151a,32,54),(0x4dbae1da55945ee80,33,54),(0x1708c0c44e785df514,34,34),(0xed5b848f4be51636c,34,55),(0x1e2541834fb124592,35,40),(0x167c99b51729a1bee,35,42),(0xd3f466f84b9cfe169e,36,52),(0x74a64bc7a35633a6bc,36,57),(0x1f5e35f5fc8305e172,36,61),(0xc4adb7ba5b9aab6e56,36,62),(0xc0af960c2261a514,39,51),(0x1500feca6a95a73d,39,52),(0x10c6056d2e07c920,40,60),(0x29e0527b7a7e61998,41,60),(0x37e3a2e3473c1b984,42,44),(0x13d9592cc199fb009,42,54),(0x4b5be29b2d28bc50b4,43,57),(0xc24c07fe4bbe42edb,43,58),(0x113f141e6f4eef5417,44,56),(0x56d498ec7f03903d4f,46,61),(0x6dced010f3f71d450d,47,52),(0x1c4ee076ee793f3ffc,47,57),(0xb44b6c8380e1ecce15,47,58),(0x411fd6ea115f2e0f03,47,60),(0x25b143681182dccb5,48,54),(0x3ad3d9b2769b9c4e9a,48,55),(0xff0cfa4b4f24e1486,48,58),(0x554f3adc3cbde59b14,48,60),(0x4e4fe7da03c52914c1,48,62),(0x39b523a781f29b3ce,48,65),(0x1664f379fa5475076,49,51),(0x4cf8b7b60656a0a900,50,50),(0x4a566cd3dcb5cbff52,50,51),(0x4dd39fcb15c07d0de,50,55),(0x3c8003d50c60019666,50,61),(0x39d9f830ea8f7feeee,51,55),(0xd5241dc9ecd6f680c,51,57),(0x432f56bf9d0db3e2e,51,60),(0x4ade8c93efbca2595e,52,64),(0x3c8485d1d6c216dad0,53,53),(0x2cbcc74aaa077029c8,54,58),(0x88f598f308ad115510,54,61),(0x1a61e60f6078de3501,61,61),(0x28f03867e9194898d1,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9298

namespace W113Vega13.C00.N9299
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9299.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x83c7a41b28eb15fa90,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,0x4f54e401728c60e4,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13a0133012c060f3d053205300f2c14240a23082002191411]⟩,⟨2,0x7e6533bdc37b170420,0x1012010001111,[.raw 2 0x1df7f55 23 0x53c0f3a0f3305321e2c02210218021604111e13013d02]⟩,⟨2,0x225b876dd46b1010cc,0x1210010001111,[.raw 2 0x1df7f55 10 0x1390132013006013d02]⟩,⟨2,0x3409680e66fa86ac04,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13a0133012c06013d020304]⟩,⟨2,0x6c6d16b73f9fb535e4,0x210010001111,[.raw 2 0x3df7f55 10 0x13202013d0139013006]⟩,⟨2,0x1d445c43c56261fcbc,0x110020001111,[.raw 2 0x35fff55 31 0x1320201af3d193c3233193001962b01280127032602ac2432193c1802ac17]⟩,⟨2,0x9246e8d031966e5234,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0xa64e93a44ddf88b798,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x2f258352ff665c194,0x1011021000011,[.raw 2 0x1d7dff5 31 0x12b021e3d053c05380537053605350f33233205300a2d282404200618281b]⟩,⟨2,0xdbbbb9085b16d754c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x3a8a07b9461a33d9d4,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x51fb28b7ace3403bb4,0x110101211000,[.raw 2 0x35ddd7f 21 0xf3d053205300f2c14240a23082002191411013902]⟩,⟨2,0x6ea492d063c4dcb97c,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224040133020304]⟩,⟨2,0x18b6e40fb6fa115e78,0x100120111100,[.raw 2 0x37df55f 31 0x1e3d053c05380537053605350f33233205300a2d282404200618281b012b02]⟩,⟨2,0x50061b8419e8d04f8c,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201340133012c022408]⟩,⟨2,0x21b493218181a1839c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x53c05360a330530052d28240220021a06181e13013d012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9299.length) := [(0xc5d72828a190ca13c,13,50),(0x91276e2678c9913c70,14,54),(0xddd769fa3e0d7da694,16,52),(0xa885076eb72cf5e92a,17,44),(0x8f0c3467336085e5d8,17,48),(0x1fd1afd6fc7e8834280,17,51),(0xfbdaa62990341984b0,18,35),(0x489319583eb882987a8,18,36),(0x248d782a0ec6546aaa4,18,48),(0x1b3cebcde593e0d364c,18,51),(0x64057071b170004a20,18,54),(0x2cd163d7848de72ca50,18,61),(0xf14dc95e62d07c7d5c,19,54),(0x1ea37913afe34a3c10,20,34),(0x8615c69297f9f984,20,51),(0x398622c443b92348c8,21,54),(0x91391a02c8b6742cd0,22,35),(0x3f94562749030c82e48,22,36),(0xad3a5e57e8d3f7664c,22,54),(0xf57168bba9e84f55d8,23,35),(0x8e1faee2b5c73949e8,24,35),(0x102225c00dfac48f4c8,24,51),(0x4096b23f13c13350fc,25,57),(0x380ffdb69c9f5b8b1d0,26,35),(0x121f08e8c8f29baebb8,26,44),(0xaf622b5dc81e0fd5d0,27,35),(0x6c8b0cf3973768585a,28,44),(0x7d710dff801d89064,28,51),(0x1d0f883a574cd36d18,29,29),(0x1b1bb45a23642bb64d4,29,58),(0xc22ba728956ed327c,29,59),(0x103277e2936e6dd47e0,29,61),(0x1286c414584913be7a,30,44),(0x10e0704dea74a2ac408,31,35),(0x6736d813a15c381198,32,32),(0x61eae31c96c9f62b72,32,44),(0x2f4a165e42d550e898,32,52),(0x1c75c0da4a35fa7e0d4,33,48),(0x15f85ef31ad4fc22c58,33,51),(0xe495f50e28b57aeb10,33,54),(0x130d9c6011606a0c,35,39),(0x5f7eb11a56c477210c,35,40),(0x1ec06cc70a28f6ba2c,36,42),(0x724e96ebde36fc8f8b8,36,52),(0x1c5bb1e602a34d8f61c,36,53),(0x806345d3ff6e1b6ea6,37,60),(0x43e8574d2349e7021e,38,44),(0x41e4be0bafedd791c2,39,51),(0x35da80fea82598668,39,52),(0xa008b3e91be666dd0,39,54),(0x233aaa6506d669daa8,39,60),(0x482219e649f04915b4,40,44),(0x27731b047803f67888,40,60),(0x18b437bb9e17c2e460,40,61),(0x6de9c90672bd4cbe5,42,44),(0x1e3cb1e7468b56d9640,43,57),(0x6c0e212f8c5f9a5644a,43,58),(0xd2dc3db02f91b11fee,43,60),(0xbfeb59c598c9b4a9c9,44,61),(0x10d0a3419e283da38c6,46,50),(0x39b559506b540b25662,47,52),(0x18aa7797257267c57f8,47,58),(0xef15695461a0e7a2c4,48,50),(0x16bd562a1a9f55d77c2,48,53),(0x13366ce02537df069f0,48,54),(0xc3e0e875bb6b4ce314,48,55),(0x376a947051ac99196fc,48,60),(0x1884ece9de5c478b966,50,50),(0x17a8dc7a7ef89e8364e,51,55),(0x95e39a55b0465d629e,51,60),(0x9aac6958509b7365aa,52,53),(0x1e24bf594b1e0567c04,53,53),(0xe60db84bb3dc0e37a0,53,60),(0xd877d9999e3eb8efa2,59,59),(0x26c4bc82f3dab9a0c32,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9299 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9299

namespace W113Vega13.C00.N9300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b6d7,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013c020604]⟩,⟨2,0x2e3f3,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,42731,0x1001010121100,[.raw 2 0x1f7775f 10 0x133020304013b022404]⟩,⟨2,38583,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c02193c7d3a01af33192e192b012a042964243223018c20141d02de17]⟩,⟨2,0x478ac,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,71854,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,78658,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224040133020304]⟩,⟨2,15015,0x100100111120,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,36208,0x1020110101100,[.raw 2 0x1fd775f 12 0x1340133012c022408013b02]⟩,⟨2,25057,0x121001010011,[.raw 2 0x377ddf5 12 0x13b0201340133012c022408]⟩,⟨2,97088,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9300.length) := [(3475,0,0),(7167,0,1),(6703,0,2),(7321,0,3),(7618,0,4),(6830,0,5),(7519,0,6),(6613,0,7),(6802,0,8),(7342,0,9),(7103,0,10),(6817,0,11),(6902,0,12),(0x7f844,0,54),(3604,1,1),(7122,1,2),(7014,1,3),(7299,1,4),(7013,1,5),(7100,1,6),(6412,1,7),(6935,1,8),(6677,1,9),(7072,1,10),(6786,1,11),(7609,1,12),(3921,2,2),(7136,2,3),(6613,2,4),(7240,2,5),(6258,2,6),(6846,2,7),(7238,2,8),(6393,2,9),(7144,2,10),(7070,2,11),(7627,2,12),(3117,3,3),(6541,3,4),(7042,3,5),(6712,3,6),(7522,3,7),(7094,3,8),(7155,3,9),(7176,3,10),(7358,3,11),(6585,3,12),(0xb71ee7,3,35),(3752,4,4),(6760,4,5),(7627,4,6),(6459,4,7),(6760,4,8),(6944,4,9),(7009,4,10),(6753,4,11),(7380,4,12),(3532,5,5),(6762,5,6),(7321,5,7),(7097,5,8),(7074,5,9),(7067,5,10),(7209,5,11),(6835,5,12),(3913,6,6),(6922,6,7),(6694,6,8),(7545,6,9),(6948,6,10),(6886,6,11),(6611,6,12),(4091,7,7),(7319,7,8),(7605,7,9),(6814,7,10),(7352,7,11),(6079,7,12),(3573,8,8),(7066,8,9),(7077,8,10),(7209,8,11),(6833,8,12),(3543,9,9),(6563,9,10),(7117,9,11),(6896,9,12),(3448,10,10),(6964,10,11),(7643,10,12),(3530,11,11),(6831,11,12),(3715,12,12),(0x6e1fe,17,36),(0x3acac,17,47),(88596,17,51),(0x4f33a,17,60),(0x4deb2,18,48),(0x1a4d9,18,51),(62257,18,60),(0x1238db,25,35),(0x6d680,25,44),(0x37582,25,60),(6337,26,60),(0x5b129,28,35),(0x48ddb,28,60),(0xb4414,29,58),(0x1ff65,30,35),(0xe1f3a,32,35),(0x25394,32,45),(28297,32,50),(0x22c3a,32,53),(0x47173,32,60),(92316,33,60),(44136,34,48),(16123,35,39),(20460,35,40),(0x1533bd,35,44),(0x1e90b5,35,45),(0x98774,35,55),(0xbc4db,35,56),(0x41bea,35,59),(0x37ee6,35,60),(0x1248f1,36,44),(0x11a634,36,50),(0x3576f1,36,52),(11059,39,45),(8369,39,50),(62004,40,44),(0x9c149,43,49),(0x46e99,43,55),(0x90f99,43,58),(0x88f74,44,46),(0x7845b,44,47),(0xaa3b2,44,48),(0x4e877,44,50),(0xc00a7,44,51),(0xec62f,44,53),(0x224ff,44,56),(85654,46,54),(0xeaa85,46,58),(0x5ea72,46,60),(0x1613e8,47,52),(0xc616e,47,57),(0x54d88,47,58),(0x78246,48,52),(0x118865,48,55),(32161,48,57),(0x9f28c,49,51),(0x52bcc,49,54),(33209,50,51),(0x35af9,50,52),(0x838d4,50,54),(0x15060f,51,52),(0x9e00f,51,54),(0x3d400,51,55),(0xc4061,51,57),(0xa6836,51,58),(47569,52,54),(0x1d2e9,52,56),(91493,53,54),(0xac935,54,57),(10423,55,60),(0x4f4e9,56,60),(0x142ba7,57,60),(0x23b1c,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(452,![4,25,19,-17,17,-10,-10,-40,-10,-20,13,-7,33]),(1234,![13,3,7,-40,-13,1,-12,3,1,12,17,3,-20]),(591,![10,-40,-27,34,-28,24,23,31,23,-4,-27,-13,2]),(224,![37,6,-2,-37,-14,-4,0,7,-1,-40,-19,12,38]),(417,![22,4,-34,-7,31,-12,40,-14,-15,14,-7,-11,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9300

namespace W113Vega13.C00.N9302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x87d77bcb273b9344a8616,0x1001010121000,[.raw 2 0x1f7777f 30 0x1390201af3804d83301af2e112a032905bc2403fe2101d21d461909b013]⟩,⟨2,0x559c69f77cd2b96075ea6,0x110121001011,[.raw 2 0x35ddf75 21 0xf3905340a320f3105301424061f04191411013302]⟩,⟨2,0x4925646147fb5a7c580c,0x110101021011,[.raw 2 0x35ddf75 25 0x1939053805340a32143105301e240c21021d06191e15013302]⟩,⟨2,0x1fabbdd24f24076d039e4,0x1001010120100,[.raw 2 0x1f777df 25 0x133021939053805340a32143105301e240c21021d06191e15]⟩,⟨2,0x894e3b97fbac9abdf7b9e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x38d4915d2dfe74a85e9ee,0x110101020111,[.raw 2 0x35ddfd5 30 0x1af3804d83301af2e112a032905bc2403fe2101d21d461909b013013902]⟩,⟨2,0x84fe27cf20580da63a090,0x1001020110100,[.raw 2 0x1f7f5df 21 0x133020f3905340a320f3105301424061f04191411]⟩,⟨2,0x363cf2590d9ebbb01e6c,0x110020001111,[.raw 2 0x35fff55 14 0x13202013901330131022402060a]⟩,⟨2,0x495613dc71a2348c33fac,0x110121000011,[.raw 2 0x35ddff5 14 0x1390131012e0224080133020304]⟩,⟨2,0xc2e1b2c20977676d9d7f0,0x110101020011,[.raw 2 0x35ddff5 21 0x5390538052e14240221061d02190f0f0133020304]⟩,⟨2,0x2be805e86b3c8c0e770f2,0x110120000111,[.raw 2 0x35dffd5 14 0x133013201310224080139020604]⟩,⟨2,0x32ba6a12a540bdb69a41c,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020f3905310a24021d041802170210140f]⟩,⟨2,0xd4bc35d9d75aaf22e2a4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x3d98fa3ecd1eb7db39910,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053914380533143214243222042112200e1d0c18020f4617]⟩,⟨2,0x1ca5499afc0519af62d4c,0x120100111100,[.raw 2 0x37df55f 27 0x53914380533143214243222042112200e1d0c18020f4617012b02]⟩,⟨2,0x5ba2dc9faa4de8e1c0c4,0x1000210111100,[.raw 2 0x1ff755f 19 0x5390538052e14240221021906180f0f013102]⟩,⟨2,0x7a88711260cbeb3792ac,0x1002010111000,[.raw 2 0x1ff757f 8 0x139020131020204]⟩,⟨2,0x48cec2d1c7088b05d08a,0x110120001011,[.raw 2 0x35dff75 14 0x139013201310224080133020604]⟩,⟨2,0x348f071977078897be3f8,0x112101000111,[.raw 2 0x35ddfd5 8 0x131020204013902]⟩,⟨2,0x2a0bdb679b2a9d10e4850,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5390538052e14240221021906180f0f01390131012e06]⟩,⟨2,0x4d4245e657ff8c3e61378,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1dc90f6559059f0834e30,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c0605390538052e14240221061d02190f0f]⟩,⟨2,0x1194e26bcd0bf4d1f4f04,0x1020010111100,[.raw 2 0x1ff755f 23 0x53905380f33052e0f2c14240221062002190f13013102]⟩,⟨2,0x2eab4e79f03442fb86794,0x1011011000021,[.raw 2 0x1d75ffd 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9302.length) := [(0xcf77e5b1650aaffee40,6,39),(0x5e3a04ac91492dd0a3de8,13,25),(0x1519641dedbbc21ae15290,14,49),(0x1190819e349da005950acc,14,54),(0x2173cbf2555d97eb8c594,14,56),(0xf1056cb78bd8f022ed520,17,36),(0x2a6fd4e60556d5e6309cc,17,43),(0x6fdd2d5c67f0d3150aab0,17,47),(0x5dab79282c26392f053b0,17,56),(0x1234176ac4097194e6c58,18,46),(0x498d3036b6d5bc623a604,18,47),(0x3556e0962a2a34791b7f0,19,33),(0xf7b58eb5f7827edc3d9ec,19,46),(0x2057f5597314de4082f88,22,25),(0x2561bb29ff980ba19ba3b0,22,36),(0x2f7b6ab3c555f54afe8624,22,46),(0xa188e5d91ad54965afce8,23,36),(0x92407176864c60538c1cc,23,56),(0x27978c553ba473b453f5c2,23,57),(0x193ec301ca55e857c91b0,24,24),(0x3382d96c9129ee27ab5564,24,51),(0xa2fda7713491c8e438c38,25,25),(0xf1eb33a8772429a00f778,25,26),(0x7016da5e70610552b7098,25,28),(0xc157ba2ddceb30216a328,25,29),(0x16786e2bcbee738aec39c0,25,33),(0xf4c1d47e59f3c239efdc,25,39),(0x56b2529cb145b116b523c,25,56),(0xe22a8cf60159a519b83b0,26,29),(0x4092de02d6f50a22b2604,26,46),(0x3fc5c502d0cebe658c894,26,54),(0x50d4252ed45fd5ff5e5754,26,56),(0x1c06bc08039f08c5a22536,26,57),(0x1604692a3046ff8d802e0,28,32),(0x47581a91fb84b99517500,28,34),(0x4df3a66ea96df2f90f758,28,36),(0x2d3bb958e254e82f78050,29,29),(0x12f10e13bf76ab5220cc20,29,33),(0xe8194261a6e5297662df0,30,52),(0x8f10376b12781c4a28150,31,31),(0xf4fd5b54745d14b65a30,32,32),(0x5a1f66679e2b8755e0eb4,32,55),(0x38126c46f1613f48967260,33,36),(0x94d3a2cfda9cc7eb47bd4,33,48),(0x23711767460b0ea14bc062,33,49),(0x91c9ed82cd6dfd242c3e8,33,52),(0xa3221f95a16e3bf19c290,33,55),(0x4e30265e8cb635f47dcf6a,33,56),(0x17a404de8bb1359a7d950,35,41),(0xae1920f4682eaa9c5d5cc,36,38),(0x4d94cc8fe5bdbef7691f4,36,39),(0x7754cd27157d0ffa87062,38,49),(0x35d97b80999baa7fa87c0,38,56),(0x1091ad36dfb3ba1f16d62,39,46),(0x24c86d48128bec235341e,39,49),(0x101abb94c2a6ae86ac8c6,39,56),(0xb99bbd00e40f3653994e,40,44),(0x31c8921ab597d72cdc6c,40,45),(0x579b6c319f6891d4272a,40,57),(0x3616a2960053c3ea2a842,41,49),(0xd02166feb72a86deb812,41,52),(0x48fedc6788f0b1954aa4a,41,56),(0x2876cfe359bc3d3fec56,42,43),(0x354445cdb421660592da7,42,49),(0x90e9b344ed1e22caae63,42,56),(0xd202f9b6327cd3b6063e2,46,54),(0x69ab6ed0279c732ab9c0c,50,54),(0x6a17943f0d5916bf7987e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9302

namespace W113Vega13.C00.N9303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x28f97,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,0x27e70,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,36062,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1d0c7,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020304013102]⟩,⟨2,0x23574,0x110101000211,[.raw 2 0x35ddff5 8 0x139020133020304]⟩,⟨2,0x250a7,0x1000210111100,[.raw 2 0x1ff755f 10 0x1330224020306013102]⟩,⟨2,0x1e8bd,0x1021011000011,[.raw 2 0x1f75ff5 31 0x12b02193805370a331932052d052c1e24322202211820121d0e18020f551b]⟩,⟨2,92092,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9303.length) := [(6949,0,0),(14003,0,1),(13224,0,2),(13900,0,3),(12646,0,4),(11899,0,5),(11980,0,6),(13814,0,7),(12462,0,8),(12685,0,9),(13431,0,10),(11810,0,11),(14029,0,12),(6870,1,1),(13845,1,2),(12491,1,3),(13799,1,4),(11984,1,5),(12623,1,6),(12275,1,7),(12545,1,8),(12664,1,9),(12992,1,10),(12525,1,11),(13680,1,12),(7349,2,2),(11464,2,3),(14003,2,4),(12717,2,5),(13360,2,6),(11397,2,7),(12762,2,8),(12836,2,9),(12365,2,10),(13341,2,11),(12989,2,12),(7459,3,3),(12539,3,4),(12427,3,5),(12120,3,6),(14631,3,7),(13046,3,8),(13014,3,9),(14189,3,10),(12129,3,11),(14035,3,12),(0x7deaa,3,25),(0x1ff3f6,3,29),(0x19eaa0,3,36),(0x2db3de,3,44),(6492,4,4),(13257,4,5),(13257,4,6),(12694,4,7),(12908,4,8),(13087,4,9),(12570,4,10),(13179,4,11),(12801,4,12),(7400,5,5),(14304,5,6),(12641,5,7),(13853,5,8),(13677,5,9),(12642,5,10),(14505,5,11),(11778,5,12),(7096,6,6),(12332,6,7),(13655,6,8),(13479,6,9),(12581,6,10),(14328,6,11),(12099,6,12),(0xbb4240,6,36),(12684,6,39),(7196,7,7),(13211,7,8),(13103,7,9),(14102,7,10),(12355,7,11),(13735,7,12),(6750,8,8),(13369,8,9),(13041,8,10),(13729,8,11),(12607,8,12),(6636,9,9),(13001,9,10),(13550,9,11),(12656,9,12),(0x251ca,9,25),(6854,10,10),(12562,10,11),(13708,10,12),(7243,11,11),(11993,11,12),(7104,12,12),(0x63d6e,13,56),(0x2f7ff,14,56),(0x3166c,16,56),(0x2ac9d,17,25),(11404,17,29),(49364,17,44),(0x264f1,17,54),(0x219d2,18,29),(6079,23,39),(37996,24,25),(0xc0020,24,47),(7024,24,48),(0x4c9f4,24,51),(0x29328,24,54),(0x129b4d,24,56),(72967,25,29),(4811,25,39),(0xeda48,25,44),(0x3b714,25,47),(0xa8cc2,25,48),(0x94885,25,50),(0x9b30b,25,51),(28121,27,56),(0x1a3c4,29,49),(0x3ecd5,29,52),(0x66a00,29,55),(0xc8053,29,57),(0xf4360,31,56),(18411,32,34),(0x43a2d,32,35),(13983,32,39),(0x8f01f,32,44),(40610,33,44),(0x6325c,33,56),(0x1b1169,35,36),(0x12fb9e,35,48),(0x11fc4a,35,55),(0x165957,36,45),(0x13c17c,36,50),(0x114821,36,51),(90,39,40),(58990,39,45),(10280,39,48),(40056,39,51),(2482,39,52),(36150,39,56),(26090,40,55),(0x37dccb,43,49),(0x5cd33,43,54),(0x95e5d,44,45),(0x801b5,44,46),(53731,44,48),(0x6e6af,44,50),(0x26bb39,44,51),(0x139334,44,54),(14748,44,56),(0xb7f5b,46,49),(0x155169,47,49),(0x3ca74,47,56),(0x16739e,47,57),(0x2fc21,48,55),(0x6b567,48,56),(0x18a25c,49,51),(0x5fab0,50,56),(0x5b9b9,51,51),(0x6ae6f,51,54),(0x9343e,51,55),(0x100255,51,57),(0x2b3bf,54,54),(0x18139b,54,57),(0x84613,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(742,![8,33,40,-21,7,-25,-7,-25,-14,-10,-8,-10,15]),(67140,![3,-3,2,-4,-4,0,-1,2,1,0,0,0,0]),(2766,![14,-29,-22,-20,23,-11,-9,-40,13,9,21,-3,16]),(879,![32,6,-22,40,-11,-36,-34,33,-12,-10,24,-37,34]),(0xe937a,![1,0,-1,-1,1,3,0,0,-4,1,-1,-1,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9303

namespace W113Vega13.C00.N9307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x150b34b67a168a40,0x1001010121000,[.raw 2 0x1f7777f 19 0x13a020a33053114240a230621021d020e0f0f]⟩,⟨2,0x39f825cfbcc8200,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13a021933232e012a012946240a21141f0e1b7811]⟩,⟨2,0x278dde64a9ca138,0x110101020111,[.raw 2 0x35ddfd5 19 0xa33053114240a230621021d020e0f0f013a02]⟩,⟨2,0x116727bf5bc0aca4,0x110020001111,[.raw 2 0x35fff55 25 0x132020a3a053705330a31052f142402200419021802110f15]⟩,⟨2,0xf5f91080cbc8048,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a33053114240a230620021d020e0f0f]⟩,⟨2,0x54e17db978c8ea0,0x110121000111,[.raw 2 0x35ddfd5 21 0x1933232e012a012946240a21141f0e1b7811013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9307.length) := [(0x8fd16815181b618c,0,54),(0x43e90a6d487bf6a0,0,56),(0x60553f94719de680,2,29),(0x7914c8a17f289fc,2,49),(0x42ef8a815f207a72,2,56),(0xa5f1e3ce1d6e2208,12,12),(0x19465f2890f4b2e0,12,19),(0x79ebb9247cd7680,12,29),(0x2359d0b1bce0baa8,12,33),(0x240c58b1256e8da4,14,49),(0x1f72fab331a3d2c2,16,55),(0xe482f55f8db1040,17,50),(0x1ba3e0a0713469b0,18,36),(0x10d786cb721bd364,18,51),(0xb48fb177020b850,18,54),(0x499ff8e87a53918,18,55),(0x3f3b583b8aca690,19,19),(0x41aa8839c0028f0,19,29),(0x949c081cb6ae5a4,19,34),(0xd51cacc56005b58,19,44),(0x1c101d0619e303b0,20,36),(0x1ed65ab62ca537f0,21,49),(0x3e3fef688aa3c5e,21,56),(0x16ded7eb0d7fd1e8,22,49),(0x3e36a25d8ce83e82,22,51),(0x1d4778d9ae6c36a2,22,54),(0x17134839c6e92ccc,23,34),(0x2357271a7d76440c,23,55),(0x1d9ee8a77fbda5d0,24,36),(0xb30feeb15c354ac,24,51),(0xc279a2690af3398,24,56),(0x8f615154eaac144,25,34),(0x18d604817c0e67ee,25,56),(0xad28ebb694bf5b0,26,34),(0xa03943a671b455c,26,51),(0x22487ef783085f34,26,54),(0x238e9ffb66c61ac0,26,55),(0x10add0905cec6fd2,26,56),(0x1991a5308ae229e8,28,36),(0x34917d2cded818c,28,51),(0x640983a341313f8c,29,34),(0xab0e36d95d61cc,29,55),(0x108b71596198a6f8,29,57),(0xc9187d68dfc6fb4,30,55),(0x1270373bd1bb258,31,34),(0x7fbbddf87e0ee08,31,55),(0xfa4b93fb954fc48,32,35),(0x1ace9531ea89eeec,32,52),(0x2d988a0b0d7b1e80,33,34),(0x29f7a1a25a2348d4,33,48),(0xb2516752fe9ae7c,33,49),(0x1e140d0ef0a5333e,33,51),(0x1674331640486296,33,54),(0xdf78b988c59767a,33,55),(0x14477809de6da982,33,56),(0x1fe99fea7724878,34,36),(0x321238a0d8cab7a,34,41),(0xbfeb504738580932,34,50),(0x1c09b375deaa67c,35,40),(0x22713f03e91334f8,35,46),(0xbb6d7b6b69ceb70,35,48),(0x389efe764d72408,36,39),(0xecd90d5c6d5144,36,40),(0xb00d85376556c504,36,52),(0x237e0667588cc348,36,56),(0xbbd977ae45b82224,36,58),(0x718a3952d08324,39,57),(0x51a568a9166779,40,55),(0x5feaddff89016ce,44,51),(0x375c88692dfa06f6,44,55),(0x3c4247fe8f545304,47,57),(0x3e13280690a0d07e,48,50),(0x483faa8a03cfc7a8,48,57),(0xa92389fd27f78c,49,51),(0x311918fcd4f37166,50,52),(0x501405a8f0599d06,50,54),(0xa42958db56bec479,51,57),(0x293c76d133d80442,52,54),(0x2e06766f3621305e,52,56),(0x49673947acbc88dc,52,58),(0x6e3960bd954a99c0,53,57),(0x10faa93861421fa5,54,57),(0x6059e861b3e3e4d4,55,58),(0x2ff77aa510c60a2d,56,57),(0x1eb8eace76559f04,57,58),(0x5737102a3d4d4a62,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9307

namespace W113Vega13.C00.N9311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5609cf74a8173135fffe,0x1001010100120,[.raw 2 0x1f777df 23 0x13d0205380a3205300a240221041d0219021214031413]⟩,⟨2,0x402823394556122ec292,0x1002010100110,[.raw 2 0x1ff77d7 19 0x13d02053705320220041d021802120a030a0f]⟩,⟨2,0x346f290decae207522aa,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x160ee4a9d2fcc01aa890,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02012d02]⟩,⟨2,0x3032929cdce92b981718,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013c02]⟩,⟨2,0x53a960611b321c29d6a,0x112101000110,[.raw 2 0x35ddfd7 10 0x13c0133013106012d02]⟩,⟨2,0x4b1c15912a3efcd16758,0x2001010100110,[.raw 2 0x3f777d7 10 0x13d02013a0130012d06]⟩,⟨2,0x15a7a3039487b08faacc,0x1001010110021,[.raw 2 0x1f775fd 23 0x53d053b053605330a2d0a240a22061d04191413013c02]⟩,⟨2,0x1d0762d3372fd9141f6e,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x146cf297aa990b443126,0x1001210110001,[.raw 2 0x1f775fd 12 0x1330131012d022408013c02]⟩,⟨2,0x17fb286262f5270c2458,0x112101000011,[.raw 2 0x35ddff5 8 0x131020133020304]⟩,⟨2,0x6ff8260dcafa4fce134,0x1021010001011,[.raw 2 0x1f77f75 28 0x12c02413a05380a3705360a354b3302291424142336200a1d018c17]⟩,⟨2,0x1d8f27cdd8c229a2f934,0x110101011021,[.raw 2 0x35ddd7d 23 0x5380a3205300a240221041d0219021214031413013d02]⟩,⟨2,0x57165d8db8961cf25562,0x120010001111,[.raw 2 0x37f7f55 29 0x13202053d053b053a2338283705330f303222081d061802160e113219]⟩,⟨2,0x41a380e4c3dc7de0823e,0x1000210111100,[.raw 2 0x1ff755f 10 0x1330224020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9311.length) := [(0x1af0df3c4f3e09c6c740,13,19),(0x6b0a47550fb48fe01504,13,44),(0x109e0cbcb46b6c4b991c,14,56),(0x340b3bd1e3ff8d18174,15,18),(0x4c9a2ed12b3d6db0c5c,17,41),(0x3986e7a283f8b454fdd2,17,48),(0x12709d34e9dff6115c096,17,54),(0x60e683a56531d335bfbc,17,56),(0x20199789453da1d7b404,18,29),(0xa9de2f30ef47c2e58fe,18,40),(0x7a0b768ec093ec80400,18,41),(0x15aba3e865af8af43660,18,51),(0x62753c96f6764bb16364,19,29),(0x3986e7a283f8b454fdd2,19,50),(0x1e76d882ba6ee1ed2ab46,19,51),(0x9100652bad14649b4806,21,51),(0x2fd1da971539657ae686,21,54),(0x41a8a8fb4f98a260c174,22,50),(0x18d37d9f6fc16208bfa28,22,51),(0x96517512239428651a54,22,54),(0x1f3ddaaa159930d4fe48,23,53),(0x4f0fb5412ad2964fe4ce,23,55),(0xd57e3a6c54aa64f2220,24,30),(0x53d382f150257784efa,24,40),(0x4792b2e4a4e15130464,24,48),(0x109e0cbcb46b6c4b991c,24,56),(0x13d71a5fc9ce36030d8,25,29),(0x42c751abe06e69f58c40,25,61),(0xd457045a08f20a944cee,26,48),(0x4c0fdbc00ecf2db9f20a,26,54),(0x9e9c9589ee203ba91ace,26,55),(0x13ce8ad5eced6cd3f14c,26,56),(0x1abaa2ac167fe41c4906,27,54),(0x66b0bbce49ca41fbb3b8,27,56),(0x6d409a5ef485a3ece5a4,28,29),(0x507e2693a6c62feed00c,28,35),(0x80e651f4d562a6ae2b0,28,40),(0x20b775490299b312a274,29,29),(0x5ccdc5ef11c3546d154,29,39),(0x57dfcc8dad2cfe60cea2,29,44),(0x5fadc1fddf3e029b7dea,30,55),(0xf258e9a83ac9b06fd00,31,36),(0x5cc790bb0c44f04850b0,31,61),(0x132540cb4dc6dfbd3cc30,33,36),(0x30eed4acd03a75409c6,33,41),(0x1c6f5f4b469cd66035a2a,33,48),(0x9741c73bfcbc3d0e0b64,33,54),(0x8698aeab902479c7bb2a,33,55),(0x4d2fb1337026e23f893e,33,59),(0x1cd075aea5fd6673022e,34,38),(0x1180dc7345ce2b1d922,35,38),(0x1931641cfda0aff3895a,35,41),(0x15a041aee75e308b8a78,35,42),(0x46cc18e9982d4cfca5a4,36,42),(0x5fed0001441175ecf90,38,48),(0x1ab7eb9f4bfb786ba31,38,52),(0x2ab37ac813f9784ea0e7,38,53),(0xd86cdbf0bc16c49f4da,38,55),(0x1fa33c04046e23442ba2,38,56),(0x133e1867961724463401,39,55),(0x15a6a48685b8777e2407,39,60),(0xb35a520fc58bddd8259,40,44),(0x106ed123be3f732bba12,40,45),(0x13fb0ddc3f181beeac21,40,55),(0x5d4a894263da5562ab4,40,57),(0x20abda1d07c53d91d29b,40,61),(0x14d74c42a7e5033c5dab,41,55),(0x1a94b7a7a5fc3000ddcd,41,59),(0xef496ccc870e5a49c89,41,60),(0x16c8ec456168c842155,42,48),(0xe42aa8dc514c2ac755e,42,50),(0x1fa7b96e281dae8d5e9,42,51),(0x48c0d0c45f78e3519d7,42,54),(0x6fcab9ac3df00f8e20,42,55),(0x1526015eadecfa18d55f,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9311

namespace W113Vega13.C00.N9312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1e4353fa393cf0b0f285381a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013d02]⟩,⟨2,0x114c2ae8e8add24b0dbcd6d3c,0x1002010101110,[.raw 2 0x1ff7757 10 0x13902013d0133013106]⟩,⟨2,0x1e1233731483d9465596f3d2,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x6e5dfd3dea47698a464aecb4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x2d92e93d4e64221f8055b0c6,0x1021010100110,[.raw 2 0x1f777d7 31 0x413c1e3a3c3823372336019b3323313c2c012778220c160a0e019619013d02]⟩,⟨2,0x3a195c1ac0a9d80dc208bf6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x4b08dd49f26988e529962d82,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x303fd9c76fc8ba0aaa576b84,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013c02]⟩,⟨2,0x45577388053a35df3e0472ae,0x1001210110001,[.raw 2 0x1f775fd 12 0x1330131012d022408013c02]⟩,⟨2,0x1d9feb4a26399de949a8e68e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1afe9192519eed1edb8de464,0x1021010110001,[.raw 2 0x1f775fd 28 0xa3d373b053841374133372d0229018c221420161d020d7d17013c02]⟩,⟨2,0x3567251dad83852e67c56db0,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020304013102]⟩,⟨2,0xa746868819fa879d1f761b64,0x120010001111,[.raw 2 0x37f7f55 25 0x13202053a0f380f3705330530052c1422021d021806111415]⟩,⟨2,0x6dd1e792af1d39cea1006826,0x1020010101110,[.raw 2 0x1ff7757 34 0xf3c6e3b28395038323755362833282c01275a221e20021801c319013d0133013106]⟩,⟨2,0x58cbbfca1465c8cf083845fa,0x110101012001,[.raw 2 0x35dddfd 6 0x13d02013902]⟩,⟨2,0x3077b6bc14d26fae1bbe1e7e,0x1021010100011,[.raw 2 0x1f777f5 33 0x53b0f38143705360533232c012a0a235a22041d0619020e4619013d013c013306]⟩,⟨2,0x1e6de1e94cb4dd4487e6b4d0,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013d013c0133022208]⟩,⟨2,0x1d9e2c67641d629d4fca2e78,0x112101000011,[.raw 2 0x35ddff5 8 0x131020133020304]⟩,⟨2,0x540dc6a10c2b8d80e50f054c,0x1000210111100,[.raw 2 0x1ff755f 21 0x53d053b0536053314240220021906181411013102]⟩,⟨2,0x6234a81f97ccc89fb36179dc,0x112101010001,[.raw 2 0x35dddfd 10 0x13d0133013106013902]⟩,⟨2,0x17504423fd922dc49285ad8e,0x120100111100,[.raw 2 0x37df55f 12 0x13d013c0133022208012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9312.length) := [(0xa3ad0d4f06c8177405908ca8,13,19),(0x1e40c43b76cf132cf5beb944,13,48),(0xb3ef4bf477d8333b526136a,14,56),(0x22afa69d2e5042c467cd0160,16,48),(0x37c6fc8cf41b9d4d6702bd42,16,54),(0x204bd041c27a65a9d597807d2,17,54),(0x1446b756ce104776c5cde3948,17,56),(0x12693d3626f9277efe8dbd38,18,40),(0x243562f1675ff738dbe8b32,18,41),(0x87dbf358efbd2b1a5c97014,19,19),(0x1060f1dcf58b0d1712390cbe,19,48),(0x31601fcdb4b418eb96ab7f20a,19,51),(0x8d006614cd8912f95a01138,19,59),(0x567fa342bc7f62dad6326368,20,51),(0x618f8537c48954dd9c03bdec,20,54),(0x3376f46791c1b58b092f1ffe0,22,51),(0x1c02bae301ef12ba8077cb300,22,54),(0x9d83cb27448a1a0dfd3c54e4,22,55),(0xbcb4ba2dfa003aa8c433931a,23,51),(0x37c6fc8cf41b9d4d6702bd42,23,53),(0xb111f847e70c4c7ffa4505c,24,39),(0x6cce79f70c06d8115129d156,24,56),(0xc3e5d991584e8346a9aa4d7e,25,44),(0x88cf68a43a3afbbb55c65d86,25,48),(0xbf1ae69e9741484a3c098eb6,26,48),(0x23eeac3ebdc9b1d673c877c88,26,51),(0x2095631dd940e05f7b792dfde,26,54),(0x2a936bf83a0ce070b963826fa,26,55),(0x14afafd94cf01431573f63e0,27,29),(0x434ec0fc4dba41b0a64504a8,27,56),(0x258c0e8a428a659baa3a5b0c,28,32),(0xe8fe1ea2dac10f909cb3e7ec,28,34),(0x1a15214ca8aad08464bc78b2,28,51),(0xf7ae7d5db6fdb417d68d1642,28,55),(0x1017b9db83595b81c21d1a828,29,29),(0x2bcd42dae2e7552373463870,29,42),(0x113f7e776e42c6a25a42c6e10,30,52),(0x29a004d6921fb1476d89f32a,30,53),(0xdbb52721f439446932208dec,30,55),(0x259b4fe2db009bd330b0a4f0,31,48),(0x6b2593cc1b72bdc7a55447ce,31,51),(0xd3569bae320c214d8589523c,31,55),(0x894eeb7be5c53360f6c79cda,31,56),(0x1f05c10004c220daa4e1a60,32,40),(0x2f47f63737b02a080f47de02,32,52),(0x292dbb3c649d8ba0cec236084,33,36),(0x1989284988000f9517d668036,33,48),(0x2994422037a08d34d232b3b32,33,54),(0x688e19a321cd63060963817e,33,55),(0x2e00322799bae7ffb64c2f64,34,38),(0x49c48a120b4809c7cf3bcdee,34,40),(0x30b90812890c8d6b7bf8b002,35,40),(0x85455a1e7c6ff6d5207c2ad8,36,38),(0x552e4db39ec95ac525245e14,36,42),(0x93ed8aee47053b4ad5d49d9,38,49),(0x1a8a39ed99304c39112345fc,38,53),(0x5718055db36bf5ede57e826c,39,51),(0x16ad6a8ad6d1d190fef682a5,39,53),(0x3934c8ebc6a72692fbd7ce,39,54),(0x462a10964c2d2052f8a49ff1,39,55),(0x374efcef9671f5e66535f108,39,60),(0x44cc60c6a3e7850e1811abd8,40,55),(0x27e4fea083362ee1b0c392ab,41,55),(0x1bda8646533d168688122aaf,41,58),(0x1981fdc131915c42708bb9c,42,50),(0x3a5dbae87a6568bd3d7bd648,42,54),(0x9ca7f5c74dd0038ec59ed37,42,56),(0x2073466b1398084c98eb6477,42,58),(0x1f8879157979af2ed85f1f01,42,59),(0x1cab4c4cfdf3bce51520ef04a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9312

namespace W113Vega13.C00.N9313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9e26a67e1daa7fe36486,0x1001010201110,[.raw 2 0x1f77f57 29 0x139022d3c1e3a0a37053505320531012864245a231420141d02125519]⟩,⟨2,0x28b7d5254b6dfcec39ac,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x1d114e2e879a77fb86de,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c02012f020304]⟩,⟨2,0x39f501ec0df1d8acd71a,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c02013a020304]⟩,⟨2,0x2545a0dfbbf89dbd71ea,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x1e2db69baf01befeba90,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x360355f9c4743176a07a,0x120010001111,[.raw 2 0x37f7f55 25 0x13202053b0f380f370533053105301422021d021806111415]⟩,⟨2,0x68d0e7ef0d460bced66,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013c02]⟩,⟨2,0x101533f4743da2dbc958,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02643c02933a4b381936323502c5333230322e042a0629028e20321d05bc19]⟩,⟨2,0x14529bce3cb71dd91466,0x2110101010001,[.raw 2 0x35dddfd 10 0x13c013a013006013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9313.length) := [(0x1eea805f76a18b8ebafc,13,34),(0x3e684bc2e8c88cb35ae,13,48),(0x3517a848f34392c31232,13,49),(0x167cbb554d148486b42c,14,48),(0x2e3218a39a904373b2d6,14,54),(0x4ba3bd65b77e08d1c068,14,56),(0xd49730c906038026f2d8,17,36),(0x8818a3332d4937970d18,17,47),(0x26bf0534d4d2d1cacae,17,48),(0xb8fcd41b23a8208ca06e,17,54),(0x1bbdfaaf2a62618be130,17,56),(0xf1f2f346619f7d04c16,17,60),(0xe358a5d91234b26bb74,18,32),(0xac28c821eaab6e6e48d0,18,48),(0xe90b5cc970fcb493677c,18,60),(0x97d60c56fe1f3eadae88,19,29),(0x1e47ae9d5b9e74151948,19,46),(0x83466a4af10efdecf1e,19,50),(0xa03ede62fa586052f106,19,51),(0x89f5c1af725b8a5cb94,20,29),(0xaa123fe603ddc1e06d0e,20,51),(0x40b5bd83f72dc147340c,20,54),(0xf75402fbb50c5c75d7e,21,54),(0xf75402fbb50c5c75d7e,21,55),(0x7f5ba4f3f9bf39bfe290,22,29),(0x149d54a075b99ac813ba8,22,36),(0x6015b563e32941e63c0,22,48),(0xe002d6a9b706032bb438,22,51),(0xae2efd997c41b2133a82,22,54),(0x49717b0ccb18c47ae032,22,55),(0x5e276246141b86a5419e,24,56),(0xd31fbcbaa704edc14612,26,48),(0xe83e87d210f31dd2bdcc,26,51),(0x1e5e14700a3753f4cd764,26,54),(0x11a1432377876cc1eebec,26,55),(0x6a9d4559eb05687e95d2,26,56),(0xc0a78d767d6d4333230,26,58),(0x17a9a6d46a61b5a62c9c,27,56),(0x83466a4af10efdecf1e,28,53),(0xf6b348d6c84f672e4246,28,60),(0x72ba15f658ef8afc3f0,29,39),(0xd83f845a3ff72e6161a4,29,51),(0x72d8b5a06c95931eb180,29,57),(0x627bfaaa870fe043760,30,49),(0x5f2988f6b0d016c89a48,30,55),(0x1c6b83f5da8707fa65bc,31,34),(0x10528e162de9da2efbb68,31,36),(0x2626aaeb638973facb50,31,49),(0x52c86eb7f2e4b4d77bfc,31,58),(0x5cd527d818da08fe5f2c,32,32),(0x39837d8fe4d1618bbd98,32,53),(0x67233c090bdaaf1914f4,32,60),(0x122192a3cff757bd33ab8,33,34),(0x1016ccbaaf7a7738c6804,33,48),(0xd4164dee49884f794f94,33,55),(0x124bfb267978fd5cbd3a0,33,58),(0x781d86ce1de312acb860,33,60),(0x199856506a74066249a4,34,38),(0xcf545369a6b86b723d8,34,40),(0x150b9544c9f90c80059e,36,38),(0x1e9c7cdf2cb9ad938db8,36,39),(0x10eb65b961efa44f3f84,36,42),(0x103a24a3b41412bdfcc1,38,48),(0xd109af80464fb028812,38,49),(0x7293a0f24d8795747ce,39,49),(0xd4c86891fee714b3ccb,39,54),(0x1225b928c86bf21dea8a,39,55),(0x1db82312c0375148ef,39,56),(0x1f4b90e1af1b43d3d43,39,57),(0x186afab98435d76cb3ad,40,52),(0x1a1daf04ae4aa1e916e6,40,55),(0x778361451bf50a092b0,41,49),(0x10cb25924fd300e063e0,41,51),(0xe824cd808b79184e6a8,41,55),(0x1bb7edb426df37cefe1,41,58),(0x1a1816c2540424ce988,42,51),(0xd3c09f640ee76ed9f29,42,54),(0x81ab41d0b63c8b8ea40,42,55),(0x209b42275c68ec773c3,42,58),(0x10e2acc0bac4292de600b,56,57),(0x25c913633c5b66814aee,58,59),(0x1483009bb5aa57ad05cb,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9313

namespace W113Vega13.C00.N9314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x983838bd4d6cd540a20ae54,0x1001010201110,[.raw 2 0x1f77f57 29 0x13902053b053a0f370a330a32052d3c2428230a2206200a1d04121e19]⟩,⟨2,0x1e52179cd7cd8525f032218,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013a02]⟩,⟨2,0x158d93c0cce9ca4dde24aafe,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013a02]⟩,⟨2,0x334de7b24d7e7c0a0959b6e,0x1001210111000,[.raw 2 0x1f7757f 33 0x18c3b23380537233623322330282d01872c0128018c240c19501801eb19013a02]⟩,⟨2,0x8ca2a203df570d8582694bc,0x110101000112,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0xab1bf04515b8458561d798,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020133020304]⟩,⟨2,0x3da8d94d4d0f51c9f8744a,0x110201000111,[.raw 2 0x35fdfd5 33 0x13a02018c3b23380537233623322330282d01872c0128018c240c19501801eb19]⟩,⟨2,0x13dd26f64b886d04234330c0,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013b020c04]⟩,⟨2,0x221f91ab0b4dbdf0930ebea,0x1210010001111,[.raw 2 0x1df7f55 8 0x132020c04013b02]⟩,⟨2,0x201e3fc3095b72338d44478,0x110020001111,[.raw 2 0x35fff55 39 0x1320204a63b01fa3803a9377d3502f73002f72f092a05290127642402c01903a4185a170ca71b]⟩,⟨2,0xd606a3c9d1bf095a2201d62,0x1012010001111,[.raw 2 0x1df7f55 25 0xa3a053905370a330532142c04210218021602111915013b02]⟩,⟨2,0x67542444adfc49fd30f08c,0x1010010201111,[.raw 2 0x1df7f55 21 0x53705360533052c1e241423042106161411013b02]⟩,⟨2,0xd558c8eb595b5fa3f4c9bbe,0x1001010120100,[.raw 2 0x1f777df 23 0x1330205380a3205300a240221041d0219021214031413]⟩,⟨2,0x29145d1ddf0d3cbb3dcdcf6,0x1000210111100,[.raw 2 0x1ff755f 10 0x1330224020306013102]⟩,⟨2,0xadd97331f1c0310baa00daa,0x111021000011,[.raw 2 0x357dff5 29 0x2d3b0a39053832370a364b320127021f121d0c19501501330224020306]⟩,⟨2,0xb43cbb3ab212cf17b80a5a2,0x110121010001,[.raw 2 0x35dddfd 25 0xa3b0a370a33143205301e240220041d021902170f15013902]⟩,⟨2,0x1a4e8cb54257e5992fbfa6c,0x120101111000,[.raw 2 0x37dd57f 21 0x13b0138013401320130012d020d013a0133012c06]⟩,⟨2,0x30e1071cc1686fe1a53753e,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12b02013b01330132022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9314.length) := [(0x18775d64aa4d1f799ef0eaf8,13,35),(0x1ed79b82f2b2ad5f00c1504,15,33),(0x5eadba9fc357c361fb06818,15,58),(0x6bd3014b8dd22a2c1dd0bc0,16,24),(0x121bf24bff1d1f932e015fd6,17,48),(0x1440d30908d94368895854f6,17,54),(0x10d625ae2638924f3ccc7cca,17,56),(0x141497b323a667f9b5f29f14,18,25),(0x28b5acef75522031153d0948,18,34),(0x3e9839d9329a8640e963e39c,18,48),(0x2130a660076032a08bf0b66c,18,59),(0x1b1b56b8e146af71a1eb8d98,19,29),(0x1f4cfb37de93f68e047538b2,19,51),(0x2ec55cd0cdfaad0bbcdf5318,20,51),(0x7158cb906e7263b0a816260,20,56),(0xaabf98c01267dc940ba6342,22,48),(0x2a799606b439e600c6b4cf36,22,50),(0x2defd5f07fc93ff827eecf0a,22,54),(0x2fa572c22e96680bb0413758,22,56),(0x63af182bf75d6a4074f7a0ec,23,34),(0x3b045b5584b8b338cf3b086a,23,55),(0x894e3c58e5edf153665803e,23,56),(0x8fa5f1171d06137119ac614,24,24),(0x5ed002988dbb626939588a0,24,44),(0x8037f114eff00add6d3568a,24,48),(0xe055b1007831aed04e3535e,24,56),(0x820c898d9a676139aac4fec,25,29),(0x150b3d0c005ffee7e7f7483c,25,35),(0xa44d7d33ead2550691964f4,25,44),(0x78e1320d7f45978d4a1e85c,25,55),(0x905fff7f575a34c3da93960,26,34),(0x1d2de57f6d4bd6e5743217e,26,44),(0x18e0d7dd32f8bba67c9b4f3e,26,48),(0x3ecd4e0a5170e39d6a18b52a,26,51),(0x18e56e891b570fb623cc984e,26,54),(0x23af288ed74e618eed2e42b6,26,55),(0x122cb071b26f21eb5ac73726,27,55),(0x17366860b450cad523322eac,27,56),(0x63f2903a84591e90fcf9baa,28,55),(0x1a60ee468d70c6f9849c53e,28,56),(0x129d96aa47f27b4098eab04e,31,50),(0x1932e9fe9d89df3d2666a28,31,52),(0x3a875451d08d13e8aa57b5e,31,55),(0xa32610a64b4acf5c91fba0c,32,32),(0xd46fae91827466ad43571e8,32,48),(0x37c8dbcba7625d32c3ee4d64,33,34),(0x64929c27e4dc08d44663f7b4,33,36),(0x34002bdb6a124e21ff2318de,33,48),(0x43f7a0298b5a789ebfa5a6d8,33,54),(0x466108aef16eb7b08dc3e06a,33,55),(0x24c2cd346d075607176d6ee8,33,56),(0x744143e56fe5be302042412,34,40),(0x7067fb28738ff2130e864e4,35,41),(0x7f9fcd6ad873d969d26234,36,38),(0xb691f86e3752816cdc5e332,36,39),(0x265a1e197fcc9401d7b5522,36,40),(0x4248fb258ca6c0c9881023e,36,42),(0x348b3031af8335edebc1811,38,44),(0x26ba3d470deade9e1d506c6,38,50),(0x157259f474b332e77a15499,38,55),(0x1e62a9c66bea8590cfa933f,39,50),(0x2c313358d8ad01640fe4d66,39,51),(0x78e5477494ccd37be25f44b,39,55),(0x2dd35993ca7aa30d31cf543,39,57),(0x185b9e4f45e09e9ad1c7267,39,59),(0x4966afd979535f7e37b07d9,40,50),(0x33caa665765634e870342e6,40,55),(0x22151dd1a0cb9e5ea37862e,41,44),(0x2907cc7d09cf52d8d76780a,41,58),(0x5edc8905ef2779719a1dd6,42,48),(0x6ce986eaef66475b7fdbb8,42,50),(0x538b8703331646b5d5074d4,42,54),(0x61edc6e1496e66bd57e7d29,42,58),(0x3ac0928cf71713d63b2c4ef0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9314

namespace W113Vega13.C00.N9315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9d8ed9ef23f2d051e15a,0x110101020011,[.raw 2 0x35ddff5 27 0x19390a380f36052c142404210a1d021a0219020e2d150133020304]⟩,⟨2,0x1703bbe687d9fe7491b60,0x1001010121100,[.raw 2 0x1f7775f 27 0x13302030419390a380f36052c142404210a1d021a0219020e2d15]⟩,⟨2,0x71aa7412b23b985cc16c,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020106013902]⟩,⟨2,0x6723bf4b157ad1601ce2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xc7b7b357d77f4ab1727a,0x1021010001011,[.raw 2 0x1f77f75 28 0x12c022d39193814364b33052e032a0a2134200a1d0213020f019b17]⟩,⟨2,0x134bd710e3923b4022650,0x1021010101110,[.raw 2 0x1f77757 12 0x1340133012c020108013902]⟩,⟨2,0x1368263738ac2ef040aee,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330203020106]⟩,⟨2,0x85df0ad4fa59a28f6894,0x110101021001,[.raw 2 0x35ddf7d 10 0x1390203040133020104]⟩,⟨2,0xc95cba05bb94dd8ba524,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9315.length) := [(0x13a27920d858a3ee74744,2,21),(0x1438134e9c9429b4109e8,2,26),(0x918e96166d5fc95090318,3,48),(0x16e0988106f132d057250e,3,57),(0x65e8cd301ffbfd9caac6,13,55),(0x3a6a52b7a86be7482f93e,14,49),(0xd66364c50a9bedfe4d98,14,54),(0x2010a124a92c6abfb0dd8,16,55),(0xc0c1a99d911f782186e0,17,25),(0x89ed4cf95e5375ddfa4,17,29),(0x870e8e202764f22355a9c,17,36),(0x233592ecf822626f7d0e,17,47),(0x233592ecf822626f7d0e,17,48),(0x3724aceeb02c1303aeb48,17,54),(0xeb6b45e9c5959ef2fe4c,17,56),(0x5f3908f54a9a769218b4,18,29),(0x978f2dfb6e4baa7320ee,18,44),(0x45d5efef0e05496362eac,18,51),(0xb4e3c34b7764d5f60802,18,55),(0x9281fa32a8a22c1abf7c,19,29),(0x516055b4b68dbd063324,19,33),(0x1eb7486c583ccf255645a,19,44),(0x3036991cd44629783f58,21,26),(0x2fa06c214433a5dde518,21,33),(0xb9170e8eae4875d34a44,21,54),(0xfddc6b86f59e746e4012,22,54),(0x1efca759d19c770d3a66a,22,55),(0x1ad3ac4bbae9b21b730ac,23,35),(0x97ae5542d67271d65d6a,23,51),(0x8f5b32996602afc2ab90,24,24),(0x39f6ae21f287615def86,24,39),(0x33bb6f7f4b751109ede64,24,51),(0x141aadbfeed501bdf574,25,33),(0x29d6513dd28f139d3c78,25,39),(0x34bd469af3c3f6f7b62a,25,43),(0x237de34b53abebc948a4c,25,51),(0xff28513b88769723ad84,26,35),(0x29aef499ef33a767720d6,26,51),(0x88f360e821f8b6e0eb4c0,26,54),(0x307ab00fc0661ec1ae9f4,26,55),(0x7e51a3fac62d5243a2d8,27,51),(0xcffa3fadd69f7f4532e4,27,54),(0x2c414bb87626c96ca714,29,36),(0x4aa5078f8daeeda3c08f6,29,49),(0x28289ea9c38fb41c6bb5e,29,54),(0x22245144c64f35448d70,31,35),(0x36a174a6c8c8686210c76,31,51),(0x238cf2cd6c38495ece948,31,55),(0x12c774f69856e0530d7c4,31,56),(0x33827758a33b63c6c6fc8,32,36),(0x3318621af952cc2fc20dc,32,52),(0x7a027c9f8f65f6249db0,33,33),(0x6b776e243b78998b8e924,33,36),(0x5acc5748da5f8c3a0b0e6,33,54),(0x38109b5a343e08426c714,33,55),(0x3259dbf932471b2478478,34,50),(0x2a8b63e52981fdcbd11a,35,40),(0x6758f90d4f85c90a2822,35,42),(0x9e0ae89b6f173786dab8,36,39),(0x562ef70df3648bc93a1ec,36,44),(0x6fed204817ba966aeead2,36,50),(0x20fe8ae19bfc73803bc6,38,54),(0x8578ae7889e708a967,39,39),(0x5b3db5467cd16b053ae,39,47),(0xa61116dd6ae78c30d763,39,49),(0x884f5251e90e0ec50469,39,53),(0x85e82d54aa52f74faae3,39,54),(0x5bc8b7415fe113e7508a,39,55),(0x1a0209249df391bd2a0b,40,52),(0x1d30277e30f10ad741cf,40,55),(0xacdbc82a38d8de8fa0,42,50),(0x24d4d840dbac7b01f43f,42,51),(0x12c7a60c9481b633b4a91,44,55),(0x1cc15cc62e4d90bb2c4e3,44,57),(0x3242d260e68a1c33071e9,48,49),(0x6697742e874a1f0f30b1,48,52),(0x8a69e09b16e4ada77b28a,49,51),(0x6e58977c55cd0f1d567e1,49,56),(0x4f132ad8318044b42624a,50,52),(0x4baaac1d22f0311f4d2a1,50,53),(0x114702f5c0d3b5608417,51,53),(0x2df46f36180003ddae5d6,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9315

namespace W113Vega13.C00.N9317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x33bdbc91831878af200,0x1002010101110,[.raw 2 0x1ff7757 19 0x139020538053705330a240220061d021c0f0f]⟩,⟨2,0x14296f36c73be99de02,0x1001010201110,[.raw 2 0x1f77f57 21 0x139020538053714240a230a220420041d02190a11]⟩,⟨2,0x67043f60349eec6ec6,0x1000210111100,[.raw 2 0x1ff755f 10 0x1330224020306013102]⟩,⟨2,0x1d927915ef77bdec82,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x33cfa231eb4d476be2,0x110101021011,[.raw 2 0x35ddf75 21 0x532053014240a230221061d02191e031411013302]⟩,⟨2,0x182bb38fbcaaf6c726,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c020a33053114240a230620021d020e0f0f]⟩,⟨2,0x227263c6e4ed73f9f6,0x112101010001,[.raw 2 0x35dddfd 19 0x538053705330a240220061d021c0f0f013902]⟩,⟨2,0x26c716415948166980,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9317.length) := [(0x1395b7758025837bd00,12,33),(0xa0f4b1e593a870083c,13,48),(0x38e8204c73fc6fe3f18,14,54),(0x204e39f705decabc63a,14,57),(0xa111fc8b5ad6f5c6a4,15,35),(0x153233529a5c97e118,17,36),(0x11d353c5866273461a4,17,54),(0x33dd360b18f3640614,18,32),(0x1cbfb61820131314a0,18,36),(0x2327adbb34d895e9e2,18,45),(0x8226dd843478877424,19,29),(0x3f5510dc3af67b4118,19,36),(0x213be5c13c971286b2,19,51),(0x9e5b8f59389a1fd0aa,19,55),(0x255107b5eb711d6164,20,54),(0x1b2234097074fcfbca,21,33),(0x4d2a6576f13d9c9988,21,46),(0x945a56947384d5fd28,21,54),(0x2f5ab219202b0caace2,22,51),(0x7a92047106b1eb4d0,22,55),(0x16ab46a63b6dfa2eac,23,36),(0x154d808e96c5876a860,23,55),(0xb9825ea46051e023f6,24,48),(0x45d7e52007eb00055b2,24,54),(0x4540eb037e7e57c4ffe,25,51),(0x35e98cebc2dde49ca,25,55),(0x37c375f0bf761c076d0,25,56),(0xbe7155055f7d8de1100,26,36),(0xf2643f25d1924807fe,26,48),(0x1f7a62941a889546686,26,51),(0x1af19ae3a07dc1752f0,26,55),(0x7c4258e3184edd1cea,27,54),(0x16b74c4fd138ae50204,28,32),(0x2a06510e3e19f50008c,28,35),(0x528391020e0db2dc9d8,28,36),(0x1358c18e22070e2cc48,28,51),(0x3d6c1c8f59023f237c2,28,55),(0x33e6e7af748facebb88,29,29),(0x1307a962e01a56deb8,29,34),(0x4312652dda55e7ed4e,29,41),(0x5754741c300fdc1222,29,48),(0x2b14ba179768c1696fe,29,53),(0xaf5013ea7f09027a2,30,52),(0x4fc1b993067bd40d98,30,56),(0x2463a0901699d6d5f4,32,32),(0x15f7a1f98b1dca417c8,32,35),(0x1ffa2feded47f22619c,32,45),(0xd46ad27fce7aa9a38c,32,56),(0x138cc9908a739996b7c,33,33),(0x3570e3610826ff60f18,33,35),(0xfaa4f600887df44e3ea,33,36),(0x1da58938b0376e601d7,33,43),(0x94821ebc45d58b1610,33,44),(0x5ceab310a0fee66afa9,33,51),(0x9d653c0b8c43a0e16e9,33,54),(0x79e4228be9ea7e1eaaf,33,55),(0x498db62cc91460453b0,33,57),(0x28809404cd3a3d3490,34,40),(0xd99c763894be1478906,34,56),(0x934e5fbf58961b10d0,35,40),(0x4f8b67fd24dfb8c2cc,35,42),(0x48cd6780c3f2fabe348,35,56),(0x1162eaeb135a6f50988,36,38),(0x87fcf485d82465b5aa,36,39),(0xc1c05c7f122290428e,36,42),(0x8b2e0571a74ca24c15,39,51),(0x3e430cade575953d5a,39,54),(0x76f149657c8f929acd,39,55),(0x7f9103b553960b2ad0,40,53),(0x7335a9dbac5558351,40,55),(0x32a530364c68ac9de,40,56),(0x6b2added399caed7ec,41,51),(0x7e1536fba4d1e1b9f5,41,55),(0x522bd409db2bf727c4,44,51),(0x362015d231b2f7b6be2,44,55),(0x2e21bf298c8b51b2dfd,44,56),(0x1d6d20f575e73731c60,45,45),(0x686ad2ea6e9b3cc18f,45,48),(0x1e7ce1942cabc6ad2e1,47,49),(0xd909cf752986939e0,47,57),(0x587102d55eae9c94cf5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9317

namespace W113Vega13.C00.N9318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x53aeedf7812899f163bc,0x110101020011,[.raw 2 0x35ddff5 10 0x1390201040133020304]⟩,⟨2,0xfc4da60ba7eeb0a16446,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330203020106]⟩,⟨2,0x1cb04754cb6de1b200b6,0x110101021001,[.raw 2 0x35ddf7d 10 0x1390203040133020104]⟩,⟨2,0xf5df83f5b07655c4d500,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330203040139020104]⟩,⟨2,0x2e1a972e401ccf05a316,0x1001010121110,[.raw 2 0x1f77757 10 0x1330203020106013902]⟩,⟨2,0x28287a34e203c6be8a90,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xb1a5acdd6926ec346120,0x1021010101110,[.raw 2 0x1f77757 12 0x1340133012c020108013902]⟩,⟨2,0x6ce609c6987f955346aa,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c020539053605340a330a240420041d02150f11]⟩,⟨2,0x6e4a9c7c921db4023142,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9318.length) := [(0x14af948ed8922a7edb628,2,21),(0x44b000c0ab41ab91f9e4,2,26),(0x45ff7c365d06328a13e8,3,48),(0x92222dcf15e6a15fc8e70,3,57),(0x88bf19512c8310658688,12,33),(0x93e3e3d9ae0ff0d82c8,14,54),(0x50b0eea05b748c9e173a,15,52),(0xba926fa36d3eba7a9f38,16,55),(0x986635195c570f0581fa,16,56),(0xa3e8f9143ffcc17f8814,17,25),(0x38ac9f46debf65cdce1c,17,36),(0x4440486a37cfda255422,17,47),(0x4440486a37cfda255422,17,48),(0x15997d44edb55a5ffc99a,17,54),(0x33bcc78664e4d8b1b10c,18,32),(0x6aabc2987501aec98556,18,44),(0xaa89ad9701f9c9080730,18,55),(0x28d383bdc5cb9746334c,19,33),(0xb7a71a3cb775c5ee0f36,19,43),(0x12f1aac1a2af634f54edc,19,44),(0x11eadcab49f5c54f5266,20,56),(0x53a82d1373beb430cce4,22,36),(0x178fcc611c5316ca17fa,22,54),(0x5f81b1020408ded9f124,23,32),(0x2259a1c735ea72b25cd9e,23,51),(0x854ffcc61404a1e957e4,24,24),(0x3aaf035181eb8a851834,24,25),(0x2ce6d57ced51b8fb25a0,24,30),(0x64a3e6a7d222cde6134,24,39),(0x3144e0142a532baa28f6,24,47),(0x142f6135d23ca1e559b44,24,51),(0x58f80962ab5c865d0548,24,54),(0x487b19f30d15b4e9ba74,25,26),(0x5e5639d3ce504a214978,25,29),(0x14af84d4c16d6bd57838,25,39),(0x50e20200e6c243ceb31a,25,51),(0x89e70fade3eac3e201f6,26,51),(0x5e2d3d41a6dca1091896a,26,54),(0x220c73dc2c6f3e7f09240,26,55),(0xdd065fbc725c35f3a97c,27,54),(0x3737e5af6a1a484e9f8c,28,55),(0x2af304ed49250f4ec60bc,29,36),(0x506831b412f2fd26aaa60,29,49),(0x1f4bc877a638224e87538,29,54),(0xcff64414cacf4a1aa2e4,30,55),(0x1acd6eb00d8a2be7a7ca4,31,35),(0x78b7dc89e184c992bc58,31,51),(0x1dac5231a2e869094295a,31,55),(0x1f98457fe24b5694aad1c,32,36),(0x109be17d4bd7211755332,32,52),(0xd2671b6a812d94d9ddcc,32,57),(0x26025b2762fde7ac34b0,33,33),(0x5e58620469d1dc5f4939c,33,36),(0x258fb91bdad9a93c35c36,33,54),(0x116da1c1986dbc9f3e4b0,33,55),(0x23a0245912158c71a504,35,40),(0x712e638a65246244a37a,35,42),(0xd83bd3b2f71c542a6c70,36,39),(0x548d41ee9bd23921d2638,36,56),(0x1c033220408f3b101c96,38,54),(0x1d21b3aa6c6a6ece3bb,39,39),(0x9102b23952f769873b0,39,47),(0x4e12f5321465076f8426,39,49),(0x46d7924f3d94849329c4,39,53),(0x1e3745729a4791407f49,39,54),(0x140277e4ba6d7648a7bd,39,55),(0x40caa8104040a811de0,42,44),(0x1e64d8e0fb9f8869c71e,42,51),(0x18e7356234c15adfea6ab,43,49),(0x1e334ce994ce80478ef,43,56),(0x132216a475953c2a9b468,44,53),(0x2e3e03e90c05536e1055,44,54),(0x58891f800f5f88f77580d,44,55),(0x2079a185de7cfb4b8c9e3,44,57),(0x6c561d1396439c0f046a,47,56),(0x228e41f90286678bce443,48,49),(0x3fa185c6725fea890794,48,52),(0xa2c65effd310d4cc1bb91,49,51),(0x3b2cc1aef66f58ff9d7d3,50,52),(0x2b95eedb7765a66ec9d1a,51,56),(0x1511ceb67e1b6d685ad4b,52,57),(0x5751c727c39014a9420a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9318

namespace W113Vega13.C00.N9323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1978d97201062114a,0x1001010121100,[.raw 2 0x1f7775f 21 0x138020204053a053014240a230221061d0219140f]⟩,⟨2,0x2139a91b5b708af94,0x110101020111,[.raw 2 0x35ddfd5 23 0x53a0a33142408210220041d02150213020e1913013802]⟩,⟨2,0x537039e19ae463b92,0x210010000111,[.raw 2 0x3df7fd5 19 0x13a020a3805310530021e021302120411140f]⟩,⟨2,0x18c33afbbae96af00,0x110020000111,[.raw 2 0x35fffd5 27 0x13a020f380f37053001270a240620021e041d021906180c173217]⟩,⟨2,0x65fccc6f3a3d4ac12,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13802193a192f052e012a0a240a21021b0a173c11]⟩,⟨2,0x4eba051dae1efe55a,0x110101020011,[.raw 2 0x35ddff5 21 0x53a053014240a230221061d0219140f0138020204]⟩,⟨2,0x10d8414949a07cb0a,0x110101021011,[.raw 2 0x35ddf75 21 0xf3805320f31053014240a23082102191411013302]⟩,⟨2,0xd33cc042f338dade,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020f3805350a24041d021802170214140f]⟩,⟨2,0x16ce38bdd69a2fa88,0x110121001011,[.raw 2 0x35ddf75 21 0xf3805320f31053014240a23081f02191411013302]⟩,⟨2,0x9b624f8a5cbf6e0e,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053a053905360533052f062004130f0f]⟩,⟨2,0x2a19773b770c4ef10,0x1201101111000,[.raw 2 0x1f5d57f 19 0xa3805310530021e021302120411140f013a02]⟩,⟨2,0xe7ffc39fcfdeb51c,0x120101110100,[.raw 2 0x37dd5df 19 0x53a053905360533052f062004130f0f012c02]⟩,⟨2,0x94feaea72d8d626e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x48a3e9fc2ba8e3382,0x1020010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xc5ee631499a43ac2,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c06053a053014240a230221061d0219140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9323.length) := [(0x1709909c437ac1e2,0,39),(0x785e231b1a406667e0,0,56),(0x4b535fb463cc81618,1,33),(0x57e36a243c1bd1fa8,2,39),(0x69cb9a252180cd0c8,14,49),(0x2ff550065159537e8,14,58),(0x2f774eb141e01b58,16,52),(0x35404718e9915807a,16,57),(0xf96b1f18c1857a00,17,17),(0x6ccf6e126edf87be8,17,19),(0xf9b5e2c692b3b730,17,34),(0x306de8984c9b745a2,17,51),(0x7a28abf2047b69a6c,18,36),(0x1e6d4932078a3731e,18,48),(0xde7eef1bd716fcde0,18,57),(0x16923a32fa84654ec,19,33),(0x2542586db4cae26c40,19,35),(0xe879b172562d48a6c,19,44),(0x5938f17f14d4ab450,20,52),(0x162786a4d2a561f5e,21,56),(0x3ab77fecbc83442fc,21,58),(0x27838e2f8546d3894,22,25),(0xe90386d624975c818,22,35),(0x599ca9235bfbdc568,22,48),(0x5b8d7b619474e0e4c,22,57),(0xbc6e40dd0d8a46038,22,58),(0x58314eef32cf488ea,23,57),(0x610bb2c19589828f2,24,51),(0x163d7e3c0984cf58a,24,52),(0x675aae5a73b17e28a,24,54),(0x2a26975f8b7698854,25,25),(0x33d97e27824456e74,25,31),(0x796c9e36086798de4,25,36),(0x1558d0c1138d13876,25,43),(0x36f531c8221deb194,25,44),(0x692039c025f5e8776,25,49),(0x4c1a018a54e0f04e8,25,54),(0x3aceca81af8a2fb18,25,58),(0x507bc108e5f9cb6cc,26,48),(0x12bf6edce7d551c72,26,51),(0xe9c00d76f6326b1a,26,57),(0x404b1ef44d27dcc22,26,58),(0x1b37e2f88b25092c0,28,36),(0x15496ba8cdd20d3e74,29,49),(0x4dd68e446f79f4d8c,29,52),(0x1e829b2bbf701efea,30,52),(0x1f50276df86facd7a,30,54),(0x83d52ef2271bbf998,31,36),(0x913211e1da88bc,31,39),(0xd0a4d70e792b21e08,31,49),(0x4692beaf3aab5a834,31,52),(0x454cc081f04627078,31,57),(0x11e43dc555ebd97b48,31,58),(0x26b7dda7057a0b044,32,49),(0x19ff637d20077f308,33,33),(0x25324e8858deaf9348,33,35),(0xe00c92e7e1a835740,33,36),(0x10628c0de39c5badba,33,48),(0x2e5abdf6163f606f2,33,49),(0x74634a67c7bc8a8aa,33,58),(0x1ed4bd1fe5cdf87e,35,42),(0x23704d023993962a8,36,39),(0x1f44533b37faf70c82,36,44),(0x278d6cb389ec9fbd70,36,52),(0xbb1a957e25a02c01,39,43),(0x7cc097833285e1e,39,55),(0x10b200e92aecd6e27,39,57),(0x2bb03a2e667ef91c,40,57),(0xbf3bd4d32580968e,41,52),(0x71ca7d640064b6d0,42,49),(0x77bf606e5afee615e,43,49),(0x8259b9cc68ae13e29,44,46),(0xe25e1b0b94433dfc4,44,48),(0x22c5b9499baa2fedc,44,57),(0x8ada9724a2df21b44,48,49),(0x1fedf25624860ec85,51,51),(0x6047db8d01cf1793a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9323

namespace W113Vega13.C00.N9324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2be01,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013a02]⟩,⟨2,0x2528e,0x1001010121000,[.raw 2 0x1f7777f 21 0x1380205390a330531052e0a240621021d02130f11]⟩,⟨2,0x1ec02,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021933232e012a012946240a21141f0e1b7811]⟩,⟨2,0x20f98,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02012e02]⟩,⟨2,8583,0x110101020111,[.raw 2 0x35ddfd5 21 0x5390a330531052e0a240621021d02130f11013802]⟩,⟨2,9872,0x110121000111,[.raw 2 0x35ddfd5 21 0x1933232e012a012946240a21141f0e1b7811013802]⟩,⟨2,52295,0x110121000011,[.raw 2 0x35ddff5 14 0x1380131012e0224080138020204]⟩,⟨2,63378,0x1020010101110,[.raw 2 0x1ff7757 10 0x1390201040136020b04]⟩,⟨2,91632,0x110101021011,[.raw 2 0x35ddf75 21 0xf3805320f31053014240a23082102191411013302]⟩,⟨2,0x20b87,0x1020010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,47279,0x121101010001,[.raw 2 0x375ddfd 10 0x136020b040139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9324.length) := [(5971,0,0),(12636,0,1),(10038,0,2),(10924,0,3),(9854,0,4),(10455,0,5),(10744,0,6),(10432,0,7),(10149,0,8),(9623,0,9),(11850,0,10),(10628,0,11),(11204,0,12),(0x1ef447,0,56),(5560,1,1),(9578,1,2),(11909,1,3),(11519,1,4),(9802,1,5),(9118,1,6),(8888,1,7),(10220,1,8),(9271,1,9),(13820,1,10),(10520,1,11),(9762,1,12),(35091,1,14),(0x39310,1,18),(0x48397,1,46),(0x5f0d6,1,49),(0x2722a,1,53),(5323,2,2),(9998,2,3),(10498,2,4),(9263,2,5),(9835,2,6),(10506,2,7),(11732,2,8),(13057,2,9),(11215,2,10),(9797,2,11),(12188,2,12),(0x350b32,2,35),(0x495b4,2,47),(0xb5485,2,48),(0x89780,2,51),(5843,3,3),(10394,3,4),(12147,3,5),(10557,3,6),(10162,3,7),(11259,3,8),(9550,3,9),(9267,3,10),(11625,3,11),(12254,3,12),(0x5d5511,3,36),(0x39224,3,48),(0x2512e4,3,57),(4817,4,4),(12155,4,5),(11148,4,6),(11332,4,7),(11503,4,8),(11191,4,9),(8036,4,10),(11184,4,11),(12986,4,12),(5325,5,5),(10906,5,6),(9635,5,7),(10751,5,8),(10110,5,9),(11144,5,10),(10122,5,11),(10833,5,12),(5104,6,6),(11379,6,7),(11215,6,8),(10891,6,9),(10774,6,10),(9762,6,11),(9115,6,12),(5908,7,7),(10330,7,8),(11179,7,9),(11849,7,10),(9207,7,11),(8114,7,12),(5152,8,8),(10198,8,9),(10351,8,10),(11373,8,11),(9956,8,12),(5964,9,9),(10413,9,10),(11171,9,11),(9289,9,12),(5168,10,10),(11234,10,11),(11897,10,12),(5273,11,11),(12669,11,12),(4496,12,12),(0xc7f8e,12,35),(0x11532a,12,50),(11330,14,49),(0x7ffae,18,35),(95818,18,57),(0x197b9,19,50),(90262,21,49),(50257,21,51),(0x1edf5,22,46),(85477,22,57),(3131,23,57),(0x2c5c2,24,35),(33853,25,51),(0x41d28,25,57),(14841,26,29),(0xef3fe,26,35),(0x36acc,26,47),(0x44abb,26,48),(0x49657,26,51),(88642,26,57),(0x53a62,29,49),(0xcc33f,29,50),(0x69060,29,52),(0xf8d80,29,58),(0x61ea0,30,57),(73731,33,49),(55029,33,50),(0x91321,34,50),(15328,34,52),(0x18487a,35,44),(3539,35,51),(0x73744,35,53),(64043,35,54),(0x4e5fa,35,58),(0x11ec7c,36,44),(0x9d516,36,49),(0x1aebd7,36,52),(0x20d8b,36,58),(0x1c3d5,44,46),(0x3589f,44,55),(0x8e885,44,57),(0x15d2b1,46,49),(0x1f8a6,46,58),(0x2cc77,47,58),(59616,48,52),(0xe04b0,48,58),(0xc68e6,49,51),(0x2f0f5,49,54),(0x56226,49,55),(0x15597d,51,58),(0x16f7dc,53,57),(0x15b409,53,58),(0xadf0f,54,56),(45007,56,57),(0xe0921,56,58),(0x67f9a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(806,![4,10,9,11,15,-6,-20,-40,-12,4,16,18,28]),(93,![8,-40,-10,5,25,-3,-29,-9,9,2,20,-9,-37]),(39133,![2,2,-4,2,1,2,1,-1,-1,-3,0,-1,0]),(111,![18,17,-40,21,6,22,6,-6,-8,-35,3,-7,-3]),(257,![0,5,14,-2,9,-40,33,-2,-12,-23,32,-18,-7]),(0x1b352,![3,3,1,0,1,-3,-4,4,-2,0,-2,-1,0]),(164,![1,5,40,4,9,19,4,-3,-16,-28,-14,36,-36]),(487,![2,20,-2,-23,-38,25,-1,33,21,6,-40,3,18]),(446,![9,30,6,39,2,17,-9,-34,11,-40,-12,40,28]),(704,![23,-5,-40,25,8,-3,-23,14,-16,13,-13,-6,11]),(167,![31,40,-3,-12,-28,-20,-4,5,-12,-10,39,-7,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9324

namespace W113Vega13.C00.N9327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9bb9a3f8e5f4f9b6,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02012b02]⟩,⟨2,0x3c04bf4dc9baf45c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1380131012e06013b02]⟩,⟨2,0x2fed183b18581758,0x110020001111,[.raw 2 0x35fff55 32 0x1320219393238643646352d331430192f0327462408202c1902180213018c1b]⟩,⟨2,0x63a4a680acf4bca4,0x110101020111,[.raw 2 0x35ddfd5 19 0x53b0533052e0a240421041d02150f0f013802]⟩,⟨2,0x4633cdc0b072dde2,0x110101021001,[.raw 2 0x35ddf7d 23 0x13a013901380136013201300224022302110133020104]⟩,⟨2,0x4308c340f8907610,0x110101001102,[.raw 2 0x35ddf5f 8 0x13a020137022204]⟩,⟨2,0x1105646d1658c145c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x41430d2024bbfa28,0x1001010121000,[.raw 2 0x1f7777f 19 0x13802053b0533052e0a240421041d02150f0f]⟩,⟨2,0x1cf55d23703c7668,0x1001010112000,[.raw 2 0x1f775ff 8 0x13802013a020104]⟩,⟨2,0x70c00b9526235bde,0x101201010011,[.raw 2 0x377ddf5 12 0x1390201340133012c022408]⟩,⟨2,0x7c1d6643820fe7c0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x17363c8211eac794,0x1010010101102,[.raw 2 0x1df775f 14 0x13a0133012c022402230a013902]⟩,⟨2,0x7c2e5ce7f8047b66,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013902]⟩,⟨2,0x3326c13bd67304e2,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9327.length) := [(0x24971ac90188de840,1,1),(0x8ea4256aff9ffe38c,1,59),(0x9568598b1afc114,2,39),(0x133388395df8dfd8c,12,25),(0x4dbf4590a2fb2090,13,35),(0x199bc1c74270ce180,18,35),(0x3fd46bfb94b54a04,20,36),(0x14615158e635fe0,20,39),(0x6980eae031c655c,21,39),(0x4c6ff66feaa3cb10,22,35),(0x2edcd77c88f466d0,22,36),(0x6d7cce82973e33e,22,39),(0x14f4ac625d3af8034,23,35),(0x48dc53e8adbd9ae08,25,35),(0x96833eca65f64996,25,43),(0x83bb5f733a14d006,25,49),(0x4652134199794e84,26,35),(0x5d82314d340f395c,26,48),(0xe55d8d1c5902a1e8,26,49),(0xe4f9087e6dc214c4,29,35),(0xfb7eb9c249cc37b6,30,49),(0xae74b7dbc3878424,32,44),(0x28a5ddd1c785a5f8,32,49),(0x6ac1069a5fec4c018,33,35),(0x48d5d8e5fc77df4c,33,44),(0x150bb4fe896ac6922,33,48),(0x1ce86e534349f7a1e,33,49),(0x68c14c39a5a4cab26,34,46),(0xd07e224a42b14ad9e,34,56),(0xb34faea057e2020b2,34,58),(0x187a3fd934c001e0,35,40),(0x20c363584300c4c9c,35,44),(0x3e7de5b30eff3d550,36,36),(0x15d609404bb4dd7e,36,39),(0xfabec3ac3be19780,36,43),(0x6a73048adedadce12,36,44),(0x56827e219fd0b5a84,36,48),(0xd96ffc90de52da98c,36,52),(0x267d61f746e1b526e,36,53),(0xd3df2891cca8d92d2,36,56),(0x155b35791fed8d82,39,51),(0xb8efc793f2fd5e2,39,58),(0x9066a66049bde2e,42,52),(0x27c9683c19f8ae3dd,43,43),(0x22c81ddab3dfdf946,43,52),(0x4999b2bdcd4ff50d,43,54),(0x9851617d7d9b7053a,44,46),(0x5f58c9f67b16dcff,44,47),(0x1abb807746c849778,44,48),(0x11fa14fd17e81574d,44,55),(0x238f8ac193e5f5bb8,44,56),(0x7febdb51e4e64c40,46,49),(0x14a8e8163e4b58481,46,52),(0x5a8491aba073d8a8d,47,52),(0x163e256a12ae7ca61,47,58),(0x508f0b6481d1b93cd,48,56),(0x606b20f46e3984129,48,58),(0x6c7192670e013c5,49,50),(0x1acfb68fc16da2382,49,51),(0x68483909f5a76718e,49,57),(0xac6084456a21be4d,50,50),(0x27e374347ca15313e,50,53),(0x2dae8d4dbbb08502,50,58),(0x20ca9d606a1f90ffc,50,59),(0x1246270e638a52e60,51,52),(0x353dfd37c12f2680c,51,53),(0x3e62a9837b0baefc,51,56),(0x10173a2cd97588428,51,57),(0x261f180038292a17,52,53),(0x1297de469f13341da,52,58),(0x99f4a729e3f20a47,53,53),(0xa030216ba77b28e8,53,58),(0x1a2e06d910d2d4b33,54,54),(0x2b9cc920323e55f65,54,56),(0x612ba42c479cd403a,56,56),(0x7340cb8c145f9900,57,57),(0x3e535401f106afab2,57,59),(0x44e84a90d9178402d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9327

namespace W113Vega13.C00.N9328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,92523,0x21011000011,[.raw 2 0x3f75ff5 10 0x13b0201300222020206]⟩,⟨2,0x259fb,0x11021000011,[.raw 2 0x3d7dff5 19 0x13b02053905380f35053304210219040f140f]⟩,⟨2,82005,0x110020001111,[.raw 2 0x35fff55 32 0x1320219393238643646352d331430192f0327462408202c1902180213018c1b]⟩,⟨2,48079,0x110101020111,[.raw 2 0x35ddfd5 19 0x53314240a230421041d020e0a020f0f013802]⟩,⟨2,50262,0x110101001102,[.raw 2 0x35ddf5f 8 0x13a020137022204]⟩,⟨2,56856,0x101201010011,[.raw 2 0x377ddf5 12 0x1390201340133012c022408]⟩,⟨2,17435,0x102101010011,[.raw 2 0x37dddf5 10 0x1390201340133012c06]⟩,⟨2,63908,0x110101021001,[.raw 2 0x35ddf7d 23 0x13a013901380136013201300224022302110133020104]⟩,⟨2,61777,0x1012010001011,[.raw 2 0x1df7f75 10 0x12c0201390134013306]⟩,⟨2,0x2b363,0x1001010121000,[.raw 2 0x1f7777f 19 0x13802053314240a230421041d020e0a020f0f]⟩,⟨2,8974,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,62071,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020206013b02]⟩,⟨2,18288,0x1010010101102,[.raw 2 0x1df775f 14 0x13a0133012c022402230a013902]⟩,⟨2,0x1a0e0,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9328.length) := [(4078,0,0),(5965,0,1),(6002,0,2),(6500,0,3),(6585,0,4),(7399,0,5),(7235,0,6),(7267,0,7),(7408,0,8),(7569,0,9),(6079,0,10),(6786,0,11),(7090,0,12),(3737,1,1),(7357,1,2),(6903,1,3),(7216,1,4),(7222,1,5),(7418,1,6),(6940,1,7),(7223,1,8),(6954,1,9),(7696,1,10),(6475,1,11),(0x361ef5,1,12),(0x5f4fd,1,49),(0x13759e,1,53),(3818,2,2),(7694,2,3),(6759,2,4),(7178,2,5),(6675,2,6),(7479,2,7),(7204,2,8),(6548,2,9),(7479,2,10),(6970,2,11),(6972,2,12),(4049,3,3),(7253,3,4),(7426,3,5),(5795,3,6),(7507,3,7),(7454,3,8),(5760,3,9),(6701,3,10),(7542,3,11),(7714,3,12),(0xda7e7,3,48),(0x1334e4,3,51),(3891,4,4),(6344,4,5),(7426,4,6),(6578,4,7),(6334,4,8),(7197,4,9),(8458,4,10),(6623,4,11),(6407,4,12),(3376,5,5),(6938,5,6),(7434,5,7),(6741,5,8),(7138,5,9),(6936,5,10),(7405,5,11),(7314,5,12),(4184,6,6),(6249,6,7),(6937,6,8),(7770,6,9),(7382,6,10),(6379,6,11),(6788,6,12),(3786,7,7),(7436,7,8),(6410,7,9),(6128,7,10),(7631,7,11),(7846,7,12),(3370,8,8),(7139,8,9),(6947,8,10),(7389,8,11),(7306,8,12),(4197,9,9),(6718,9,10),(6906,9,11),(5965,9,12),(4001,10,10),(6739,10,11),(6713,10,12),(3545,11,11),(6788,11,12),(4202,12,12),(0x75c7e,12,32),(10917,12,33),(0x48048,12,56),(38988,13,35),(0x1a76d,14,58),(0x3705a,15,35),(0x21a45,16,50),(0x59556,16,58),(0x50df6,17,35),(0x8499f,17,36),(0x1abda,17,49),(70073,17,59),(0x37ae7,18,35),(0x585db,19,35),(11176,20,53),(0x1b194,21,35),(0x375e5,25,59),(0x34ed2,26,35),(0x33463,26,48),(0x40d6c,26,49),(0x3742a,26,51),(0x1f773,28,35),(0x1ff04,32,35),(0x70571,33,34),(60995,33,48),(0xfdb35,34,35),(0x86721c,34,36),(0xe7ab2,34,46),(0x16930c,34,50),(0xafe79,34,53),(0x1f3230,34,55),(0x14faa2,34,56),(0x50189,34,57),(2293,35,41),(0xa0e6d,35,50),(0x18de0,35,51),(57949,36,39),(0x14cc36,36,44),(0x2eb9c3,36,48),(0x13b080,36,50),(0x137c53,36,51),(0x13a231,36,52),(0x13fcba,36,56),(0x12152d,36,58),(3258,39,44),(0x1b3d44,44,46),(0x899e2,44,53),(0x1cdc10,44,56),(0x24ed3,44,59),(0x27fb9,47,58),(0x86481,48,50),(0x8bec0,48,56),(0xb3456,48,58),(0x92fe8,49,57),(0x293d7,49,58),(0x37650,50,50),(0xbabca,50,52),(77063,50,53),(0x1a5a45,51,53),(0x5c716,51,56),(0x293a2,51,58),(0x12215e,53,56),(67930,54,59),(0x2b4dd,56,56),(45806,57,57),(0x2dea9,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(964,![27,32,29,-16,28,-7,-7,-29,-7,-4,-24,40,23]),(374,![40,-21,-22,-18,-23,6,6,7,6,23,-34,4,2]),(839,![22,-36,-30,18,40,-14,-21,-12,-14,-13,11,5,-2]),(1405,![8,2,-10,-7,1,-2,25,-1,-2,-20,6,-22,40]),(167,![1,11,-14,-40,25,-11,39,-34,-11,36,24,-18,-34]),(431,![21,17,0,26,-30,-40,8,12,-40,16,25,14,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9328

namespace W113Vega13.C00.N9330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33a570ae823beffa2,0x110020001111,[.raw 2 0x35fff55 33 0x13202283a2d38018c3669350a330f30322f022728240620341902180e1101a51b]⟩,⟨2,0x5bd4e3093c48ed240,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,0x33fb2a075da753c58,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020f3805310a24021d041802170210140f]⟩,⟨2,0x81c1c8f97180b0fba,0x120101010001,[.raw 2 0x37dddfd 16 0x13b013601350601340133012c020108]⟩,⟨2,0x23c15f4e79fc65428,0x110101020001,[.raw 2 0x35ddffd 14 0x13b013601350601330203020106]⟩,⟨2,0x1a4b4c2740cb1a586,0x110101021001,[.raw 2 0x35ddf7d 14 0x13b013601350203080133020104]⟩,⟨2,0x4a9cc0f84bc9ec440,0x1001010121100,[.raw 2 0x1f7775f 17 0x1330203041e3b01293c240a210c1d550b]⟩,⟨2,0x12e81796750949fae,0x1001010121110,[.raw 2 0x1f77757 14 0x1330203020106013b0136013506]⟩,⟨2,0x2a617dace430f5450,0x1012010001011,[.raw 2 0x1df7f75 10 0x12c0201390134013306]⟩,⟨2,0x2fe1e823d38c681b4,0x1021010101110,[.raw 2 0x1f77757 16 0x1340133012c020108013b0136013506]⟩,⟨2,0x12eb2403dcb5ebd76,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3805310a24021d041802170210140f012e02]⟩,⟨2,0x1a5b991b41282a778,0x100120111100,[.raw 2 0x37df55f 16 0x139013801340133013202240c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9330.length) := [(0x6b8ade90dd08d58298,0,56),(0xa0bafac9cc033be26a,0,59),(0x89c210042748acd78,2,39),(0x10165fb5cc721bf7f4,12,17),(0x39f78f5fdf87d2898,13,49),(0xa803af32c748f338,14,14),(0xb2f8fd65bbf64860,14,22),(0xd5f525a7e94d863ec,14,35),(0x10a2c03e8c0f7e5e8,14,44),(0x88b406cfb4e37ae1c,14,49),(0x3fb89f8fb6f98460c,14,50),(0x1089c15cabdb002b54,14,53),(0x663041747410d3aec,14,59),(0x74e0ac4f905dc48d0,16,49),(0xb94392f67472594,17,19),(0xe891662043e1fca28,17,36),(0x2c9509094eb276,17,39),(0x2d5ea2a2a31c72228,17,53),(0x5ccce74f4b94b50d2,17,58),(0x19f4303c5e7678b64,18,50),(0x59eb805811f77d9c,18,51),(0x30f315b16583e5e24,18,56),(0x154e86e7595f08a702,18,59),(0x81bfbac91e1d72f3c,19,57),(0x1d8295ffd9a24e2a44,22,35),(0x12be1b7875a38774fe,22,43),(0x6832c5baded8889a,22,49),(0x19ed42f28a175c4094,22,53),(0x22fe0f683cebf031e,22,56),(0x2d912a8dbbb869fec,23,36),(0x54a9f6fb3899f25ea,23,52),(0x166267af9751114f2c,24,36),(0x8affd0d230b44138,24,53),(0x11ee5d3b9236142b4,25,25),(0xcbbf46798fcdecec,25,36),(0x121410877d0d386baa,25,43),(0x582ae25ff31d85ad6,25,52),(0x104c570ea318a3ee4a,26,51),(0x1417515cfce871c2c6,26,53),(0x21fe2d90456d7c2a0,26,59),(0x1895f4398d9274f62,28,54),(0xb837f4103ef94290,31,43),(0x688df6616d3d84e88,31,48),(0x45a8de1e8af6d86,31,52),(0x289898531f04f2204,31,53),(0x7018fa2d6617a8178,31,59),(0x52bf0b344716d189a,32,53),(0x742e6d98be79ed5ea,33,49),(0x10efff91547d0d92e8,33,53),(0x22c4c06d6e40b4152c,33,59),(0x103088ceb282f95ade,34,54),(0xf10aaa08362adda6,35,42),(0xfe17293c3e35e2434,35,50),(0x1ffad416f0710e78e,36,38),(0x2ef5d08f2179f36e6,36,39),(0x8eaa641d68dda3f88,36,48),(0xb0e85b2878d86840,38,53),(0x5a4727e9a4913bc3,39,43),(0x1bf9ed27910baf23a,39,49),(0x2519daee8d8a8411,40,44),(0x1700af95f4a2bcc46,40,52),(0x115fe6b8caf7a4752,42,52),(0x240f005f5cc400fe,42,53),(0x1b9c73b78450335b6,42,57),(0x8c3b175bf615afd4,42,59),(0xa0e84430fbfd15fd4,43,44),(0x99ae1b866f18bf88a,44,44),(0x9a5c41b1bb7428a59,44,52),(0xe1ef03ce30168949c,44,54),(0xb9bea754c575f5d07,44,56),(0xb1bafd952a7920a0,45,54),(0x45cfa472fd0f151b,48,57),(0x3aa4e77578d71c05c,50,51),(0xaa3c1e5ee8297d431,50,53),(0x40a1cddea7ef9d0f5,50,54),(0x3526d3ed99e1f6d9a,50,59),(0x2fd4a03a394287481c,51,57),(0xa3c2946f825e664ea,54,54),(0x8aa3ec26c85e0adbc,54,56),(0x47bce15a8509bb967,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9330

namespace W113Vega13.C00.N9332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,95265,0x1001010121000,[.raw 2 0x1f7777f 21 0x13802053c0533052e0a2404210220021d02130f11]⟩,⟨2,0x42521,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13c0201390138013406]⟩,⟨2,88681,0x110020001111,[.raw 2 0x35fff55 33 0x13202283a2d38018c3669350a330f30322f022728240620341902180e1101a51b]⟩,⟨2,0x267bb,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021933232e012a012946240a21141f0e1b7811]⟩,⟨2,10574,0x102101111000,[.raw 2 0x37dd57f 10 0x1390138013406013c02]⟩,⟨2,0x1e770,0x120101111000,[.raw 2 0x37dd57f 21 0xf380a310530142414230620021f021d1411013c02]⟩,⟨2,98491,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,75553,0x110121000111,[.raw 2 0x35ddfd5 21 0x1933232e012a012946240a21141f0e1b7811013802]⟩,⟨2,8480,0x110101021011,[.raw 2 0x35ddf75 25 0x5390a3805310530052c142414230621021f021d1415013302]⟩,⟨2,64376,0x1010210101100,[.raw 2 0x1df775f 12 0x13c01380134022408013902]⟩,⟨2,4520,0x101201010011,[.raw 2 0x377ddf5 12 0x13902013c01380134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9332.length) := [(1110,0,0),(2187,0,1),(2002,0,2),(2437,0,3),(2238,0,4),(2148,0,5),(1908,0,6),(2059,0,7),(2170,0,8),(2178,0,9),(2203,0,10),(2325,0,11),(1898,0,12),(0xf98ee,0,58),(1316,1,1),(2813,1,2),(1918,1,3),(2149,1,4),(1901,1,5),(2789,1,6),(1948,1,7),(1926,1,8),(1946,1,9),(1614,1,10),(2814,1,11),(3371,1,12),(0x27abc,1,46),(0x275f6,1,50),(0x9a812,1,52),(0x15329c,1,53),(0xe2162,1,60),(1633,2,2),(1325,2,3),(2938,2,4),(1901,2,5),(2928,2,6),(1635,2,7),(1894,2,8),(1901,2,9),(1407,2,10),(2255,2,11),(3890,2,12),(1030,3,3),(2287,3,4),(2278,3,5),(2491,3,6),(2386,3,7),(2269,3,8),(2250,3,9),(1426,3,10),(2334,3,11),(2495,3,12),(0x479d40,3,35),(0x58d681,3,36),(0x1026ca,3,48),(0xd662f,3,53),(252,4,4),(1945,4,5),(3355,4,6),(2679,4,7),(1930,4,8),(1898,4,9),(1981,4,10),(3475,4,11),(3072,4,12),(1133,5,5),(2005,5,6),(2351,5,7),(2270,5,8),(2236,5,9),(2423,5,10),(1961,5,11),(1633,5,12),(384,6,6),(1225,6,7),(1974,6,8),(2035,6,9),(3051,6,10),(1721,6,11),(1483,6,12),(1006,7,7),(2384,7,8),(2360,7,9),(2740,7,10),(1360,7,11),(951,7,12),(1109,8,8),(2272,8,9),(2425,8,10),(1924,8,11),(1671,8,12),(1144,9,9),(2419,9,10),(1972,9,11),(1651,9,12),(728,10,10),(1570,10,11),(2589,10,12),(1326,11,11),(2915,11,12),(1416,12,12),(0x99f81,12,46),(0xfa5a8,12,50),(0x29f12,13,36),(7159,14,36),(0x30f66,18,36),(61369,18,54),(0x1e662,18,56),(0x7461f,21,36),(83542,22,36),(29294,25,35),(0x66ac3,25,49),(0x1befd,25,53),(0x447fc,25,58),(0x79bc7,26,48),(0xe6278,26,58),(0x81ef1,28,36),(0x1a4b3,29,35),(76471,31,34),(0x612f7,33,35),(70962,33,48),(61487,33,58),(0x8e9ea,34,50),(0x76475,34,54),(0x5c6f7,34,57),(0x26c758,35,35),(0xa0173,35,36),(0x15166a,35,50),(0x198e38,35,54),(0x2b76dd,35,56),(0x1cf318,35,57),(12686,36,39),(0x1cdece,36,44),(0xaf1e2,36,45),(0x2c4c58,36,52),(0x86c23,36,56),(24916,39,60),(56715,43,59),(0x14b6a1,44,46),(0x97482,44,50),(0x91488,44,51),(0x102935,44,54),(0xf236d,44,56),(0x42c6b,44,57),(0xc7417,46,52),(0x24ac8,46,59),(0xb10c2,46,60),(0x49e3c,47,52),(79192,48,50),(0x7460b,48,57),(0x325fa,48,59),(0x1b154,49,49),(0x22567,49,52),(0x135379,49,57),(0x1eade,49,59),(0x1e9e7,50,52),(0x4cf9e,51,59),(0x43ce9,52,52),(0x1e0531,52,58),(0x14ce3e,52,60),(0x5e84d,53,59),(9540,54,54),(0x50301,54,56),(0x2e052,56,56),(0x951b6,58,59),(0x1545be,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(663,![3,-26,-38,4,-16,12,-7,21,12,12,10,-23,-40]),(905,![5,-13,-9,-13,-33,2,40,24,2,2,-22,12,25]),(0x1bc7c,![2,0,-3,3,0,0,-1,-1,0,0,-2,4,0]),(5,![17,3,-31,30,5,-2,-13,-6,-2,-2,-19,40,0]),(2371,![3,-3,-25,-20,40,6,4,-6,6,6,-28,-22,15])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9332

namespace W113Vega13.C00.N9333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x77a20e9c7a20b51e,0x1001010121000,[.raw 2 0x1f7777f 19 0x138020a33053114240a230621021d020e0f0f]⟩,⟨2,0x10868b5b8a15b584,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013c02]⟩,⟨2,0x6071cafc75dab4d4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5330a240a22021d04160215020e0f0f013c02]⟩,⟨2,0x91880285ae1fe12,0x1011010002011,[.raw 2 0x1d77ff5 8 0x12c02013c020204]⟩,⟨2,0x13eddc9607066b86,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204013c020204]⟩,⟨2,0x5f31aaf7fc487d60,0x100101211000,[.raw 2 0x37ddd7f 19 0x13c0205330a240a22021d04160215020e0f0f]⟩,⟨2,0x95744d9390246c1c,0x100102111000,[.raw 2 0x37df57f 8 0x13c02012b020204]⟩,⟨2,0x141b094489a5d248,0x100102111100,[.raw 2 0x37df55f 8 0x13c020204012b02]⟩,⟨2,0xc57c7fc54c8eb5a6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021933232e012a012946240a21141f0e1b7811]⟩,⟨2,0x11e2ddf643913108,0x110020001111,[.raw 2 0x35fff55 29 0x132022d3c0a3a0f3823360a350a331930192f142b022a141918185f19]⟩,⟨2,0x6126420e9f2fbbe0,0x210010001111,[.raw 2 0x3df7f55 12 0x13202013c01330131020c08]⟩,⟨2,0x319a5a12081a1fb6,0x110101021001,[.raw 2 0x35ddf7d 17 0x13c0136013201300200020b0133020104]⟩,⟨2,0x340254117de22de,0x1012010101100,[.raw 2 0x1df775f 10 0x1340133012c06013902]⟩,⟨2,0x2aaad0948e31936a,0x102101010011,[.raw 2 0x37dddf5 10 0x1390201340133012c06]⟩,⟨2,0x9d120c10b4e740e,0x101201010011,[.raw 2 0x377ddf5 12 0x1390201340133012c022408]⟩,⟨2,0x1bb80054a00741d4,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9333.length) := [(0x2602426bd0cf9e4,2,39),(0x839f93ec16c08d98,12,17),(0x57945d41afec1cbc,12,18),(0x283f8da4809010b26,12,57),(0x963feaa83c05c7e2,14,57),(0x110ce71a491c4b08,17,33),(0xbbaa72fa2b6a1798,17,48),(0x11eb23183e1f38866,17,51),(0x10d9c2e829ba29c88,17,58),(0x47840316ce3f0db4,18,48),(0x1dbf4c5f9980abfc,18,51),(0x6927821bd72e9086,18,53),(0x11e31f449f116cce2,19,57),(0x18f17da6049642cc,21,36),(0x2372cf37e765aea94,22,34),(0x56652b14f4f41752c,22,36),(0x16478afd051403c6,22,50),(0x41a3e3e0ed5a79a8,22,51),(0x1a666ac0fd43bfbac,22,58),(0x404f1ae3ac122e1c,23,36),(0xda450314e5bf3a8e,23,51),(0x4306f73c98451094,24,35),(0x17e51800dc8e205a,24,52),(0x3d8814711fcc4e2a,25,51),(0x37543b8b77c0bdc38,26,34),(0xf9e3b5dfe4b65852,26,48),(0xb07fbf435a4390da,26,58),(0x246f5d240f879d50,32,32),(0x2de6752acf557070,32,34),(0x47276d150c51264,32,52),(0x564130ea40cb7986,32,60),(0x1cacbafd6c14929a8,33,34),(0x1730cddcdb6b98a2e,33,48),(0x4dd222081bf9f924,33,51),(0x5e9ec28f500cd7450,34,54),(0xd338ffbf8e88683c,34,56),(0x4986f431fa505549c,34,60),(0xbfbc4401c615e874,35,50),(0x3b9899146bb588b88,35,54),(0x194c97f3ae3cf8de,36,38),(0x45d19e3d94f19dd4,36,39),(0x290e29dc82e43608,36,40),(0x374de1de1805fe17a,36,44),(0x5ee21f8abe87a448,36,54),(0x12a028a1d9f1f3db,39,50),(0x17d0134959105179,39,51),(0x22d31e05d46bb5e5,40,44),(0x331f5c0c167009c,40,50),(0xf2d282e53760919,41,44),(0xbb725d1c10c41a,42,54),(0x1d54e0eed03f120f1,43,46),(0x13aa6dd8f669d3883,43,54),(0x138828cb3b392eaf0,44,45),(0x1f5980aaac7a04ed2,44,46),(0x6ceba4af730df88e,44,50),(0x26d7fefb8a8be9bf6,44,51),(0x901e3c3838197214,44,53),(0xe5e5a4b84b85aff1,46,59),(0x268bf5c13500b2be4,47,59),(0xc88279df15d9832,48,48),(0xbf04e3e06095236d,48,50),(0x12960a981aa05d5b,48,53),(0x1e812640ce74999e6,49,49),(0x66e488998de3fc15,49,59),(0x1d6e5e1558c8d8584,50,50),(0xe3f31c4730efb4f9,50,52),(0x3102c5b8f360aaec8,50,56),(0x7c71d819745948c8,53,55),(0x44111acbcc2aa889f,53,60),(0x13f6f04354e2c29cd,54,54),(0x14923b2542a8ef70d,54,56),(0x13f6f04354e2c29cd,54,58),(0x2284ff8021a26ad11,54,60),(0x200d1e366a7bc77f1,56,56),(0x2cd2544447b1a89f4,56,60),(0x4bd78866bec6b64cb,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9333

namespace W113Vega13.C00.N9338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x269d5,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013a022204]⟩,⟨2,0x5497b,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x1fdad,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,70203,0x110010000211,[.raw 2 0x35f7ff5 12 0x13902013c01340133020308]⟩,⟨2,0x336dc,0x110010000112,[.raw 2 0x35f7fd7 10 0x13902013c0134012d06]⟩,⟨2,33870,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13a0222040134020104]⟩,⟨2,50142,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c0219394b380196331930032a02296424322378201e1d0a1902ac17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9338.length) := [(6327,0,0),(12575,0,1),(12872,0,2),(12071,0,3),(12470,0,4),(12698,0,5),(12591,0,6),(12484,0,7),(12649,0,8),(12391,0,9),(12447,0,10),(12614,0,11),(12495,0,12),(0x137a73,0,35),(5980,1,1),(12609,1,2),(12666,1,3),(12631,1,4),(12661,1,5),(12290,1,6),(12355,1,7),(12698,1,8),(12630,1,9),(12524,1,10),(12725,1,11),(12070,1,12),(0x96089,1,35),(0xda2c5,1,48),(5975,2,2),(12737,2,3),(12568,2,4),(12138,2,5),(12525,2,6),(12718,2,7),(12144,2,8),(12804,2,9),(12693,2,10),(12296,2,11),(12855,2,12),(6289,3,3),(12441,3,4),(12709,3,5),(12620,3,6),(12519,3,7),(12717,3,8),(12365,3,9),(12484,3,10),(12591,3,11),(12500,3,12),(0x8e94a,3,51),(5868,4,4),(12573,4,5),(12683,4,6),(12806,4,7),(12502,4,8),(12965,4,9),(12855,4,10),(12702,4,11),(12829,4,12),(6137,5,5),(12548,5,6),(12658,5,7),(12278,5,8),(12687,5,9),(12605,5,10),(12341,5,11),(12800,5,12),(6200,6,6),(12421,6,7),(12567,6,8),(12520,6,9),(12486,6,10),(12583,6,11),(12300,6,12),(6174,7,7),(12670,7,8),(12322,7,9),(12375,7,10),(12568,7,11),(12237,7,12),(6150,8,8),(12715,8,9),(12618,8,10),(12370,8,11),(12820,8,12),(6033,9,9),(12248,9,10),(12463,9,11),(12315,9,12),(6165,10,10),(12509,10,11),(12366,10,12),(6164,11,11),(12717,11,12),(0x222ec5,11,51),(5962,12,12),(1889,14,39),(0x107a96,16,35),(50731,17,57),(0xe897f,19,35),(0x7f0f0,19,48),(76605,19,57),(74276,20,48),(98040,20,57),(5190,21,39),(0x82785,22,48),(0xb6186,22,57),(20819,24,39),(0x107903,24,49),(0xb3c72,24,52),(0x1d6c90,25,35),(27919,25,48),(0x45eb8,25,52),(0x4f12f,25,54),(0x3fcfb,25,56),(0x53297,25,60),(1239,26,48),(1687,27,39),(0x4f178,28,35),(0x3a956,28,48),(0x66c73,29,36),(0x9bdac,29,43),(0xc7bed,29,49),(62301,29,51),(0x6dcd1,29,52),(67333,29,53),(0xe95e6,29,56),(0x77e47,29,60),(0x2dd22,30,43),(0x3e0c7,30,44),(84951,30,49),(0x64633,30,52),(36857,30,56),(0x2586a,31,35),(63381,32,53),(0x4d922,32,57),(0x9653e,33,48),(0x78a43,33,57),(49435,34,48),(0xf9c59,34,58),(0x192d99,35,44),(0x67c978,35,49),(0x25cc36,35,50),(88755,36,39),(0x12993e,36,44),(0x177c48,36,48),(0x229deb,36,58),(110,39,42),(1277,39,47),(29356,39,53),(11939,39,55),(0x1f621,39,56),(16417,39,58),(35107,39,60),(0x17145d,44,49),(0xd5530,44,53),(0x12478e,44,58),(38659,47,51),(0x138e36,48,49),(0x14dfbd,48,52),(0x21511,48,60),(0x603a4,49,50),(0x36cf3,50,52),(0x47a61,50,60),(0x60c8b,51,55),(0x64b9c,51,58),(0x75778,53,54),(0x5ba84,53,58),(21582,54,58),(0x2ca1e8,56,57),(0x146847,57,60),(0x80925,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(738,![2,14,24,17,8,-16,-13,-23,-16,22,-34,40,22]),(323,![13,-40,-8,14,-16,1,-15,-1,1,29,14,16,-20]),(1345,![19,18,-40,13,-13,-28,7,20,-28,26,15,-17,38])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9338

namespace W113Vega13.C00.N9341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ba95ca70d8aa80f1370a734,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013a022204]⟩,⟨2,0x7965dd4ae58f378173019b6,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x343caf1246dfcc19d8f9ef0e,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x3e69f1fc77ee1eb006d49c58,0x1020010001101,[.raw 2 0x1ff7f5d 31 0x13e021e3c1e331e30072701b4223a20741d0a1a3a190c180a10460101eb19]⟩,⟨2,0x403055bd2564039f921f934c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13a022204012f020304]⟩,⟨2,0x262093969791ce4f7ffc7146,0x111021000011,[.raw 2 0x357dff5 17 0x13d013c0131012b020901330224020306]⟩,⟨2,0xd0ba08461774c01f08daf32,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0xedf1702464fdc1ed5bdb74,0x1001010210011,[.raw 2 0x1f77df5 8 0x137022204013402]⟩,⟨2,0x624fa601be3d436d167f794,0x1001010110002,[.raw 2 0x1f775ff 10 0x13a0222040138020304]⟩,⟨2,0xbeb92ce3ec6bc2b62a333e,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x23353ae845f9e51e7f7ab168,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c060539053014240a230221061d0219140f]⟩,⟨2,0x17b8b7a196a42561b109235a,0x110120101100,[.raw 2 0x35df75f 25 0x1873c1e31012a6e240a1f0a1d0a1c20180a1001a013013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9341.length) := [(0x2f79179d946a1fcb9bcaa2dc,1,17),(0x48b6232f1cfb17a2e55911f0,13,35),(0x2d3f0f0ffbc1790d8a4d5360,14,57),(0x850b7c0f3f8b9dbddc5e280,14,59),(0x3c664e18fe48f09fa75aab30,16,35),(0x2fc526243264cad3d3f9d8e4,16,62),(0xbce0a2d053ff5d996cc96cc,17,17),(0x483c38179ed456bb01a9cfe,17,51),(0x3a941affe7665166ebf590d0,17,53),(0x7bf5da83abb3f4690ded598c,18,48),(0x524314fbe9ada327e670035c,18,51),(0x38f68b6972a7c90d1e445af6,19,55),(0x5cb42fba83f8237bc878c2ae,19,57),(0x14c055d91239eb80c00f5722,19,59),(0x1604f7bf10b53a6ccc561d18,19,61),(0x1f71c1722b6073943d4be76,22,39),(0x97388be4537033245339cf2,22,48),(0xb5e82681296157f695d2e9c,22,57),(0xe8613496f3c5b2db9941842,23,51),(0x445c6df354de33d6fd78c48,24,24),(0x2f4075e4662def323082aac,24,39),(0x4bf80ad6884696ed5b068e7e,24,51),(0x211ed20fb9c04bcfe62e0c50,24,52),(0x2fbf5095fdecf4823dc01b28,24,53),(0x16ba5b56b6637fb18313ffdc,24,54),(0x167ed2bf30839e0b3887771c,24,60),(0xb267a6770c80287433c2af8,25,29),(0xf79ae70bbb825442fb2924ac,25,35),(0x3a149226fb6ab444a460226,25,39),(0xbc9887bde541f2d5199fdf0,25,43),(0x19f6f0160568b9c5507b9fe,25,44),(0x6ca9327559b5f2b0bc0df70,25,48),(0x21e2ae7bbdb579697430c12e,25,51),(0x1a16327721715c27c6d714bc,25,58),(0x595c6e6582a9061f4babdd2,26,39),(0x5317051f5814376101919c7e,26,48),(0xffe550bea6de8d58e9afde4,26,51),(0x626230151ceb852d7b70bf8,26,57),(0x96fc973343d2f87e3932fa6c,29,36),(0xd5526c1a69fefb416cf78d78,29,52),(0x3ccfd4f554aa7ebfa71796e6,29,54),(0x576e95a09426fe1c42299cee,30,49),(0x29d8c224f61c516c6364c57c,30,60),(0x3fdd55cd22f254a3d37d492,31,39),(0x50988e9f9a42ce8cd582b840,31,48),(0xbc311a714f5fb4bf75681098,32,36),(0xa5f50ab51bd51bfd51f06e30,33,35),(0x1ddf6efabcc74573f9566d26,33,48),(0x310705b48432ea130b0b994,33,56),(0x7d9f286431425a48c3d2716a,33,57),(0x2d2ed6316f03358c64f72a50,34,61),(0xfaa0cd13209ff7615e35361e,35,61),(0xe3a07f14b945d9d0ba09e76,36,39),(0xe4ff28109ddb98a5f0a944a6,36,54),(0x2eab2c4ad28f0c2fc8099f,39,39),(0x8d83b61139061e220b80314,39,49),(0x19a335c8172e7e6703e49d71,39,52),(0x845e3b727c752b99bd4606e,39,53),(0xbf4b714be977b65600549f3,39,56),(0xc5be71e754ce4e244fae93,41,44),(0x3876842402a9fea7355888e,41,49),(0x3b7c83e32cd8a0a572d70eb,41,58),(0x8f0d7f5a36336b23c85730f,41,60),(0x3eedb9b0c85972fc0a87703,42,44),(0x5ceb04f594383fde562cad2,42,58),(0x68bc0dd990ad874a4e372e4e,43,58),(0x62c919fb98a54beb34554fcf,44,48),(0x10899e9c99cb489e8e4f4c41,44,53),(0x94980fbb857f464f9baa6a58,44,58),(0x7dc8c47161ae0c7acf2a5057,48,49),(0xb5830b1b23f61e13d06a1bc7,48,56),(0xaf868f89ef99de214ab03aa6,48,62),(0x188a2816727d1f297028fd0ff,49,61),(0x5b9c9df2f8fbd9552f0f3bde,53,60),(0x120376d6c1e95478dd81d7304,53,62),(0x57cf837d1ecbe50ea91210b,54,54),(0x8e2608fc90c9c8ccc7791ad7,55,62),(0xe7ce8f3721d10f0d0ad6a060,56,59),(0x28dbc04545e94b705b4c73d6,57,59),(0x4bde7bf8c6f0007c20c616d0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9341

namespace W113Vega13.C00.N9342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf6d37114df5aba6081c3718,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013a022204]⟩,⟨2,0x18685643f3ba87fe43beeafa,0x210010000111,[.raw 2 0x3df7fd5 32 0x13902323e0a3c0a3a05352d30142c01271e2302190a181a120e110a0301871b]⟩,⟨2,0xda92bb5ea2c349718fe6248,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x66227281ba861bcdcd1ff94,0x110020000111,[.raw 2 0x35fffd5 33 0x13902413e233c323a32366e300f2c04270a241e1e341946183817018c0302cf1b]⟩,⟨2,0x578f2bdfcbcc4c2984b17c2,0x1020010001111,[.raw 2 0x1ff7f55 41 0x13b0203db3e06a03c07b63603c23302c53006290528182702ac2302ac226e2001aa1d01be130bf51b]⟩,⟨2,0xe19ebfe7d45b61906636c12,0x120101010011,[.raw 2 0x37dddf5 23 0x539053014240a230221061d0219140f01340133012c06]⟩,⟨2,0x399ee0f5e0bf4f7bbfca038,0x111021000011,[.raw 2 0x357dff5 17 0x13d013c0131012b020901330224020306]⟩,⟨2,0x1be17cf921f2e6edcddb536,0x1010020001111,[.raw 2 0x1dfff55 30 0x13b026e3e193d553c3c3a323632350531192f01290a240c180a17018719]⟩,⟨2,0x100c56646a46e9a120ac3e64,0x1010010001121,[.raw 2 0x1df7f5d 6 0x13b02013e02]⟩,⟨2,0xc3084ba4591fb82337b867c,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0xc57db6d0c69b5c6af75acee,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13a022204012f020304]⟩,⟨2,0x1297185cabe0fdbe0046ade,0x1001010110002,[.raw 2 0x1f775ff 10 0x13a0222040138020304]⟩,⟨2,0x61c8ddb4af6d31ef1b324cc,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c060539053014240a230221061d0219140f]⟩,⟨2,0x5cc07e7c20be5e81e9ab70,0x1001021010011,[.raw 2 0x1f7ddf5 25 0x1370201873c1e31012a6e240a1f0a1d0a1c20180a1001a013]⟩,⟨2,0x4bdd9c83bb17180779600c2,0x110120101100,[.raw 2 0x35df75f 25 0x1873c1e31012a6e240a1f0a1d0a1c20180a1001a013013702]⟩,⟨2,0x11111e118e5fff83685c1a4,0x120101111000,[.raw 2 0x37dd57f 23 0x13e013c01360130022402230203020f013b0133013106]⟩,⟨2,0x19d8141a339407c24421c0,0x101021010011,[.raw 2 0x377ddf5 12 0x13d0201340133012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9342.length) := [(0x29148744df7128c03a3a584,2,39),(0x111ddbc5f55867d9f885ef78,13,35),(0x9ed1166cd61b2bf67433d44,13,56),(0x19e65e2eaaf6346662d5799e,13,57),(0x7d9900976bb3db032837fa8,14,62),(0x1fec92e13ac23db82b20b19e,16,52),(0x21098eef576ff3c6cf3a6d22,16,56),(0x431fd9eab66e6f89c83418,17,19),(0x1107d41ab5274392493aeb8,17,39),(0x1938107120987a7a5f84bf86,17,51),(0xa317ab03ec3b7c782752442,17,62),(0x51a344ccbdb3bb0c3f8b7bc,18,44),(0x457fb5f6fef53a110bd9c2d8,18,48),(0x7f8792cfc13f4b0875881a2,18,51),(0x278fb4f63a451f20d8dd3b24,19,35),(0xea5fde5cdf24aadbd95b362,19,62),(0x17f60b269f44e9e7f41c57ca,20,58),(0xa1be1cbf303da2bf159fba2,20,60),(0x10c3bdd6d108b895622856b6,21,62),(0x106c74d4c107211da75d8d14,22,53),(0x3738ef01f272b062ecd3ebc,23,58),(0x2c36eedf9e2d329927bcfa6,24,39),(0x3174044e9783f9e353a2708a,24,51),(0x5f73d3474a863c4f4d8ed86,24,53),(0x75d8b4189936b5f0bc4bbec,25,25),(0x164604f020de3d98e30b5bee,25,43),(0x30d8fcd48ceccd7671c501c,25,44),(0x1709caf91e0519bc61fc087a,25,59),(0x58ce80bce65caa1877f130c4,26,35),(0x183f124f4e5a536150680c4,26,39),(0x3d4699b03152d135cfffff0a,26,48),(0x35908ad7a4222f5944e3174e,26,57),(0x11ce284d68daa1939bf8ce7e,27,48),(0xc7d245bba4cad1def0bc744,29,29),(0xa5b3f7fd5be5973f7ee8b8,29,62),(0x44149e8741b42ec34ac721a2,30,54),(0x8b2371391afd94459d31216,30,57),(0x124f01f14a67b58fafe03b02,30,60),(0x1384fb0ece68e587714aea04,31,36),(0xf7fa91a4ea8391da4d2cfa,31,43),(0x241a501c182a94a56783ea3a,31,51),(0x1213847745b36628d27e86ac,31,57),(0x28a50900867d21b511d855be,31,59),(0x189b948d3ff706662e334c88,31,60),(0x8a29dca075338e639d634c,32,39),(0x1ecb9316932d93b388fa7b60,32,62),(0xd2e8c5aaa7c0b1de21f1c70,33,35),(0x14333064e715cd34b2b7e4,33,39),(0x1facf83feb040f3258341e8e,33,48),(0xac97e213f299b4e6a93378c,33,57),(0x741e76023e76b2009767c00,35,41),(0x3fe76546c562b6a73e790616,35,61),(0x7d9db9787cfaaaf9fe8fe72,36,38),(0x45d1a7e74dabcf09804355,38,57),(0x33dfbc28d21fad48f98715,39,39),(0x36652597223bf1ca0ca5cac,39,50),(0x4a058246034c2a4a0b2684f,39,52),(0x78b91ef29d5c3a8d063911f,39,56),(0x8b31ba1d4cbf14cedbd2843,39,59),(0x402741c202d18214fe77c20,40,44),(0x286ffe0d56ebd3f84f0858c,40,54),(0x20b32e1797c53d53ad32e56,40,60),(0xd248cbda2fb3e4338012ab,41,56),(0x21fce551ea7d52d392b9507,41,57),(0xcc71fa857389abd623be8f,41,58),(0x5bbc0528e08591aadb24dc4,42,44),(0x8bca3bc5ecf862da7ea9e9,42,57),(0x5a7ea0494ef54dc228cc69d,42,58),(0x364f826ed9dad48aab4f9d5,42,60),(0x31bf295a9244902a2ddf92,42,61),(0xb1bd8abd23ce15f552afcab,42,62),(0x1994e5933d836a2bd4a0c38,47,54),(0x5c9e847d186f98075cd308df,48,56),(0x213ed9df1795377c40d1c9ff,54,54),(0x890bc6dc2b1a10dc461ab84,56,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9342

namespace W113Vega13.C00.N9343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b7df6389e9ad383bd23abc,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x1f6f20ac9cf8cd1fea2ad3c,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x3ccfce65157962178533af4,0x120010000111,[.raw 2 0x37f7fd5 39 0x1390203db3d01c83602ac3004bf2c0b270426028e2001961d501c02de196e183214781108b31b]⟩,⟨2,0x157433b90d84646bf6f2584,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013a022204]⟩,⟨2,0x174a48b3e57c2db9c4d4038,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x1e67f43ed3f518da6691308,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13a022204012f020304]⟩,⟨2,0x1294d8bf00221c732b2bb8,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x13dac1f4eec426d1036eb24,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13a0222040134020104]⟩,⟨2,0x63bfaa6b37dd91d3ab82f0,0x1001010120100,[.raw 2 0x1f777df 21 0x133020532053014240a230221061d02191e031411]⟩,⟨2,0x8353734c6da624b4e75e18,0x1000120111110,[.raw 2 0x1fdf557 16 0x13302240203020108013c013a013106]⟩,⟨2,0x7f559af76e7c3e6f2406e4,0x1021010001011,[.raw 2 0x1f77f75 35 0x12c024b3d323a6439019638029333322f032a07293224029820281d14191e13058a1b]⟩,⟨2,0x4ce3ae28e1406c3c179428,0x1020010000101,[.raw 2 0x1ff7fdd 33 0x13d013a013906053c05301e2d02270a23142212201a1d06190418320350013c19]⟩,⟨2,0x130eb5612ee9d91f238e1b8,0x111021000001,[.raw 2 0x357dffd 16 0x13c013a013106013302240203020108]⟩,⟨2,0x4e18c269ce5b7273a85334,0x121101010001,[.raw 2 0x375ddfd 31 0x53d0a3c0a3a37393c36053502261e1d161202117d15013d013c0137020108]⟩,⟨2,0x5a396f9a4934d03ae55724,0x1021010100100,[.raw 2 0x1f777df 30 0x13d013c02330131012b020b0532053014240a230221061d02191e031411]⟩,⟨2,0x65b817d490b350c9809734,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13a0205320a22041e021d021802100f0d]⟩,⟨2,0x2cad0379f0eeedf0691800,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x13702193d01913c19350a31012a012846243222141f0a1e1e1d221801c319]⟩,⟨2,0xbf10d6118a106880ab93d0,0x110102101100,[.raw 2 0x35df75f 6 0x13402013702]⟩,⟨2,0x1fa01e97d1e502e06a22cc,0x2110100101100,[.raw 2 0x35df75f 23 0x143d0a3c0a3905350530052c021d041304111913013702]⟩,⟨2,0x2f1a3b92c38053945fc02f4,0x1020010101100,[.raw 2 0x1ff775f 26 0x13d013c013706012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9343.length) := [(0x17ee7a77511858991f6654,1,42),(0x10bd98dfec0811547cdb124,3,40),(0xafa98933cc2faa6bd8c9bc,3,41),(0x661121e030e1b012aaea94,3,42),(0x17bacc4f8ca09b699c5cc8,13,25),(0x12bdb3154267e2fed3f2114,13,61),(0x3b1c14250c18d4a0ba61c8,14,19),(0x29cb322f30a787a18bda7e0,14,44),(0x10da0032ff919a653ea1530,14,48),(0xa9963b3e23fe508a725734,14,53),(0x5fb67eb23651d261bf4b808,15,61),(0x91a2caf5a4662e76dee230,16,17),(0x7e02455eb4eab8a171f5980,16,35),(0x2a5fdb6758c11979b8a26e8,16,59),(0x176dfc944148fd6f8704508,17,17),(0x108c6f55728153d35d8ac8,17,19),(0x4360ab0ab9bc30201fba4d4,17,57),(0x584357773256ffb4a921c90,18,48),(0x19350f1f93b4ae82c57da80,18,60),(0x3e88cf17faf4072347d8720,19,35),(0x13467ff3ed3c40e28bca29c,19,51),(0x16886133a2630cccc3e328,20,25),(0xa3959820fdd44c859a149c,21,55),(0xbec1fa8597856d20b05b48,22,48),(0xeea029d8083658088d7d10,22,50),(0x384bd851960cf1e56ac8068,22,53),(0x496dfad685e9721e4e78c2c,22,55),(0xba57825b669f93fba2d610,23,54),(0x3fa7a79a1736135472c1f84,23,58),(0x1de4d729e3630cdc4c5f030,23,60),(0x3d3838f90e9862bf73343a8,24,24),(0x5b9d3f8b449d39e0792046,24,39),(0x1444229897b928d10035120,24,61),(0x456655d89358e081ff7d00,25,29),(0xe277b01c0e1f1c6814f22,25,39),(0xaee851470d032c22f2076f8,26,35),(0xab24a03c78b1528357d16,26,39),(0x4554a8800761e2c73b799e4,26,48),(0x1308a893579da2fcb9ec964,26,57),(0x107fcca2bd585eb462a7028,26,60),(0x1a5aac2c0365cdaad2134,27,39),(0x340890dceae58b63705c858,29,29),(0xe0021c7acca9f95ffdb1e8,29,31),(0xae938436703d25e4c838a4,29,49),(0x3448e611b69b2d5731d6e8,30,39),(0xb88b3dfdd0a05d831007bc,30,49),(0x40e1f75d63d6f3f6edc2d3c,30,52),(0x39b93d72d11dc15759a5a88,30,54),(0x2ec3742d43e4a31fb54a054,30,61),(0x7c6512faa96943b837e86,31,39),(0x2994b0f85f7d850e7546198,31,44),(0x35bbdc2a4fd894e04a32c,31,48),(0xb661388401e0d147f93df8,31,54),(0xadfd944d5c055e4304d5e0,31,60),(0x14bd2f60498ca9f136cb724,31,61),(0x2d0d20b90ef69b92e902d60,33,48),(0x2d88c16fc6d71ea55141114,33,50),(0x7f0d8f4a83b576c6555f14,35,41),(0x31eb662e279dfeec52162,39,42),(0x30fcc0447fe18999963f46,39,46),(0x28d3b1d4ff85b329ab3acb,39,52),(0x1b79c3a244f3b2eadade2a,39,53),(0xdf88f0ab9eb92ebb72ad5c,39,56),(0x3f54e13fc890133dc4b77,39,60),(0x4406264ac139d3987dd152,40,49),(0xc2b0b66c2e087ae3d5dd8a,41,58),(0x630a0d6e067326cbb0292c,41,61),(0x96a6e7c316aff3244198,42,48),(0xc447d37cf61c88f8de031e,42,55),(0xa35c340981716d09d044f8,42,60),(0x7cb6cf3e8106a46ae925438,48,56),(0xc28a95001a257fa11711d0,53,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9343

namespace W113Vega13.C00.N9344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x68765de12da8357fce1b388,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013b020c04]⟩,⟨2,0x4550bc9c12f1785f92cebc8,0x210010000111,[.raw 2 0x3df7fd5 29 0x13902283b053523300a2c01270a22081a041902130a1208111e035519]⟩,⟨2,0x7bc2d7efecc5991186651a0,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013a022204]⟩,⟨2,0x84e0acfd6f31619b4762c60,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x69abeb0954917e97489ab34,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x4a811c22ed7dbdc76570fd4,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1380133012c06013b020304]⟩,⟨2,0x1181f0b194d529873a5df04,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013b02]⟩,⟨2,0x7a9291b83122689ab9baccc,0x120101010011,[.raw 2 0x37dddf5 23 0x539053014240a230221061d0219140f01340133012c06]⟩,⟨2,0x2c174e15ed213d6058c80b8,0x110020000111,[.raw 2 0x35fffd5 31 0x13902193b053a0f3705361e30142c012706200c1e0e19161812171403691b]⟩,⟨2,0x4f076941bfb10b68d86921c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13a022204012f020304]⟩,⟨2,0x4376dfc526411cbfd76f110,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x48064db6797557f7f19edb8,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020c04013b020304]⟩,⟨2,0x65b62017a28f2dfd235950,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13a0222040134020104]⟩,⟨2,0x381b3fb63d493793e467b40,0x1001010110002,[.raw 2 0x1f775ff 10 0x13a0222040138020304]⟩,⟨2,0x1879f5277e0b0fd6c45f18,0x111021000011,[.raw 2 0x357dff5 14 0x13b012e012c0601330224020306]⟩,⟨2,0x3fba1687c52b59413f7f4c4,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02193b1939029338193602ac331930092901276424642301d2200a1d04bf19]⟩,⟨2,0x1cefba840afd3697e046e40,0x120101111000,[.raw 2 0x37dd57f 25 0xf3b053205300f2c14240a2308200219141101380133012c06]⟩,⟨2,0x913cf8726a5e833ca3d650,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013b02]⟩,⟨2,0x4651b1d3a9b48ed4812749c,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c060539053014240a230221061d0219140f]⟩,⟨2,0x38bd20cda0ebfb1179fd308,0x1001021010011,[.raw 2 0x1f7ddf5 33 0x13702693b053a01a53923356434018c2c0128018c2446231c200c1e341801c319]⟩,⟨2,0x23efd2d5dafa4f53000acec,0x100120111100,[.raw 2 0x37df55f 14 0x13b01330132022402030a012b02]⟩,⟨2,0x11cb09a239896a1c7d59930,0x102101111000,[.raw 2 0x37dd57f 12 0x13b02030401380133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9344.length) := [(0x2488e36f5c9fad4ff0044680,1,14),(0x3224169b738de47e264ab18,1,19),(0x219f7d96fbd6488513c08b8,1,42),(0x57ae52c8660d33dcb35b7ea,2,39),(0x5ae4e292fc4c34a978606b8,16,52),(0x3735489dda7343f5f3a8700,17,17),(0x155de69531c70486b16c4c0,17,19),(0x4046f72630265592d44946,17,39),(0x133df836918f7e353f788d0c,17,51),(0x5daf469680a8b4f2d677448,17,59),(0x20ef6b5b92150c71a80a4890,18,48),(0xc4898144c25bb6169ec38,18,51),(0xc09f9fd7802cbe405d1c6fc,18,59),(0x1e7186b724538d3f61d7230,19,29),(0x3fe726f05469a2efe7db300,19,35),(0x6f5074fbc2e1e8cfcb3d0dc,20,58),(0x7b339e7c4259d844420f720,21,44),(0xc1af428b2a22881196be5c,22,39),(0xa8392a706db22001243868,23,44),(0x8ff51af4b870c896d97e92c,23,58),(0x15e4c941db780f6289916ca,24,39),(0xe714820938700e7967589c0,24,51),(0x312185a389aaa60ba8a251c,24,52),(0xd79d475802bd9f82790da78,24,53),(0x73b4cd9f8e253913dcc4028,25,25),(0x4d760a629faa238529cb13c,25,43),(0x3278f93d0aca1764bb439908,25,56),(0x41d9ffc1216d57f31fa54be8,26,35),(0x2538d0ed8c712c17933e5788,26,48),(0x21180f52a255c82382ce7038,26,57),(0xdd9bf69564143c6ec97d364,27,48),(0xc08522779ef667751fb61f4,27,51),(0x14b40313d6ef7c9d6a913e88,28,59),(0x1055df633413b7124d956d50,29,35),(0x135e0ff5f63062dd758752c8,29,56),(0x8449aa80aa157a2fcc10764,29,59),(0x1ec30688e011dbd3eade5524,30,52),(0xf8ff289f25abf3fd57439b0,30,54),(0x5b0150579e361aaa1cc63e0,31,35),(0x6af9f559099a5b41f0a8b80,31,36),(0x27efe5f8dfe6f1c3ddded50,31,43),(0xa636ff57a8ab608a3093258,31,44),(0x17418cf4ee732257990b6a04,31,57),(0x221d90dfc3035aa090af00d0,32,36),(0x1723584f9080e6e14f695e0,32,49),(0x6c10e0435841147e05f9908,32,54),(0x1905c2dea7da3b171774b0e8,33,48),(0x29856bb49f794b7c6f1c6e60,33,57),(0x8965a0ccc51ac47e74872c8,35,41),(0x92a24cc8dae714f0e55b124,36,38),(0x112c68915c4cbeaf4000f080,36,54),(0x2122cf319cbcd9494f028c2,38,44),(0x237fcb3f3268bf2eef10e20,38,57),(0x14b42e6092c6b10610cbad,39,39),(0x10a16291b5dbeafefc104f,39,44),(0x9a365f16bc76aede37e3b5,39,50),(0x91d9186e1ccb33b10a3192,39,52),(0x4640155c6259bd7de32d50,39,53),(0x48326f88129c3230f5d4142,39,56),(0x1088d40c21da1d92bf5dadb,39,58),(0x3527044f31092e99903498a,40,44),(0x10917c3bfde14a791e96b8e,40,57),(0x4919063df5cb3e363393bc,41,57),(0x178ff814d95e3c4b1b8dae8,41,58),(0x29eb723dd359666a199b574,42,44),(0x154447532e424b61bc186a,42,55),(0x44fc9b49765d872e430bac0,42,57),(0xcfe861c9340e1f4ce4f278a,47,54),(0x5769bb28ea84fb812fa9dfce,48,56),(0x1b0df530e0c322e1a1f27568,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9344

namespace W113Vega13.C00.N9347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x435f3840a2823e78c702,0x110020000111,[.raw 2 0x35fffd5 29 0x13902143c0f3b0a36143001270a240e190a180217041202111e033219]⟩,⟨2,0x2c4dba6cfc61b585fd94,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x1dfab101dcd00cfd0de2,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x74730180aa20df108d6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x1e88dc50dd44787c84f0,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c0219394b380196331930032a02296424322378201e1d0a1902ac17]⟩,⟨2,0x118fe55357fb6d177ef0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x10470d413054bb37d88e,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x1eb54b8db640677216c6,0x10120101100,[.raw 2 0x3ddf75f 25 0x13c020a3b0a390a3705350530052c021902130411020d1915]⟩,⟨2,0x76bf671cafb4966a6ec,0x1101021010011,[.raw 2 0x177ddf5 25 0xa3b0a390a3705350530052c021902130411020d1915013c02]⟩,⟨2,0x54b95058df81a3e1c3e,0x110101201100,[.raw 2 0x35ddf5f 8 0x134020137022204]⟩,⟨2,0x2bb4277d3fac09d559c,0x110102101100,[.raw 2 0x35df75f 6 0x13402013702]⟩,⟨2,0x2631a6b23baf941bab0,0x120010000111,[.raw 2 0x37f7fd5 23 0x13902053c053a0a360a30052c0a230419021404110f13]⟩,⟨2,0x2b7b4a881f4cffe3c8e,0x1021010101100,[.raw 2 0x1f7775f 23 0x1340133012c060539053014240a230221061d0219140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9347.length) := [(0x156cfec560b37bb404da,2,39),(0x9c453bcc9341892bea38,3,25),(0x18eb5d2a60060210c86,3,39),(0x6dda37a9f9b7c845083c,6,25),(0x56f7a3dfbe75289176ba,13,44),(0xbe07032645374716cb2,14,48),(0x1757b90e250759580c94,14,49),(0x63c589c380a897f8f0de,14,57),(0x3570d9a5589a3bcbabbc,14,58),(0x4aca74257318583354f4,17,36),(0xbe73f823e065fea1d54,17,47),(0xbb44a39e990229685e,17,48),(0x6ce5a50e1341a58f408a,17,51),(0x88f5247863c9ae7f5fc,17,53),(0x3cd17f9ae5e7b89f157e,17,57),(0x12f2140871902f96d046,18,43),(0x1c23be593a315b5a050a,18,44),(0x3f6e2026bd2526b4175a,18,48),(0x1c4f0c01e8cce2553348,18,49),(0xef76cf51faf322ee8e8,18,57),(0x1ba0c729c0c3ff8601fec,19,35),(0x3811f0c85dd59d1f5260,19,57),(0x529741ee96454492c270,21,36),(0x86211d2a7cac382a7c,21,39),(0xf8ef7ee0c13e987b760,21,48),(0x3a831b186f2261c6c10,22,25),(0x3c8d6eb0d7dbd10b20fc,22,48),(0x8c718b069d1713405ae,22,59),(0x1beb84c781496f80f28,23,25),(0x1df4308be87fbcc840b8,23,54),(0x3980a1e8af12f2f811c,24,39),(0xfb9d4309b8638302e10,24,51),(0x1cb3ede4caf94a0b4f8a,24,55),(0x19605c0a9b5960c81fdc,25,33),(0x7cc0448bf053751d9202,25,43),(0x1a6a5141c092fe505f8c,25,52),(0x2fdb8a804ac64aba1078,25,54),(0x8d5acfb85c7e05abfb8,25,60),(0x18486bf03b2526d39c4,26,39),(0xfa6be88913a95044968,27,48),(0x141ba51eba3fb70221e0,29,29),(0x12ef3f3a5866d3ace334,29,51),(0xa5e4aeb385bb8f04e6c,29,54),(0xbca97dc61e1ea3999618,29,56),(0x33fdacd0f3d4bce330c6,30,52),(0x18d9c009d9a5d7812b22,30,56),(0x4214a32bb8dada5949d8,31,35),(0x2a2316b6df4e063908b6,31,48),(0x5d6eb3d1556a6a6f0e34,32,36),(0x768ba277c506c6f9b934,33,35),(0x10cb298be4cfa18abf8,33,39),(0xc172b8e4fd8b9ecd20a4,33,48),(0x6b30700cb4a41e5e6354,33,57),(0x2b285df643651e0013a38,35,50),(0x17c51692b63df46f2c7b2,35,59),(0x67f003224d1f695459c2,36,52),(0x13259aadf2fcd87be5a0,36,54),(0x6e22fee1d6fee914a92,39,43),(0x260acdf27fbebe8ca71,39,48),(0x379dab8131590482182,39,54),(0xe70b0952b706856fb3,39,55),(0xa6475614b2b8afc5efa,39,56),(0x27b2aefe6d573e60e16,39,60),(0x89192a2c7b9879ca36,40,44),(0x11542000e93aa2a5bc6,41,44),(0x195b5801314400d5bc6,41,56),(0x5ff812b5a2a2d9d7aa2,42,44),(0x46275881ccf4951b820,44,44),(0x43508b9ea6a2703bad72,44,53),(0x3f93964c0aa9730b8b8c,44,57),(0x5fc1dd40ffdc5cbc7f0,47,56),(0x72e8bc3bcc3e64741158,48,49),(0x87474eecbf39a2894ae,48,56),(0x796743afc6ec3c21e4cc,51,59),(0xc03e29c17dbbf16a3e6,54,54),(0x5dfcf0d911d53b3f45e8,54,60),(0xc3abc5a41cc295301968,56,59),(0xaf81981d17da2c5ab2b1,57,57),(0xa7f4c92a2fbf352f6e8f,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9347

namespace W113Vega13.C00.N9348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x98476c961fba1c4acfac402,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0xc317fc42d995df3bf40a2be,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0xe1eb59900cf42dafd203210,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x5b36a425bf2f764ea881d28,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5bfb906118ec8b58b1ff44,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0xe7c30519efc8c3aa09268e6,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0xe5d40720f8662a4d45746a,0x1021010001011,[.raw 2 0x1f77f75 29 0x12c0219394b380196331930032a02296424322378201e1d0a1902ac17]⟩,⟨2,0x89aa2c9f57e57e3f32a3db8,0x2101001010011,[.raw 2 0x377ddf5 12 0x13c0201340133012c022408]⟩,⟨2,0x3e86d5e129ee2ef513ace60,0x110100121100,[.raw 2 0x35df75f 23 0x53c053a05390536053205301422062004181413013702]⟩,⟨2,0x1626c9c3b68835d64062afc,0x110102101100,[.raw 2 0x35df75f 6 0x13402013702]⟩,⟨2,0xd42f9aadf5b3b4948ac6bfa,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053c053a05390536053205301422062004181413]⟩,⟨2,0x591c30cdbe7625375acbe80,0x2010110101100,[.raw 2 0x3dd775f 12 0x1340133012c022408013c02]⟩,⟨2,0x1f2dc3c8c7cf52f638abbf2,0x1001010210011,[.raw 2 0x1f77df5 25 0xa3c0f3905300a2c0a243222041d021a101908183215013402]⟩,⟨2,0x143f49f2bab011aa984d8ad8,0x120010000111,[.raw 2 0x37f7fd5 25 0x13902053a0a3605340a30052c0a2304190218021402110f15]⟩,⟨2,0x44feb20505ffc0227c1cb4c,0x1011020001011,[.raw 2 0x1d7ff75 12 0x12c02013b01340133022408]⟩,⟨2,0x141cad0d92d361ea3f942a0,0x110100201110,[.raw 2 0x35dff57 12 0x13a02013701360135022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9348.length) := [(0x2080f815279fdd43379fe2be,13,44),(0x1123b578c3cba40fe59a30fe,14,58),(0x158615b091b32b35d5cdeba,17,39),(0x14642bd766251ec1b8c0cd7c,17,57),(0x318667a2a925572bb321d38,17,59),(0xb3756a665052179937bcc08,18,25),(0x94b97df0a3e2a9dbcb1ca2c,18,35),(0x27744bb86fd8756c4167f970,18,48),(0x3349a4fccf04b6decf2670f8,19,35),(0x870e4e473b3295f7bc01ada,19,57),(0xd9d97a4c584e8a2d80ef5ac,19,60),(0x6fc0d2691b5922a78fa2906,20,44),(0xa883c26be7354338271aeea,20,57),(0xe0b4e601780c7318723eb2,21,39),(0x2fde3865fd9701c74dcb172,21,44),(0xa25953470d0cb5096fa1c56,21,49),(0x3b62251e2a2913046d865ca,21,57),(0x2e1e0803278de5448c52aea,21,59),(0x5626312054dae25132d18db0,22,36),(0x8b2a1c49ffa440aac89e48,22,44),(0x47a07ed4d302314b64d336e,22,47),(0x2b204ce4f955d45cb7d56aa6,22,57),(0x2b85a234729fa5c25097084,22,59),(0x35f1fef99212ec196cf27c4,23,54),(0x1f911d6e1cbfba82e913d8c,24,24),(0x3c4e32489a8997726da5ec6,24,39),(0x5030576c76a41c9a2df114,24,40),(0x36767eb6901b93f33989fd5c,24,51),(0xdb65e1593976ed34c0b96fe,24,53),(0xeaccec259d9f195085e0b3c,24,54),(0x55212547d9cd30b1528df68,25,28),(0x1476f5c668e757f06d2ae66,25,39),(0x22fdde6d4463c81c6de4c6f2,25,44),(0x196fd34af5b55fd0ed97a4da,25,49),(0x3abecc418898505b9f308a4,25,52),(0x399cfcd8107e6315aa7bdf6,25,59),(0xb155217389eade1f6c4c05c,25,60),(0x6c8ea90eafb942676a512798,26,35),(0x16003d927b1ff007222c666e,26,48),(0x69ff87687637107e3e78b26,28,48),(0x32cfaaad8b897569eb3f7bd8,29,52),(0x21753ce3426c51b0a43e71d0,29,56),(0x4a38cc32bd8c5935f1cf5340,30,35),(0x1988aefe27fd611ab51098de,30,52),(0x87437c5e5bdc08d62fbeb86,30,54),(0x1262d848b70e395c46c46f8,31,35),(0x3f45c7500bbb31e5afbdf0e,31,48),(0x181fabacff44fedc40b456,31,54),(0xadcb579b12dc1b8d81137ec,31,58),(0xb90ac01e7ba8dc9b272bf14,32,36),(0xb4c87bfee6d744537714ce2,32,58),(0x26ca2cc1d686ea8c7fe850d4,33,35),(0x15d4e8f34fda6372d8e32bc4,33,36),(0x114076b42b92c59132dca4ce,33,48),(0x62928e750df83f6cec26cf4,33,57),(0x24b98805ed88d7ebe98df286,35,59),(0x5a7a3e2537734ff42867562,36,38),(0x1dba0f225ad76dccfde1,39,39),(0x27bb794a59235db7191139,39,43),(0x37f2fe2bdb81dd269536a51,39,44),(0x776ef5834cf4f825b876d91,39,56),(0x18d0d8dbdc9902bc5618230,40,44),(0x14301763a0f5b7ccd841d77,40,54),(0xcc80161a811c306a1ef4aa,40,58),(0x296f4ca560e4d22c4f0659,41,44),(0x123be470c3ac9fe833dc5f4,41,52),(0x2dc8df6862051a37752cc42,41,54),(0x2ab4f2319dc83caa7c1148c,42,60),(0x1b1344734711537798e3e76,44,44),(0x648ae14f425e3de751392d8,46,60),(0x1e1c61cb1589ff3a80e97418,48,50),(0x2201392ee7abc96963607a8e,48,56),(0x3f3c6730d92c0848564a1c7f,48,58),(0x108fed2852789a93b9c2dbdf,54,54),(0x37b5619fb23004344f7c3898,59,60),(0x31224a42435645e540852548,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9348

namespace W113Vega13.C00.N9349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c2705b07efe004d63d6c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x61267c12dad73de8396a4,0x1001010121100,[.raw 2 0x1f7775f 21 0x1330203040539053014240a230221061d0219140f]⟩,⟨2,0x3d32ff1d2c8cdd076c424,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xafbebfd08f42e6917a730,0x120010000111,[.raw 2 0x37f7fd5 39 0x1390203db3b01c83602ac3004bf2c0b270426028e2001961d501c02de196e183214781108b31b]⟩,⟨2,0x2fa70087ec8536ec3df74,0x110010000112,[.raw 2 0x35f7fd7 19 0x13902053b0538053604190218041214030f0f]⟩,⟨2,0x31b1a1be0c7b2f98ba080,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x676077f48ee7691df8cec,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0133020304]⟩,⟨2,0x17bfdef8ff0d7b0eb8bec,0x110101201100,[.raw 2 0x35ddf5f 8 0x134020137022204]⟩,⟨2,0x24ece7c60cbb6b0bf76cc,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13701360135022308013a02]⟩,⟨2,0x20f223a56566d6aa195a4,0x2110100101100,[.raw 2 0x35df75f 8 0x13b020b04013702]⟩,⟨2,0x20a0ce533e0b321ad0854,0x110102101100,[.raw 2 0x35df75f 6 0x13402013702]⟩,⟨2,0x3556845ba558f23725484,0x1001012010011,[.raw 2 0x1f77df5 6 0x13702013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9349.length) := [(0x63a3b621b41df8fda1ac,3,40),(0x9929400148236ec3a6774,13,44),(0x2d40f0d9761389f91071c,13,59),(0x47a7b7bcf051fb036819c,14,44),(0x8d8d64a68acef84f5e228,14,57),(0x3763f23eec9767fcd40f8,15,44),(0x317f662b4c2bc2ab53098,16,35),(0x7db1f65e501e0e1cc9258,16,44),(0x1143bec969fc3f6373010,17,25),(0xded1620f2d8e7b835dca0,17,29),(0xa65f69b4889e9c3a50d80,17,34),(0x175dcfcb8f048f4ac01e58,17,48),(0x181305886846c9c804163c,17,51),(0x16e30364a468bd256a5814,17,53),(0x10fcdcb74c79519279bc88,17,57),(0xf4c06031216e19b890fe4,17,58),(0x6d47de77afd6462afee00,18,25),(0xd96be845397814870198,18,35),(0xb3ae286598d6a91973218,18,48),(0x3dcd755bd10fabfaa73ec,18,58),(0x36190904045b8a3c38608,19,29),(0x28f7fabed34b6a74b039e8,19,35),(0x4f2015bb439a5bb8b4924,19,44),(0x680f777c9e88686193bdc,19,55),(0x48a27434f7307f3411d18,20,35),(0xfc0377261c153b6a0c8e,24,39),(0x7134e2128b70a376be1a8,24,51),(0x394804bb979312cb9c604,24,53),(0x81538c93258d99bce8104,24,54),(0xa2555909ee8eabda85fd0,24,59),(0x116d31257ffa8b400ee92,25,39),(0x1d3742d7a298ae36b93b4,25,43),(0x3371b0dabf6b4655f2cf0,25,44),(0x4dfaa72bb953ff738f32c,25,48),(0x2466bb5250e041963e55c,25,49),(0x304dd497ad510fe0eab7c,25,52),(0xb7f6efe264ba4fac855ec,25,54),(0x525e03df227b8605b5aa,26,39),(0xa8781e0b9c3765b38b9d4,26,48),(0x1463caf95e95ba8e9c40,27,39),(0x1a192fc2aa05ceb9c3c50,29,29),(0x1a8e3c93a2bd66809e8e7c,29,49),(0x7ade294b692cce4737824,29,56),(0x1476dedfc8e32263768b8c,29,57),(0x1f9e609b0975519b2c63b4,29,59),(0x1cf8010b01ff360a31c10,30,49),(0x87e414ea73ac87428c08c,30,54),(0x10976a2b922e00289ba124,30,59),(0x75f3c72b51bc22797592,31,39),(0x2ab6f1549b1c282acc3f4,32,44),(0x6b8250115d435d998285c,32,49),(0x3100b35df420e15270bc60,33,35),(0x184a203ffbba4927074084,33,48),(0x197ff7e18020738d388d30,35,58),(0x69b812a39b019f79a4a,39,39),(0x7dfba559bc75b911c48e,39,51),(0x259a1c92ecdda5d45f196,39,52),(0x2ba963647c454caf73433,39,56),(0x3f34e01b4fedd7cb0005,39,57),(0x15c932530025f9b325184,40,54),(0x140fa5a1cb3449fbe4854,41,44),(0x40cf7d0d3778686ec212,41,59),(0x1498716d81c4f781c88d4,44,46),(0x1198233f20ee4d2a66378e,44,53),(0x88f32398bdf099912f082,45,59),(0x3ce6f8a9af866e653dc866,48,49),(0x3466984eda4745d9ef1268,48,59),(0xd379982eded2b027ef0ea,49,51),(0xead2ef1c2e4d870d3300c,50,58),(0xd3ffa1a06a8d2898c1920,51,51),(0x382d0381364a12928b65a,51,53),(0x114a69df7400262279c866,51,59),(0x825bf08f5f35ee8934dda,53,54),(0x131ca2ce41940e75b41ff0,53,59),(0x10645df37362824381b99a,55,55),(0x1e8fc61514d5b7a34639ac,55,57),(0x365ea1fe021776b5c0524,56,57),(0x135a3383c6e9f96cc045b4,57,58),(0x36f1a4e47311ea2d13f152,57,59),(0x990cdb3ed9d8e157fab94,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9349

namespace W113Vega13.C00.N9354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f2768032f9f1c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x243570ef8da05c,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x2b673ec88ffdc0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x2dae0453d4a5bc,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201390138013306]⟩,⟨2,0x49ca4bbd1898a0,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x1f1f7794fb0b48,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x1acf879f4d016c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2cd9faa24addf8,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x5d2341c1e75f8,0x1001010210011,[.raw 2 0x1f77df5 8 0x137022204013402]⟩,⟨2,0x14652de7019758,0x1001012010011,[.raw 2 0x1f77df5 6 0x13702013402]⟩,⟨2,0x318b834d32b58c,0x110120001110,[.raw 2 0x35dff57 12 0x13c02013701360135022308]⟩,⟨2,0x213da7ba6a2aa0,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9354.length) := [(0xa0a98db8601748,1,11),(0x1132aec4c685afc,1,48),(0x80f19b73d8809e4,1,51),(0x10d5f20171c7c18,1,55),(0x26db97bda26c92c,1,56),(0x684d5d39e38ab8,2,53),(0xee528b820eb86c,9,60),(0x38a7af5adc368,11,26),(0x25c041b3df46734,11,56),(0x3274c4011d17b04,11,59),(0x15fed8ccfbaa40,13,61),(0x8e00a811cc7dd6,14,61),(0x65d036dac3b50,17,19),(0x9dcd0566c9ebf0,17,29),(0x330e2c29daf980,17,34),(0x709786f52e7e10,17,51),(0x64d71b5284b878,17,53),(0x175e482ad4e6d8,18,29),(0x2faf64df14b78e,18,61),(0x80cbc802f793ee,19,61),(0x12c7f80f9b99e30,20,35),(0x23e8d40b2811f8,22,53),(0x9663f127d6672c,22,60),(0x211c10a1d0fd4c,24,53),(0x84266cc19606a8,24,60),(0x877c861414c546,24,61),(0x5d15ee3e2e22c0,25,25),(0x107a98cc4cb2fd4,25,44),(0x9d73794fc57de,25,49),(0x16a78fea6d55412,25,52),(0x4c45ff8af2dc14,25,54),(0x31ec8c13fee94,25,57),(0x1f3b6d050482,25,58),(0x105bd5647e98340,26,35),(0x56ae2cb021ebfc,26,48),(0x6bb795ebc4b70c,26,51),(0xb68412592228c6,26,61),(0x40f5e1e4c1c83c,27,60),(0xb23231fb5829b0,27,61),(0x13e5148c44d7fe0,28,35),(0x282259aa211b58,29,29),(0x3448b1d48ad24,29,50),(0xc78528aa52ee8,31,58),(0x4c7575556ad920,32,35),(0x10ed53ed0754e48,33,35),(0xb22016183773e0,33,50),(0x275edd0367efa60,34,48),(0x721a7386b42c70,34,51),(0xb18347e569343c,36,49),(0x1201869ccc54fbc,36,50),(0xf8d137e15aea68,36,54),(0x688876ee32b58,39,51),(0xa546093350d84,39,53),(0x425e75e924803,39,61),(0x175d96b532b44e,41,50),(0x14d73ee0ad11ae,46,57),(0xb7d77a85b957f0,46,59),(0x21fc5134c0e056,47,49),(0x10246c2891c17aa,47,52),(0x1fa0991b609e46a,47,56),(0xf9d8bc04dd7c80,47,57),(0x40e0fac61bda40,48,49),(0xb4658d9190c214,48,50),(0x16bded802e41bc,48,56),(0x2d1518eb2f4e50a,48,57),(0x14e33dcea047488,48,59),(0x46228065d567ce,50,60),(0xe3eaa157d202b8,51,51),(0xc475d50e32c03a,52,53),(0x163e3b8bbb6fd2a,52,60),(0x7e6051d1f76582,53,54),(0x68b74b120378ca,53,57),(0xd26e9de2149ac6,53,59),(0x1a01a390e8a4a14,54,54),(0x187a5272c4de064,54,58),(0x1a01a390e8a4a14,54,60),(0x9f8b6c0792fdb2,55,56),(0x52ccb3d0084fb9,55,61),(0x9f28a25e053980,56,56),(0xabd098175f3d14,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9354

namespace W113Vega13.C00.N9355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,53907,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x1d386,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x1bb92,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201390138013306]⟩,⟨2,18404,0x1000210111100,[.raw 2 0x1ff755f 23 0x53d053a0533053205301e24021a021906181913013102]⟩,⟨2,0x2412c,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,11007,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,38056,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x23ef5,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013d02]⟩,⟨2,27324,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x20a57,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,20255,0x100102111100,[.raw 2 0x37df55f 6 0x13d02012b02]⟩,⟨2,25230,0x121101010001,[.raw 2 0x375ddfd 10 0x136020b04013a020104]⟩,⟨2,20312,0x1001012010011,[.raw 2 0x1f77df5 6 0x13702013402]⟩,⟨2,0x1e2d2,0x110120001110,[.raw 2 0x35dff57 12 0x13c02013701360135022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9355.length) := [(4494,0,0),(9309,0,1),(9879,0,2),(9655,0,3),(9909,0,4),(9750,0,5),(10021,0,6),(9393,0,7),(10290,0,8),(9116,0,9),(9355,0,10),(9565,0,11),(9659,0,12),(4891,1,1),(10186,1,2),(9194,1,3),(9620,1,4),(9566,1,5),(9248,1,6),(9364,1,7),(9856,1,8),(9821,1,9),(9354,1,10),(9976,1,11),(10108,1,12),(0x10c38f,1,46),(0x6f68d,1,49),(0xb6f6f,1,50),(0x26b0b6,1,51),(4825,2,2),(9435,2,3),(9624,2,4),(9559,2,5),(9326,2,6),(9460,2,7),(9169,2,8),(9785,2,9),(9704,2,10),(9794,2,11),(9840,2,12),(5015,3,3),(9502,3,4),(9542,3,5),(9956,3,6),(9531,3,7),(9903,3,8),(9163,3,9),(9794,3,10),(9430,3,11),(9615,3,12),(1945,3,29),(0xeec0e,3,48),(4729,4,4),(9441,4,5),(9326,4,6),(9622,4,7),(9443,4,8),(9975,4,9),(9722,4,10),(9760,4,11),(9756,4,12),(4809,5,5),(9477,5,6),(9866,5,7),(9498,5,8),(9971,5,9),(9667,5,10),(9659,5,11),(9496,5,12),(4931,6,6),(9808,6,7),(9593,6,8),(9401,6,9),(9908,6,10),(9370,6,11),(9506,6,12),(5152,7,7),(9730,7,8),(10041,7,9),(9466,7,10),(9422,7,11),(8938,7,12),(4482,8,8),(9667,8,9),(10009,8,10),(9487,8,11),(9500,8,12),(5211,9,9),(9149,9,10),(9773,9,11),(9063,9,12),(4772,10,10),(9524,10,11),(9654,10,12),(4922,11,11),(9818,11,12),(5174,12,12),(0x2dd39,16,35),(0x6c861,17,60),(0x3ead0,21,35),(19593,22,48),(0x3e718,22,51),(41597,24,48),(0x8d9a1,25,35),(0xf4f54,25,44),(0x1dd05,25,51),(0x1d8b1,25,58),(0x4c546,26,48),(0x205be,26,51),(97765,29,50),(0x37476,29,54),(0x46919,29,59),(0x9be0c,29,61),(0x36cdf,30,58),(79253,32,58),(0x3073e,33,35),(94299,33,58),(34881,34,39),(0x291ca6,34,50),(0x37b6d,34,51),(58259,34,53),(14678,34,61),(0xb80d7,35,36),(0x57c03,35,47),(0x4ce7a,35,51),(0x1d3fd,35,55),(0x50c4f,35,56),(0x1b3115,35,57),(0x5513c,35,59),(0x2e1306,35,61),(0xb9043,36,49),(0x167e2b,36,58),(20627,39,51),(36089,39,53),(21662,40,44),(0x6b8a1,44,46),(0x61915,44,48),(0x731a7,44,51),(0x4ceb4,44,58),(0xaa6a2,44,60),(0x8c906,45,58),(0x8d570,46,59),(0x152645,47,49),(0xde177,47,59),(0x320fb,48,57),(25112,48,59),(0x505bd,49,51),(0x856b7,49,55),(0x67354,49,56),(0x1d1d0,50,56),(0x69c36,50,59),(64090,50,60),(0x5deb1,51,51),(0x8349e,52,60),(0x667b5,53,56),(0x20610,53,57),(0x1506d0,53,59),(0x6577b,54,58),(0xb8efc,54,60),(0xae3b4,56,60),(76172,57,58),(86771,58,59),(71668,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(670,![0,28,20,-12,6,-8,-18,-36,-6,-12,-2,19,40]),(882,![5,17,19,-40,-22,-5,28,27,-7,-21,-4,-22,8]),(165,![10,-40,16,-8,-37,-20,-19,8,20,21,6,8,24]),(517,![12,-16,-10,25,-7,-10,19,-15,7,-40,15,-11,13]),(2708,![40,16,-19,7,-14,-10,-12,6,-38,13,20,-2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9355

namespace W113Vega13.C00.N9357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,85235,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x1d221,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,36899,0x1001010110002,[.raw 2 0x1f775ff 10 0x13d0222040138020304]⟩,⟨2,29748,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13d0222040134020104]⟩,⟨2,0x1b04d,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13d022204012f020304]⟩,⟨2,0x1c7a0,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013d022204]⟩,⟨2,36951,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,76332,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201390138013306]⟩,⟨2,68395,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c02053c053a1e3805352333052f01290a240a231a20061d4617]⟩,⟨2,58322,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013c02]⟩,⟨2,65407,0x112101000011,[.raw 2 0x35ddff5 8 0x131020133020304]⟩,⟨2,0x2fde9,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9357.length) := [(8375,0,0),(16624,0,1),(16982,0,2),(16734,0,3),(16923,0,4),(16517,0,5),(16279,0,6),(16791,0,7),(16842,0,8),(17226,0,9),(16159,0,10),(17132,0,11),(16778,0,12),(8554,1,1),(17056,1,2),(16296,1,3),(16691,1,4),(16747,1,5),(16577,1,6),(16771,1,7),(16520,1,8),(16420,1,9),(16393,1,10),(16688,1,11),(17342,1,12),(73683,1,39),(0x22c50,1,49),(0x51d024,1,51),(0x131ee8,1,58),(8049,2,2),(16888,2,3),(16518,2,4),(16281,2,5),(17131,2,6),(16087,2,7),(17359,2,8),(16407,2,9),(16999,2,10),(16992,2,11),(16762,2,12),(8266,3,3),(16668,3,4),(16693,3,5),(16567,3,6),(17235,3,7),(16623,3,8),(17059,3,9),(16495,3,10),(16520,3,11),(16452,3,12),(0x2099d1,3,48),(0x2d5318,3,51),(8264,4,4),(16545,4,5),(17144,4,6),(16695,4,7),(16803,4,8),(16313,4,9),(16690,4,10),(16553,4,11),(16648,4,12),(8412,5,5),(17344,5,6),(16408,5,7),(16584,5,8),(16000,5,9),(17640,5,10),(15997,5,11),(16413,5,12),(8148,6,6),(16808,6,7),(15715,6,8),(16685,6,9),(17034,6,10),(16135,6,11),(16625,6,12),(8012,7,7),(17346,7,8),(16882,7,9),(17176,7,10),(17143,7,11),(16327,7,12),(8429,8,8),(17880,8,9),(15371,8,10),(17554,8,11),(17111,8,12),(8708,9,9),(15961,9,10),(17588,9,11),(16519,9,12),(0xba501,9,53),(8627,10,10),(15491,10,11),(16577,10,12),(8827,11,11),(17076,11,12),(8645,12,12),(7803,16,39),(0x28956,16,50),(32551,17,48),(0x2bede,17,51),(58856,17,53),(1902,20,39),(17433,24,29),(16234,24,39),(0x39f0b,24,48),(0x3682a,24,49),(0x47324,24,50),(57130,24,53),(0x849eb,24,58),(0x3e0e7,25,58),(1764,27,39),(17391,29,39),(0x296b6,29,44),(0x17bc0d,29,50),(1782,30,39),(0x48600,30,58),(16816,31,39),(0x1cdad,32,44),(0x130520,34,44),(0xae127,34,48),(0x2225b,34,51),(0x110ce8,34,61),(0x30c152,35,35),(0xc448b,35,44),(51971,36,39),(0x5cbf6,36,44),(0x184212,36,50),(37159,37,44),(66099,39,44),(44609,39,47),(73378,39,50),(28723,39,53),(0x21dec,44,48),(0x4256d,44,51),(44696,44,58),(0x227775,44,60),(0x142a56,44,61),(0xcbe2d,47,49),(0x4d33f,47,56),(0x264be,47,58),(0x2226c8,47,60),(0x4fab5,48,52),(0xd8787,48,56),(0xb4be5,48,57),(0x4a3bf,48,59),(0x5ffb2,48,60),(0x3a65c,49,51),(0x357ed,49,53),(0x92ea5,49,55),(0x10672d,50,53),(0x3216ec,50,59),(0x3a020,51,53),(0x96412,51,57),(0x17c949,51,60),(0x3a1bb,53,56),(0x10f259,53,58),(0x1e194,53,59),(0xe7d6c,53,60),(55919,55,60),(0x3d4f4,58,58),(0x431c4,59,61),(0x18af8,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(774,![1,38,11,-22,3,-4,-3,-16,-2,-24,-7,6,40]),(24034,![2,-1,0,-2,-3,-2,4,4,1,-3,-3,-2,1]),(258,![22,-15,-1,-22,-32,-15,36,40,10,-26,-27,-21,5]),(44,![17,0,3,3,-3,-25,-19,6,35,34,-39,40,9]),(1301,![12,-3,-17,40,-4,29,10,-5,-18,-15,-27,16,15]),(980,![13,13,-39,16,-11,-25,30,-36,40,-18,28,10,-11])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9357

namespace W113Vega13.C00.N9358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa10814670bfe38,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x55046d1825954a,0x110010001112,[.raw 2 0x35f7f57 29 0x1320201873c193832360531012a6e2416180a170a1414130a1201d217]⟩,⟨2,0x7b2ddfa270d9f2,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020304013102]⟩,⟨2,0x7304b9d9267500,0x1000210111100,[.raw 2 0x1ff755f 10 0x1330224020306013102]⟩,⟨2,0x39c629e0efc56,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2d2b9b97f8ce86,0x1001010211001,[.raw 2 0x1f77d7d 10 0x12d02013d013c012f06]⟩,⟨2,0x7e83470e7f25d2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0xa14a6ff5c5222e,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013c02]⟩,⟨2,0x1cc56e9a9ee3ea,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9358.length) := [(0xe987b196639cfa,1,48),(0x389337b1ad25050,1,61),(0x1f875218e4c09428,3,35),(0x539615b97476b38,3,53),(0x62cef68a92d2164,11,59),(0x9b3b83a3f4c60,13,61),(0xa00d96d0b1bf42,14,50),(0x21643c3232c1fe0,14,51),(0x2c2f306ff4b672,14,55),(0x113ac5042c4ec14,15,44),(0xfc12111e467506,16,50),(0x1f60203aa71a960,16,61),(0x1c41f8ebfac0b06,17,48),(0x379f46b3767584,21,44),(0x78eecdd1b7b4a0,23,44),(0x16c7c3aa4d687b0,24,35),(0x256ada36b3b30,24,39),(0x178deaca017903a,24,53),(0x2103551f3a809c6,24,58),(0x466e779566b342,24,61),(0xe8c916313659e,25,39),(0x92f6818df49b18,25,44),(0x2c692a2a2ef24a,25,50),(0x1e3f26b44cb4184,25,58),(0x10789712733fdf4,25,60),(0x16e6804e8bf12be,25,61),(0x1e90fb5a666d74,29,29),(0x1617dde4a48388,29,48),(0xd9ba7b9e7bd2a8,29,51),(0x210adf60bd003a6,29,60),(0x5cf50937d47dd0e,29,61),(0x15e22baf2106f24,30,58),(0x9e140170ea718e,31,44),(0x1cdcf0d223ef2f6,31,58),(0x197fc7a1b0e904,32,44),(0x80d02bfb1ecd0a,33,48),(0x895561a578a06,34,39),(0x51c8a26426fa3ec,34,57),(0xbf85b20b8420102,34,60),(0x24634c12fb4270c,35,57),(0x291a037078f6692,35,59),(0x25fa1ba5e7e728e,36,44),(0x192164d426d5cc,36,60),(0x1db576f250a7c6,39,47),(0x2be91ebd297da4,39,50),(0x2a024fc82d5688,39,51),(0x10d149b92a6f22,39,53),(0x2877f3cd940feb,39,61),(0xc449ad989ff52,42,44),(0x3e1620dd2388de,44,47),(0x1fe6314935483d1,44,48),(0x374422c9f9220bd,44,54),(0x2ac551f565f6b61,47,49),(0x422e72fb5397793,47,56),(0x3714aa30914ff17,47,60),(0x1158f960d373621,48,48),(0x8aab773e00eda3,48,57),(0x263ce31abab4abc,48,59),(0x23995f837ba3988,48,60),(0x6c6837ee3dc03f9,48,61),(0x209c8d97d94064e,49,49),(0xbf35af229ab728,50,50),(0xd6bcf71859089b,50,51),(0x7749784076ee44,50,53),(0x40c257a4f1e871f,50,59),(0xa1dbf541afff672,50,61),(0x1367050767dba5e,51,55),(0x14343aa680205ea,51,56),(0x3af57b823fb7913,51,59),(0x20ddb77a02cf913,51,60),(0xcff9cc691c46462,51,61),(0xa811a8a4a1eff3,53,54),(0x1f5969778605d59,53,56),(0x114549779ea5ed7,53,59),(0x60ce608114e8029,53,60),(0x3f4a9efd6c602c9,53,61),(0x22b352d874cd6c,54,58),(0x34584b7d70e2331,55,55),(0x132d5ff2cda02e8,55,59),(0x1f73d325a86b628,55,61),(0x9b5e01b98f27d5,57,57),(0x12cc17e072d31eb,57,58),(0xb0da443a73cb89,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9358

namespace W113Vega13.C00.N9359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x159c306a9d43463e,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013b020c04]⟩,⟨2,0x36a08e1cd266ca8,0x110020001111,[.raw 2 0x35fff55 32 0x13202783b283a413628354130412f372b012a0128012750244e19441802931b]⟩,⟨2,0x135f240418e17bc4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x135f40d80a5cec2c,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0xd5c58ee9064ea4,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201390138013306]⟩,⟨2,0x140e52433aebfcb4,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013b02]⟩,⟨2,0x19719bc79f36fc6,0x120010001111,[.raw 2 0x37f7f55 37 0x1320202f23a0196391e38018236019b332330052778240e2001861d1a190214401302d91b]⟩,⟨2,0xc0254e29c0ee3d0,0x1001210111000,[.raw 2 0x1f7757f 25 0x1e3b053a0a320a30192c1e240a2206190e180a032815013802]⟩,⟨2,0x1375a8fccd19d824,0x110101021011,[.raw 2 0x35ddf75 21 0x532053014240a230221061d02191e031411013302]⟩,⟨2,0x1232f4e7eea0fc3c,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x5e4cdf5c15bb620,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1330224020306013b012e012c06]⟩,⟨2,0xee1348e325f93a8,0x1020010101110,[.raw 2 0x1ff7757 29 0x13a0201040a3b0a3a19360a350a330f320530052e0c1d0612020e2817]⟩,⟨2,0x13903c683e3a120,0x1010010201110,[.raw 2 0x1df7f57 12 0x13a020104013b0138012d06]⟩,⟨2,0x6d3218a9dd3ec70,0x110102101100,[.raw 2 0x35df75f 6 0x13402013702]⟩,⟨2,0x58a7a19bdacb940,0x121101010001,[.raw 2 0x375ddfd 29 0xa3b0a3a19360a350a330f320530052e0c1d0612020e2817013a020104]⟩,⟨2,0xa065007fe6db65c,0x1020010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x57648cbe4f46f9c,0x1001021010011,[.raw 2 0x1f7ddf5 23 0x13702143b0f3a14360f3519320a22041e021804102313]⟩,⟨2,0x11a95e560d888b8,0x1001010210011,[.raw 2 0x1f77df5 8 0x137022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9359.length) := [(0x8697aff6fb35a4d8,1,17),(0x11c72730ebc47414,1,22),(0x13bb8ca3085369b4,1,26),(0x5ef41d9b8bc9ea4,3,41),(0xe659c232dcf55d4,15,44),(0xd1eea9d44f9c58e,16,56),(0xc65d963c50a6f58,16,57),(0xe1927880ec00a28,17,34),(0x30d433ecf9e2c998,17,36),(0x40362077ebf0c810,17,48),(0x16af800f42ec0a08,17,51),(0x2ad078aac3003ec6,17,59),(0x3faf655e7c16290,18,48),(0x1e08805ae47af6e4,18,58),(0xc98bb8858b344760,19,35),(0x1ae07e8288ee7d5a,19,56),(0x104121d3df7f997a,20,44),(0xceb4748ff6f72dc,20,58),(0x368595ea7a7f1a,21,44),(0xa1e25a53b729704,22,50),(0x641a22203cee97e,22,58),(0x281e218689ae5f84,23,44),(0x32dff6330e8f78b2,23,58),(0x27b68b0653495698,23,59),(0x186eda234ece9b18,24,51),(0x5e05e1ffeb1c6fac,24,59),(0x1e5932ad59c9b760,25,25),(0x8cfd9a3dc1160d0,25,31),(0x50abd23dde310854,25,49),(0x38d3e604ba3f48bc,25,53),(0x2d79cdb5e4e00be6,25,56),(0x58ec7650216036b4,26,48),(0x876c2f363f76f078,26,51),(0x6fd42a6440b43e4,26,55),(0x435470a706e1f676,26,58),(0x263343dcd08e752,28,58),(0x9d33e46599425f0,29,33),(0x4dd9c7a9da120fc,29,57),(0x1f2ea6c24f5194fa,30,44),(0x30ad385d2d6770d2,30,50),(0x5439202a2c8efb76,30,58),(0x1750fa55e4efaaf0,31,36),(0x23952c87a6f05c72,31,44),(0xa822a7ebae90634,31,47),(0x5452759a0c216fac,31,58),(0x5a5ba299b61dcaba,31,59),(0x42a8988b16c6ae42,32,58),(0x1b65fa862a9fcbe0,33,48),(0x1f47fbd9e91c68a,33,50),(0x723ce4751caff30,33,58),(0xa136f623ee2b8,36,52),(0xe8b2fb0ceab56588,36,57),(0x94e2a7d996ea53e,38,44),(0x926e1409ea573b1,38,50),(0x9c81e341f1d090,39,47),(0xe9eb6fb4772841,39,50),(0xd02d3a69ac6d3a0,39,51),(0x2c53d0cded65ca0,39,53),(0xc2dd4324e254e3,39,59),(0x25d995ccf9d8b85,41,44),(0x4115092e2252270,41,50),(0x104008f0d453a147,44,54),(0x2091beec45485678,47,49),(0x18ad2e9ea49f0c752,47,56),(0xc13d8714484954ac,47,57),(0x31f187e658b6a4e7,48,56),(0x90ecb420a00bae94,48,57),(0x5c027ae6e57bf0f2,49,55),(0xa421ba8d635f18b2,51,57),(0x5e56dec4ff5b536c,53,53),(0x80ee4f422b0b17ca,54,59),(0x8f2b36c5469de4ee,57,58),(0x777cba979a7f4f9b,57,59),(0xa343c42a7b24ffe9,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9359

namespace W113Vega13.C00.N9363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x166576225525c650864c32,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b022204012f020304]⟩,⟨2,0x5003339dfc91bf78576d0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0222040138020304]⟩,⟨2,0x8b089afcac134f88bd75a,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x1402f194ff7669cda56d84,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x3cb92d08eca52e494df50,0x110101021011,[.raw 2 0x35ddf75 21 0x532053014240a230221061d02191e031411013302]⟩,⟨2,0x1098d9bb4240640c54db8a,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,0xeb48c51c23392256c078e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0xb206d9e2c873f93ce9d12,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13b0222040134020104]⟩,⟨2,0x7c428bb5309722f2abb58,0x1010010001112,[.raw 2 0x1df7f57 12 0x13c02013b013a0134022208]⟩,⟨2,0x703029db6a5b985fcaefa,0x120010001111,[.raw 2 0x37f7f55 36 0x1320202f23d0293391e380536019b332330052a782401a220241d1a1902140e1302d91b]⟩,⟨2,0x1f3ae40a28dbedc52a44a,0x1001010120100,[.raw 2 0x1f777df 21 0x133020532053014240a230221061d02191e031411]⟩,⟨2,0x10e45379c52cc49b7c6cd0,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x90f7f14487396f96f48e6,0x1012010000011,[.raw 2 0x1df7ff5 12 0x13d02013a01340133020308]⟩,⟨2,0x172fe6683fa398a30d16d2,0x1011020000011,[.raw 2 0x1d7fff5 21 0x13d02053b053a053505320420021e021902180a11]⟩,⟨2,0x40db929169a8071fc85aa,0x1012010101100,[.raw 2 0x1df775f 10 0x1340133012c06013a02]⟩,⟨2,0xd9fbbd316a110f5e19ca,0x1210010101100,[.raw 2 0x1df775f 19 0x13d013501340133013201300223020f013a02]⟩,⟨2,0xb5548b2b09968568641ec,0x1001012010011,[.raw 2 0x1f77df5 6 0x13702013402]⟩,⟨2,0x5ca50594f3e873e549148,0x1001021010001,[.raw 2 0x1f7ddfd 17 0x13b0205320a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9363.length) := [(0x485cd1b3592b6c1c3a5d2c,1,14),(0x11f4819c58bce5c7e013c,1,19),(0x24a627b44ed201488e44e4,14,53),(0xca4e8ffe319b79a28fef4,14,58),(0x90ddf8b8413540e9570ec,14,60),(0x150cc811ded9db621917ec,16,26),(0x24d94f0627cced6633fc84,16,56),(0x441eab1f712554cd680f2,16,60),(0x71303f010f4583784bd98,17,53),(0x442068cd84ccfd6ebab58c,17,58),(0x35b5cc986cf99478c9a392,18,48),(0x26924ec2402f1488105af6,18,58),(0x276388d51a28e8e49d8c,19,25),(0x25c2b3330e8865025d2fec,19,35),(0x4595a0a65bbe3bd153338,19,51),(0xac1cbff6d9c55528ec828,19,55),(0x100694239bdf3982641c52,19,60),(0x375a6a6d8ecfcb6883ca6,20,50),(0x1175014a7c1afef39b4154,22,48),(0x639feba74707e773ce5e56,22,50),(0x97173d13112997ec7375e,22,51),(0x202d0e295ecabb92d0a8f8,22,58),(0x267027165e248ea97231a,23,59),(0x4d0625cbdaa3ea9200e6f6,23,61),(0x16242a92391feaf69b1dc,24,24),(0x33d30d1c05ac9ee8af4c6,24,39),(0x210f1e3fefcb9dbcfab6dc,24,53),(0xa9e9fb875bc2485397aec,25,25),(0x510ca7dd7f75f7f44e8f8,25,35),(0x1f07bd9c8bb102f77903e,25,39),(0x18b1a70c95264eead05576,25,49),(0xbe846eb29ae1a07440664,25,56),(0x22629819adccb24671c966,25,61),(0x5c599f5e7f0f744aef1acc,26,35),(0x43c42212707349567844e2,26,48),(0x5b7b1fcc4e1afd063ca440,26,51),(0x2ab34d57359cc0b64d59ba,26,58),(0x82c448ccae1792ff6bdaa,26,61),(0x39f1ce092d8f3e234a8212,27,61),(0x502e563131813a44d2fa,29,44),(0x73c16392e6ef6965acdb6,30,49),(0x84122d52c8cb8cab77f8c0,30,52),(0x200701f744ee2db2736422,30,54),(0x33fe58840f0395a314f0,31,31),(0x134ef52313e2bd4c3acddc,31,50),(0x95fc54cc82e3884b59ed2,31,53),(0x23c8067299c8cb1db207dc,31,59),(0xf7f8a9816c49d2d9b3ed8,31,61),(0x265846ba7784b1bb8f3502,32,54),(0x216501ca304ce834dc49b6,33,50),(0xae336dd52be3f8f93b76e,34,38),(0x12b8871d10f99f351c3cf4,35,41),(0xad7ef80880d8efbce0d2a,36,40),(0x21468258650955a66c014,36,42),(0x47782831e706ab75eb555,38,61),(0x2e3aa173a0771bfefa04,39,39),(0x25eb3b27a9619d66917f8,39,50),(0x4fd16ed8c03f8c968e8b0,39,53),(0x26a11138a52ce1cf561,39,59),(0x136745cda18692f77f51d,39,60),(0xec292b7c876b53e00bfb,39,61),(0x13ffac687d3dec1b409ee,40,50),(0x8de160b30e14dbab317e,40,54),(0x3ae35d0d55e72276ca9d7,40,58),(0x3776c155bfbd2e13be1bc,40,59),(0x196149956dbc3f323f5c6,41,58),(0xe7a042a07a7addca642e,41,61),(0x3aa9be1350116280b35ac,42,50),(0x2ae66c79e4f4da64b8fc8,42,55),(0x7157bbcc6a7db65a7f5c2,42,58),(0x172e0db7b8c2fc30e6075,42,59),(0x8d6881ec2e72e21bac8e99,47,56),(0x43782543537260b3d5437a,48,56),(0x51499c07975efe69ffa487,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9363

namespace W113Vega13.C00.N9364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1d7b008,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x773d87d,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b022204012f020304]⟩,⟨2,0xc332757,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13b0222040134020104]⟩,⟨2,0x51c0e39,0x1010010001112,[.raw 2 0x1df7f57 12 0x13c02013b013a0134022208]⟩,⟨2,0x61878c4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0x2df483a,0x101201010011,[.raw 2 0x377ddf5 12 0x13a0201340133012c022408]⟩,⟨2,0x11d1587,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x12d9450,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,0xb10a06c,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013d02]⟩,⟨2,0x541a65d,0x110121001110,[.raw 2 0x35ddf57 10 0x12f020304013b022204]⟩,⟨2,0x56b5a4d,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9364.length) := [(0x53fcf,0,0),(0xa8ced,0,1),(0xa8d50,0,2),(0xa8c26,0,3),(0xa8454,0,4),(0xa8ae6,0,5),(0xa88ed,0,6),(0xa87e5,0,7),(0xa8c4b,0,8),(0xa8edd,0,9),(0xa8e20,0,10),(0xa8906,0,11),(0xa883b,0,12),(0x6e33a205,0,44),(0x26454dea,0,51),(0x542d5,1,1),(0xa89d1,1,2),(0xa8a4f,1,3),(0xa8b8d,1,4),(0xa8640,1,5),(0xa87e8,1,6),(0xa881e,1,7),(0xa86c1,1,8),(0xa88e2,1,9),(0xa88ab,1,10),(0xa8cab,1,11),(0xa8966,1,12),(0x1706687dd,1,35),(0x2ceb0877,1,49),(0x5ece54f,1,53),(0x5446e,2,2),(0xa89ec,2,3),(0xa8cb6,2,4),(0xa8756,2,5),(0xa87df,2,6),(0xa86c9,2,7),(0xa87df,2,8),(0xa8843,2,9),(0xa8514,2,10),(0xa8c14,2,11),(0xa8ca1,2,12),(0x5428f,3,3),(0xa8870,3,4),(0xa87f4,3,5),(0xa8cf9,3,6),(0xa8b67,3,7),(0xa8553,3,8),(0xa8603,3,9),(0xa878c,3,10),(0xa8a28,3,11),(0xa8b29,3,12),(0x540fc,4,4),(0xa8990,4,5),(0xa8db9,4,6),(0xa8c8f,4,7),(0xa87b1,4,8),(0xa88e5,4,9),(0xa8a26,4,10),(0xa8c50,4,11),(0xa8c9f,4,12),(0x544ee,5,5),(0xa892b,5,6),(0xa8b71,5,7),(0xa89cb,5,8),(0xa8877,5,9),(0xa8a86,5,10),(0xa86f6,5,11),(0xa8651,5,12),(0x541b1,6,6),(0xa84de,6,7),(0xa8dfe,6,8),(0xa8d66,6,9),(0xa8a37,6,10),(0xa87b7,6,11),(0xa860a,6,12),(0x543a2,7,7),(0xa8e1e,7,8),(0xa8c8c,7,9),(0xa8bd7,7,10),(0xa8437,7,11),(0xa842a,7,12),(0x5427e,8,8),(0xa841c,8,9),(0xa89f3,8,10),(0xa8833,8,11),(0xa8864,8,12),(0x5412f,9,9),(0xa8517,9,10),(0xa8b81,9,11),(0xa8da0,9,12),(0x54240,10,10),(0xa88ce,10,11),(0xa8bef,10,12),(0x5455b,11,11),(0xa8a29,11,12),(0x54355,12,12),(0x14e74d8c,14,44),(0x1745ef82,22,48),(0xffa2365,22,51),(0x48e36b,24,39),(0x94d01f6,24,48),(0x2e393cf6,24,49),(0xd2a9dce,25,44),(0x4202b391,25,49),(0x2490f68f,25,51),(0xef3ecb9,25,60),(0x8cfb6c2,26,44),(0x253a41e6,26,51),(0x1287b195,31,44),(0x55891cb,31,51),(0x13da973,34,39),(0x100968e4,34,47),(0x124436c,34,48),(0x72d05a4f,34,50),(0x2cecbb75,34,59),(0x50971d10,35,47),(0x2672a6c2,35,48),(0x31cf3925,35,50),(0x26ca5c6c,35,51),(0x6db735f4,35,58),(0xca3e1,36,39),(0xb6cce1e3,36,44),(0x22b631e8,36,49),(0x5b73e7d7,36,51),(0x28094d9f,36,52),(0x32f8d891,36,60),(0x244129,39,39),(0xc51322,39,53),(0x16fe5495,44,46),(0xa9c86760,44,50),(0xa0532d6,44,53),(0x45d4e455,44,59),(0x291051a7,47,52),(0xaaa3877,47,53),(0x52bd46ca,47,56),(0x26c9c425,47,60),(0x327144d,48,49),(0x460947f3,48,56),(0x19e540d6,48,57),(0x2856e9d6,48,58),(0x809c5c8,48,59),(0x1a93ca3e,49,50),(0x5fa8b54c,49,58),(0x476351b,49,59),(0x1578ffb3,50,51),(0x1f6a2a5a,50,52),(0x17138a74,50,53),(0xb1516bc7,50,56),(0x4477b687,50,57),(0x2f750395,51,53),(0x2baa272b,51,56),(0x571594d9,51,58),(0x5898cdb7,51,60),(0xb83123b,52,58),(0xdbcaa74,53,54),(0xcd8d5d8,53,55),(0xca4bdd1,53,57),(0xe7e6734,53,58),(0x24ddbd4b,53,60),(0x9084a755,56,58),(0x3d7bd50,56,59),(0x3062a63d,58,60),(0x6dea1e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9543,![7,30,20,16,22,-20,-11,-40,-14,8,-28,33,37]),(0x39cfa,![5,40,1,-35,-21,8,19,23,10,-29,-28,-13,28]),(34427,![36,-38,-16,12,6,-1,1,18,-21,-40,-15,20,14]),(0x2e4f59f,![0,3,3,4,4,-2,-3,-4,-1,3,-2,3,-1]),(0x142a00,![27,0,-16,-1,5,-4,-1,3,5,-13,-40,19,32]),(0x48313,![3,40,3,4,12,6,11,-18,-17,-17,-26,7,36]),(0x4c623,![10,-9,1,-31,-28,0,40,38,-30,-30,4,2,3]),(0x4715579,![4,-1,-2,-1,3,2,-1,-2,-3,-1,0,1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9364

namespace W113Vega13.C00.N9365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c5cbda,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x4f8fbcb,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x4b3b519,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13b0222040134020104]⟩,⟨2,0x5e32fb8,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0222040138020304]⟩,⟨2,0x899eef2,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013c02]⟩,⟨2,0x3bb9f65,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13b022204012f020304]⟩,⟨2,0x1f6eb5e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0x5a82acf,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013c020c04]⟩,⟨2,0x4ed3249,0x110101001112,[.raw 2 0x35ddf57 10 0x138020304013b022204]⟩,⟨2,0x18b06a6,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013c02]⟩,⟨2,0x57a2ae9,0x101201010011,[.raw 2 0x377ddf5 12 0x13a0201340133012c022408]⟩,⟨2,0x34db447,0x120101111000,[.raw 2 0x37dd57f 25 0xf3c053205300f2c14240a2308200219141101380133012c06]⟩,⟨2,0xe4f5c,0x111021000011,[.raw 2 0x357dff5 14 0x13c0132012b0601330224020306]⟩,⟨2,0x602118c,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9365.length) := [(0xacca5,0,0),(0x159ac1,0,1),(0x15950b,0,2),(0x1597d1,0,3),(0x159a61,0,4),(0x159b05,0,5),(0x15962d,0,6),(0x15984c,0,7),(0x159e43,0,8),(0x159f5d,0,9),(0x1597d5,0,10),(0x1599ef,0,11),(0x159718,0,12),(0x2489607d,0,44),(0xac98d,1,1),(0x159642,1,2),(0x159df2,1,3),(0x159dde,1,4),(0x159b2d,1,5),(0x159738,1,6),(0x15986d,1,7),(0x15994f,1,8),(0x159574,1,9),(0x159d00,1,10),(0x15971a,1,11),(0x159a37,1,12),(0x125859124,1,35),(0x46a90496,1,52),(0x4f291815,1,53),(0x110872fa8,1,56),(0xaccf4,2,2),(0x159d68,2,3),(0x1598ae,2,4),(0x159c98,2,5),(0x159a12,2,6),(0x159a61,2,7),(0x159b02,2,8),(0x1598f2,2,9),(0x159c66,2,10),(0x159480,2,11),(0x159a39,2,12),(0xaca84,3,3),(0x15944c,3,4),(0x159918,3,5),(0x159f94,3,6),(0x159ccb,3,7),(0x159712,3,8),(0x159da4,3,9),(0x1596ec,3,10),(0x159a82,3,11),(0x1599eb,3,12),(0x69cf23bb,3,48),(0x11f27cded,3,51),(0xacc4e,4,4),(0x159913,4,5),(0x15998a,4,6),(0x1599b9,4,7),(0x15996f,4,8),(0x15a11c,4,9),(0x1595b4,4,10),(0x159d9a,4,11),(0x159769,4,12),(0xacc36,5,5),(0x1599f8,5,6),(0x159a92,5,7),(0x159797,5,8),(0x15976d,5,9),(0x159a18,5,10),(0x159aba,5,11),(0x15990f,5,12),(0xacb6a,6,6),(0x1598bf,6,7),(0x159f4e,6,8),(0x1595d4,6,9),(0x159eae,6,10),(0x159546,6,11),(0x15984d,6,12),(0xaccb9,7,7),(0x159b96,7,8),(0x15961d,7,9),(0x159bbb,7,10),(0x1596cb,7,11),(0x159a64,7,12),(0xac9ac,8,8),(0x1594f7,8,9),(0x159790,8,10),(0x159c4a,8,11),(0x159da5,8,12),(0xac96c,9,9),(0x159c2e,9,10),(0x159d2a,9,11),(0x159bab,9,12),(0xacb61,10,10),(0x1599ee,10,11),(0x159be3,10,12),(0xaccea,11,11),(0x159835,11,12),(0xacae4,12,12),(0x4c957ed,13,44),(0x2be6263,14,44),(0x6468d4b,15,44),(0x12dc0e8,17,47),(0x78e24ee,17,48),(0x7bd5755,21,44),(0xc7f6f3e,22,47),(0xd7ffd23,22,48),(0x9d2d428,22,51),(0x1d7f4112,24,35),(0x8719d2,24,39),(0x32bb74f,24,47),(0xc7c6bbf,24,48),(0xb52c546,25,35),(0x15b28aca,25,44),(0x8e8bca3,25,51),(0x190f07,26,39),(0x121bc91c,26,44),(0x141a38dd,26,48),(0x27ecec0f,26,51),(0x2ac7b89,26,60),(0x19cb2119,30,35),(0x352aa55b,31,44),(0x1d27681,32,35),(0x81b44b9,33,44),(0x84dd50c5,34,59),(0x89d38ac3,35,36),(0x9a34f489,35,44),(0x2ba0c76c,35,50),(0x92fb6004,35,51),(0xfc9f3bc6,35,60),(0x4bdc0f48,36,50),(0x60473948,36,51),(0xaf55a550,36,52),(0x448c8a1e,36,53),(0x16f33ee4,36,59),(0x208a153,39,51),(0x147fcdc,39,53),(0x45dc77e4,44,50),(0x8a39290,47,52),(0xca314da,47,53),(0x398dde23,47,56),(0xe4242af,47,57),(0x1434d492,47,59),(0x23df064b,48,52),(0x17b4c85d,48,56),(0x15f685ce,48,57),(0x11534689,48,59),(0x239309ce,49,59),(0x23629ca8,50,51),(0x94ebe813,50,52),(0x1f5b552,50,54),(0x19a3f123,50,56),(0x45272f67,51,56),(0xb4acc95,51,59),(0x4adf6089,55,56),(0x47f8394d,56,60),(0x280e4231,57,60),(0xbb2c61d,58,60),(0x1774f1a9,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d0f8,![10,37,16,8,27,-11,-17,-38,-12,6,-24,38,40]),(1948,![8,-14,4,-15,-20,-11,32,18,-13,-27,-6,11,40]),(0x12aea2,![33,-6,-40,-24,12,8,-8,5,5,0,-23,4,-4]),(0x1c43c,![19,10,-15,-4,37,-12,-33,-34,-6,30,-12,40,2]),(0xbf40b,![18,8,-19,-13,-13,7,14,18,2,-1,-40,11,12]),(0x3b4c7,![14,-1,-13,11,-4,-40,19,-10,30,-22,11,13,3]),(0x5c6b508,![4,4,-3,-2,4,1,-2,-4,-1,1,-2,2,-1]),(0x5912c,![3,-32,-15,40,31,3,-33,-19,15,-31,27,-13,-1]),(0x13569d,![29,-13,9,-3,8,-12,22,7,-40,-40,-1,15,23]),(0xca782,![6,30,40,8,-7,-38,-16,-7,10,-14,22,26,-29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9365

namespace W113Vega13.C00.N9369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x85d047a5f84e901e95bbe8,0x1001010121100,[.raw 2 0x1f7775f 25 0x1390133013206053e05320530052e14240a23081d02191411]⟩,⟨2,0x283836da7614eb7d94fdb52,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13c02013b0137013406]⟩,⟨2,0x819abf9819f1e30a5d8d52,0x1000200111100,[.raw 2 0x1fff55f 30 0x13e027d3c643a193619326431642f4b2c032802270a1f1e1e141b029319]⟩,⟨2,0x31693db7b1534669ca54312,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13e02012b020b04]⟩,⟨2,0x13400ec66124300140296ca,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13c0201390132012f06]⟩,⟨2,0x102ce833fee563e2589fdea,0x110101001112,[.raw 2 0x35ddf57 10 0x13d013a013406013c02]⟩,⟨2,0xbd3f54fc69bd691fd2ade0,0x1010010001112,[.raw 2 0x1df7f57 10 0x13d02013c013a013406]⟩,⟨2,0xb872b69772443d0dcf51c8,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d02013a0134013306]⟩,⟨2,0x63d9f540a50eff0a6b958c,0x2100100111100,[.raw 2 0x37df55f 8 0x13e020b04012b02]⟩,⟨2,0x10562b660c324208a224aa4,0x120010001111,[.raw 2 0x37f7f55 23 0x132024b3e4b3619331930192b0229032764230a1d6413]⟩,⟨2,0x48e1dd0fc8776c79ef26ca,0x110101000211,[.raw 2 0x35ddff5 10 0x1380201390133013206]⟩,⟨2,0x98c6aa216bd11db9010fba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x9245b5b5766f0a4940e99a,0x110100121100,[.raw 2 0x35df75f 29 0xa3e0f3c193b053605350f3314320a300a20061d021c02182d19013702]⟩,⟨2,0x2f2d07bb9bce5f4bcd08e6,0x1010010201110,[.raw 2 0x1df7f57 16 0x13e012f012c022308013c013a013406]⟩,⟨2,0x11ba16b3c41f1b7e0db002,0x112010000111,[.raw 2 0x35f7fd5 10 0x1330132013106013902]⟩,⟨2,0x7c3ff012487090dd49571a,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013e020b04]⟩,⟨2,0x87ee148d1895d3162a851e,0x111211000011,[.raw 2 0x3575ff5 30 0x7d3c643a193619326431642f4b2c032802270a1f1e1e141b029319013e02]⟩,⟨2,0x4bedb385b5584e3fc94a4c,0x1020010101110,[.raw 2 0x1ff7757 14 0x13e012f012c0223080136020b04]⟩,⟨2,0x26f517c650a031ffabb0f0,0x101101210001,[.raw 2 0x375ddfd 16 0x13c013a013406013e012f012c022308]⟩,⟨2,0x1186bdc02404c3c17da47e,0x1001000111012,[.raw 2 0x1f7f577 16 0x13e013a012c02230801360135012e06]⟩,⟨2,0x7a06ff1e905e91b204cadc,0x121101010001,[.raw 2 0x375ddfd 14 0x136020b04013e012f012c022308]⟩,⟨2,0xef94bf05f54ce1f41bfa96,0x1001011020011,[.raw 2 0x1f75ff5 29 0x137020a3e0f3c193b053605350f3314320a300a20061d021c02182d19]⟩,⟨2,0x1970ba43fdea3641f0a2c,0x1021010101100,[.raw 2 0x1f7775f 25 0x1340133012c06053e05320530052e14240a23081d02191411]⟩,⟨2,0x997d9c8399bc787c2254c,0x1010010101120,[.raw 2 0x1df775f 12 0x13e012f012c022308013a02]⟩,⟨2,0x7a74ba04b391b831ea9c00,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩,⟨2,0x376577bdc105858b5f9dae,0x1012010101100,[.raw 2 0x1df775f 10 0x1340133012c06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9369.length) := [(0xe5e9c83dc2d38e253389c80,13,35),(0x31fb3b09d962c4411e0c716,13,44),(0x659554e42409a4d35fd410,14,14),(0x117da0d50064b7261fdfaf0,14,44),(0x37c8ade053de0423fa0127e,14,50),(0x3d8e82bafc46f2be054a80,14,55),(0x94e3b2c6a1a0a4b776044,14,58),(0x7d90f54f702ca247b40210,15,50),(0x24ebfb85086222fdc6b961c,16,50),(0x6ba18477c8c896bdac0280a,16,62),(0xd2eba186aef7d949e2a6e8,17,17),(0x1202a6ec41141d6e4ec1152,17,48),(0x56fd91b87a7c8aa5c73d9e0,18,48),(0x73c326bb56b9fd3a68e1a4,18,50),(0x42181cf7d8fec39211e8c3a,18,51),(0x291f2e9780321fdd136f2b8,19,35),(0x3bf8859564deef8e875ea36,19,58),(0x86ef927501495e479394e6,22,51),(0x36cb5877bd0f801726ba66,22,53),(0x4a50395b26bd05eda6e525c,23,60),(0x1a2f7ca104407d66dbf8794,24,52),(0x2778842c0e3503ab6d1d4ca,24,53),(0x29399ec8ecf95915d1648c0,24,54),(0x1d43c3c916f5b4ce22ed37e,24,59),(0x6e9b47eeb2b44ebdaee59e,24,60),(0x26af28218087bedd93948c,25,25),(0x1d3c3e17a054a5da5d2220,25,29),(0x351b0cc8ade710d76ff50a,25,39),(0x2a12835c049988ecfabb6a,25,41),(0x1afb0c9b8b6b092149124e,25,42),(0x29073e612dc379b1e117fc0,25,44),(0x25074334696200395d694c,26,39),(0x3715f216102a43453f3ba90,26,44),(0x1ca86edf33d18c8ebb86ab2,27,44),(0x1626f450316a6c1f219c7ec,29,29),(0x4a908a2b2a8ff311794d9e,29,48),(0x5a9cf177d55543941918ec,30,39),(0x1bc3cad0b23c5abe748af92,30,52),(0x6dabbd271b549e8cf472cb2,30,54),(0x439b8a8885d24f06ce0fd02,31,44),(0x17371480808097349194412,31,53),(0x12de6554cf07388f06894be,33,48),(0x213b2d16f30bcf113ebbf90,33,59),(0xa1c3afd0596a70cc7219d8,35,41),(0xa5ec34a691902827b07497,38,44),(0x7e1345a0f4e6a5a34250c6,38,49),(0x81d03f731623740854258f,38,59),(0x439d78521694f580d9132d,38,62),(0x331c9c3bc93ca38b12fc8,39,39),(0x5dad46dba512081efca287,39,46),(0x9de4edee5da2e129c4df6e,39,51),(0x97f8d6e651bb987306d9e0,39,52),(0x435973ec117068709fcfca,39,56),(0x1af3be25038823428f3b93,39,58),(0x409bfd15836d4007fd3ee2,39,62),(0x8490a78606fc3f64c7800f,40,50),(0x4b639a409b349284411d9a,40,54),(0x40bc25c011f5bde2ed203f,41,58),(0x5ef94120df8a4254028577,41,62),(0x2f1a3a4f312b165cf6e16c,42,47),(0xceb16d12154b847548f0df,42,50),(0x3deb8e14f4275fec4dde13,42,51),(0x33fb62b8c53b5c32e3f164,42,55),(0x4e0f20c61b918063d52792,42,58),(0x4bea9dd048f8dab26d1875,42,62),(0x3de4961726129e834d7495b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9369

namespace W113Vega13.C00.N9370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,67633,0x110101001112,[.raw 2 0x35ddf57 10 0x13d013a013406013c02]⟩,⟨2,90375,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,92549,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13c02013b0137013406]⟩,⟨2,18536,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c02013d013a013406]⟩,⟨2,0x1c79b,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13c0201390132012f06]⟩,⟨2,96216,0x1010010001112,[.raw 2 0x1df7f57 10 0x13d02013c013a013406]⟩,⟨2,24672,0x110010001112,[.raw 2 0x35f7f57 10 0x13202013c0139013806]⟩,⟨2,86244,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,14150,0x1010010001211,[.raw 2 0x1df7f75 10 0x13d02013a0134013306]⟩,⟨2,31918,0x110121001110,[.raw 2 0x35ddf57 10 0x1390132012f06013c02]⟩,⟨2,45565,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x25ded,0x111021000011,[.raw 2 0x357dff5 12 0x13e02013901330132022408]⟩,⟨2,0x27286,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9370.length) := [(6222,0,0),(13261,0,1),(12929,0,2),(14265,0,3),(11391,0,4),(13103,0,5),(14321,0,6),(13385,0,7),(13539,0,8),(12837,0,9),(13398,0,10),(14221,0,11),(13674,0,12),(6498,1,1),(13456,1,2),(12924,1,3),(13936,1,4),(12944,1,5),(12620,1,6),(12716,1,7),(12798,1,8),(13484,1,9),(13105,1,10),(13002,1,11),(13175,1,12),(6897,2,2),(12024,2,3),(14204,2,4),(13442,2,5),(11954,2,6),(12886,2,7),(12832,2,8),(13898,2,9),(12985,2,10),(12466,2,11),(13041,2,12),(0x2c130c,2,59),(6933,3,3),(12604,3,4),(12760,3,5),(14278,3,6),(13160,3,7),(13288,3,8),(11992,3,9),(12791,3,10),(13938,3,11),(13179,3,12),(0x1b5578,3,35),(67353,3,51),(0x44023,3,59),(6226,4,4),(13872,4,5),(12534,4,6),(13390,4,7),(13306,4,8),(14208,4,9),(13425,4,10),(12970,4,11),(13511,4,12),(6586,5,5),(12486,5,6),(13054,5,7),(12986,5,8),(13480,5,9),(13251,5,10),(12480,5,11),(12841,5,12),(7261,6,6),(13132,6,7),(13292,6,8),(11868,6,9),(13001,6,10),(14012,6,11),(13105,6,12),(5327,6,59),(6671,7,7),(13228,7,8),(12936,7,9),(13297,7,10),(12646,7,11),(12679,7,12),(6598,8,8),(12802,8,9),(13155,8,10),(12954,8,11),(12867,8,12),(6985,9,9),(13019,9,10),(12326,9,11),(13035,9,12),(6519,10,10),(12771,10,11),(12924,10,12),(7135,11,11),(13493,11,12),(6650,12,12),(79677,17,48),(61575,17,59),(20746,18,48),(7104,24,39),(23822,24,43),(0x45e9d,24,44),(0x1b3cf,24,51),(0x2b898,24,52),(54962,24,59),(0x6cc01,24,61),(0x4882c,25,35),(0x2052b,25,44),(55045,25,49),(0xf3cbe,25,51),(0xce0a1,25,61),(0x50821,26,48),(0x52bbd,26,51),(0x21212,30,35),(0xf7145,31,44),(0xa98b1,31,51),(50988,32,59),(0x133f36,35,35),(71700,35,39),(0x1f2a2c,35,48),(0x29283,35,50),(0x7049d,35,53),(0x4f9c2,35,55),(0x2640ba,35,58),(0x1c70d6,35,62),(0x1522ab,36,44),(92520,36,51),(0x1216dc,36,52),(0x7ea49,36,53),(0x3510d,36,54),(465,39,39),(287,39,52),(0xc08e6,43,50),(0x12d52b,44,52),(0x3bb48,44,53),(79362,44,57),(0x250df,44,61),(0x1ae2d0,47,52),(26480,47,53),(0x181099,47,56),(0xb3785,47,57),(0x25480,47,61),(0x285be,48,54),(0xd40ea,48,56),(0x5c6f6,48,57),(15513,48,58),(0x10c2d8,48,61),(0x247b95,49,55),(0x26b48,50,54),(0x1ac4cc,50,56),(0xbe043,50,59),(0x1c185c,50,61),(66397,51,53),(0x20870,51,57),(19406,51,58),(0x709e5,51,59),(0x1d0b60,51,61),(0x2e7f5,53,61),(0x7730c,54,58),(0x36e24,54,60),(0x8f8e7,55,56),(0x3a679,55,59),(0xf8a09,56,58),(0x8327b,58,59),(0x26960,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(564,![11,21,14,-1,13,-12,-8,-36,-21,11,-18,40,31]),(945,![8,40,-13,-35,-22,25,5,19,7,-12,-23,4,6]),(59223,![4,1,-4,1,3,3,-3,-2,-2,-2,1,-1,-2]),(873,![24,-10,-29,34,-26,-15,40,1,6,-32,-3,29,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9370

namespace W113Vega13.C00.N9371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18dae,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013c02]⟩,⟨2,84348,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013d020c04]⟩,⟨2,22434,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,60154,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013d02]⟩,⟨2,50731,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c02012f020304]⟩,⟨2,0x28614,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c020138020304]⟩,⟨2,99679,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,49843,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,18883,0x1210010001111,[.raw 2 0x1df7f55 8 0x132020c04013d02]⟩,⟨2,49788,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1380133012c06013d020304]⟩,⟨2,13722,0x120101111000,[.raw 2 0x37dd57f 25 0xf3d053205300f2c14240a2308200219141101380133012c06]⟩,⟨2,21536,0x111021000011,[.raw 2 0x357dff5 14 0x13d012e012c0601330224020306]⟩,⟨2,44798,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013c02]⟩,⟨2,45665,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12b02013d01330132022402030a]⟩,⟨2,23162,0x101201010011,[.raw 2 0x377ddf5 12 0x13a0201340133012c022408]⟩,⟨2,0x19c9b,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩,⟨2,42432,0x102101111000,[.raw 2 0x37dd57f 12 0x13d02030401380133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9371.length) := [(4546,0,0),(8970,0,1),(8883,0,2),(9110,0,3),(9042,0,4),(9051,0,5),(9023,0,6),(9052,0,7),(8994,0,8),(8835,0,9),(9031,0,10),(9013,0,11),(9076,0,12),(4384,1,1),(9173,1,2),(9082,1,3),(9066,1,4),(8715,1,5),(8897,1,6),(8804,1,7),(9012,1,8),(9491,1,9),(9283,1,10),(9169,1,11),(8720,1,12),(0x6f8b4,1,35),(0x16cbe8,1,56),(4688,2,2),(8795,2,3),(8859,2,4),(8672,2,5),(8914,2,6),(8897,2,7),(9065,2,8),(9592,2,9),(9140,2,10),(9202,2,11),(8741,2,12),(0x1e27af,2,59),(4550,3,3),(9062,3,4),(9325,3,5),(9093,3,6),(9198,3,7),(9004,3,8),(8439,3,9),(8807,3,10),(8893,3,11),(9318,3,12),(0x9e0c1,3,59),(4452,4,4),(9123,4,5),(8963,4,6),(8982,4,7),(9088,4,8),(9297,4,9),(8777,4,10),(9293,4,11),(8942,4,12),(4579,5,5),(8884,5,6),(8967,5,7),(9053,5,8),(9174,5,9),(8886,5,10),(9174,5,11),(8919,5,12),(4484,6,6),(8929,6,7),(9105,6,8),(9366,6,9),(9000,6,10),(9254,6,11),(8821,6,12),(0x880e0,6,44),(0xb2802,6,51),(59475,6,59),(4454,7,7),(9064,7,8),(9325,7,9),(9015,7,10),(9211,7,11),(8804,7,12),(4511,8,8),(8707,8,9),(9061,8,10),(8869,8,11),(9154,8,12),(3847,9,9),(9466,9,10),(7864,9,11),(9815,9,12),(4448,10,10),(9258,10,11),(8807,10,12),(4154,11,11),(9609,11,12),(4285,12,12),(0x33544,15,44),(40156,17,59),(1877,17,61),(54766,21,44),(0x28bf3,22,51),(60983,24,48),(62296,24,53),(0xa8198,25,35),(0x925c0,25,44),(0x3e89d,25,51),(33191,25,53),(8291,26,44),(0x93022,26,48),(0xb88ec,26,51),(0x3b31b,26,59),(0x1d939,26,61),(0x2aabc,30,44),(17932,30,51),(0x355a0,30,53),(0x11673e,31,44),(0x6f293,31,51),(21390,32,44),(169,33,59),(0x230286,35,36),(0x132212,35,44),(0xa7359,35,47),(0xa8400,35,50),(0x2c1e59,35,51),(0x110a13,35,55),(0x2c53f9,35,61),(0x260b47,36,51),(0x19221d,36,52),(0x17b358,36,56),(41152,39,51),(9690,39,53),(7966,39,57),(0x60d91,44,45),(0x3eac6,44,46),(0xefe69,44,51),(34083,44,53),(0x6e5af,45,59),(0x152821,47,52),(18028,47,53),(0x10ebe9,47,56),(0x2adc2,47,57),(0x86192,48,50),(0xaf272,48,52),(0x70a63,48,56),(0xcff84,48,57),(69729,50,51),(0x1012f8,50,52),(0xe21e6,50,56),(0x88387,50,59),(0x1db6b,53,57),(0x30a12,54,59),(0x269b77,55,56),(84434,55,59),(0x10f5ad,56,61),(0xe1f3e,57,61),(48849,58,60),(0xa65a3,58,61),(11543,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72492,![1,2,1,0,3,-1,-2,-4,-2,0,0,3,3]),(733,![6,40,-7,-25,-22,14,10,14,3,4,-34,13,6]),(67,![2,-10,-10,10,-7,-7,-9,-9,7,40,-9,28,-22]),(1591,![14,-18,-40,30,4,24,0,6,2,-23,-20,9,9]),(84707,![1,1,-3,-2,2,4,-1,-2,-2,2,1,-2,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9371

namespace W113Vega13.C00.N9373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,75249,0x1010010001112,[.raw 2 0x1df7f57 12 0x13d02013a01360135022308]⟩,⟨2,0x20a1e,0x110102001110,[.raw 2 0x35dff57 12 0x13c02013701360135022308]⟩,⟨2,0x365e7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,31313,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,17639,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013c02]⟩,⟨2,0x3876d,0x1010010201110,[.raw 2 0x1df7f57 20 0x13c0133012c022402230a013a01360135022308]⟩,⟨2,49097,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x22370,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013c02]⟩,⟨2,98924,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9373.length) := [(1087,0,0),(2757,0,1),(4174,0,2),(4168,0,3),(2243,0,4),(3221,0,5),(2357,0,6),(3619,0,7),(3015,0,8),(1592,0,9),(3398,0,10),(2656,0,11),(2825,0,12),(342,1,1),(2501,1,2),(4217,1,3),(2918,1,4),(2330,1,5),(2948,1,6),(3696,1,7),(3376,1,8),(3575,1,9),(3003,1,10),(3645,1,11),(2736,1,12),(0x2a06a7,1,51),(386,2,2),(1424,2,3),(3955,2,4),(3072,2,5),(3933,2,6),(2659,2,7),(3084,2,8),(4182,2,9),(2622,2,10),(2244,2,11),(2453,2,12),(389,3,3),(3919,3,4),(3566,3,5),(3787,3,6),(2145,3,7),(2568,3,8),(3366,3,9),(2714,3,10),(1668,3,11),(2569,3,12),(937,4,4),(3278,4,5),(2118,4,6),(3956,4,7),(3906,4,8),(1389,4,9),(2963,4,10),(2623,4,11),(3272,4,12),(1249,5,5),(2668,5,6),(2782,5,7),(2799,5,8),(2919,5,9),(2540,5,10),(3556,5,11),(3414,5,12),(1053,6,6),(3392,6,7),(3712,6,8),(2187,6,9),(2557,6,10),(3573,6,11),(3782,6,12),(804,7,7),(1614,7,8),(3649,7,9),(2863,7,10),(3125,7,11),(2928,7,12),(0x32e23,7,53),(387,8,8),(4017,8,9),(3708,8,10),(3168,8,11),(2016,8,12),(1255,9,9),(2884,9,10),(3466,9,11),(3521,9,12),(1021,10,10),(3394,10,11),(3915,10,12),(1005,11,11),(2109,11,12),(775,12,12),(25837,16,51),(83257,18,48),(33020,20,51),(13394,22,48),(0x521af,23,53),(0x2762e4,24,35),(0x65e32,24,44),(0x815db,24,48),(0x83e47,24,49),(0xd3039,24,53),(0xfb639,24,54),(0xfa1bb,25,35),(0x45a76,25,44),(0xb87d1,25,53),(0x32940,25,61),(0x79bc7,26,48),(0x16eb98,26,51),(36434,27,53),(0x84400,30,35),(0xb3321,30,44),(24510,30,53),(0x45a1c,31,51),(0x8b3fe,32,44),(0x4f089,32,53),(13060,33,51),(0xaa758,34,35),(27403,34,55),(0x10f30b,34,58),(0x1ae575,35,44),(0x2d0501,35,47),(0x2a43b8,35,48),(0x1bc37,35,58),(0x1ff666,36,44),(0x2727c6,36,51),(0x4f206,36,53),(0x720495,36,60),(0x2acb4,36,61),(0xa73b5,43,47),(0x17df1f,44,50),(0x5dec0,44,60),(0x34baf1,44,61),(0xd6021,46,53),(0x18fd01,47,51),(66295,47,53),(0x115a4e,47,54),(0xefa58,47,56),(0xa4ce9,47,61),(81369,48,52),(0x26d0e,48,54),(0x8bfa5,48,56),(0x1fa39,48,57),(0xa4f68,48,60),(0x49a7b,48,61),(0x177378,49,55),(0x188cdd,50,52),(0x4090f,50,54),(0x1bdc1f,50,56),(0x5a7ae,50,57),(0x159590,50,59),(0x2b00f,50,60),(0x74047,50,61),(0x65e1b,51,56),(0x1985b7,51,59),(0x252ca0,51,60),(0x236bc5,51,61),(0x3c4da,53,53),(0x1cc05,53,58),(87103,54,54),(0x5be72,55,56),(483,55,59),(0xfec47,56,58),(0x1a842,58,59),(0x222aca,58,61),(0x222912,60,60),(0xddb71,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(405,![16,33,20,-5,15,-18,-16,-37,-16,-4,-27,31,40]),(1045,![4,-40,-1,28,16,-18,3,-5,-19,18,3,24,-4]),(2651,![26,-9,-1,15,21,9,-6,0,-11,-40,-3,-23,1]),(1021,![22,-20,-33,-10,3,-8,-4,12,40,6,-29,4,22]),(2240,![26,11,-36,-40,32,5,28,-26,-27,31,4,-16,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9373

namespace W113Vega13.C00.N9374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xff85c79e0,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013d02]⟩,⟨2,0x3c81c8ec0,0x1210010001111,[.raw 2 0x1df7f55 8 0x132020c04013d02]⟩,⟨2,0x57c1804e4,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013d020c04]⟩,⟨2,0x3ae030324,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x151da43b34,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x18427e7800,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013c02]⟩,⟨2,0x1ba02dfe70,0x110101001120,[.raw 2 0x35ddf5f 8 0x13c020137022204]⟩,⟨2,0xa45a79f0,0x110102001110,[.raw 2 0x35dff57 12 0x13c02013701360135022308]⟩,⟨2,0xb9f834218,0x120101111000,[.raw 2 0x37dd57f 25 0xf3d053205300f2c14240a2308200219141101380133012c06]⟩,⟨2,0x502ab98c4,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013c02]⟩,⟨2,0x6d9756698,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1380133012c06013d020304]⟩,⟨2,0x190636320,0x111021000011,[.raw 2 0x357dff5 14 0x13d012e012c0601330224020306]⟩,⟨2,0x740aee84c,0x102101111000,[.raw 2 0x37dd57f 12 0x13d02030401380133012c06]⟩,⟨2,0x350464a4,0x101101010021,[.raw 2 0x375ddfd 14 0x13a02013c0133012c022402230a]⟩,⟨2,0x14c608ab78,0x1010210101100,[.raw 2 0x1df775f 12 0x1340133012c022408013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9374.length) := [(0x3018ed5b50,17,48),(0x4008943bb0,18,34),(0x110035da20,21,36),(0x1dc11c3746,21,51),(0x2ef58b8e80,22,36),(0x2880f013bc,22,44),(0x21aea569e4,22,50),(0xbc3324d980,22,51),(0x30fe8de684,22,61),(0x399132abc,23,53),(0x2723ff5a24,24,35),(0x37d7e7dd1c,24,44),(0x12f84231a4,24,48),(0x42f40ac1b6,24,51),(0x1bd83bafb2,24,53),(0x22bfeb0154,24,61),(0x877faa698,25,53),(0x9e583f858,25,61),(0xbc69f8a838,26,34),(0xecd52dbb4,26,44),(0x57e5110fac,26,48),(0x1a650c056,26,51),(0x43aaf7c7fc,30,35),(0x94f2f83e14,31,44),(0x4b2f2fc77a,31,51),(0x31bae983a6,31,53),(0x3482f2a1a0,32,44),(0xbe2a65674,32,48),(0x5aff6964,33,48),(0x3a279138d4,33,51),(0xd781d176a4,34,55),(0x7c066b2fa6,35,47),(0xd2d6beb780,35,61),(0x7987bd5988,36,36),(0x2c5c1e47f8,36,44),(0x1e370b9cd0,36,51),(0x425d41acacc,36,52),(0xed7cce2164,36,54),(0x898e812b18,36,56),(0x2370df272a4,36,60),(0xc87b485b90,43,43),(0x855db16704,43,53),(0x7934bd5bca,44,50),(0x12e80c3616c,44,52),(0x69da8ec396,44,54),(0x96df316fca,45,48),(0x477ed4c8a1,46,53),(0x209c0befca,47,60),(0xff8d9f21c,48,48),(0x54c0b2caf4,48,50),(0xe16a98467,48,51),(0x7643258000,48,60),(0x1118b3b1b2,50,50),(0x146229315c0,50,52),(0x8f76456658,50,54),(0x6a449501a6,50,56),(0x4e3e2d86c4,50,59),(0x9e42b53750,51,52),(0x4de3ce64a,51,57),(0xee0714fc6c,51,60),(0x9272a7cb5,52,52),(0x772ef18aec,52,54),(0xf339272554,52,60),(0xc27fabac9c,52,61),(0x98283d2e15,53,53),(0x31d36dcffe,53,54),(0x1d1e8bb36c,53,55),(0x3ce0fa759a,53,61),(0x2db714d54f,54,54),(0x8a769ab360,54,61),(0xebf9192acc,55,56),(0x1403c31e84,56,58),(0x260614badc,56,61),(0xf137b5224,57,61),(0x70a6c53a66,59,60),(0x704546dc81,60,60),(0x99b2eaaec4,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9374

namespace W113Vega13.C00.N9376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3b1ac,0x110020001111,[.raw 2 0x35fff55 29 0x132022838053737361e350f3305301e2f012728241619041306114b19]⟩,⟨2,0x440f6,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380205370f330a2e14240a21061d021502130a0c1e13]⟩,⟨2,14816,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138021933232e012a012946240a21141f0e1b7811]⟩,⟨2,53780,0x110101020111,[.raw 2 0x35ddfd5 23 0x5370f330a2e14240a21061d021502130a0c1e13013802]⟩,⟨2,0x1e933,0x110121000111,[.raw 2 0x35ddfd5 21 0x1933232e012a012946240a21141f0e1b7811013802]⟩,⟨2,57249,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b0205380a3705330a2204210220021d020f1411]⟩,⟨2,0x37ad7,0x120100111100,[.raw 2 0x37df55f 21 0x5380a3705330a2204210220021d020f1411012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9376.length) := [(4164,0,0),(0x1f4af3,0,1),(8657,0,2),(8488,0,3),(8425,0,4),(8631,0,5),(8809,0,6),(8784,0,7),(8895,0,8),(8798,0,9),(8759,0,10),(8166,0,11),(8620,0,12),(0x204f7,0,49),(0x13417e,0,56),(4334,1,1),(0x60a948,1,2),(8591,1,3),(8504,1,4),(8724,1,5),(8888,1,6),(8721,1,7),(8691,1,8),(8591,1,9),(8610,1,10),(8458,1,11),(8580,1,12),(0x450b7,1,19),(0xb5a2b,1,25),(0x47f4f,1,33),(0xad221,1,35),(0x18adb5,1,46),(0x2f4e72,1,51),(4496,2,2),(8215,2,3),(8724,2,4),(8707,2,5),(8618,2,6),(8244,2,7),(8736,2,8),(8728,2,9),(8690,2,10),(8517,2,11),(9006,2,12),(0x10e365,2,49),(4537,3,3),(8503,3,4),(8596,3,5),(8935,3,6),(9163,3,7),(8543,3,8),(8453,3,9),(8505,3,10),(8662,3,11),(8133,3,12),(0x5cf20,3,25),(0x36b392,3,48),(0x6b893,3,51),(0x31068,3,53),(4287,4,4),(8672,4,5),(8720,4,6),(8645,4,7),(8812,4,8),(8699,4,9),(8714,4,10),(8293,4,11),(8651,4,12),(4354,5,5),(8698,5,6),(8576,5,7),(8617,5,8),(8538,5,9),(8593,5,10),(8655,5,11),(8601,5,12),(4318,6,6),(8659,6,7),(8285,6,8),(8302,6,9),(8376,6,10),(9133,6,11),(8465,6,12),(4497,7,7),(8301,7,8),(8347,7,9),(8402,7,10),(9028,7,11),(8183,7,12),(0x112fb8,7,55),(4262,8,8),(8652,8,9),(8621,8,10),(8954,8,11),(8890,8,12),(4393,9,9),(8735,9,10),(8663,9,11),(8889,9,12),(4338,10,10),(8747,10,11),(8866,10,12),(4038,11,11),(8320,11,12),(4528,12,12),(0x2dcb79,12,49),(0x1877e,14,49),(33395,15,55),(37740,17,25),(0x18e3d,17,36),(0x542ae,17,43),(0x694e8,17,47),(0x9f1dc,17,51),(0x1beac,18,25),(15721,18,48),(0x49347,19,33),(28098,19,54),(0x3a70a,19,55),(18707,21,36),(0x3f151,21,49),(0x3607d,23,36),(0x28f7a,23,55),(0x2351e,24,36),(18837,24,43),(0x32fca,24,51),(0x98bcf,24,55),(42422,25,25),(0x5c386,25,26),(0x191752,25,36),(53292,25,44),(0xb803f,25,54),(0x593e3,25,55),(0x79fa9,25,56),(0x5dbd2,26,47),(0x5dda7,26,48),(0xf2ceb,26,55),(0xbef27,26,56),(64265,27,55),(0x254f6,29,33),(51496,30,55),(0xd1d30,32,55),(0x55047,33,48),(0xeac60,33,55),(2797,36,38),(80945,36,39),(0x1246d4,36,48),(0x11c87c,36,51),(0x579f0,36,52),(0x1354a0,36,54),(0xa4815,36,55),(0xac2f7,36,56),(2276,39,51),(40429,41,55),(0xb148c,43,44),(19845,43,49),(0xa6b1f,44,46),(0xc5390,44,47),(58816,44,48),(0xaa872,44,51),(0x116658,44,53),(0x1b1c5,44,56),(0x224fa,45,56),(0x1b670,48,54),(0xeccd1,49,49),(0x6a9be,49,51),(0x2f5cf,49,54),(0x12a4a3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51441,![3,1,0,1,2,0,-3,-2,-2,-1,-1,4,1]),(1246,![26,12,0,9,17,-1,-25,-15,-23,-9,-11,40,8]),(19608,![0,0,3,-4,1,0,-2,-4,2,2,2,-1,4]),(266,![4,-2,31,-40,7,0,-19,-40,16,20,16,-14,40]),(48061,![1,-2,1,0,-4,-1,2,2,-1,-1,0,2,3]),(568,![11,-34,-36,11,-2,-24,-40,8,8,28,16,-5,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9376

namespace W113Vega13.C00.N9379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xaf2d8060f9c71b5619a,0x110101001210,[.raw 2 0x35ddf77 10 0x13a0201380133012d06]⟩,⟨2,0x99407a5a3c68da7d9be,0x120101001110,[.raw 2 0x37ddf57 23 0x13a021e391e361e331e30052b012946220c190a163c13]⟩,⟨2,0xd663e1ccb5fc097965e,0x110102001110,[.raw 2 0x35dff57 28 0x13a02413928360a35233441331e30052b012a44190a170e1201a517]⟩,⟨2,0x1bd6f70aff5bf01f5410,0x1020010101110,[.raw 2 0x1ff7757 42 0x13a0133012c022402230a01e139193801e13601af333230322f042a03280326142001d21d5a1205bc19]⟩,⟨2,0x5434ffa5d234eeb1642,0x1001012110001,[.raw 2 0x1f775fd 28 0x413928360a35233441331e30052b012a44190a170e1201a517013a02]⟩,⟨2,0xe24637116e93a7e34ca,0x1021010110001,[.raw 2 0x1f775fd 23 0x1e391e361e331e30052b012946220c190a163c13013a02]⟩,⟨2,0x166b4d264075cd0a22b0,0x120010001101,[.raw 2 0x37f7f5d 29 0x139020a3a053814370a360f330f30052c021d0c190414021314011419]⟩,⟨2,0x1304cf3eaf46b11d6f2e,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x10be3e7d2273254f5ca,0x1002010111100,[.raw 2 0x1ff755f 10 0x13a0133012d06013102]⟩,⟨2,0x1185bbac2056ead752ac,0x110101000211,[.raw 2 0x35ddff5 10 0x13802013a0133012d06]⟩,⟨2,0x3478109741cda65df5c,0x112101001011,[.raw 2 0x35ddf75 10 0x13a0131012d06013302]⟩,⟨2,0x8511fac73f722b796c2,0x112101000011,[.raw 2 0x35ddff5 10 0x13102013a0133012d06]⟩,⟨2,0x28f528a7fc3bda6c7fe,0x120100111100,[.raw 2 0x37df55f 23 0x537053305320530142202210420021d02181413012b02]⟩,⟨2,0xac1905cad947559cdea,0x120100101100,[.raw 2 0x37df75f 29 0x137020a360f330530052f0f2c0f2b082102200a190214020f060d2d19]⟩,⟨2,0x777aae3d9eb345a9f5e,0x1110120001100,[.raw 2 0x15dff5f 32 0x13a01390135023301310130012c02240211053a05390537021d06190218050d]⟩,⟨2,0x1750de9363284a1de2,0x121101010001,[.raw 2 0x375ddfd 42 0x1e139193801e13601af333230322f042a03280326142001d21d5a1205bc19013a0133012c022402230a]⟩,⟨2,0xd97e86baf6d116efbe6,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020537053305320530142202210420021d02181413]⟩,⟨2,0x327c6e080fde3308d5e,0x1100120101100,[.raw 2 0x17df75f 27 0x13502193a14390f3705360f3305300a2c0a24081d121904180f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9379.length) := [(0x4c24a81199459ce2e44c,12,16),(0x4d00f6625a8bb1cefa2,13,58),(0x9e2cf88a409be7436e0,14,19),(0x1815a4009b05ab323b4c,14,29),(0x23d64395bf1212b731f6,14,44),(0x254e99c190a15e99a00c,14,50),(0xa6811c4773b2b89ab86,14,53),(0x2716345a8572a393a2a8,14,58),(0x39f52d999a5321377e4,16,26),(0x23f093fc2dfc6fc781dc,16,56),(0x230c6e32b9466fc94c50,17,29),(0x143be82b2c4a03dad40a,18,44),(0x33327dd4c96adaa218d8,18,53),(0xd9b320659a34ecc4cc4,19,25),(0x1be6451ea2ebc62b74,19,26),(0x30c04b1d706369455d3a,19,51),(0x90dc94472589e1d5744,20,25),(0x5669f898861851a76610,20,51),(0x2a9a224d72b932bda8e8,20,57),(0x1aaf4486bf2db19e8a08,21,25),(0x2239cfad7bc057d04e9c,21,36),(0xf2fb347182b66d481f8,21,53),(0xe7efe6a16bbabd3186e,22,50),(0x1e04c54419ce1a64b67a,23,54),(0x1f60f1332af343dc486,24,39),(0x1b3546c6838aa5e9736,24,40),(0x89b25b4ab118f5067b0,24,48),(0xaae9e985f85234ee0ce,24,54),(0x2367db50973b698f8e6c,24,57),(0x12bd52501ecb26dcbd24,25,25),(0xc8deba61bf2ea8bda0,25,39),(0xea3b52d3822f533b9c,25,42),(0x4e4e3ca06c3a2135cb4,25,43),(0xeebd62eff9a7873486e,25,54),(0x66bea939db3851c1544,26,29),(0x2c8f805d1b7a682e72fe,26,44),(0x44c27ec32a256c5c9d88,26,48),(0xa025e569effe8cbfd2fa,26,51),(0x47773f8afa188f619f60,26,55),(0x615e50f835c5af2cf7a,27,44),(0xd1e1d69b1a2128aa01c,27,51),(0xa493be2f9e7a171134,29,29),(0x108ca3a494984c606ab8,29,33),(0x63f9a22b9a0c7a641c92,29,54),(0x5243d8165bfb28536372,29,57),(0x8112a88522c2083fd1e,30,51),(0x11d19943c30c8cf5460c,30,54),(0x382431043184e50565a4,30,55),(0xa44e8e68937cbb49826,31,55),(0x2a9184045f435e71416c,32,55),(0x7604450f820c8d1e39e,33,48),(0x333cc722d40e0d2e04e8,33,50),(0x51179fa5dd8035b5356,36,38),(0x324768076336af39242,36,40),(0x413d523adf81ce56fb9,38,53),(0x1c6486a15a24315e9e5,38,55),(0x3aaaa1659959635d37b,38,58),(0x2419583c3fc9ec9cf37,39,44),(0xa173224fb938cd177f,39,51),(0x4686c129897cac93a02,39,54),(0x33de3530f657c234f7,39,57),(0x53c9c0ba25d2206c9b6,39,58),(0x5193eadbe728a6c172a,40,44),(0x141aca93d173ee69c7e,40,53),(0x42f53dad913f7af578f,40,54),(0x4b7e2305d37a3aafdfa,40,55),(0x1f9d028d3333d891803,40,57),(0x405624e4038b7c64,41,44),(0x29a1440fa57147f195b,42,44),(0x35e05696b9ef970b795,42,53),(0x20ef4ac67b64b6b7545,42,57),(0x5140ca21d9ec3ff7bfb,42,58),(0x5dab18bb3940084b3486,47,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9379

namespace W113Vega13.C00.N9380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x448133ecac60,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013a02]⟩,⟨2,0x59b0aa7173f0,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x1f7f9ea45e30,0x1001010210001,[.raw 2 0x1f77dfd 8 0x13a020134020104]⟩,⟨2,0x516a0ce21e48,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020537053305320530142202210420021d02181413]⟩,⟨2,0x12e3aff609a0,0x110020001101,[.raw 2 0x35fff5d 28 0x139021e301e2f0527782402210c20321d64193e180e10320101d717]⟩,⟨2,0xafeaafcb998,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020304013102]⟩,⟨2,0x42a6ab466380,0x110121001110,[.raw 2 0x35ddf57 8 0x12f020304013a02]⟩,⟨2,0xad182d0f0bc,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x2c5a9177a50,0x1001010210011,[.raw 2 0x1f77df5 8 0x13a020104013402]⟩,⟨2,0x61f37991f14,0x120100101100,[.raw 2 0x37df75f 29 0x137020a360f330530052f0f2c0f2b082102200a190214020f060d2d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9380.length) := [(0x15fcdab20e570,1,14),(0x5131f4219b80,1,17),(0x2328d454e0d20,1,33),(0x72b0ff3e4c2f0,1,35),(0x7a4b923fae50,1,48),(0xc5aeb35d5728,1,50),(0x3ccc87ecd9ad0,1,51),(0x162bec72890a8,1,56),(0xdaff4b9177a8,1,57),(0xa8b8fc1d4a30,3,29),(0x170a777c518,3,39),(0x1807b8fc4be18,3,48),(0x15cd51c6087f0,3,53),(0x456a8bdc9110,11,35),(0x21e8e710907c,13,44),(0x70b3680592cc,14,44),(0x82277d8b087c,15,44),(0x143ddce34f76,15,55),(0x7b08c2f30700,17,29),(0x4959ac23ba3c,17,44),(0x38ae9484a4d8,17,47),(0x2961a62b8488,17,48),(0x6a76af3efb08,17,51),(0xd8e6fd9157e0,17,53),(0x8cefcaa97f8,18,48),(0x7d4d21c02510,19,35),(0x2ecc38de442c,19,44),(0x520e8b5a5460,19,51),(0x9039f2eaeb8,19,57),(0x19fb3272c400,24,24),(0xdd4d324ec0,24,29),(0x20d271aedc0,24,39),(0x1da808ff535c,24,44),(0xcab3b8bd95ac,24,55),(0x42b167022380,25,25),(0x258fb63af6e0,25,29),(0x33c9b0fe1610,25,35),(0x5c6baf555bf0,25,48),(0x1ba88d20d69c2,25,55),(0x545679f790e4,26,44),(0x39e204067348,26,48),(0x36fbdaa2f848,26,51),(0x22c5580f8e7c,27,44),(0x980c503714b0,29,35),(0x6fa9ec981380,29,52),(0x78db1b391d8,29,54),(0x1a759206a50,29,55),(0x1fd6bb5c1690,29,57),(0xb2194c5b122a,31,55),(0x1691bbefabc86,32,55),(0x2b74b77455ac,33,44),(0x76d6c54f1d30,33,48),(0x6cdbc514588,33,53),(0x78cfb393971a,33,55),(0x4ccabe8f7110,34,35),(0x29a2e208ff6e8,35,51),(0x978c2b4a3540,35,53),(0x1ff081466c48,36,39),(0x645cf6a7e498,36,48),(0x233b1e2c02c8,36,54),(0x19b0987638198,36,56),(0xce1f7ee5ec,39,39),(0x3e72ccc5134,39,53),(0x6128df0e60f,40,55),(0x277c247db4bc8,43,49),(0xc3bcee000270,44,51),(0xf1e2bd665fac,44,53),(0x4a39ed8cc6ea,44,57),(0x2056115dce862,44,58),(0x12621f24e6a48,47,49),(0x3373287edd84,48,54),(0xc24afac98cc9,48,55),(0x35b700754bc,48,56),(0x29988c54b4f8,49,57),(0x26c3ea2909a8,50,50),(0x8968ac5cc440,50,51),(0x245431741bd5f,50,55),(0xaad2ccb43da0,51,51),(0x2e61bbf1dfc68,53,56),(0x138d2f47223a0,53,57),(0x4d65a5f632b5,55,57),(0xb6b031fb11c8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9380

namespace W113Vega13.C00.N9384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,84442,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x1a1f0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,99743,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,99137,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x33fbe,0x110020001111,[.raw 2 0x35fff55 21 0x13202233c053a23390533012646240a190c184111]⟩,⟨2,0x20ac7,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1330224020306013c020104]⟩,⟨2,50358,0x111021000011,[.raw 2 0x357dff5 12 0x13c02010401330224020306]⟩,⟨2,79638,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,21540,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020537053305320530142202210420021d02181413]⟩,⟨2,0x1b31f,0x120100101100,[.raw 2 0x37df75f 27 0x13702193b0a3a053919360533052f042102200a190614120d4117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9384.length) := [(8060,0,0),(17795,0,1),(17827,0,2),(17903,0,3),(16064,0,4),(17910,0,5),(17967,0,6),(18023,0,7),(18026,0,8),(17913,0,9),(17837,0,10),(17709,0,11),(17763,0,12),(8532,1,1),(17204,1,2),(17478,1,3),(17493,1,4),(17461,1,5),(17686,1,6),(17982,1,7),(17829,1,8),(17440,1,9),(17252,1,10),(16836,1,11),(16918,1,12),(0xdb4f0,1,56),(8655,2,2),(17446,2,3),(17646,2,4),(17429,2,5),(17581,2,6),(17733,2,7),(17633,2,8),(17428,2,9),(17320,2,10),(17099,2,11),(17136,2,12),(0x5a2fc,2,44),(0x40e6d4,2,57),(8696,3,3),(17916,3,4),(17387,3,5),(17367,3,6),(17293,3,7),(17318,3,8),(17381,3,9),(17430,3,10),(17497,3,11),(17494,3,12),(0x2b1308,3,25),(0x76637,3,36),(0x56943b,3,48),(0x2abc7b,3,51),(0xfffee,3,55),(7839,4,4),(17947,4,5),(18285,4,6),(18548,4,7),(18375,4,8),(17992,4,9),(17717,4,10),(17271,4,11),(17354,4,12),(8689,5,5),(17360,5,6),(17304,5,7),(17302,5,8),(17387,5,9),(17437,5,10),(17526,5,11),(17491,5,12),(8534,6,6),(16893,6,7),(17006,6,8),(17311,6,9),(17512,6,10),(17872,6,11),(17835,6,12),(8183,7,7),(16678,7,8),(17293,7,9),(17664,7,10),(18379,7,11),(18197,7,12),(8414,8,8),(17319,8,9),(17583,8,10),(18094,8,11),(17997,8,12),(8686,9,9),(17444,9,10),(17517,9,11),(17460,9,12),(8665,10,10),(17134,10,11),(17194,10,12),(8236,11,11),(16681,11,12),(8360,12,12),(0x2f9bd,15,55),(9624,15,57),(32041,17,29),(95445,17,36),(0x2f727,17,44),(0x72035,17,47),(0x1f66e,17,48),(0x5990b,17,50),(0x22ae4,17,55),(8237,18,48),(41636,23,57),(0x46fc7,24,51),(0xa304a,24,55),(0x3c20c,24,57),(0x343e7,24,58),(0x41868,25,35),(0x42539,25,57),(0x20c17,25,58),(0x1f968,26,44),(82038,26,48),(0x2fa08,26,55),(21298,28,55),(47596,29,53),(0x7ba21,29,59),(0x5e345,30,55),(76255,31,55),(94353,32,57),(93358,33,44),(65540,33,48),(63837,33,53),(0x82a19,33,55),(28479,33,57),(0x72cec,34,59),(0x5f0d2,35,36),(23066,35,39),(0xebf12,35,44),(0x84b96,35,49),(65143,35,53),(9179,35,60),(0x1e59ce,36,54),(0x21a4e1,36,57),(0x161261,36,59),(26476,38,55),(493,39,39),(17367,39,49),(14500,39,50),(0x317d8,44,45),(0x33230,44,51),(0x770f9,44,54),(0xeb204,44,58),(0xa804d,44,59),(0x59516,44,60),(0xd4d17,45,55),(0x4fd6f,47,56),(0x2ad7a,47,57),(0x1b5372,47,59),(0x9ab3e,48,54),(0x275c5,48,56),(0x1fcd0,48,59),(0x3ce32,49,60),(0xafb0e,50,59),(0x8affc,51,54),(0xba688,51,57),(0x57c88,51,58),(0xf1d50,51,59),(1435,53,54),(0xe18d8,53,59),(0xc7ad1,54,57),(0x16194c,56,60),(0x2e906,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1131,![6,23,13,-4,27,-4,-21,-40,-29,-4,10,37,32]),(48346,![1,0,1,-3,-4,0,2,-1,0,-1,1,0,3]),(68502,![3,0,-3,1,0,3,1,-1,-1,-4,0,-1,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9384

namespace W113Vega13.C00.N9386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x47e211c6289e80d090514,0x110020000111,[.raw 2 0x35fffd5 23 0x13d021e3a143001270a24081e0a1d0819121812175f13]⟩,⟨2,0xdca1f0d2dddbef980b430,0x120010000111,[.raw 2 0x37f7fd5 33 0x13d026e3a01a0393c3701873601a030012801261e200a1c4a1614140a1202d919]⟩,⟨2,0x9b0f06a7e90204d414e52,0x1001010121100,[.raw 2 0x1f7775f 21 0x133020304053d053705300a240221041d04190f0f]⟩,⟨2,0x68b3baf822da42068c5a4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x67f1de5e8281b09f0653c,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x44de1b642a5db3e02c5b0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1b61f2b410f4fa08b8322,0x110101001211,[.raw 2 0x35ddf75 8 0x138020304013302]⟩,⟨2,0x59e44525aecb0b01bce4c,0x110101020011,[.raw 2 0x35ddff5 21 0x53d053705300a240221041d04190f0f0133020304]⟩,⟨2,0x496f0bfa601b7abcd0676,0x1000120111100,[.raw 2 0x1fdf55f 31 0x53d053c053b0a3a05350a33052d28240221022006182317013d013a013106]⟩,⟨2,0xc3c73370a28d19da89f0,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x83f35f6253accdf698fdc,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053c0a3705330532052d0420041d020f1411]⟩,⟨2,0x3ce86b1fbeed61faa6848,0x120100101100,[.raw 2 0x37df75f 27 0x13702193b0a3a053919360533052f042102200a190614120d4117]⟩,⟨2,0x93e004e03cd53feded358,0x1020010101110,[.raw 2 0x1ff7757 37 0x13d013b013a013901370a2d3d0a3a05372d3605350533053105300126101d0e1202115019]⟩,⟨2,0xaa1e2695babffc60a440,0x120100111100,[.raw 2 0x37df55f 21 0x53c0a3705330532052d0420041d020f1411012b02]⟩,⟨2,0x2dc9bbe5e51748ae0d6ce,0x1001010210011,[.raw 2 0x1f77df5 23 0x53d053c05350533052d052c0a22041d06191413013402]⟩,⟨2,0x28b85122bdc325272f95a,0x1021010100100,[.raw 2 0x1f777df 25 0x1370133012b060537053205300a240221041d041914030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9386.length) := [(0x1a7575b9699706c0aed54,13,44),(0x2cdc9a986926b0bd2bce8,13,49),(0xa4858a94f8366a9b2e9e,14,39),(0x16024fce5a69ef9dc59b3a,14,44),(0x202ce32230d380441e634,14,49),(0x8f16df0d13fdd660cb5d6,14,57),(0xa7bd146f4212514a0540a,14,61),(0xa426319b213db4f6a348e,15,60),(0x149b7c58a4ff27e88249a0,16,59),(0x52f708d75e4b7cb2f2014,17,19),(0x19d727e1bfda1d122cb6a,17,39),(0xd9ad12ccaec1b355ae08,17,48),(0x657503811e4520ab2a10a,17,57),(0x44e0d2fd737962a884790,17,60),(0x290d540e866dc9f32d82d8,17,61),(0x1eaf2c9e4a3f4919cfc68,18,25),(0x1097b03229e7548ea71c04,18,48),(0x3318928d12c873c3e72c,19,25),(0x19faee9ffa8db651dbe9fc,19,35),(0x77fb24e9b7e69349dc9c2,20,58),(0x36b18eb3781c64185e34,21,29),(0x3ddde6871530b159573e4,21,36),(0x16ffdf5de2163b3afa62e,21,44),(0x1262f140fe09b01397cdbe,21,53),(0x6ffd8d10d27c8c4073a06,21,58),(0x73fb619983de42848e02e,21,60),(0xdd21a317b8f3e1ebd5e24,22,25),(0x3b650626d04bfa5b7f9b0,22,48),(0x8174147df39f2bc67023a,22,58),(0x17eb6ec8f699f68b11900c,22,61),(0x7cbcc161edcc2036e1f6a,23,54),(0x16ec7ad621a45dfba6a04a,23,58),(0xc27dca7a3490ca22d90e4,24,24),(0xed5fd8bd1a0e2d19dfa8,24,39),(0xc088881ca0ab1d50821f2,24,51),(0x1b328535798f470c83a7c,24,54),(0x76617e479f3457e6bb166,24,55),(0x1300076efa10679314fe4,25,25),(0x606b094d54f9140384490,25,26),(0x65a1938371041a04c536c,25,33),(0x1c3cd249ddc9e0997340c,25,39),(0x16fe60fb31e4ec8ed7fd40,26,35),(0x2123157368b2db47779ce0,26,48),(0x5a7dc3e3da7583363ae6a,26,60),(0x1cb845875a5ad3fe1e7a20,26,61),(0x545bbf55294476409cc50,29,35),(0x15645869c3f32250d64a24,29,43),(0xb1d9776a69436091295fc,29,49),(0x59c5669b189fd1cdcc998,29,52),(0x3e30b39c2ee9d568b530,29,54),(0x96719d24cde2e10e99d58,29,56),(0x14a266ed29d18d837e6316,30,52),(0xb78b2e3685e1ee15d9a04,30,54),(0x1b31d9799a599c9b935b22,30,55),(0xce35ca9da7c2968cbb95a,30,59),(0x30bac4805282d967ab14e,31,43),(0x7a86a6c1f53b2a1d431ac,31,55),(0x4fcbb22b7c38e29308088,32,55),(0x13b16b1202278cf0aecca,32,60),(0x67859069c1bda1514ad18,33,35),(0x1b8e99747306ccefe18fe6,33,48),(0x20d8cc69e2d4268d8ea95,38,55),(0x84820aab87198ac33dee,38,60),(0x2e7ce985ce6cfb2e07dd,39,43),(0x187f1102ef53379956950,39,47),(0x2f0a598512bf12395548a,39,51),(0xb780ab94a1fe5ec6f099,39,53),(0x324e0be2cf608e04562fd,39,56),(0x24bd4b14c86586c4cab2e,39,59),(0x1dd9fbed26c60cde325f1,40,44),(0x16caa875b27fa53207734,40,55),(0x9c9d1811584937c654b7,40,58),(0x112e13f8f176c7fcc7d0d,42,44),(0x16531ef96297d033f67a,42,58),(0x270d2a5b0d1de0ee9e70ba,47,54),(0x9f6e0c7aeef4239ddda6b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9386

namespace W113Vega13.C00.N9387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2a137,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,53795,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x32eed,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013d02]⟩,⟨2,1714,0x110010001211,[.raw 2 0x35f7f75 10 0x13202013d0138013306]⟩,⟨2,98123,0x1000210111100,[.raw 2 0x1ff755f 27 0x53c053b0a3a05350f330532052d32240221022006182817013102]⟩,⟨2,95795,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,86787,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,90195,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x20626,0x120100101100,[.raw 2 0x37df75f 27 0x13702193b0a3a053919360533052f042102200a190614120d4117]⟩,⟨2,59982,0x120100111100,[.raw 2 0x37df55f 21 0x53c0a3705330532052d0420041d020f1411012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9387.length) := [(732,0,0),(1930,0,1),(2152,0,2),(1181,0,3),(2793,0,4),(515,0,5),(1219,0,6),(1209,0,7),(1605,0,8),(2217,0,9),(1440,0,10),(1436,0,11),(1152,0,12),(640,1,1),(1044,1,2),(1737,1,3),(1261,1,4),(2007,1,5),(1789,1,6),(1629,1,7),(1555,1,8),(1077,1,9),(1632,1,10),(1594,1,11),(1666,1,12),(554,2,2),(1790,2,3),(1625,2,4),(2589,2,5),(1295,2,6),(1699,2,7),(973,2,8),(859,2,9),(1574,2,10),(1190,2,11),(1642,2,12),(726,3,3),(696,3,4),(1596,3,5),(1888,3,6),(1832,3,7),(1991,3,8),(1824,3,9),(1498,3,10),(1930,3,11),(1903,3,12),(0x15031d,3,25),(0x2b1a8d,3,48),(0x817c7,3,51),(0xac3a4,3,53),(0xbb1e1,3,55),(802,4,4),(1903,4,5),(1150,4,6),(1592,4,7),(1317,4,8),(1316,4,9),(953,4,10),(1379,4,11),(1663,4,12),(0xc4d40,4,55),(856,5,5),(916,5,6),(1755,5,7),(1257,5,8),(2311,5,9),(1602,5,10),(1248,5,11),(1578,5,12),(1143,6,6),(1486,6,7),(2166,6,8),(1682,6,9),(1827,6,10),(2053,6,11),(1599,6,12),(808,7,7),(1467,7,8),(1670,7,9),(1711,7,10),(1459,7,11),(1603,7,12),(951,8,8),(1331,8,9),(1854,8,10),(1886,8,11),(1572,8,12),(410,9,9),(1639,9,10),(1461,9,11),(1673,9,12),(776,10,10),(1834,10,11),(1760,10,12),(923,11,11),(1532,11,12),(773,12,12),(0x1e712,13,44),(78006,15,55),(0x3ea80,17,29),(0x62c7a,17,47),(0x72553,17,48),(0x816cb,17,50),(0x3b75e,17,51),(0x6b000,17,55),(0x5e6bb,17,57),(0x79dfc,19,50),(0x19f53,20,44),(93826,21,44),(0x1e49d,23,55),(0x75431,24,35),(20321,24,39),(0x21988,24,48),(0x6bcab,24,51),(27825,24,53),(0x3cd71,24,55),(0x1a8fd,25,35),(3001,25,39),(0x1cf70,25,59),(0xe6325,25,61),(0x4bbb5,28,55),(92791,29,44),(0x2ffeb,29,56),(0x311a3,29,59),(0x31007,29,60),(0x51904,30,55),(0x4aa3b,32,44),(0x4e819,33,44),(0x22ca7,33,55),(14253,35,49),(0x20421f,35,50),(0x1a0b48,35,60),(5512,38,44),(9039,38,55),(480,39,39),(2520,39,49),(1195,39,50),(29369,39,51),(326,39,54),(11628,39,58),(65595,44,44),(50202,44,47),(0x1a72dc,44,50),(0x33939,44,51),(0xb1a61,44,54),(0x690ed,44,59),(78475,45,60),(0x1c6b32,47,56),(0x15b2f1,47,59),(0xb3c3d,48,54),(0x79f2e,48,60),(0x3b21e,48,61),(91318,49,49),(0x10628a,49,51),(49464,50,57),(0x115662,50,60),(0xf8c33,51,60),(0x73cd0,51,61),(0x2c0ba,53,54),(0x260ab,53,58),(0x1b671a,53,59),(0x15ca07,53,61),(0x9f0a2,54,57),(0xa3c35,55,61),(0x58083,58,58),(0x6b66c,58,59),(0x212a1,58,60),(0x4c64d,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98175,![1,0,1,-1,1,-1,-1,-4,-2,0,1,3,4]),(839,![6,2,11,-23,-40,12,3,13,10,5,-15,10,15]),(95,![40,-24,-34,5,-6,26,5,0,-10,-36,-1,-4,2]),(407,![2,3,-27,12,-15,-36,40,-9,31,-3,10,25,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9387

namespace W113Vega13.C00.N9388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x390af,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,67725,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x1acea,0x210010001111,[.raw 2 0x3df7f55 8 0x13202013b020c04]⟩,⟨2,72791,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013b02]⟩,⟨2,12834,0x110101021011,[.raw 2 0x35ddf75 21 0x537053205300a240221041d041914030f11013302]⟩,⟨2,54677,0x110101000211,[.raw 2 0x35ddff5 8 0x138020133020304]⟩,⟨2,0x24652,0x110101001211,[.raw 2 0x35ddf75 8 0x138020304013302]⟩,⟨2,0x1e50c,0x120100111100,[.raw 2 0x37df55f 23 0x537053305320530142202210420021d02181413012b02]⟩,⟨2,4565,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020537053305320530142202210420021d02181413]⟩,⟨2,38587,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1330224020306013b012e012c06]⟩,⟨2,0x18815,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,19783,0x120100101100,[.raw 2 0x37df75f 29 0x137020a360f330530052f0f2c0f2b082102200a190214020f060d2d19]⟩,⟨2,11969,0x1021011010011,[.raw 2 0x1f75df5 29 0xa360f330530052f0f2c0f2b082102200a190214020f060d2d19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9388.length) := [(9939,0,0),(18130,0,1),(17787,0,2),(18817,0,3),(18547,0,4),(19825,0,5),(18550,0,6),(19188,0,7),(18699,0,8),(18352,0,9),(18223,0,10),(18678,0,11),(18073,0,12),(9317,1,1),(19237,1,2),(18865,1,3),(18719,1,4),(18340,1,5),(18914,1,6),(18706,1,7),(18432,1,8),(19472,1,9),(18825,1,10),(19270,1,11),(19105,1,12),(19097,1,35),(0x4a85eb,1,51),(0x1f97c,1,55),(0x7ae8c,1,58),(9769,2,2),(18962,2,3),(19160,2,4),(18005,2,5),(18899,2,6),(18367,2,7),(18617,2,8),(19235,2,9),(19110,2,10),(18927,2,11),(19248,2,12),(9162,3,3),(18362,3,4),(18496,3,5),(18889,3,6),(18793,3,7),(19127,3,8),(18668,3,9),(18972,3,10),(18727,3,11),(18972,3,12),(0x1974ee,3,25),(0x40c4cb,3,35),(0xa310ab,3,36),(76681,3,44),(0x307c61,3,48),(0x52b1f,3,50),(0x4975ec,3,51),(0x11e789,3,53),(0x2d2982,3,59),(9193,4,4),(18333,4,5),(18955,4,6),(18813,4,7),(18963,4,8),(18939,4,9),(18938,4,10),(19015,4,11),(19090,4,12),(9727,5,5),(18647,5,6),(19160,5,7),(18984,5,8),(18242,5,9),(18468,5,10),(18585,5,11),(18291,5,12),(9396,6,6),(18662,6,7),(18685,6,8),(18866,6,9),(18847,6,10),(18768,6,11),(18813,6,12),(9431,7,7),(18844,7,8),(18442,7,9),(18637,7,10),(18540,7,11),(18501,7,12),(9164,8,8),(19126,8,9),(18478,8,10),(19021,8,11),(18583,8,12),(9247,9,9),(19251,9,10),(18436,9,11),(19103,9,12),(0x7ff44,9,44),(9409,10,10),(19037,10,11),(18990,10,12),(9206,11,11),(18881,11,12),(9538,12,12),(0x34df1,14,44),(0x71fce,15,55),(0x3d85e,17,47),(0x52589,17,48),(0x58c7c,17,50),(31134,17,51),(21368,17,57),(0x191ae,17,59),(0x45af6,18,57),(56041,19,57),(0x48c45,24,35),(0x71b68,24,44),(17338,24,48),(0xc2c7d,24,51),(0x87491,24,55),(36452,25,25),(0x258ac,25,54),(0x39bbc,25,57),(0x75ace,26,35),(58493,26,47),(0x4c8e9,26,48),(0x51a2f,26,55),(46114,26,59),(0x5659d,29,55),(96550,29,57),(0x23044,30,55),(0x84b85,31,44),(0x7beb3,32,44),(0x48c75,32,55),(44220,32,57),(92820,33,44),(0x3b43e,33,48),(0x2b8d1,33,55),(0x7d134,35,50),(0x1b996,35,54),(9668,36,39),(10401,36,52),(0x55020,36,58),(15948,38,44),(18531,39,44),(11671,39,51),(0xd860d,43,56),(0xde896,44,44),(0xd1cd4,44,50),(0xb243e,44,58),(0xa5bdf,47,53),(0x1a63f0,47,56),(0x858e9,48,54),(65137,48,57),(0x52a9d,49,51),(98025,50,58),(0xdf7a3,51,57),(0x3fadf,51,59),(0x3f38a,53,54),(0xb5357,53,58),(78742,54,57),(0x7e814,54,59),(0x151e41,55,58),(0x23af4,56,56),(17142,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74918,![3,0,0,-2,2,0,-4,-4,0,0,0,4,3]),(1234,![7,-19,9,-32,-40,-12,10,13,13,10,2,16,14]),(435,![40,-19,-33,-3,-11,33,-7,15,3,-18,-16,-7,-22]),(213,![12,31,4,-21,-2,-9,2,-9,36,-40,21,-32,6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9388

namespace W113Vega13.C00.N9389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa3be0697c19fdfe6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0x8f9c9e5eaa332a5e,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013802]⟩,⟨2,0x3d79868996f4f3a8,0x1001010121100,[.raw 2 0x1f7775f 21 0x133020304053a053205300a240220041d04190f0f]⟩,⟨2,0x8e52b87fc64e6b5e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩,⟨2,0x58318c1c93892db8,0x120010001111,[.raw 2 0x37f7f55 30 0x132026e3978376e3655336e30232b0129012832230e1914150a1401dc19]⟩,⟨2,0x10b935412a5e6e8da,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02053a053705330a320a301e220a20041d021a04182315]⟩,⟨2,0xa2e26a99f70bff52,0x110101020011,[.raw 2 0x35ddff5 21 0x53a053205300a240220041d04190f0f0133020304]⟩,⟨2,0xbb0f494ed975448,0x110101001211,[.raw 2 0x35ddf75 8 0x138020304013302]⟩,⟨2,0xeb6a7096207d0e02,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x47ee665439f711d8,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x81460c31c5bafbc,0x120100111100,[.raw 2 0x37df55f 25 0x53a053705330a320a301e220a20041d021a04182315012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9389.length) := [(0xaa46037a57077a770,1,35),(0x7ea532ad66bf73b84,3,25),(0x154d26a9fcef109f18,3,48),(0xb057dc550a79e8202,3,50),(0xc23dda47d3fd9b5c,11,17),(0x6aa3bba4fc35a104,13,44),(0x1b0b16c7f9b2994,14,39),(0xc9666398d0812444,14,44),(0x1b2d68df01836977a,14,53),(0x2ba5a44247e18a5bc,14,58),(0x3eabde2d430f00f8,15,44),(0xfe8e5823bc183970,17,25),(0xb04139c1d09556c8,17,29),(0x10d831bedb8bdf08,17,39),(0x3d22b967827da94e,17,47),(0x626ca2e926f411aa,17,48),(0x19510ea3b90cf4218,17,51),(0x66839bbd785b0d04,17,53),(0x6608a8bab0f52512,17,58),(0x1b5f544e353a14e8,18,25),(0x3d0f9965f174cca,24,39),(0xbe876519cc9e895a,24,43),(0xb2e1472970917d6c,24,51),(0x14ab401fde21bdf64,24,53),(0xba61b6db3969c502,24,55),(0x496867b8c8cf3a54,25,25),(0x13e042c866a17f0b0,25,35),(0x328611e9730a9fa5c,25,44),(0x401e6c5029fad3b0,25,54),(0x13c050d249bc16bdc,25,57),(0x24a316b9e898ac76,26,58),(0x1090a8cc112633156,29,43),(0x3b861cd3e885e8d8,29,48),(0x186f933c86d9e54e,29,54),(0x2541c824c17c7c664,29,55),(0xd97e8128e588d3c,29,57),(0x2473f6026c2ce7940,30,55),(0x7f73d7f5f7afa5c,31,39),(0x1267816154c26b30,31,55),(0x1163c21755cdaa2f0,32,55),(0x1cbda39669f4559fc,33,35),(0xd1272fc703c2ac8e,33,48),(0x74e7299799d4a11e,33,57),(0x4d7261810607249a,33,58),(0x44f1c6a711edbdd82,35,50),(0x85f180b916abf686a,36,55),(0x19034b39614efb5a,38,44),(0x1742e86d2254b86c,39,47),(0x11645b910a34433,39,49),(0x118db557942e7a1c,39,53),(0xf9b38676a57675,39,54),(0x1d2b73d2f9e101c,40,44),(0x17e22f970e6f1c50,40,55),(0x362e8ed819e71ad66,43,44),(0x5d26c9bcf7fb76603,43,49),(0x171673c3e7c7ba202,43,53),(0x2f09f11920f35d46,44,48),(0x2d231a1e705bfd44a,44,51),(0x35065e3d943395c6a,44,53),(0x4d0fa135271009aaf,45,55),(0x3a4764214e287106b,46,57),(0x22d262a86c41d711f,47,54),(0x3d9f1bd9a2a646aee,47,56),(0x138822151836b15e6,47,58),(0xd13f14408bf04344,48,48),(0x1bab093a0d1c7e55d,48,49),(0x2594fb08c1e048e49,48,55),(0xf9165933e855a697,48,57),(0x61d8f23d14828f29f,48,58),(0x16e51d68a128b080b,49,49),(0x34dd4e6acf007caa2,49,51),(0x670a246dfc17f49e,49,54),(0x17ce80cdc531921aa,50,50),(0x3a1a3d8536ae70c87,50,55),(0x4bdd18e7cb230c7ed,50,58),(0x1353b5a51bf49c66d,51,53),(0x93575223b3d8697c,51,58),(0x3d2ab9bffb65e6e0,53,53),(0xd15cdd5d50033897,53,54),(0x3662bc502f0efe1a4,57,58),(0x18cf4f8a0128d42ed,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9389

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9389 : AffineWireTree.Solves t9389 goal := N9389.conclusion
theorem solve9388 : AffineWireTree.Solves t9388 goal := N9388.conclusion
theorem solve9387 : AffineWireTree.Solves t9387 goal := N9387.conclusion
theorem solve9386 : AffineWireTree.Solves t9386 goal := N9386.conclusion
theorem solve9385 : AffineWireTree.Solves t9385 goal := AffineWireTree.combine t9385 l9385 goal solve9386 solve9387
theorem solve9384 : AffineWireTree.Solves t9384 goal := N9384.conclusion
theorem solve9383 : AffineWireTree.Solves t9383 goal := AffineWireTree.combine t9383 l9383 goal solve9384 solve9385
theorem solve9382 : AffineWireTree.Solves t9382 goal := AffineWireTree.combine t9382 l9382 goal solve9383 solve9388
theorem solve9381 : AffineWireTree.Solves t9381 goal := AffineWireTree.combine t9381 l9381 goal solve9382 solve9389
theorem solve9380 : AffineWireTree.Solves t9380 goal := N9380.conclusion
theorem solve9379 : AffineWireTree.Solves t9379 goal := N9379.conclusion
theorem solve9378 : AffineWireTree.Solves t9378 goal := AffineWireTree.combine t9378 l9378 goal solve9379 solve9380
theorem solve9377 : AffineWireTree.Solves t9377 goal := AffineWireTree.combine t9377 l9377 goal solve9378 solve9381
theorem solve9376 : AffineWireTree.Solves t9376 goal := N9376.conclusion
theorem solve9375 : AffineWireTree.Solves t9375 goal := AffineWireTree.combine t9375 l9375 goal solve9376 solve9377
theorem solve9374 : AffineWireTree.Solves t9374 goal := N9374.conclusion
theorem solve9373 : AffineWireTree.Solves t9373 goal := N9373.conclusion
theorem solve9372 : AffineWireTree.Solves t9372 goal := AffineWireTree.combine t9372 l9372 goal solve9373 solve9374
theorem solve9371 : AffineWireTree.Solves t9371 goal := N9371.conclusion
theorem solve9370 : AffineWireTree.Solves t9370 goal := N9370.conclusion
theorem solve9369 : AffineWireTree.Solves t9369 goal := N9369.conclusion
theorem solve9368 : AffineWireTree.Solves t9368 goal := AffineWireTree.combine t9368 l9368 goal solve9369 solve9370
theorem solve9367 : AffineWireTree.Solves t9367 goal := AffineWireTree.combine t9367 l9367 goal solve9368 solve9371
theorem solve9366 : AffineWireTree.Solves t9366 goal := AffineWireTree.combine t9366 l9366 goal solve9367 solve9372
theorem solve9365 : AffineWireTree.Solves t9365 goal := N9365.conclusion
theorem solve9364 : AffineWireTree.Solves t9364 goal := N9364.conclusion
theorem solve9363 : AffineWireTree.Solves t9363 goal := N9363.conclusion
theorem solve9362 : AffineWireTree.Solves t9362 goal := AffineWireTree.combine t9362 l9362 goal solve9363 solve9364
theorem solve9361 : AffineWireTree.Solves t9361 goal := AffineWireTree.combine t9361 l9361 goal solve9362 solve9365
theorem solve9360 : AffineWireTree.Solves t9360 goal := AffineWireTree.combine t9360 l9360 goal solve9361 solve9366
theorem solve9359 : AffineWireTree.Solves t9359 goal := N9359.conclusion
theorem solve9358 : AffineWireTree.Solves t9358 goal := N9358.conclusion
theorem solve9357 : AffineWireTree.Solves t9357 goal := N9357.conclusion
theorem solve9356 : AffineWireTree.Solves t9356 goal := AffineWireTree.combine t9356 l9356 goal solve9357 solve9358
theorem solve9355 : AffineWireTree.Solves t9355 goal := N9355.conclusion
theorem solve9354 : AffineWireTree.Solves t9354 goal := N9354.conclusion
theorem solve9353 : AffineWireTree.Solves t9353 goal := AffineWireTree.combine t9353 l9353 goal solve9354 solve9355
theorem solve9352 : AffineWireTree.Solves t9352 goal := AffineWireTree.combine t9352 l9352 goal solve9353 solve9356
theorem solve9351 : AffineWireTree.Solves t9351 goal := AffineWireTree.combine t9351 l9351 goal solve9352 solve9359
theorem solve9350 : AffineWireTree.Solves t9350 goal := AffineWireTree.combine t9350 l9350 goal solve9351 solve9360
theorem solve9349 : AffineWireTree.Solves t9349 goal := N9349.conclusion
theorem solve9348 : AffineWireTree.Solves t9348 goal := N9348.conclusion
theorem solve9347 : AffineWireTree.Solves t9347 goal := N9347.conclusion
theorem solve9346 : AffineWireTree.Solves t9346 goal := AffineWireTree.combine t9346 l9346 goal solve9347 solve9348
theorem solve9345 : AffineWireTree.Solves t9345 goal := AffineWireTree.combine t9345 l9345 goal solve9346 solve9349
theorem solve9344 : AffineWireTree.Solves t9344 goal := N9344.conclusion
theorem solve9343 : AffineWireTree.Solves t9343 goal := N9343.conclusion
theorem solve9342 : AffineWireTree.Solves t9342 goal := N9342.conclusion
theorem solve9341 : AffineWireTree.Solves t9341 goal := N9341.conclusion
theorem solve9340 : AffineWireTree.Solves t9340 goal := AffineWireTree.combine t9340 l9340 goal solve9341 solve9342
theorem solve9339 : AffineWireTree.Solves t9339 goal := AffineWireTree.combine t9339 l9339 goal solve9340 solve9343
theorem solve9338 : AffineWireTree.Solves t9338 goal := N9338.conclusion
theorem solve9337 : AffineWireTree.Solves t9337 goal := AffineWireTree.combine t9337 l9337 goal solve9338 solve9339
theorem solve9336 : AffineWireTree.Solves t9336 goal := AffineWireTree.combine t9336 l9336 goal solve9337 solve9344
theorem solve9335 : AffineWireTree.Solves t9335 goal := AffineWireTree.combine t9335 l9335 goal solve9336 solve9345
theorem solve9334 : AffineWireTree.Solves t9334 goal := AffineWireTree.combine t9334 l9334 goal solve9335 solve9350
theorem solve9333 : AffineWireTree.Solves t9333 goal := N9333.conclusion
theorem solve9332 : AffineWireTree.Solves t9332 goal := N9332.conclusion
theorem solve9331 : AffineWireTree.Solves t9331 goal := AffineWireTree.combine t9331 l9331 goal solve9332 solve9333
theorem solve9330 : AffineWireTree.Solves t9330 goal := N9330.conclusion
theorem solve9329 : AffineWireTree.Solves t9329 goal := AffineWireTree.combine t9329 l9329 goal solve9330 solve9331
theorem solve9328 : AffineWireTree.Solves t9328 goal := N9328.conclusion
theorem solve9327 : AffineWireTree.Solves t9327 goal := N9327.conclusion
theorem solve9326 : AffineWireTree.Solves t9326 goal := AffineWireTree.combine t9326 l9326 goal solve9327 solve9328
theorem solve9325 : AffineWireTree.Solves t9325 goal := AffineWireTree.combine t9325 l9325 goal solve9326 solve9329
theorem solve9324 : AffineWireTree.Solves t9324 goal := N9324.conclusion
theorem solve9323 : AffineWireTree.Solves t9323 goal := N9323.conclusion
theorem solve9322 : AffineWireTree.Solves t9322 goal := AffineWireTree.combine t9322 l9322 goal solve9323 solve9324
theorem solve9321 : AffineWireTree.Solves t9321 goal := AffineWireTree.combine t9321 l9321 goal solve9322 solve9325
theorem solve9320 : AffineWireTree.Solves t9320 goal := AffineWireTree.combine t9320 l9320 goal solve9321 solve9334
theorem solve9319 : AffineWireTree.Solves t9319 goal := AffineWireTree.combine t9319 l9319 goal solve9320 solve9375
theorem solve9318 : AffineWireTree.Solves t9318 goal := N9318.conclusion
theorem solve9317 : AffineWireTree.Solves t9317 goal := N9317.conclusion
theorem solve9316 : AffineWireTree.Solves t9316 goal := AffineWireTree.combine t9316 l9316 goal solve9317 solve9318
theorem solve9315 : AffineWireTree.Solves t9315 goal := N9315.conclusion
theorem solve9314 : AffineWireTree.Solves t9314 goal := N9314.conclusion
theorem solve9313 : AffineWireTree.Solves t9313 goal := N9313.conclusion
theorem solve9312 : AffineWireTree.Solves t9312 goal := N9312.conclusion
theorem solve9311 : AffineWireTree.Solves t9311 goal := N9311.conclusion
theorem solve9310 : AffineWireTree.Solves t9310 goal := AffineWireTree.combine t9310 l9310 goal solve9311 solve9312
theorem solve9309 : AffineWireTree.Solves t9309 goal := AffineWireTree.combine t9309 l9309 goal solve9310 solve9313
theorem solve9308 : AffineWireTree.Solves t9308 goal := AffineWireTree.combine t9308 l9308 goal solve9309 solve9314
theorem solve9307 : AffineWireTree.Solves t9307 goal := N9307.conclusion
theorem solve9306 : AffineWireTree.Solves t9306 goal := AffineWireTree.combine t9306 l9306 goal solve9307 solve9308
theorem solve9305 : AffineWireTree.Solves t9305 goal := AffineWireTree.combine t9305 l9305 goal solve9306 solve9315
theorem solve9304 : AffineWireTree.Solves t9304 goal := AffineWireTree.combine t9304 l9304 goal solve9305 solve9316
theorem solve9303 : AffineWireTree.Solves t9303 goal := N9303.conclusion
theorem solve9302 : AffineWireTree.Solves t9302 goal := N9302.conclusion
theorem solve9301 : AffineWireTree.Solves t9301 goal := AffineWireTree.combine t9301 l9301 goal solve9302 solve9303
theorem solve9300 : AffineWireTree.Solves t9300 goal := N9300.conclusion
theorem solve9299 : AffineWireTree.Solves t9299 goal := N9299.conclusion
theorem solve9298 : AffineWireTree.Solves t9298 goal := N9298.conclusion
theorem solve9297 : AffineWireTree.Solves t9297 goal := N9297.conclusion
theorem solve9296 : AffineWireTree.Solves t9296 goal := AffineWireTree.combine t9296 l9296 goal solve9297 solve9298
theorem solve9295 : AffineWireTree.Solves t9295 goal := N9295.conclusion
theorem solve9294 : AffineWireTree.Solves t9294 goal := AffineWireTree.combine t9294 l9294 goal solve9295 solve9296
theorem solve9293 : AffineWireTree.Solves t9293 goal := N9293.conclusion
theorem solve9292 : AffineWireTree.Solves t9292 goal := AffineWireTree.combine t9292 l9292 goal solve9293 solve9294
theorem solve9291 : AffineWireTree.Solves t9291 goal := N9291.conclusion
theorem solve9290 : AffineWireTree.Solves t9290 goal := AffineWireTree.combine t9290 l9290 goal solve9291 solve9292
theorem solve9289 : AffineWireTree.Solves t9289 goal := AffineWireTree.combine t9289 l9289 goal solve9290 solve9299
theorem solve9288 : AffineWireTree.Solves t9288 goal := AffineWireTree.combine t9288 l9288 goal solve9289 solve9300
theorem solve9287 : AffineWireTree.Solves t9287 goal := N9287.conclusion
theorem solve9286 : AffineWireTree.Solves t9286 goal := AffineWireTree.combine t9286 l9286 goal solve9287 solve9288
theorem solve9285 : AffineWireTree.Solves t9285 goal := N9285.conclusion
theorem solve9284 : AffineWireTree.Solves t9284 goal := N9284.conclusion
theorem solve9283 : AffineWireTree.Solves t9283 goal := N9283.conclusion
theorem solve9282 : AffineWireTree.Solves t9282 goal := AffineWireTree.combine t9282 l9282 goal solve9283 solve9284
theorem solve9281 : AffineWireTree.Solves t9281 goal := AffineWireTree.combine t9281 l9281 goal solve9282 solve9285
theorem solve9280 : AffineWireTree.Solves t9280 goal := AffineWireTree.combine t9280 l9280 goal solve9281 solve9286
theorem solve9279 : AffineWireTree.Solves t9279 goal := N9279.conclusion
theorem solve9278 : AffineWireTree.Solves t9278 goal := AffineWireTree.combine t9278 l9278 goal solve9279 solve9280
theorem solve9277 : AffineWireTree.Solves t9277 goal := AffineWireTree.combine t9277 l9277 goal solve9278 solve9301
theorem solve9276 : AffineWireTree.Solves t9276 goal := AffineWireTree.combine t9276 l9276 goal solve9277 solve9304
theorem solve9275 : AffineWireTree.Solves t9275 goal := AffineWireTree.combine t9275 l9275 goal solve9276 solve9319
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = false
      rw [pair2]
      exact decide_eq_false (not_le.mpr h2)
    · change decide (11 / 50 ≤ pairMass w 3) = false
      rw [pair3]
      exact decide_eq_false (not_le.mpr low3)
    · change decide (11 / 50 ≤ pairMass w 4) = false
      rw [pair4]
      exact decide_eq_false (not_le.mpr low4)
  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v9031 : Valid t9031 x := by
      refine push_valid 38 t8835 ⟨negLinear l8835, true⟩ x v8835 ?_
      change 0 < evalLinear (negLinear l8835) x
      rw [evalLinear_neg, e8835]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e9031 : evalLinear l9031 x = signedMass w 7512 := eval_mask w 7512 l9031 (by decide +kernel)
    have v9032 : Valid t9032 x := by
      refine push_valid 38 t9031 ⟨l9031, false⟩ x v9031 ?_
      change 0 ≤ evalLinear l9031 x
      rw [e9031]
      exact hpos 7512 (by decide)
    have e9032 : evalLinear l9032 x = signedMass w 4284 := eval_mask w 4284 l9032 (by decide +kernel)
    have v9232 : Valid t9232 x := by
      refine push_valid 38 t9032 ⟨negLinear l9032, true⟩ x v9032 ?_
      change 0 < evalLinear (negLinear l9032) x
      rw [evalLinear_neg, e9032]
      exact neg_pos.mpr (hneg 4284 (by decide))
    have e9232 : evalLinear l9232 x = signedMass w 3215 := eval_mask w 3215 l9232 (by decide +kernel)
    have v9233 : Valid t9233 x := by
      refine push_valid 38 t9232 ⟨l9232, false⟩ x v9232 ?_
      change 0 ≤ evalLinear l9232 x
      rw [e9232]
      exact hpos 3215 (by decide)
    have e9233 : evalLinear l9233 x = signedMass w 4788 := eval_mask w 4788 l9233 (by decide +kernel)
    have v9234 : Valid t9234 x := by
      refine push_valid 38 t9233 ⟨l9233, false⟩ x v9233 ?_
      change 0 ≤ evalLinear l9233 x
      rw [e9233]
      exact hpos 4788 (by decide)
    have e9234 : evalLinear l9234 x = signedMass w 4755 := eval_mask w 4755 l9234 (by decide +kernel)
    have v9274 : Valid t9274 x := by
      refine push_valid 38 t9234 ⟨negLinear l9234, true⟩ x v9234 ?_
      change 0 < evalLinear (negLinear l9234) x
      rw [evalLinear_neg, e9234]
      exact neg_pos.mpr (hneg 4755 (by decide))
    have e9274 : evalLinear l9274 x = signedMass w 6572 := eval_mask w 6572 l9274 (by decide +kernel)
    have v9275 : Valid t9275 x := by
      refine push_valid 38 t9274 ⟨l9274, false⟩ x v9274 ?_
      change 0 ≤ evalLinear l9274 x
      rw [e9274]
      exact hpos 6572 (by decide)
    exact solve9275 x (fun j => hw.nonneg _) (weights_mass w hw) v9275
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
