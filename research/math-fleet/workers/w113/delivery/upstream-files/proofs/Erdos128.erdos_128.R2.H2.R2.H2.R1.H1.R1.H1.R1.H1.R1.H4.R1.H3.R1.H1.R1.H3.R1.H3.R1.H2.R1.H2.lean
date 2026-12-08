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
def t9390 := AffineClosure.negative t9274 l9274
def l9390 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9391 := AffineClosure.positive t9390 l9390
def l9391 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9392 := AffineClosure.positive t9391 l9391
def l9392 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9393 := AffineClosure.positive t9392 l9392
def t9394 := AffineClosure.negative t9392 l9392
def l9394 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9395 := AffineClosure.positive t9394 l9394
def t9396 := AffineClosure.negative t9394 l9394
def t9397 := AffineClosure.negative t9391 l9391
def l9397 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9398 := AffineClosure.positive t9397 l9397
def l9398 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9399 := AffineClosure.positive t9398 l9398
def t9400 := AffineClosure.negative t9398 l9398
def l9400 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9401 := AffineClosure.positive t9400 l9400
def t9402 := AffineClosure.negative t9400 l9400
def t9403 := AffineClosure.negative t9397 l9397
def l9403 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9404 := AffineClosure.positive t9403 l9403
def t9405 := AffineClosure.negative t9403 l9403
def t9406 := AffineClosure.negative t9390 l9390
def l9406 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9407 := AffineClosure.positive t9406 l9406
def l9407 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9408 := AffineClosure.positive t9407 l9407
def l9408 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9409 := AffineClosure.positive t9408 l9408
def l9409 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9410 := AffineClosure.positive t9409 l9409
def t9411 := AffineClosure.negative t9409 l9409
def t9412 := AffineClosure.negative t9408 l9408
def t9413 := AffineClosure.negative t9407 l9407
def l9413 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9414 := AffineClosure.positive t9413 l9413
def l9414 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9415 := AffineClosure.positive t9414 l9414
def t9416 := AffineClosure.negative t9414 l9414
def t9417 := AffineClosure.negative t9413 l9413
def l9417 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9418 := AffineClosure.positive t9417 l9417
def l9418 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9419 := AffineClosure.positive t9418 l9418
def t9420 := AffineClosure.negative t9418 l9418
def t9421 := AffineClosure.negative t9417 l9417
def l9421 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9422 := AffineClosure.positive t9421 l9421
def t9423 := AffineClosure.negative t9421 l9421
def t9424 := AffineClosure.negative t9406 l9406
def l9424 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9425 := AffineClosure.positive t9424 l9424
def l9425 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9426 := AffineClosure.positive t9425 l9425
def t9427 := AffineClosure.negative t9425 l9425
def l9427 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t9428 := AffineClosure.positive t9427 l9427
def t9429 := AffineClosure.negative t9427 l9427
def t9430 := AffineClosure.negative t9424 l9424
end W113Vega13.C00

namespace W113Vega13.C00.N9393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x480ae,0x110020001101,[.raw 2 0x35fff5d 28 0x137021e301e2f0527782402210c20321d64193e180e10320101d717]⟩,⟨2,7333,0x120010001101,[.raw 2 0x37f7f5d 32 0x1370201e135193464337d30012a042701c824642214201e193c14321301fa19]⟩,⟨2,41832,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136021933232e012a012946240a21141f0e1b7811]⟩,⟨2,53436,0x1001010121000,[.raw 2 0x1f7777f 23 0x13602053805350a33052e0a240421021d021302100f13]⟩,⟨2,0x1e2d2,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020f3605310a24021d041802170210140f]⟩,⟨2,0x2d132,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,70987,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩,⟨2,0x36779,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9393.length) := [(2520,0,0),(7171,0,1),(7371,0,2),(4586,0,3),(5418,0,4),(5173,0,5),(5978,0,6),(7153,0,7),(5031,0,8),(6653,0,9),(5680,0,10),(5954,0,11),(6509,0,12),(0x1157b7,0,35),(2642,1,1),(5192,1,2),(6103,1,3),(5639,1,4),(4692,1,5),(4651,1,6),(7304,1,7),(4736,1,8),(6164,1,9),(5919,1,10),(5507,1,11),(7470,1,12),(53965,1,39),(0x2f1ba2,1,48),(0x35b8b,1,49),(0x113a59,1,52),(0x1b1d22,1,53),(0x156c16,1,55),(2834,2,2),(6343,2,3),(5807,2,4),(4915,2,5),(4853,2,6),(5806,2,7),(4964,2,8),(5311,2,9),(6627,2,10),(7211,2,11),(5968,2,12),(2462,3,3),(5950,3,4),(7009,3,5),(6740,3,6),(5505,3,7),(7050,3,8),(6260,3,9),(5702,3,10),(4950,3,11),(5661,3,12),(76249,3,51),(3213,4,4),(7381,4,5),(6746,4,6),(4247,4,7),(7203,4,8),(5557,4,9),(5914,4,10),(5836,4,11),(4565,4,12),(3264,5,5),(5836,5,6),(5518,5,7),(6589,5,8),(6893,5,9),(4948,5,10),(4215,5,11),(5368,5,12),(2623,6,6),(6301,6,7),(5876,6,8),(6731,6,9),(5262,6,10),(4494,6,11),(6347,6,12),(3112,7,7),(5593,7,8),(4389,7,9),(6683,7,10),(7061,7,11),(6522,7,12),(3318,8,8),(6937,8,9),(4959,8,10),(4243,8,11),(5452,8,12),(2133,9,9),(6408,9,10),(6769,9,11),(5060,9,12),(2939,10,10),(6350,10,11),(6333,10,12),(3404,11,11),(6635,11,12),(3117,12,12),(0xbdbee,12,35),(0x3b1e7c,12,36),(6054,12,39),(0xcf559,12,51),(0xc455e,14,35),(0x79262,16,35),(0x2122d,17,36),(8512,17,39),(0x4311d,17,51),(0x1b490,17,53),(0x1ebf3,18,35),(0x858f8,19,53),(0x2cb59,19,55),(0x1e608,22,49),(0xde139,24,36),(0x733dc,24,53),(0x3f7ad,25,35),(0x5bbe3,25,36),(6112,25,39),(0x27a99,25,44),(0x4462d,25,51),(0x4e5ff,25,53),(19993,26,39),(44549,26,48),(0x2a910,29,55),(0xf72d3,31,35),(0xdda2f,34,36),(61224,34,49),(0xa4fbf,34,52),(35426,34,56),(0x39fc1a,35,36),(0xb7061,35,43),(0x1fdc74,35,45),(0xf4a80,35,48),(0xb8ecd,35,50),(0x1ea08f,35,56),(0x306299,36,36),(0x2c6eb,36,39),(54651,36,42),(0x1236ca,36,51),(0x265215,36,53),(0x247a90,36,54),(2113,39,39),(70182,39,51),(4542,39,54),(0xcf581,44,47),(0x4302d,44,48),(0x6936a,44,49),(0x2bcba,44,51),(0x7a653,44,54),(0x21efce,47,53),(0x7852a,47,55),(0x1f2733,47,56),(0x3e7f8,48,50),(0x29f717,48,56),(0x5684a,49,50),(0x153f4d,49,53),(0x21e279,49,56),(0x4df36,51,53),(0x248031,51,54),(0x1492a3,51,56),(0xc6a0b,53,53),(0x23272c,53,54),(0xc0321,54,54),(0x28d006,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17,![15,-6,-3,-8,-10,-8,11,2,-8,-8,2,7,40]),(84,![2,12,-13,33,-21,-38,-18,40,-38,30,5,-3,-4]),(406,![23,-25,-34,-24,-29,24,-5,5,24,0,20,-40,31]),(553,![34,21,3,-7,-32,-40,-19,38,-40,-10,14,23,33]),(36229,![1,-2,3,-4,-1,1,-2,-1,1,1,1,2,-3]),(323,![24,16,-13,11,-21,14,18,-26,14,-40,17,29,-16]),(28327,![1,-1,-1,0,0,2,-4,-3,2,2,1,0,-2]),(0x255c0,![0,1,-3,1,-1,2,1,1,2,0,-1,-4,2]),(393,![1,6,-30,8,-10,18,14,10,18,1,-11,-40,16]),(735,![40,-27,-28,28,9,-24,-31,13,-24,-3,-1,1,20])]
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
theorem conclusion : AffineWireTree.Solves t9393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9393

namespace W113Vega13.C00.N9395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x268f49011bc7dde43b7036,0x210010000111,[.raw 2 0x3df7fd5 19 0x139020538053605310530021e04120411140f]⟩,⟨2,0x3c4c4810f3ececd405c0c,0x110101020111,[.raw 2 0x35ddfd5 37 0x2de3901af3505d53301af301d2a012905bc240594214620018c1d461946130cd919013602]⟩,⟨2,0x681e89d45b8d883348f10,0x120010000111,[.raw 2 0x37f7fd5 31 0x139023236553528343c30012a32240a22062002190e180a15141414126e1b]⟩,⟨2,0x94e42f74f40e110c2d37e,0x110121001011,[.raw 2 0x35ddf75 21 0xf3605340a320f3105301424061f04191411013302]⟩,⟨2,0x90e417d61c221d95e7168,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xd90717bf4ac61d8c7851a,0x1201101111000,[.raw 2 0x1f5d57f 19 0x538053605310530021e04120411140f013902]⟩,⟨2,0x204bcc3b09948fcba1010,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x79258e6f3a6fe4f3892c8,0x110101020011,[.raw 2 0x35ddff5 25 0x53905350532053014240220041d0219021314130133020304]⟩,⟨2,0x11bcc488e6b00009ded2b0,0x110101021001,[.raw 2 0x35ddf7d 25 0xa3705360a35053014240220021f021d041214130133020104]⟩,⟨2,0x4c443465386ad3144eb74,0x110101020101,[.raw 2 0x35ddfdd 37 0x143901f5370289357d331930192e042a04c42402210a20141d1413561101f51b0136020104]⟩,⟨2,0x1ddee6404d6625ae3c500,0x1021010001011,[.raw 2 0x1f77f75 37 0x12c0202de3901af3505d53301af301d2a012905bc240a2105d020018c1d461946130cd919]⟩,⟨2,0x205f101f403f4c0ed7c48,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3605310a24021d041802170210140f012e02]⟩,⟨2,0x56a1629e9deaacc89ffb4,0x120101010011,[.raw 2 0x37dddf5 27 0x53905350532053014240220041d02190213141301340133012c06]⟩,⟨2,0x3428340ef798f8701113c,0x120101110100,[.raw 2 0x37dd5df 37 0x2de3901af3505d53301af301d2a012905bc240a2105d020018c1d461946130cd919012c02]⟩,⟨2,0xcc402e2813a92a2d14aec,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9395.length) := [(0x8c494b615d850edcfe0a6,2,39),(0x60e3f550d155db2709470,12,39),(0x38a8b4f0351a01891a8f0,14,14),(0x9c054e005ed4bf33c9912,14,44),(0x14358c43bc7b787374710,14,57),(0x2b006d357d7b87eac5fc4,16,22),(0xa0577dad9a3b95d3c776,16,44),(0xf65c388d5dd81b0b762e4,17,17),(0x1998ffff14f51601ca9b8,17,19),(0x1218b8ec5fd6a700c99cb4,17,29),(0x88923e087e2a04b19747c,17,32),(0x142dc286cba6f06eadb234,17,34),(0x25bede739420df79fd71a,17,39),(0xf1daca42af8291149b8e6,17,53),(0x205257ab7ef66f6de471a0,17,56),(0x58ee51840c05402071a7bc,18,34),(0x38bb188908ab48fe2f8830,18,35),(0x51afd70e65b52dc6b47832,18,48),(0xc641a27e6d68393e93168,19,19),(0xe0a69a8c43fa32b9687d0,19,22),(0x3594c0d127134a44a9af4,19,48),(0x1740dd6f9d71179d970e9c,19,53),(0x549c6bcc4eb458f420d504,20,52),(0xa5d9aeca388992a2cdb0,21,25),(0x9c62000e43109c5aefc70,21,55),(0x3c79ceddbe28606962e2a2,22,48),(0x3ebffdb4c82132f4054ddc,22,54),(0x118aac489ddba85d0b1656,22,56),(0x8d717639a374ec62c2e96,22,57),(0x1e9ae5ed08f9b8ad81a98,23,51),(0x36782e5102a20e5c97bc0,24,25),(0x120bef217ed6d8992bd5b8,24,51),(0x10380e968f4ead3f15dd0,24,52),(0x2572458211f2915725efe,25,42),(0x6bab5132a7f319cf1b656,25,43),(0x16ccab8c024803a2643e2,25,53),(0x7e01161021c85474032ca,26,48),(0x16ad78b39589ba33a88a98,26,52),(0x4a79a568489cdc2a86d720,26,56),(0x2884e2560ce92c68d27ef2,26,57),(0x1dd24d981fb38e65122130,27,52),(0x42656cb307396901bf55a0,27,53),(0x707871337565d38cf6fc2,28,52),(0x5770708369ffe8288ce818,30,36),(0x4d704d1411d3e7fe6a7d0,30,53),(0x11edd1337ee6f2354fda6c,31,51),(0x257468b7b3be355a39885a,31,53),(0x33c9a3e2bac0c59e5c7eda,31,56),(0x661cef1c271683aa369c60,31,57),(0x3f8658df0531a345352d8,32,49),(0x183288dfad742f18b13e1c,33,35),(0x31d6df280a6996b2f7b1b6,33,48),(0x23dc5b95feb9d1be49efc8,33,52),(0x3648a284cc7fefa400c1bc,33,57),(0x39ee83a2b721f49cc8b28,35,42),(0x6afcc9c9eb0a7dc90b5d0,36,38),(0xf4b262956ed022852895c,36,39),(0x9960176838150b3878f96,36,40),(0x770996f170eeae04de61e,36,41),(0x2dfaed5b8357f1b63396,39,42),(0x1068450b5e45129c8a348,39,44),(0x6be67505c6d1910dd1f34,39,49),(0x364db2174695531c747aa,39,55),(0x24926b76d6dc229fd1d18,39,57),(0x5249275d12803e8ae3618,40,53),(0x364db2174695531c747aa,40,55),(0x379b7d1ce4ab0cb39acdd,40,57),(0x155da21cc996eb72e471a,41,49),(0x2be15433713f2e43a4a8b,41,52),(0x716b788e99faa11df7cb0,41,53),(0x2b96c181cefd5d511f87b,41,55),(0x83d0d0c11a1d574fc0a7,42,43),(0x20717e5094f4c8fdd1596,42,51),(0x24c69dedec312604de391,42,54),(0x415af10bcf78fe5f11785,42,55),(0x66b6bb042b35d91262d8a,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 108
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
theorem conclusion : AffineWireTree.Solves t9395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9395

namespace W113Vega13.C00.N9396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x92bc3197a754fbca2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0xcdbea19d2f4feeee,0x210010001101,[.raw 2 0x3df7f5d 21 0x137020f38053405310530052f061304110a011911]⟩,⟨2,0x15756b917664aa214,0x120010001101,[.raw 2 0x37f7f5d 31 0x1370223395f380196350f335f30032a6e242620021810153414261301e119]⟩,⟨2,0x3a07447b18676da8a,0x110020001101,[.raw 2 0x35fff5d 32 0x1370201af3901af3801af2f0929102702de245a21461d01e61901a01805ee15]⟩,⟨2,0xbe78b16154ea81cc,0x110010002101,[.raw 2 0x35f7fdd 8 0x137020139020104]⟩,⟨2,0xf1ac885cf22b6292,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3605310a24021d041802170210140f012e02]⟩,⟨2,0x7a08f9bb57e9aa4fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x1911374daff94ed4c,0x110101021001,[.raw 2 0x35ddf7d 25 0xa3705360a35053014240220021f021d041214130133020104]⟩,⟨2,0x297d55726bfec1470,0x1021010101100,[.raw 2 0x1f7775f 29 0x1340133012c06053805370a3505320530052e1e240220041d04131915]⟩,⟨2,0x63d08efad07e7d714,0x110101020011,[.raw 2 0x35ddff5 29 0x53805370a3505320530052e1e240220041d0413191501390133013206]⟩,⟨2,0x8b556137801198ac,0x120101010011,[.raw 2 0x37dddf5 29 0x53805370a3505320530052e1e240220041d0413191501340133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9396.length) := [(0x86bb3732b2b130290,1,33),(0x58043c859d5f773e2,2,39),(0x4f55daf1ef340b382c,2,47),(0x3a83585badc3e0e24,2,56),(0xb4f4ee37507a04c64,12,12),(0xd116135feac754ff8,12,16),(0x142ed4522f86a932b4,12,19),(0x2f3dce429c38aa954,12,33),(0x12820938cdbcae64dc,12,44),(0x4a1b5322da66d7e94,14,49),(0xb91c168704281938,17,17),(0x2b282c843c1df71cc,17,34),(0x2398a9c89f80826a4c,17,35),(0x1c7e3fd1a2a9543f60,17,48),(0x3c8370b2434e1e57c,17,52),(0x1a17a6ade6ec16c84,17,53),(0x2a757b4336a15c004,18,34),(0x9020bc96e987f1b74,18,35),(0x2ab55603ada0446e5c,19,34),(0x2d1efb6b84e497588,19,35),(0xf2dddf094d83e580,19,53),(0xae723531d03d74dac,20,36),(0xddd8b0a9a3be07f58,20,52),(0x28bab75f87b38a16ac,22,35),(0x22d7c7564c969973c,22,36),(0xb752d328c857d1b3e,22,48),(0x76fc783176661190a,22,49),(0x1b0ac5863720bd07cc,22,55),(0x2d369a43da51aa2888,22,56),(0x218b0695683d5c59fc,23,36),(0x7def09f728e837e86,23,53),(0x1d9bee91b16939541e,24,51),(0x1693ccf6b5b5f2ef44,24,52),(0x2b984378703482f68,25,36),(0x850d95020abeec5a,25,39),(0x3be2acc7045b0f56,25,42),(0x2282118c31880d6a00,25,51),(0x59785900c76e589ba,25,55),(0x383c9cf6efefb940,26,35),(0x14f572e29ffb2a44,26,36),(0x2a56700c4f3ae516a,26,52),(0xe8c47588038e44d44,26,55),(0x710c616f03e2fc6f0,26,56),(0x346583427a8ce507c,28,52),(0x2ed7c3a476ba6a9d8,29,52),(0x43a9504ed0682b40ac,30,36),(0x22d49c9d9548c0e478,31,53),(0x13cab3a1974db6557c,31,56),(0x59785900c76e589ba,32,53),(0xb007d602609256d64,33,35),(0x3dd732b0c67ba9aa8,33,48),(0x38f84f54d3dcda050e,34,48),(0x5fc2c691c4c286f900,35,49),(0x746fbf99f8f8b98a,36,38),(0xec5ebc191e3b13fe,36,39),(0x49688b7e08ce87f5e,36,40),(0x39cfdd92740eb0fe90,36,44),(0x2007acafca4531cc,38,49),(0xa40e07d4e60e5e5,39,42),(0x1414594ce04703bf6,39,49),(0x2d6b26bc93a51716,39,52),(0x1a7e924c29b616aa6,39,55),(0x1ba4604aa96cdef37,39,57),(0x207257d7345d6ab8c,40,55),(0x3bfe52a27cebd8f17,41,53),(0xe3b6fd5a189afdf7,41,55),(0x14fa327c313e46942,42,49),(0x10ed9e009e2b87508,42,53),(0xb9ec599a7a8b513b,42,54),(0x1e8eb505172760360,42,55),(0x203aa84dfba21522c,42,57),(0x27a321d9abd5c2c7bf,43,57),(0x1eded2bf77cb2af6c,44,44),(0x64985a6cb2b77445e,44,48),(0x193e5c60e526b6a4c,46,46),(0x13298d3c5b997ab70f,48,53),(0x1ac970a621b963cf97,49,51),(0xf1b030e67dfbd8882,49,56),(0x1430b207fe340f9b29,51,57),(0xe134b91c06cc303ae,52,54),(0x86952aca8172dda441,54,57)]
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
theorem conclusion : AffineWireTree.Solves t9396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9396

namespace W113Vega13.C00.N9399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11f391b04726891a8518,0x210010000111,[.raw 2 0x3df7fd5 19 0x139020a3605310530021e021302120411140f]⟩,⟨2,0x1ee03b80b175341cfde8,0x120010000111,[.raw 2 0x37f7fd5 36 0x1390201af373c3601f53501e13401d7300f2c022a06283c240a22541848160a12039f1b]⟩,⟨2,0xc843195d3b91554fd86,0x110121000111,[.raw 2 0x35ddfd5 21 0x1939192f052e012a0a240a21021b0a173c11013602]⟩,⟨2,0x5cff5f9176d9c489d52,0x110101021101,[.raw 2 0x35ddf5d 27 0x53905380a350a240220021f0218021202110a1301390137013606]⟩,⟨2,0x8fcb39879a5764ccf7a,0x110121000011,[.raw 2 0x35ddff5 14 0x1360131012e0224080133020304]⟩,⟨2,0xd877786f66b70305a92,0x1021010001011,[.raw 2 0x1f77f75 37 0x12c0202de3901af3505d53301af301d2a012905bc240a2105d020018c1d461946130cd919]⟩,⟨2,0xcec7a943581c0094b9a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136021939192f052e012a0a240a21021b0a173c11]⟩,⟨2,0x3131421f23100f87d4c,0x1001101111020,[.raw 2 0x1f5d57f 8 0x137020304013902]⟩,⟨2,0x127ed5de4fc106e2e71a,0x1201101111000,[.raw 2 0x1f5d57f 19 0xa3605310530021e021302120411140f013902]⟩,⟨2,0x355dd53e7423f37a63e,0x110121001011,[.raw 2 0x35ddf75 21 0xf3605340a320f3105301424061f04191411013302]⟩,⟨2,0x19475f7ddb909fb9f516,0x110101020011,[.raw 2 0x35ddff5 25 0x53905350532053014240220041d0219021314130133020304]⟩,⟨2,0x42de2c54553f35ca8da,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x17867380104142bfc28,0x120101110100,[.raw 2 0x37dd5df 37 0x2de3901af3505d53301af301d2a012905bc240a2105d020018c1d461946130cd919012c02]⟩,⟨2,0x8e794c5578904399fe8,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x110eac5c215ef165d8a,0x1021010101100,[.raw 2 0x1f7775f 27 0x1340133012c06053905350532053014240220041d021902131413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9399.length) := [(0x14995467901519aef34e,2,39),(0xec6170e0e9274fdaaa2,13,49),(0xe3e8389476aa64e6392,14,49),(0x147792812dabd3d9fb74,16,56),(0x145bfe8aa3c4afd14b4,17,17),(0x1290bcd419b1482e1d90,17,29),(0x73a244e7ccc80fbdda8,17,34),(0x1301b30be319ce57716,17,39),(0xe1103843450dd8cbbcc,17,48),(0x423ed2293dfb8215620a,17,55),(0x592e774a718c590fe808,18,34),(0x47d9ce6756850ceddea8,18,48),(0x8b8b7167279a97ec3b2,18,56),(0x10351cc2ed78361b41ba,18,57),(0x7856fe2f960941f30d8,19,19),(0x66286d898ec3d9b61668,19,35),(0x15fbf77d19082dc6adde,19,44),(0xee4cebb521fe9a7c87a,19,49),(0x71fe93aa0d730546f58,19,56),(0x1ebec95375ea09b4e4f8,20,36),(0x2adc17a566613e4edb02,21,49),(0x598a03cb9da0fc10eaa8,21,54),(0x1d049a9755fd1b4c0e34,21,57),(0x29eb07af5fc924528d70,22,34),(0x3a01bc0f45e978178050,22,35),(0x3d4c8ba9eab62b3354,22,39),(0x508a2e262a4e8357dd90,22,48),(0x3fe48ea5a3f0582b301e,22,54),(0x120a3d20f6fac54924b6,22,55),(0x4be11fd11891c3701da,22,57),(0x46adae3e99217704c33e,24,51),(0x2e5f960c74f428159e3a,24,52),(0x17ec6cbfe3464c4c853c,24,53),(0x2a70f7749b14632ffd6,25,42),(0x88d08162851477212c0,25,43),(0x1993581bd30f5fa793e4,25,44),(0x6f457bf2791de218fd20,26,35),(0x14d4edcbe673f1c812cc,26,48),(0x51ab141c6ea192b09e4,26,53),(0x15944dbcc4a7082b9738,26,54),(0xcc4b1cef28f06b3e384,26,57),(0x202be35a2a37687b5ff4,27,52),(0x180e5559880141462414,27,53),(0x26370d2c8cfdbd399aa2,28,52),(0x1a658c281e042a1766e8,29,52),(0xea874de66b23c0e8d8d4,30,36),(0x1952a6f033453afeacda,30,52),(0x11928cbc73bf3a84b386,30,53),(0x1daf7e79c0f90f9647c0,31,43),(0x1ab12520a37729b37f4a,31,51),(0x4fb3e148e3b2d396f93c,31,53),(0x184b86f9fe246bb7b458,31,57),(0x76a9df9007ed7c08ba68,33,35),(0x4ac26c82d99972e7ef14,33,48),(0xd6b98ceec636753cbbc,33,52),(0x6a3b28af5c86aa5055e,33,53),(0x3ca81d0306f65b11f80c,33,55),(0x962f98a25cd6665024f0,33,57),(0xcacee3f125bb352a96,35,42),(0x55e53f855c675689552,36,38),(0x5f6cc4acaeb965d7efa,36,39),(0xe550fa296e30f86634a,36,40),(0x2aeb794d909d342f460,36,41),(0xf29f74c68ebc9f3bc0,36,42),(0x16c44e18dc01957e086,38,53),(0x587694b3e6545bcc152,39,49),(0x4db0c8df5d36e8a8773,39,52),(0x7703b2b251ebaea91c0,39,55),(0x6438ba078cce9e17293,39,56),(0x9e23f2a2d90f1b363ac,39,57),(0x17c0167dc6331031a7c,41,49),(0x22aa77db605793f81f4,41,52),(0xd535b5f3cfc18a0ba42,41,53),(0x1c4197cc7b2daed12e5,42,44),(0x33150627e4f90580756,42,52),(0x3ca82b5bd740f9b24b2,42,57),(0x1ca61e0b344a89f5895f,44,56)]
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
theorem conclusion : AffineWireTree.Solves t9399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9399

namespace W113Vega13.C00.N9401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e1aa,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,90719,0x1020010001111,[.raw 2 0x1ff7f55 21 0x13a020a360a330f3105250a240a230620041d1411]⟩,⟨2,0x28197,0x110101020011,[.raw 2 0x35ddff5 29 0x1350224020b06053a0f36053505340f330532021f021a021804111e15]⟩,⟨2,0x1a74f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x340bd,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136021933232e012a012946240a21141f0e1b7811]⟩,⟨2,62773,0x1001010121000,[.raw 2 0x1f7777f 23 0x13602053a0a330531052e0a2404210220021d02130f13]⟩,⟨2,31381,0x111021000011,[.raw 2 0x357dff5 27 0x1360131012e06053a0a360a3328240220021f021a021802111913]⟩,⟨2,1149,0x120101111000,[.raw 2 0x37dd57f 25 0xf360a310530142414230620021f021d1411013a0133013106]⟩,⟨2,24566,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩,⟨2,0x1c056,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9401.length) := [(6242,0,0),(13374,0,1),(13866,0,2),(12645,0,3),(13174,0,4),(13005,0,5),(13245,0,6),(12966,0,7),(12990,0,8),(13111,0,9),(12871,0,10),(13182,0,11),(12762,0,12),(0x4cba4,0,34),(0x25b690,0,35),(68153,0,39),(0x17d7fe,0,54),(5934,1,1),(12246,1,2),(13363,1,3),(12876,1,4),(13267,1,5),(13191,1,6),(13424,1,7),(13236,1,8),(13079,1,9),(13225,1,10),(12608,1,11),(12504,1,12),(0x7f1ce,1,56),(5775,2,2),(13921,2,3),(13096,2,4),(13131,2,5),(12598,2,6),(12962,2,7),(13095,2,8),(12881,2,9),(13295,2,10),(12904,2,11),(13326,2,12),(0x749e9,2,34),(0x3540a6,2,49),(0x6dc8a,2,54),(6120,3,3),(12631,3,4),(13006,3,5),(13506,3,6),(13501,3,7),(13053,3,8),(13180,3,9),(12928,3,10),(12783,3,11),(12689,3,12),(0x7d030e,3,36),(6730,3,51),(6266,4,4),(13045,4,5),(13247,4,6),(13660,4,7),(13113,4,8),(13120,4,9),(13083,4,10),(12584,4,11),(12928,4,12),(6488,5,5),(12967,5,6),(12928,5,7),(12967,5,8),(13004,5,9),(13012,5,10),(13145,5,11),(13171,5,12),(6323,6,6),(12683,6,7),(12973,6,8),(12913,6,9),(13060,6,10),(13265,6,11),(13517,6,12),(6066,7,7),(12907,7,8),(12893,7,9),(13003,7,10),(13726,7,11),(13328,7,12),(6493,8,8),(13004,8,9),(12989,8,10),(13151,8,11),(13170,8,12),(6518,9,9),(13060,9,10),(13120,9,11),(13139,9,12),(6476,10,10),(13073,10,11),(13031,10,12),(6217,11,11),(12814,11,12),(0x5086a,11,53),(6158,12,12),(0x38b5b,15,35),(24827,17,48),(0x2c270,17,56),(0x24dd3,18,48),(5837,18,53),(0x21dfa,19,34),(86943,19,49),(85325,19,53),(73502,22,35),(0x75167,22,36),(0x1c0da,24,51),(242,25,39),(0x19266f,26,35),(0x19798,26,36),(0x6119e,26,48),(0x6bb7b,26,51),(92544,26,56),(0x58e5d,27,35),(0x3f8a6,29,53),(83020,31,35),(55714,32,53),(0x6ceca,33,35),(0x1ac01,34,34),(0x3f1e86,34,36),(0x3d060,34,46),(0x268691,34,49),(0x2b0f1,34,50),(0x34d73,34,52),(43982,35,39),(31566,35,40),(0x7e5af,35,50),(0x478a1,35,52),(32837,35,56),(0xbc789,36,49),(0x2e935,36,50),(0x22ca53,36,52),(0x105502,36,53),(0x82202,36,58),(6142,39,51),(33447,39,52),(38715,42,54),(0x27d9c1,46,49),(0x123c5f,46,58),(93508,47,49),(0x95c57,47,57),(0x5a01d,47,58),(0xe6e47,48,52),(0x34255,48,53),(0x6e3fa,48,57),(0x4dace,48,58),(0x68f4b,49,49),(90136,49,51),(0x9e97b,49,52),(0xfa9d8,49,53),(0x6f65d,49,55),(0x83eaa,50,53),(0xb6b9b,51,52),(0xff8b7,51,57),(0x32447,52,52),(0x7ac55,52,54),(0x96da8,52,55),(0x1071c8,53,54),(0xe4988,54,57),(0x2c1e8,54,58),(0x27c99,55,56),(0x31799,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(723,![12,-40,-17,-9,-24,9,16,38,9,5,6,-33,-22]),(2035,![21,-16,-40,29,7,1,-16,-12,1,-5,7,5,13]),(1605,![19,34,-6,-10,-28,-6,-15,24,-6,-1,0,-17,40]),(23219,![0,0,0,1,-1,0,4,0,0,-4,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t9401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9401

namespace W113Vega13.C00.N9402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19398fc6b6692586c,0x210010001111,[.raw 2 0x3df7f55 10 0x13202013a0138013706]⟩,⟨2,0x71453ead6a137f8a,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013702]⟩,⟨2,0x29f1fa2a723f6d2f2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136021933232e012a012946240a21141f0e1b7811]⟩,⟨2,0x12020bf46b287819a,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013a02]⟩,⟨2,0x8d53da7ada1879e2,0x110101020001,[.raw 2 0x35ddffd 16 0x13a0138013502240801330203020106]⟩,⟨2,0x15df7875733155f68,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x259235b6c866aa144,0x120101010001,[.raw 2 0x37dddfd 18 0x13a0138013502240801340133012c020108]⟩,⟨2,0xe99a39befe7325d8,0x110101020011,[.raw 2 0x35ddff5 27 0x53a0f3505330f320a30052e32240a23061d041323150133020304]⟩,⟨2,0x2a5e64cbffdc265e,0x101101210000,[.raw 2 0x375ddff 12 0x13a02012c02240223020208]⟩,⟨2,0x957cd3c8b0e5e8b4,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9402.length) := [(0x1d1068de85066a7778,0,35),(0x134437808da05540,0,47),(0xd27b42fee92c4176c,0,54),(0x7ed985688cde5c916,0,58),(0x1298196e65e534d96,2,39),(0x1a99a967d87c9ddcc,3,56),(0x2b3ce4564319f35a8,17,48),(0x3e9d099c272c69b0c,17,51),(0x4f3dc9fb1378d8b2,17,55),(0xc350e05ff92c0cb14,18,35),(0x6582ef4df5aa66a88,18,36),(0x6d58e56cc1e6fd578,18,48),(0x1668cd627282db8a,18,50),(0x3b4877079ba800e24,18,51),(0x149b83db2ba4887ac,19,19),(0xa470af2276bc1bc0,19,50),(0x1b75f8f18eb3597a,19,53),(0x771478f322d98a36,21,46),(0x89ffbeca1c5c9861c,22,35),(0x71d431e3c17bfeba8,22,36),(0x2e1dec8d8fad4d24,22,39),(0xd1df412596cf348e,22,43),(0xfcb781f8af11b6cc,22,47),(0x300a3cde79dd059e0,22,56),(0x2625742e439ef73e4,23,54),(0x69e780034afec71a0,24,35),(0x401f5fad9919fd8,24,39),(0x8eef054e69ca462c,24,46),(0x7fe1f9c7737ded58,24,54),(0x10876d07b4228e584,24,56),(0xab7c032a2e241426,25,46),(0x11fa7d8f02410fc2e,25,50),(0x2c4bda1f8cf601a0a,25,51),(0x446719d6781b030f0,26,35),(0x3f53b7091b8c7512,26,46),(0x2877749416bb27e64,26,48),(0x27007a645a415cc1e,26,51),(0x57b18809bfd93852,26,56),(0xdb63028a3eb2179a,27,46),(0x42b5cee73a71d7654,28,36),(0x2a106c26b792c9880,28,53),(0x3da71801c534440,28,56),(0x2fc5fd0e6b1eb7efa,29,53),(0x554ad75b5f4f03224,30,36),(0x16641987573c477da,31,43),(0x330fd860039d05fe8,31,46),(0x39bbaac25b35fd96,31,51),(0xba81c3c3e4f8df074,32,36),(0x1055e3a20d383da14,32,53),(0x886ec3c89cd20c42,32,56),(0x5e712bf2eacbad6c,33,35),(0x1a6eba563d75824f0,33,36),(0xa3117dabcbd3e4de,33,48),(0x12f1e0670f373d788,34,34),(0x133afc2b1d5c490a22,35,49),(0x5b1b102930f3de250,35,53),(0x70a166f7f01b2022,36,39),(0x14c6b6e5adc9f886c8,36,44),(0x8a6b2a2a6ab073bbc,36,54),(0x9fc504386ef04b,39,42),(0x16a3ba4195be0cb9,39,49),(0x6088b69869cd1d0a,39,52),(0x26f1259aa59f25a6,40,50),(0x18ce1878337600f2,41,53),(0x88633c302f61a015,42,49),(0x9dc38c103b13d04,42,50),(0x58adace7a0a3ce4a3,43,44),(0x1d5d8067a8ac10b9b,44,52),(0x3b0625456d56b4a86,46,53),(0x395b95920c13df364,47,52),(0x42a84b016ea915032,48,50),(0x2625d7c41fd9ae2f5,48,52),(0x67e4a61279988aa2c,49,51),(0x4f5d18f18f1e03bbf,49,58),(0xc409496ba09c77b40,50,56),(0xa224b681e816c48ad,50,58),(0x9aadcef3a10527ac2,52,54),(0x246aa3326ba51c023,52,56),(0x9bd3879fdec79faaf,53,56),(0x14360acb23f5b421f,53,58),(0x2107c91ddedd7dff2,54,56),(0x206f46b02ca711d73,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t9402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9402

namespace W113Vega13.C00.N9404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x632c2cd5eac65a3ffdec,0x110020001111,[.raw 2 0x35fff55 14 0x13202013601330131022402060a]⟩,⟨2,0x42010ab64a9eadb28a0e,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013702]⟩,⟨2,0x847c36db2b7ecf5039ce,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3559cc8bc04c5044e054,0x1001010121000,[.raw 2 0x1f7777f 21 0x1360205390a330531052e0a240621022002130f11]⟩,⟨2,0x10f81aaf061c9de1dfef4,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x56f4ab03fc559977b1b8,0x110121000011,[.raw 2 0x35ddff5 14 0x1360131012e0224080133020304]⟩,⟨2,0xb49e2f1a49be34eb5b6,0x110101020111,[.raw 2 0x35ddfd5 21 0x5390a330531052e0a240621022002130f11013602]⟩,⟨2,0x71a6d1c54cbae28384,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x119f13bebd407ffe0f2,0x110101021011,[.raw 2 0x35ddf75 29 0x193805352d321e300a2c28240a21021d061c0619021304124119013302]⟩,⟨2,0x17ae704ac8a6122a08ca,0x120101111100,[.raw 2 0x37dd55f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x3283502ba532e43bd532,0x1021101110000,[.raw 2 0x1f5d5ff 33 0x1aa39233832373c3546345f333c30022a462432200a180a17181201aa1b013202]⟩,⟨2,0x2e626819903b5a6f4024,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9404.length) := [(0x112230d938c923160bf4,0,40),(0x14baca2c8d6772e1a4b3c,11,22),(0xdee9b1fe577728e8031c,11,26),(0x51db8705463c6f9a9f10,12,19),(0x11ece4df86a1a87fd358,14,14),(0x571e92d30a59a87cf3d4,14,17),(0x962be64e5f6eaa49a588,14,56),(0x2f275ab886e6de971e332,14,57),(0x4c08f30a87b496ef2f0c,15,35),(0xebf79fae00a9079e7a4,15,56),(0x67f7d0585c3b4be3174c,17,19),(0x3b1e4aed556b2436d2b2,17,47),(0x2a0237ec6b65687546,18,40),(0x11927795108443c4dec68,18,46),(0x14bab62506e7d6fb7556,18,49),(0x1d78de914d6a8a8aaf1e,18,51),(0x1d82d33f85e2f414070ac,18,57),(0x6467cb032c44075718a0,19,19),(0xc05556e9a47d61a58cc,19,33),(0x59454bf3605c360f320c,19,35),(0xe2d8923ee0d921bc12b4,19,50),(0x1774de008c36427437918,20,36),(0x20bb4cd02d3ce32a1f408,21,36),(0x14259ece76bc776ab976a,21,56),(0xa3e52f2ce6e1147e144c,22,36),(0x1090828bf48315f1652ec,22,46),(0x1b3751aa1756193e856a2,22,51),(0x111b7e676771953b807bc,22,54),(0x14c219b6936e8b0a425c,23,36),(0x8960a7c5057efdccad8e,23,52),(0x13e2752f5a5a92aef23e2,23,54),(0x59c52bb4326a96a1af9a,23,56),(0x6270d53655c2c7a56234,23,57),(0x1250990226285cf7be50,24,54),(0x8cd3961f88fe8e416a78,24,56),(0x13f838cc73086808d4a4,25,25),(0x9124b165b08416f96894,25,36),(0x31e8711fc63d3899192a,25,43),(0x5a4370f147fb29e586e,25,53),(0x1cf0b5ff63510a8a1f4d0,26,35),(0xa38f61c208c018a3239c,26,48),(0xc1cd3e06595d69947520,26,51),(0x279bb3acf3ca8a74edca2,26,57),(0xcfb21ad4372100306a0,27,52),(0xc808cad40f3118f910b4,28,35),(0x15c4ef3b8ae029e74ceec,28,36),(0xbce6f3d7370bdfb44f1a,29,53),(0x14981f7c71865c1567154,31,46),(0x367c8abf0ca64fe70cbc,31,52),(0x2075a125f4529961a8540,32,35),(0x52efe882db19d85bfca4,32,36),(0x1318fc0d4fcd72523fb80,32,56),(0x25cc172bd2149cda925bc,33,35),(0x283ef308554c2a79d36d8,33,36),(0xa632a943af59fcb12b2,33,46),(0x4ef8ef2f002dbf09d00a,33,48),(0x16194a1c9329711ea9b96,33,50),(0xdb519bc50a0a45d55b5a,33,56),(0x159085f737e30d0e08544,34,34),(0xc38f468d644d76b9290,35,41),(0x35ef6fa00b586f3405eec,35,50),(0x18abe8df0d0a81e3b61a,36,38),(0x1e6c12c14ffabf8448ba,36,39),(0x548fc377d0da0a6a8fbc,36,40),(0x1116fa6df08c5add5fce,39,46),(0x1086fa0c7cf8b1445aec,39,50),(0x155e7bc4a33233a8bf9e,39,57),(0x124b0eb448bd1261b88f,40,52),(0xe3bab0b2a9a328d69db,40,53),(0xf117e8bf831b6170992,41,53),(0x1e4d1da8292ed2b032c1,42,49),(0x11f0b6e28e2bd6dbeb34,42,56),(0x1b6764f0d60108136327,42,57),(0x13db3426be26f54964c36,44,57),(0x1a6920552eeb46096e741,46,52),(0x9a379cd9bc944c771835,48,50),(0x329a7e2ca25bc12d16e22,50,52),(0x67b7fb6fb60c5a6a76b8,50,53),(0xf179940c2c60284318ac,51,56),(0x213f70904edec137021de,53,54)]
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
theorem conclusion : AffineWireTree.Solves t9404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9404

namespace W113Vega13.C00.N9405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2a64d,0x110020001111,[.raw 2 0x35fff55 14 0x13202013601330131022402060a]⟩,⟨2,0x277df,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013702]⟩,⟨2,95917,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,83597,0x1001010121000,[.raw 2 0x1f7777f 25 0x13602053505340f33052e1e240a220a21041d0213040e1e15]⟩,⟨2,0x3d1c4,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013902]⟩,⟨2,42802,0x110101020011,[.raw 2 0x35ddff5 14 0x1350224020b0601390133012c06]⟩,⟨2,0x2ca71,0x100102111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,9076,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9405.length) := [(4949,0,0),(9077,0,1),(7185,0,2),(7934,0,3),(7875,0,4),(6728,0,5),(9217,0,6),(7800,0,7),(7957,0,8),(7926,0,9),(9529,0,10),(8645,0,11),(7694,0,12),(0xa7ad8,0,34),(0x869e7,0,35),(21101,0,39),(0x74e1e,0,48),(0x20ee0b,0,51),(0x106a4a,0,54),(0x189352,0,56),(4395,1,1),(7830,1,2),(8013,1,3),(8168,1,4),(7756,1,5),(8598,1,6),(8049,1,7),(7998,1,8),(7990,1,9),(8794,1,10),(8382,1,11),(7759,1,12),(4496,2,2),(8385,2,3),(8478,2,4),(9361,2,5),(7587,2,6),(8543,2,7),(8359,2,8),(8351,2,9),(7416,2,10),(8028,2,11),(8465,2,12),(0x6c2a59,2,34),(0x15ad4c,2,35),(0x931c9,2,54),(4157,3,3),(8243,3,4),(8391,3,5),(8147,3,6),(8306,3,7),(8378,3,8),(8422,3,9),(8057,3,10),(8217,3,11),(8460,3,12),(4103,4,4),(8638,4,5),(8072,4,6),(8349,4,7),(8290,4,8),(8302,4,9),(7994,4,10),(8230,4,11),(8311,4,12),(5060,5,5),(7168,5,6),(8701,5,7),(8332,5,8),(8306,5,9),(6952,5,10),(7832,5,11),(8457,5,12),(4430,6,6),(7957,6,7),(8157,6,8),(8167,6,9),(9010,6,10),(8434,6,11),(8023,6,12),(4195,7,7),(8289,7,8),(8299,7,9),(7911,7,10),(8135,7,11),(8392,7,12),(0x666b0,7,36),(4184,8,8),(8373,8,9),(8088,8,10),(8190,8,11),(8454,8,12),(4179,9,9),(8056,9,10),(8184,9,11),(8450,9,12),(4617,10,10),(8516,10,11),(7895,10,12),(4160,11,11),(8121,11,12),(0x3e5f8,11,22),(0x22c7e,11,26),(0x1070b4,11,53),(4343,12,12),(0xc52b9,12,49),(0xc953a,12,50),(11836,14,44),(0x47da3,17,50),(25250,18,34),(0x26c3c,18,51),(2475,18,56),(0x78dd0,19,49),(0xdba21,20,36),(0x77a59,21,36),(0x2c6c8,22,47),(0x41e58,22,49),(0x914c9,22,54),(44354,24,35),(3868,24,39),(0x3b538,24,54),(0x5123f,25,36),(0x274c3,25,49),(0x2e9c4,25,51),(0x3679c,26,34),(0x33080,26,35),(0x482b8,26,48),(0x27c0f,26,49),(62057,28,36),(0x9a56d,30,36),(24824,31,34),(0x40d5c,32,56),(0x12aed3,34,36),(0x6a1e1,34,46),(0x75442,34,49),(0x19422f,34,50),(0x213fcc,34,57),(0x6cb2f,35,49),(0x1ee29,35,50),(0xbef92,35,51),(0x1ebbd7,35,53),(90732,36,40),(0x188c4,36,42),(0x496456,36,44),(0x5d8f28,36,53),(0x112bda,36,54),(0xc16bd,36,56),(36147,39,53),(18797,42,49),(0x1cfc17,43,51),(0x37a695,44,46),(0x290f77,44,49),(0x1d883d,44,51),(0x39d293,44,54),(0xa7b23,45,56),(0x104148,46,53),(28666,47,53),(64437,48,50),(0x3bd31,48,57),(0x16b683,49,53),(0x29b1e,50,50),(0x14ae08,50,52),(0x1e5343,51,56),(0x90280,52,52),(0x983f7,52,54),(0xaf4b0,52,56),(0x957c0,52,57),(0x195c54,53,54),(0xdac09,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68074,![1,-4,-1,-1,-2,1,2,3,0,0,1,-3,-3]),(0x207f7,![0,3,1,-4,-4,0,1,3,1,1,-2,-1,4]),(2923,![25,-5,-40,3,10,17,-26,10,-11,-11,0,-16,29]),(314,![14,38,9,-19,3,37,-11,1,-22,-22,-1,-2,-40]),(2762,![40,18,-26,-6,-10,-40,25,-11,-5,-5,32,9,-11])]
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
theorem conclusion : AffineWireTree.Solves t9405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9405

namespace W113Vega13.C00.N9410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37a83276f15797127d9ec2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1e319c96b8754c4cd32f68,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x1e9b3320a741f5f8741906,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2c7217ae4b8bc1bf32e42c,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x204cb96be15d90cc7dd524,0x1001010121100,[.raw 2 0x1f7775f 12 0x13302030401350224020b06]⟩,⟨2,0x220d1b72b60bee17cc17c4,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0xa3e9d462f9909d1c751da,0x1000110121100,[.raw 2 0x1fd775f 25 0x53a05330532052d1e24022002190418021114130135020b04]⟩,⟨2,0x38b0a2a7a08d0c6ed61f2e,0x1020110101100,[.raw 2 0x1fd775f 14 0x1380134012d0224080135020b04]⟩,⟨2,0x109f672946ab084f2cd3b2,0x1020010001110,[.raw 2 0x1ff7f57 28 0x13a0219374b366433012a0329012832220a20141d461c0a1201e117]⟩,⟨2,0x429ed65920e00ff3499ce6,0x2010010001110,[.raw 2 0x3df7f57 25 0x13a020539233305300a2e012a282414230c1d02131c124615]⟩,⟨2,0x1101531fcac2a4e23bee0,0x111001020011,[.raw 2 0x357dff5 25 0x135020b04053a05330532052d1e2402200219041802111413]⟩,⟨2,0x1c78a92b4ecca6af811732,0x20011000111,[.raw 2 0x3ff5fd5 27 0x13702053805310f30052c0a231e22021d021c041802110a0b1417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9410.length) := [(0x21d2eedf67c013556d2088,3,32),(0x195c667a9f1bd317a514e0,3,40),(0x271d71d8f312bc0481602c6,3,48),(0x1740181f598a0c62d46adf0,11,17),(0x174fc6a9360796235829ec0,11,26),(0x98da1fc35b5608ce7092,11,39),(0x5bbaa8c7c77d41beeda168,15,50),(0x429cc52a08dbd5876295de,15,58),(0x32735a3098bd39402e8aec,16,35),(0x3c004f38e65c223b85997c,16,55),(0x4d61e200392545090876fc,16,58),(0x1df2bdaab58f32d0181404,17,19),(0x175bc0ac43eb182f139d8b4,17,36),(0x1731deab726a7510cc909a,17,48),(0x61dcd9f89bc9160d1875d8,17,49),(0x1aa38ab4635293d5db0008,17,57),(0x32cbad5c8acce839630c00,18,25),(0x9193371d3d2a9a8f53c626,18,47),(0xd1ffcee1a96312d56e9f98,19,35),(0x7347395dd73e5f5eed6c8,19,51),(0x155ec0d7ee7d667b8f5ea8,19,54),(0x2553c5213e630302409b1e,19,57),(0xaef1d7f1ab7a043c6473c,21,36),(0x56525102c43282ea5cbf74,21,58),(0x2f505eb30d7007a3460550,22,58),(0x43b781665379ea0eb5ecf0,23,34),(0x5f04fc8e09b44cec960704,23,35),(0x1b7bcdb125d3e62f30c5a8,24,32),(0xb5631621802d1dfb000520,24,34),(0x127e3032a04f50baa290,24,40),(0xdc4569ac26f2b5e4726f14,24,51),(0xaddd756976ae1786fa5e88,24,52),(0xc112e46589a8646415c2,25,42),(0x249afd5e137c885620a8da,25,49),(0x158d767fa9951c0cbcf340,25,57),(0x98063b1047a74dfefed312,25,58),(0xc48e008b8abbde0b35f958,26,35),(0x490bbc5741f8f072ff0018,26,48),(0xc01b52893f6c46d8910ece,26,51),(0x2aa4a6dabc57abb3caf116,27,49),(0x4b1c6a851da72245aeb338,28,34),(0x12f67ec62d4bbb940deaf0,29,32),(0xc0e34ffc2f042f7e27898c,29,34),(0x96ce0b4a69bb52a087ea60,29,35),(0x423b993c309931d549812,29,50),(0x23dcf062b5aacfedd44394,29,52),(0xb15dae57a382a785cf6292,29,53),(0x18bf2bd07683540908bdc30,30,35),(0x12db0c748f452a16943a8,30,40),(0x4aa9c9bcd4d2ea8f3d218c,30,52),(0x44c9c6f1ba57dc3ea38dbc,30,58),(0x56bcc5bdf13c95ca578fe4,31,35),(0x11999cf9de58ea065d7a64,32,50),(0x57ce0b239c561fa8e116d0,32,58),(0x962696a0b3a6998d6744c,33,34),(0x55c9ba9ba312b4ba32b276,33,58),(0x7ebf20de583ca70862b98,34,38),(0x434c0ff834baa6145aad2,35,41),(0x1a2b435a3a1c99cbda2eb2,36,39),(0x67795471e46d4f096bac1e,36,52),(0x51b5206d76f7619e88ddf,37,39),(0x1fa354fcd4f51e6a3ecc6,38,49),(0x2b9fc2f548ee1d14c21e,39,39),(0x14ab02a3c50f848dfb990,39,46),(0x1d78b0ddfbd5628b22c336,39,51),(0xd04e0be16a88121cdd36,39,58),(0x27171fe7b3553ffa66bd8,40,58),(0x223fb6eb9d32cb3fadbfe,41,50),(0x4750660079166ef293aa0,42,47),(0x5fe0978e97d2949623e5a,42,50),(0x7172b9d6d69bca5ddc3467,46,50),(0x33e169681a592386d2f56e1,47,49),(0x3c3dc139d7c846b1fec2f4,47,52),(0xb69d56da24ee591f7d803c,48,52),(0xddb7b6b6619cad2ae0e38,49,51),(0x55381dab58595c9df545e,50,50),(0xef7ac72b18770e07e58bf5,50,56),(0x2fcfbe3c637d76b36b710f,50,57),(0x66603cbb59870ce176aab,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 111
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
theorem conclusion : AffineWireTree.Solves t9410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9410

namespace W113Vega13.C00.N9411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2126f,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2317c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,64675,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,5006,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,65051,0x1010010000112,[.raw 2 0x1df7fd7 8 0x13902013a020304]⟩,⟨2,0x256d2,0x1010010001112,[.raw 2 0x1df7f57 8 0x139020304013a02]⟩,⟨2,0x1ad47,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x2a253,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,33055,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x1c87f,0x1020110101100,[.raw 2 0x1fd775f 14 0x1380134012d0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9411.length) := [(6237,0,0),(14235,0,1),(14245,0,2),(13963,0,3),(12334,0,4),(14160,0,5),(14210,0,6),(14211,0,7),(14201,0,8),(14183,0,9),(14141,0,10),(14304,0,11),(14243,0,12),(7414,1,1),(14400,1,2),(13762,1,3),(14737,1,4),(13326,1,5),(14049,1,6),(12976,1,7),(13284,1,8),(13277,1,9),(12704,1,10),(14095,1,11),(14612,1,12),(0x13572c,1,48),(98739,1,50),(0x4c929,1,52),(0xdb13c,1,56),(0x12937f,1,57),(7097,2,2),(13676,2,3),(14497,2,4),(13469,2,5),(13906,2,6),(13240,2,7),(13476,2,8),(13415,2,9),(13020,2,10),(14013,2,11),(14300,2,12),(7283,3,3),(14681,3,4),(13642,3,5),(13558,3,6),(13508,3,7),(13440,3,8),(13676,3,9),(13762,3,10),(13193,3,11),(13622,3,12),(0x90be93,3,35),(0x252905,3,48),(0x1e68be,3,50),(0x979cd,3,51),(6494,4,4),(13973,4,5),(14235,4,6),(13755,4,7),(13845,4,8),(14041,4,9),(13751,4,10),(14054,4,11),(14551,4,12),(6905,5,5),(13593,5,6),(13937,5,7),(13827,5,8),(13820,5,9),(14026,5,10),(13581,5,11),(13402,5,12),(6921,6,6),(13524,6,7),(13638,6,8),(13562,6,9),(13397,6,10),(13920,6,11),(13996,6,12),(7088,7,7),(13972,7,8),(13931,7,9),(14292,7,10),(13549,7,11),(13152,7,12),(6960,8,8),(13812,8,9),(14056,8,10),(13716,8,11),(13380,8,12),(6920,9,9),(14037,9,10),(13533,9,11),(13370,9,12),(7322,10,10),(13307,10,11),(12828,10,12),(7082,11,11),(14089,11,12),(0xa6a76,11,19),(0x156334,11,35),(0x1e7d1f,11,49),(0x29767,11,53),(0x149a3e,11,54),(0x1618cf,11,55),(7246,12,12),(0x166882,17,36),(4647,17,47),(0x4397b,17,48),(0x68914,17,50),(0x8fe66,17,51),(0x73956,17,56),(0x193d3,18,36),(0x51445,18,47),(0x45564,19,51),(0x2ffc6,19,56),(0x731d5,24,34),(0xfc182,24,35),(0x46220,24,48),(38970,24,51),(34763,24,52),(0x8e56b,24,56),(0x16212c,25,35),(0x1a6bb,25,52),(73831,25,57),(0x2f483,26,48),(0x100974,29,35),(0x6f986,29,49),(0x3dc7c,29,53),(40936,29,54),(0x1b9cd,30,35),(0x66fd4,32,34),(14974,32,50),(0x1e088,32,53),(0x18b67d,34,35),(0x154d5f,34,51),(0x7e787,34,52),(39696,34,58),(55361,35,39),(0x65307,35,48),(0x2702e4,35,50),(27197,36,39),(0xecd0c,36,49),(0x2b0deb,36,50),(0x105386,36,52),(0x1f8a46,36,55),(0x40d68,36,56),(1589,39,39),(108,39,40),(37064,39,51),(0x66130,44,51),(0x163ffd,47,49),(0x12736f,47,52),(0x30383,47,54),(11517,47,56),(0x46489,48,49),(0x787db,48,50),(0x88c6b,48,52),(35903,48,55),(0x8db78,49,51),(0xe2a2a,50,50),(0xf1c5f,50,51),(0x415f3,50,55),(0x23879b,50,56),(30067,50,57),(0x42ad8,51,56),(0xcde3e,54,56),(0x200b68,55,56),(0xdf54e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(593,![1,40,26,2,19,-13,12,-25,-14,-14,-36,14,33]),(56490,![1,-2,3,-3,3,-1,-3,-4,1,1,1,0,-2]),(287,![10,-1,4,-40,-23,1,7,8,10,-1,-5,24,6])]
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
theorem conclusion : AffineWireTree.Solves t9411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9411

namespace W113Vega13.C00.N9412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2060f58cea527652514c,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370222020c06013902]⟩,⟨2,0x9964d9800de1394a7778,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360133012c06013902]⟩,⟨2,0x1a714c769096cdf322e2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x150f8616ecf25f3d4960,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x345fa9fda8401592e6e6,0x10012000111,[.raw 2 0x3df7fd5 19 0x137020a39053805300219041202110210140f]⟩,⟨2,0x384731c238c6fba2e260,0x110020001111,[.raw 2 0x35fff55 12 0x1320201390133012b022408]⟩,⟨2,0x132b7b29ce2c7645131c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xe6678e7a8d5ebb82a8a,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x2dccd5383286c5641e1a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x326da26579192127abbe,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x68330d7d30ce1cb02da8,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x1e1ec3e7caecf9eef062,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩,⟨2,0x90c039eda26b893f4d2,0x1000110121100,[.raw 2 0x1fd775f 12 0x13302240203060135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9412.length) := [(0xb907af4702afd489d8a0,3,25),(0x1fa170f47d21658e53378,11,17),(0x98d6fad5f98e3cf8214,11,19),(0x910d417ca88c4825656e,13,50),(0x3aece7348bf1b97945f8,13,55),(0x8856b74e7356a2090672,14,50),(0x101c5ad6ea6a425e3fea,14,56),(0x26ee6f63801d14509fbc,15,34),(0x9db6c3b93a7804dadf8,15,35),(0x3fd860412c690fba96,16,54),(0x50e5ff5a47bde3a5040,17,25),(0x173c94c4c15cb7e58529c,17,36),(0x6f8b07af50ba1412f50e,17,47),(0x6d0df645624164bded4a,17,48),(0x1477170a1706716cfe9e6,17,56),(0xee12307e65dc4b2eee8c,18,25),(0x14e5629c33fa0f0a8b2,18,39),(0xcd2b2b7e0d9a28c93408,18,48),(0x1177f4f5ddaf8c8aeda86,18,57),(0x13147260ab4f603a91d8,19,19),(0x2f0a2b8b93689eabb3a5c,21,36),(0x28ee327abd4411dcc252,21,50),(0x5547e8c43fa3df7232e4,21,56),(0x8635cc31db867177b220,22,36),(0x12a53090ea2441d27b52,22,47),(0x496b272bc9523a30dba0,22,50),(0x284e5bfc78eddabcf11e,23,57),(0x39e84b80b6d163b7212,24,51),(0x21c6f5587ace4f78338,25,25),(0x1ea3cf642b9bbfd22d2c,25,26),(0x335cf23543a46bec7b2,25,39),(0x3eb85dafad16dd64d3e8c,26,35),(0x13e3d593524382f49ee04,26,36),(0x2c8bc87802feb201642a,26,47),(0x8193bac1ec7c0c8aa596,26,48),(0x58096253108771fdd8a4,26,51),(0x20b1ef6035dd0174351d8,26,56),(0x82d7477d1c8159b17fae,27,56),(0x45750eaa95c04420db30,29,29),(0x434d6214c8ea4d50778,29,34),(0x51570734e0168816a66c,29,49),(0xd61b4e79edb45404e5c4,29,53),(0x35ec3e60b24446c753d2,30,55),(0x19ebfd5592ec46027379c,31,35),(0x75f4f831d873a78a9264,32,34),(0x1c04f753a64ac4527d12c,32,36),(0x101e9ab30a9731eba160e,32,56),(0x18fe5b51547924a0553c4,33,36),(0x1874e885af63759daa1d8,33,50),(0xafe1b93108f24459b940,33,56),(0x3acd94855f6ab731cc18,34,40),(0x6c7e9de55ed36adf488,34,41),(0x7c3cf93edbb8d7530dc,34,42),(0xf029f557a25377002b6,35,38),(0x11b76568888718fa34a0,35,39),(0x192dd2608f445c4d1f14,35,42),(0xc1f4f9dfe4266f6c334,36,38),(0x1c4c93682d64994c7e6,36,39),(0x2a597b252acdc8e96be8,36,42),(0x259d1387ebd724af789a,38,55),(0x216f042d1ff67e7745,39,39),(0xbcc164c7269395f4d69,39,55),(0x125b5f5a22a4f4f4b6f8,40,44),(0xbc7c280733be50b342,40,49),(0x3a077cb8d039d425eee,40,55),(0x1e35737ef96e8c7b96a4,41,50),(0x4663cf6d325cfaa7245,41,54),(0x2638c4cf24d72abd5080,41,55),(0x2813e7070449fecb49dd,42,56),(0xaac4c494d098129e13a,44,46),(0x1080404140a6ae7686a42,44,55),(0x52086158987992dfdf3c,47,54),(0x6a15db1d830d6c568982,48,55),(0x141c8e12311d3dc20301,49,49),(0x1d19a6dae012f7785bbb,49,57),(0x22f495b7ae21f274c0f9e,51,53),(0x359aa6b6727092943057,51,56),(0x2e7f1a91baec485ac37b4,53,55),(0x1c90f12a20f059578605d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9412

namespace W113Vega13.C00.N9415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2ed96,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x196aa,0x110101001112,[.raw 2 0x35ddf57 10 0x136020304013a022204]⟩,⟨2,0x390a5,0x120010001101,[.raw 2 0x37f7f5d 32 0x1390201e135193464337d30012a042701c824642214201e193c14321301fa19]⟩,⟨2,0x4913e,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,58572,0x1021010001011,[.raw 2 0x1f77f75 35 0x12c02193a193903a93605a3334b30322f082a0c2903c22403902303d620781d09fb19]⟩,⟨2,2739,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩,⟨2,0x1ac9e,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13a022204012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9415.length) := [(2413,0,0),(3815,0,1),(4140,0,2),(4162,0,3),(5353,0,4),(4045,0,5),(3573,0,6),(3685,0,7),(4170,0,8),(3969,0,9),(3776,0,10),(3994,0,11),(3788,0,12),(2039,1,1),(4365,1,2),(4431,1,3),(4120,1,4),(4333,1,5),(4008,1,6),(4020,1,7),(4432,1,8),(4240,1,9),(4145,1,10),(4345,1,11),(4105,1,12),(0x4931fe,1,35),(59142,1,49),(0x168eb8,1,54),(0xe3d89,1,57),(2039,2,2),(4044,2,3),(3698,2,4),(4074,2,5),(4546,2,6),(4458,2,7),(3974,2,8),(4234,2,9),(4324,2,10),(4121,2,11),(4326,2,12),(1993,3,3),(3582,3,4),(4074,3,5),(4614,3,6),(4544,3,7),(3928,3,8),(4222,3,9),(4362,3,10),(4095,3,11),(4396,3,12),(0x1229c8,3,35),(74736,3,39),(0x20404d,3,48),(98181,3,49),(0x1ebaff,3,51),(2497,4,4),(3703,4,5),(4226,4,6),(4179,4,7),(3503,4,8),(4004,4,9),(3931,4,10),(3657,4,11),(4024,4,12),(1985,5,5),(4797,5,6),(4516,5,7),(3860,5,8),(4461,5,9),(4302,5,10),(4057,5,11),(4073,5,12),(1563,6,6),(3653,6,7),(5079,6,8),(3754,6,9),(4187,6,10),(4701,6,11),(4580,6,12),(1922,7,7),(4713,7,8),(4031,7,9),(4165,7,10),(4536,7,11),(4206,7,12),(1828,8,8),(4519,8,9),(4345,8,10),(3939,8,11),(4145,8,12),(1913,9,9),(4309,9,10),(4403,9,11),(4578,9,12),(2098,10,10),(4294,10,11),(4168,10,12),(2051,11,11),(4215,11,12),(37970,11,17),(0x460ae,11,57),(1846,12,12),(0x2913b3,12,35),(19062,12,39),(0xa3385,16,35),(25657,17,29),(7356,17,39),(0x47fa6,17,47),(0x195a9,17,48),(0x1ed11,17,51),(37269,17,57),(3808,18,39),(0x3360c,18,48),(0x3e637,18,51),(11840,22,39),(0x5af94,24,48),(0x4c53e,24,51),(0x3b48f,24,52),(52343,24,53),(0x23c80,24,54),(0x346e7,25,51),(0x230ec,26,35),(17340,26,39),(15714,26,48),(0x3c5c6,29,53),(0x3b04b,30,53),(26103,32,52),(0x240f49,34,52),(0x140769,34,55),(0xc6de4,35,35),(0x74878a,35,36),(26758,35,39),(0xedbdc,35,44),(0x7f5c4,35,50),(0xd4b14,35,51),(0x3e0312,35,58),(0x233ca7,36,36),(0x244db,36,39),(0xa3f74,36,44),(0x8f306,36,48),(10754,36,51),(0x6e628,36,52),(0x18086d,36,55),(0x11de75,36,58),(2277,39,39),(26239,39,52),(26979,39,54),(21720,39,55),(35776,39,57),(0x53ba3,44,47),(0x6d3bc,44,48),(81369,44,55),(0xa64e0,44,58),(0x20012,46,57),(0xa7409,47,52),(0x165157,47,53),(0xaaf4b,47,54),(0xe98b5,48,54),(0xb1df6,48,55),(0x23180,48,57),(0x115c77,49,53),(0xcad18,50,53),(0x9d5a3,50,54),(0x4f3c3,50,57),(0x11cb11,51,55),(0x26869,51,56),(0xfa3d4,52,56),(0x3bec0,53,53),(0xb0a30,53,56),(0x71e1f,53,57),(0x48bc6,55,58),(78643,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23233,![0,4,3,2,2,-2,0,-1,-3,0,-3,3,2]),(647,![16,13,-12,-19,-15,7,-13,9,-2,-28,10,-1,40]),(1206,![13,10,-13,-16,-16,-19,40,23,-30,15,4,-16,-6])]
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
theorem conclusion : AffineWireTree.Solves t9415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9415

namespace W113Vega13.C00.N9416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26703,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x30785,0x120010001101,[.raw 2 0x37f7f5d 32 0x1390201e135193464337d30012a042701c824642214201e193c14321301fa19]⟩,⟨2,0x4c454,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,303,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1ef61,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053a053905330530142202210420021d02181413]⟩,⟨2,0x22193,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,51443,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,13390,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1380133012b06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9416.length) := [(2052,0,0),(4101,0,1),(3476,0,2),(2808,0,3),(3338,0,4),(2877,0,5),(3253,0,6),(3355,0,7),(3334,0,8),(3439,0,9),(3945,0,10),(3457,0,11),(3837,0,12),(2587,1,1),(3541,1,2),(2829,1,3),(3315,1,4),(2199,1,5),(3462,1,6),(3456,1,7),(3300,1,8),(3610,1,9),(3704,1,10),(3950,1,11),(4172,1,12),(0x28d73,1,35),(0x23969,1,48),(0x1d326f,1,53),(1715,2,2),(3800,2,3),(3575,2,4),(4166,2,5),(3733,2,6),(3213,2,7),(3243,2,8),(3410,2,9),(2922,2,10),(4261,2,11),(4068,2,12),(2276,3,3),(3955,3,4),(4106,3,5),(3593,3,6),(3811,3,7),(3355,3,8),(3288,3,9),(2962,3,10),(3521,3,11),(3286,3,12),(0x119404,3,48),(1851,4,4),(3824,4,5),(3506,4,6),(3937,4,7),(3247,4,8),(3047,4,9),(3194,4,10),(3412,4,11),(3553,4,12),(1879,5,5),(3110,5,6),(3890,5,7),(3578,5,8),(3007,5,9),(3574,5,10),(2853,5,11),(3349,5,12),(1722,6,6),(3924,6,7),(3725,6,8),(3425,6,9),(3689,6,10),(3094,6,11),(3195,6,12),(1395,7,7),(3457,7,8),(4396,7,9),(3280,7,10),(3968,7,11),(2620,7,12),(1995,8,8),(4070,8,9),(3867,8,10),(3186,8,11),(2710,8,12),(1670,9,9),(3919,9,10),(2611,9,11),(3202,9,12),(1858,10,10),(3435,10,11),(3229,10,12),(1849,11,11),(4807,11,12),(0x4ec1f,11,55),(0x306fb,11,57),(2655,12,12),(501,17,25),(0x904af,17,34),(0x7d7d0,17,36),(12530,17,39),(0x9b1ab,17,47),(0x23052,17,51),(22505,18,39),(0x28da5,18,51),(71784,19,35),(14355,22,39),(0x10eb84,24,35),(572,24,39),(0x28c6e,24,48),(0x8041d,25,35),(9162,25,39),(0x4ad15,25,44),(28128,25,48),(0x2c461,25,55),(0x52f70,25,57),(0x96eb0,26,35),(6783,26,39),(16295,29,55),(44700,29,56),(0x534d3,29,57),(0x2884d,29,58),(15906,32,58),(0x21713c,34,55),(0x3cd8a,34,58),(0x324dda,35,36),(21364,35,39),(0x214fa2,35,44),(0x50738,35,49),(0x17602a,35,50),(0x5fed3,35,56),(0xe5548,35,58),(22212,36,39),(0x150490,36,49),(0x195cbb,36,51),(0x47bf02,36,58),(22,39,39),(3812,39,44),(3239,39,55),(43622,39,58),(0x4d90c,44,47),(0x82292,44,48),(0x57328,44,50),(0x2210d,44,55),(0x29532,44,57),(0x417a4,47,49),(0x4366a,47,52),(0x185952,47,53),(0x14668b,47,55),(0x723f9,47,57),(0x116bc2,47,58),(0xf963b,48,55),(0xad737,48,56),(0x25c02,48,57),(0x60061,48,58),(0x2535f,49,49),(0xcb3d9,49,53),(48592,50,57),(79355,51,52),(0x9ee82,51,55),(0x96409,51,56),(0x9d61f,51,58),(10751,53,53),(0x1cac5a,53,56),(0x9ac55,56,56),(0xa223b,56,58),(0x20b64,57,57),(0x105acd,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(521,![14,3,6,-21,-12,2,-8,-11,-5,-15,2,14,40]),(364,![12,-40,-22,-17,-27,25,-16,2,25,0,27,-38,-4]),(1012,![11,34,-4,-27,-13,-40,0,0,10,18,25,-9,-13]),(554,![9,32,9,2,2,-15,-8,-7,-21,-10,-8,25,40]),(1829,![4,-21,-10,5,-17,34,-4,32,7,-40,-17,-12,35]),(567,![3,-5,-19,10,7,40,17,-26,-8,15,-23,30,-2])]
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
theorem conclusion : AffineWireTree.Solves t9416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9416

namespace W113Vega13.C00.N9419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2bedd44be2134bc2b123d0c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013b02]⟩,⟨2,0x1392ddfdeaa9c569856fa14,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013902]⟩,⟨2,0x171987ee124704ec37012a6,0x1010010001112,[.raw 2 0x1df7f57 14 0x13b0137012c0601380133013106]⟩,⟨2,0x2083e35545493b8bf1ebe2,0x11011000211,[.raw 2 0x3d75ff5 8 0x137020904013b02]⟩,⟨2,0x450fa3c4db0f9afa368d22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0xeb72b705d1643f0c6e163e,0x1100100111200,[.raw 2 0x17df57f 8 0x13b020137020904]⟩,⟨2,0x287256a83297a5e2b507b00,0x110120001110,[.raw 2 0x35dff57 10 0x13a0201380133012b06]⟩,⟨2,0xabe9160370c0837f9a9a,0x10011000112,[.raw 2 0x3df5fd7 10 0x13702013b0131012d06]⟩,⟨2,0x1ed3bed5187df6683f10668,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x129c999d95c2f307f37b1c,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x68630cdc35341ec66ca56e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x9eede569f5e38e1fe0f33a,0x110101020011,[.raw 2 0x35ddff5 25 0x53b053505320530052e1e240a23081d021919130133020304]⟩,⟨2,0xcdb31e1b4b8065a3aba554,0x11011020011,[.raw 2 0x3d75ff5 8 0x135020704013b02]⟩,⟨2,0x2ae9521ed31d86ef71d498,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x1366a43c88dbfe762cdacb4,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x5508ec5c8c149bc5408ba4,0x111001020011,[.raw 2 0x357dff5 23 0x135020b04053b05370532053014240a23021908181411]⟩,⟨2,0x2ba3eeb431481aab35a37c,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9419.length) := [(0xf0fc382c572b2d6318a2bd4,3,48),(0x5890e14f2589bae52f9f68,13,44),(0x140a0af0eba00763db64bd6,13,53),(0x8fbdd5cc8de71dc0ede9404,14,50),(0x8b5991d3b718f683d6bcdac,14,57),(0x238de48aa2c577e6c3bf1e4,14,59),(0x1441fe6319413f57df2982,17,39),(0x12f6fc31f8dc79eb1208c8,19,59),(0x7a4f2847f7738c0e01e840,20,55),(0x28b3908eca51f00c75fac9c,21,55),(0x62df1a48c93e9aa9e6550fa,22,55),(0x4dece70bddb6681cc015de,22,58),(0x1d369d7d0dcfcffdaccf394,23,35),(0x77b06b7d84e2eb4771255e,24,37),(0x13f2e4c4c63ce2029fa00a,24,40),(0xe87e7180e6dbfa428d9880,24,48),(0x45e1a64060afc1a1b0cbe8,24,51),(0x776b113d13b3165d1272a9c,25,34),(0x784aa6847e0016393bbbf0c,25,35),(0x7f5749006fd0d9e72d4091c,25,44),(0x6f8c8cf9c246cdbf734dee,25,49),(0x32b9f8c100a25837074c4fc,25,52),(0x6096fccca51649d8fa947fc,25,53),(0x1b450b0006eaaf3613442a0,26,48),(0x39d800d7ec49b67abf68cc,26,50),(0x81066b55cad2930d6e126de,26,51),(0x2f15a05dfaa3382e12b1356,27,49),(0xf6204b58d815bebc3044bc,28,58),(0x2fa3e9dfc607a1f1f852e3a,29,49),(0x4721148a7f4dcc95b72d8a0,30,34),(0x18616cc5d59e54b52d90e8c,30,44),(0x36ee7d4520015914970a52e,30,52),(0xfdf62a465d23df344a4f62,32,44),(0x43abc244534a3cf79f84d0c,32,53),(0x31c9cbd332cb7e19ba8a3a0,32,58),(0x2539ea46f72a2bcfa416926,33,50),(0x1a96de0ae04512339177d7ec,34,36),(0x94ed39b55609d55ebe6e00,34,40),(0x4688d79d941135a6bbf330,34,41),(0xa48a1408474c9ab990a457e,34,56),(0x1d28bcf300289cc514fdf464,34,58),(0x9bde6caac802adc61ed3ba,35,44),(0x454e46a6f72b739f467e37c,35,48),(0xf13fdabeeadd1bb8d370dba,35,57),(0xaa4a329753b010fb007386,38,44),(0xd0e1aed736a30588f197,39,39),(0x17f047a793ea2f03c1a307,39,50),(0x46add791f8abd3c3b32736,39,51),(0x27bf7914e3ce204df726ad,39,52),(0xcc2f07df7f1534e79640df,39,55),(0x5e4527a1af971256e27937,40,44),(0x56ff05c5b6424433dfc6ee,40,52),(0x330c2bf3801dfb1a0f15ef,40,53),(0xeab26d73a56b205db30a8b,40,55),(0x436ca42aadf74553ed587,40,56),(0x7d7936615d44a08dba3d60,41,53),(0x1b68cde735a3b5d2a06e74,42,58),(0x60b6c833d8d0b6c835ff089,44,48),(0x861440de2fc52f1a3a1ba21,44,50),(0x8a6db5774891c74307c154b,47,49),(0xdd168c9e241cd4ed840a4,48,50),(0x3b0f105da61907ffb4c25c8,48,52),(0xa6fbfa57efe154d0c4ba963,48,55),(0xdbd8daa63cf0e1e4c5d6151,48,56),(0x9229884dadaeefc0c7cc77a,50,50),(0x49668e0146c7755cac867ba,50,53),(0x18346133da72c4cae8a7c50,50,58),(0x65db6e8554b27e3d576e4f7,50,59),(0xd6d74b6a8bbb43e48becf36,51,56),(0x4c720624bc9fd072f88fe54,51,57),(0xc4f7f709ec9393080ffcfd3,53,55),(0x733cb8a3eccc0407da09e88,53,56),(0x7828759e8908b6cb18a7351,54,57),(0xbfe1a6942cfbc0e25073ce1,55,55),(0x41324771b1b456d02c0caf9,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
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
theorem conclusion : AffineWireTree.Solves t9419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9419

namespace W113Vega13.C00.N9420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1ff149e6429d6cdc078,0x110010001121,[.raw 2 0x35f7f5d 6 0x13202013902]⟩,⟨2,0xa50a971a00d3d49da8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x172873f660cda451de0,0x11021000011,[.raw 2 0x3d7dff5 25 0x13b0205380a330a32053014240219041802110210140b1415]⟩,⟨2,0x717fa2640249bbb9c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x10d71bbf84077bbbfac,0x21011000011,[.raw 2 0x3f75ff5 27 0x13b020a360a33053214302822022102200218021602110a0c1917]⟩,⟨2,0xea6417582787940b98,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x101834643295ad48fcc,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x1319267820c7675380,0x1021010101100,[.raw 2 0x1f7775f 14 0x1340133012c0601350224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9420.length) := [(0x16bf4ca1452470a6ac,3,39),(0x587f0d3c0cb85085e90,11,17),(0x47f3a86322418955508,11,26),(0x34d9b93418875cfabac,11,44),(0xd0df45eea619d7ede0,13,54),(0x2c7394ccaf3744ab898,14,35),(0x197cd9c4db4b252b004,14,57),(0x1bb36865ca9f2553210,15,35),(0x74b5be2a26cefc0a640,15,36),(0x5bbd430830122adba30,16,34),(0x1ca68f9f9b8ca1460a8,16,35),(0x90d61d2daf2adf62a0,16,50),(0x10e74797129b1590634,16,54),(0x18ba88e95bbeeb1768,17,39),(0xc1b09a75309c75a248,17,49),(0x29eaaf614450c5aa7d8,17,51),(0x248ee1c8e843808541c,17,58),(0xeae3f0bb30874a7210,18,35),(0x4186295f381b04558,18,39),(0x4e2778e4b6485f95e8,18,49),(0x1c846b3fcee94f47998,18,59),(0x105a44e09565b6b248,19,53),(0xf9ea08ae30cf7644b8,19,54),(0x1ba4f732aaa230e5170,21,35),(0x29482cb3555a2094a40,22,36),(0x24cf51ae9ff010d7764,22,48),(0x342ca274a9cefef9350,23,35),(0x28d4e2415a9c92c08b4,24,58),(0x4e4183448b6f09f3308,24,59),(0x7e8d6e7c0bd79c9a940,25,34),(0x3b722f5f2d7d018ad8,25,35),(0x1f40931f9304e8ccc9e,25,44),(0x17171bd3d400bd3d61c,25,53),(0xbce3607c74d2135898,25,54),(0x16365c37c568d2bca44,26,48),(0x28e188c61891cfea114,26,51),(0x16f1352073e6718b514,29,53),(0x187bf27a153e6329c7c,29,54),(0x1a73f9f5d8dc0eac4b8,31,34),(0x41ab7bbbda95edfa0c8,32,36),(0x2e01f3252b04fcfb1fc,32,50),(0x47d08e8ae22d8a5d658,33,35),(0x13a3f73ee22a8e28c70,33,48),(0x28ba03b51fdc10bb60,33,50),(0x7be1cef9fed98840ec0,34,36),(0xcb94791efb7cd5e68c,34,46),(0xbd875154217d11a290,34,48),(0x322b3649aacc425384,35,42),(0x4c3dcfe81f826f99644,35,48),(0x513ba099b89beb7ddb4,35,55),(0xb20d22715a8fe86808,36,42),(0x10737708c025ec3b2c54,36,48),(0xe982d543dd20f1a0404,36,51),(0x1452b3e29f4fbfa3858,36,53),(0x68d6a89859c4d3bc,39,39),(0xc6df11dc6d308f0b1,39,44),(0xbd2701e46a8bf06ac,39,52),(0xe2331a56d95139f4c,39,54),(0x501bc284f3e671671c,39,55),(0xbb3a874a8c8675fc382,44,46),(0x29d3a27d3050e92012f,44,48),(0x45c6a94119f5a30a614,44,50),(0x1038bbb9606c6c41e7d,44,56),(0x57c366df9ad1ad14679,44,59),(0x61dc9d6d864438d6dde,46,53),(0xcc66f3e5baf97571804,47,53),(0xae40911ccb4e1aa3400,47,54),(0x323b07efba8a75fb904,48,48),(0x32e54ae20504a8e9f6,48,53),(0x1fcce37e3ba230b30e,49,49),(0x1faf5cbfa7510d1c642,49,56),(0x495f717e1d7985cc970,50,50),(0x3f7c07010c8a65ff50e,50,58),(0xd621594aed435a1f82,51,51),(0x282acf0209b1b3fd6fa,51,57),(0x54cde9bb2fb98dc0a6,52,52),(0x1278cf2f4e67aa7a6cc,52,56),(0x797c855ab14dae40f32,53,56),(0x41ceeaf9499dee95478,54,57),(0x19cb7becf9de721f322,55,55),(0x1fb927c74b1b613c598,55,57),(0x6176989b97a5f09ad0,56,59),(0x265d8ec198e23a17f00,57,59),(0x13e4fac2cf80ceedc36,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9420

namespace W113Vega13.C00.N9422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x241b9,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x3e87a,0x110010001112,[.raw 2 0x35f7f57 27 0x1320201873a19360531012a6e24141d16180a170a140a1201a015]⟩,⟨2,0x1a16e,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,20258,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x22b19,0x111021000011,[.raw 2 0x357dff5 10 0x13b0201330224020306]⟩,⟨2,0x1d59e,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x18f2d,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13a0205320a22041e021d021802100f0d]⟩,⟨2,99863,0x121001010011,[.raw 2 0x377ddf5 14 0x135020b0401340133012c022408]⟩,⟨2,4482,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9422.length) := [(19521,0,0),(40135,0,1),(40266,0,2),(39511,0,3),(38923,0,4),(39657,0,5),(40078,0,6),(40053,0,7),(40421,0,8),(39721,0,9),(40032,0,10),(39735,0,11),(39855,0,12),(19857,1,1),(39501,1,2),(39826,1,3),(40118,1,4),(39946,1,5),(39423,1,6),(39450,1,7),(39294,1,8),(39780,1,9),(39727,1,10),(40052,1,11),(40124,1,12),(0x15406d,1,51),(0x1a94cb,1,59),(19571,2,2),(40361,2,3),(40305,2,4),(40273,2,5),(39271,2,6),(39361,2,7),(38786,2,8),(40023,2,9),(39640,2,10),(40219,2,11),(40259,2,12),(19564,3,3),(39604,3,4),(38997,3,5),(40450,3,6),(40310,3,7),(40916,3,8),(39458,3,9),(39709,3,10),(38908,3,11),(38636,3,12),(64085,3,35),(0x333b2a,3,48),(0xeb326,3,50),(0x403692,3,51),(0xda016,3,59),(19429,4,4),(39619,4,5),(40197,4,6),(40202,4,7),(40519,4,8),(39760,4,9),(40019,4,10),(39628,4,11),(39634,4,12),(19608,5,5),(40095,5,6),(39981,5,7),(40594,5,8),(39408,5,9),(39800,5,10),(39281,5,11),(39301,5,12),(19812,6,6),(39617,6,7),(39073,6,8),(40066,6,9),(39567,6,10),(39944,6,11),(39739,6,12),(19841,7,7),(39215,7,8),(39954,7,9),(39607,7,10),(39842,7,11),(39674,7,12),(19111,8,8),(40253,8,9),(39563,8,10),(40460,8,11),(40431,8,12),(19803,9,9),(39703,9,10),(39394,9,11),(39278,9,12),(19868,10,10),(39855,10,11),(39921,10,12),(19742,11,11),(39560,11,12),(0x22d01d,11,53),(0x1464e5,11,54),(19977,12,12),(0x95ba0,17,50),(42424,17,55),(0x136ce7,24,35),(0x493fc,24,44),(96373,24,55),(74619,25,34),(0x5547b,25,44),(0x58834,25,52),(65883,25,53),(0x44ef2,25,54),(0x92ecb,25,58),(0x221fe,26,51),(0x45f72,29,53),(58645,29,55),(0x20e1a,29,58),(394,30,39),(26304,30,44),(0x9342c,34,35),(0x3b7cc9,34,36),(0x67977,34,57),(0x9bfb0,35,35),(0x75ae58,35,36),(0x20f50,35,39),(0x2b7a1,35,44),(0xc2622,35,48),(0x286e49,35,50),(0x42c45,35,52),(0xada02,35,58),(13243,36,39),(0x2d715e,36,44),(0xb6567,36,48),(31,39,39),(26148,39,44),(1054,39,47),(37264,39,50),(18059,39,59),(26051,44,44),(63349,44,48),(0x6c217,44,50),(0xad47a,44,55),(0x34c3f,44,56),(0x3ebb7,44,59),(0x83956,46,53),(0x1199fe,47,54),(40363,48,48),(0x4f67d,48,50),(0x41208,48,52),(0x110e8a,48,54),(68545,48,56),(0x7f3c4,48,58),(53232,49,55),(0x255752,50,50),(0x248d4,50,52),(0xd3aca,50,53),(0xc6d0c,50,55),(0x16fd9d,50,58),(0x7f107,51,55),(0x34b0c,51,57),(0xd6b08,51,58),(0x4df00,53,53),(0x5cb44,53,56),(67214,53,58),(17886,53,59),(98461,54,59),(0x20e4e,55,59),(0x4f9f0,56,58),(0x66f1c,57,59),(0x6f7b3,58,58),(0x1d53df,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b4bf,![1,2,1,-4,0,0,-2,-2,0,-1,1,2,4]),(32,![9,17,7,-35,-4,0,-19,-19,0,-13,10,16,40]),(61486,![0,4,1,-2,2,-1,2,-3,-1,3,-2,4,-3]),(1431,![13,-11,-25,32,15,23,-17,-13,-40,14,-4,20,19])]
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
theorem conclusion : AffineWireTree.Solves t9422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9422

namespace W113Vega13.C00.N9423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x35f63ea8dc0384db0d4bb3a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x9e2e62fab85c82762ac65e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x1465d6c1f5c11db124ef72e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013b02]⟩,⟨2,0x10a3b660c24027074f9afec,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013a02]⟩,⟨2,0x95f3b2c5ec5580dbe156cc,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d013a02]⟩,⟨2,0x6f3e9e7a0503f656945c5c,0x111211000011,[.raw 2 0x3575ff5 8 0x131020704013b02]⟩,⟨2,0x4486079d2de3352ee7c65e,0x1100100121100,[.raw 2 0x17df75f 10 0x13b020b040135020704]⟩,⟨2,0x172973be5692072dfef620,0x1100100111200,[.raw 2 0x17df57f 10 0x13b020b040137020904]⟩,⟨2,0x49f3eae60f11a6e75b9326,0x1001010121100,[.raw 2 0x1f7775f 23 0x133020304053b05320530052e14240a23081d02191411]⟩,⟨2,0xc27f86a18bc158030b1a7c,0x1010010001112,[.raw 2 0x1df7f57 29 0x233b053a1437193205301e2c0a2402190210060e321501380133013106]⟩,⟨2,0xf99ffb3ab27fad87c06d22,0x110101020011,[.raw 2 0x35ddff5 23 0x53b05320530052e14240a23081d021914110133020304]⟩,⟨2,0xb1d1bd710c4645a9d14234,0x120010001111,[.raw 2 0x37f7f55 10 0x13202013b0135012506]⟩,⟨2,0x2954d85802294be9f8ee0ea,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x28a420b8dbca224d5d9ca9a,0x1001001110002,[.raw 2 0x1f7d5ff 29 0x13a02193b19380191320a31192c022a4624141f1e1d22180a1001aa17]⟩,⟨2,0x9b3513626b0c4efd0deb0c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xfabbf8e7c214161c49968e,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013b0131012f022308]⟩,⟨2,0x15c2092e0afccaa24e9f0ca,0x10011000211,[.raw 2 0x3df5ff5 25 0x137020a3b053305320531052c0a22021d02180611140b1415]⟩,⟨2,0x126879dbe1f2d4247ed25c,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x2d14d211f629a20ee31976,0x11001020011,[.raw 2 0x3d7dff5 27 0x13502053b0538053305320530052e0a240219061802101e0b1417]⟩,⟨2,0xb13c766c5f53477ff737a4,0x111001020011,[.raw 2 0x357dff5 27 0x135020b04053b053805370533053205300a240219061802101415]⟩,⟨2,0x1e7a891f7036e3fd985818,0x101101210001,[.raw 2 0x375ddfd 16 0x1380133013106013b012f012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9423.length) := [(0x4a1acd8312ab801b239a1a,1,39),(0x2d842394f1f3593c8ecdd84,11,19),(0x42e42937413cb5a09981f20,13,35),(0x47209593cbc140ba6a70a2,13,48),(0xd2f2abe893808132d893ff8,13,50),(0x1a9819deabbbb87465cec8,14,14),(0x3025e30c78a87dc8f519b84,14,44),(0xeed576e02be6f3eb7b97fc,14,50),(0xb911d04fb5f1b62092d06,14,58),(0x7e071998e7b2f9963deaa2,15,44),(0xf855d26cd45f55ded3b058,15,50),(0x8df45fac047963453adb44,16,34),(0x18a94162cfdcd73f6559522,16,50),(0x7b76de578923c39a1af4b76,16,59),(0x39697932f4f25595bf491a,17,39),(0xf2e55c91993b499fc0dad0,17,48),(0x1aa1bd5bc709a769ddd614,19,39),(0xb36c347d4ea09bbda2b8e4,19,48),(0x4e36c6ee48ea6c5998fe9a4,19,51),(0x1478c8e60b0a0dee0ff30fa,21,50),(0x9074ea42153c1c8a9939a8,23,34),(0x1fbe5d5e19a56561e00c6c,23,35),(0xeafdf5df4d34332f29c988,23,51),(0x2bb9cd9b3660afee6546f1c,24,24),(0x8a104d6ee8586af8fa63de4,24,34),(0x5800dae0108f8ade5b62778,24,52),(0x38859e3ccd5325b9dc4e834,25,44),(0x9c90718d73a641d7c89506,25,51),(0x463cc49a390c687441d65de,25,53),(0x40ed0525ff271ed146d51be,25,58),(0x24ed9d3d3fa08d757a0cb26,26,44),(0x4f7f8a5c3265bac84cd27cc,27,55),(0x6f986bd511877cc2bdfc768,28,36),(0x2e4c5a9b826ceed2398e67a,28,47),(0x454649f6efcc217b9b501c0,29,29),(0x1d42bbc6c4be050c644434,29,39),(0x2510142e122f93d8d8df4,29,48),(0x44e69ab2313a03a88060f62,29,57),(0x8f48bc9795ae15fa294ca0,30,32),(0x7458d31ec28826add63733e,30,44),(0x242130c57444dc7b795f6f2,30,53),(0x69e75f98c4c7babb93dd24,31,51),(0x3db35baad229546cd677184,31,53),(0x1df8d7912fbd9f1fd459c6,32,39),(0x1056bffbb74071cbf0a8d02,32,47),(0x3b71168a5e9f5dac66af940,32,56),(0x54354bb93a445aa35975f80,33,50),(0x15a50acf5729b8e0f10f8c,34,41),(0x166c09ab674c7c21651e530,35,39),(0x24968471caa8fef910b0fb8,35,41),(0xa7367afeafae1c6c3dd158,38,44),(0x7f6c9a1f16481f2223ffc4,38,53),(0x741cff080bc64d232496f1,38,56),(0x60e68b3177817f66e154,39,39),(0x80a29efe0c6695100b8fff,39,46),(0xf324f439353056196cb851,39,47),(0x9b9ccb4d586b61fd3c4681,39,50),(0xa9ebc8a6c46750153af7aa,39,51),(0x27b2c2b3bf0f4ea97eea52,39,54),(0x32dd2687f9624de20bd606,39,59),(0x5e710f87c125dc92128128,40,44),(0x3c3a4b768be89856a66549,40,53),(0x3a608521449e1af58366,40,55),(0x5efe2010a36a832be8209d,41,59),(0xd613ea5c3a7cdec629d96,42,44),(0x23ffa2742da3ab398525fb,42,49),(0x13b70ef0bdf35f670685e6,42,51),(0x31f9cc3c1b8307ffdb62ab,42,59),(0x1c08e83394491855a16ce3a,48,48),(0x1a40b73d8dd832561863bc2,48,53),(0x222d2c4698b392e0def68a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9423

namespace W113Vega13.C00.N9426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x40e4e4a8c67c6d1a68dec2,0x210010000111,[.raw 2 0x3df7fd5 8 0x139020137020604]⟩,⟨2,0x43a674e810e26679e6c642,0x120010000111,[.raw 2 0x37f7fd5 23 0x139020a350a340a30052b0a2202190418021402120f13]⟩,⟨2,0x16244a0390c02b99c1de26,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x2fccaaa001b838b9705e2,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x22b2ec3deeca6a37662eb6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1c808ab51dee6665b00f7c,0x110101001211,[.raw 2 0x35ddf75 8 0x136020304013302]⟩,⟨2,0x9f208710255b7349cde26,0x1001010121100,[.raw 2 0x1f7775f 25 0x133020304053905350532053014240220041d021902131413]⟩,⟨2,0x42266a396a39af240525de,0x110101020011,[.raw 2 0x35ddff5 25 0x53905350532053014240220041d0219021314130133020304]⟩,⟨2,0x17ffa6009d66c9229a1caa,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020539053805370a220620021d02180f0f]⟩,⟨2,0xfbccd3f20094c58615412,0x110101201100,[.raw 2 0x35ddf5f 19 0x134020539053805370a22021d061902180f0f]⟩,⟨2,0x2e2ac006544dbcaa4b988,0x111001020011,[.raw 2 0x357dff5 12 0x135020b0401330224020306]⟩,⟨2,0x2496d46fc3d1b5307a6e6,0x1021101110000,[.raw 2 0x1f5d5ff 16 0x137013501340133012b02240c013202]⟩,⟨2,0xc15811865217412d25d4e,0x1001010210011,[.raw 2 0x1f77df5 19 0x539053805370a22021d061902180f0f013402]⟩,⟨2,0x310293b50b21526df4a53e,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340133012c0224080135020b04]⟩,⟨2,0x3875713e03de5d5852ab8,0x1021010101100,[.raw 2 0x1f7775f 27 0x1340133012c06053905350532053014240220041d021902131413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9426.length) := [(0x187af5320649ecd8ab6682,13,56),(0x7ea44fadb24fac8813dce,14,44),(0x1b70142a8a57300e00b40c,14,57),(0x386af0ec0d3fbcc3307288,16,56),(0x213e44a0a8c5568966ebc,17,17),(0x53798c652e04c56296e60,17,19),(0x13a166dbd938d0ee7a1fc,17,29),(0x51e67ecb92b01a7e6da1c,17,39),(0x2f13c36a6559e1ac968562,17,48),(0x5cdc78ffd8e23952c2d5dc,17,53),(0x950a8c62659d6e2289a874,17,55),(0x17d4922960de7fe63e8cec,18,25),(0x225fe80879f9140bd33e84,18,35),(0x655fa62242d44db73daa82,18,48),(0x13525492b7fd589d38a214,19,19),(0x83d20fe99cdc8431fae960,19,35),(0x262e818801a6872c8c40e2,19,50),(0xc07eb04ce0ffdb06f9174,19,53),(0x96995d8a5fce2e1bbcb26,20,57),(0x311130582bbc90763fd3a,21,39),(0x9415670c4b5b9a15238a2,21,48),(0x3d35a797c4ce68b239a53e,21,55),(0x52b293998f763831d7dc40,22,25),(0x10b930e0ecfa1db7cddfc,22,39),(0x72b8d82b7b23b18fd79a1a,22,48),(0x73dc452becaa01105e1aa,22,50),(0x317b0cddaf65c0530ad9de,22,55),(0x56a8452ac13333acbca35c,22,57),(0x240cfca3c8b49a5889d1cc,23,35),(0x4a73f4b192f79c18d0bb5c,23,51),(0x94be8ed8a91a9c591cfb0,24,32),(0x4518580fad4f42cb0618c,24,39),(0x9613dc85e5a861313c152c,24,51),(0x87c4529957813c990023d2,24,52),(0x187bdca31b85c37a7d754c,25,25),(0x388b4bd9553cfee60cebd4,25,44),(0x2d95f2f7e232fb2b3d32e2,25,56),(0x33f85a43e53d50b8cb958,26,39),(0x3cd1ab286ff1488cef093a,26,48),(0x9388d7ab18a6de848b0d3c,26,57),(0x60ae648814a1ae0c2e1a8c,27,53),(0xa0d99300bf1a1e373c6da,27,57),(0x224d43888a408434639660,29,49),(0xabb10bc135cad69cf82bc,29,52),(0x39a6498c8b84ad220516c2,29,53),(0xa397cdf604e6304e593aa8,30,52),(0x98111d9803479b52647de,30,53),(0x5183e95c045075d843133c,30,56),(0xa9d5eeddf3e4309de37090,31,53),(0x2353fb1ad321e3be64e3c,32,32),(0x11e90fa4268f7ed0ff1b04,32,33),(0x273c3eaf4594b5c51d20d0,32,36),(0x4b7fcd1694396dc47324,33,33),(0xbed20e7dc4b098d8f29ce4,33,35),(0x503ffdefb5ad7804185a30,33,48),(0x34fcd116ef82fe41321ca4,33,53),(0x2e7351e58d45f3f60ad106,33,55),(0x63da07f45a4bf4cdd4a4f2,33,57),(0xe8bf4fc606b6bbd045e4,36,38),(0x1a3377fdc19f395e1068da,36,40),(0x27146d6c073fcf7296a8f,39,51),(0x46e1b3dd0fec3a964ddec,39,52),(0x1cac5bb4365250c9b1975e,39,54),(0x5637a2a13ffc2c549446a,39,56),(0x7c53cc1dec5a0e768d9ca,39,57),(0x119d79f4f2b7a7e0c9a888,40,44),(0x3904eccf8b97ae61e37b5,40,49),(0x87d4275ed99cc15310d02,40,52),(0x60d588b27223b395a4448,40,57),(0xf73fe16fc910e86c200f0,41,52),(0xdf8c61b95b4611b2cf52a,41,53),(0xc7ed006db14e9bf2f9982,42,47),(0x29cead2a4df61b8e61b7b,42,55),(0x3184da07d6500c157d90d,42,57),(0x12dd0e2618e03d6f83db644,48,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 110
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
theorem conclusion : AffineWireTree.Solves t9426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9426

namespace W113Vega13.C00.N9428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21cc3,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,65203,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0x2fd9a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x1c712,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,84310,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,32667,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x2e670,0x2101001010011,[.raw 2 0x377ddf5 12 0x13a0201340133012c022408]⟩,⟨2,0x1c967,0x2010110101100,[.raw 2 0x3dd775f 12 0x1340133012c022408013a02]⟩,⟨2,33453,0x1021011000011,[.raw 2 0x1f75ff5 16 0x12b020137013501340133013202240c]⟩,⟨2,26281,0x110101020011,[.raw 2 0x35ddff5 33 0x233a2335053328320a30052e012901be241e230c201c1d02190187190133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9428.length) := [(4055,0,0),(8435,0,1),(7461,0,2),(8042,0,3),(7781,0,4),(7720,0,5),(8452,0,6),(7362,0,7),(8205,0,8),(7591,0,9),(7458,0,10),(8992,0,11),(8051,0,12),(0x4fcf1,0,47),(3854,1,1),(7962,1,2),(7285,1,3),(7448,1,4),(7899,1,5),(7909,1,6),(8387,1,7),(8510,1,8),(8090,1,9),(8099,1,10),(7745,1,11),(7650,1,12),(0x67fda,1,51),(4322,2,2),(7279,2,3),(7614,2,4),(7864,2,5),(7589,2,6),(8571,2,7),(7699,2,8),(8592,2,9),(8307,2,10),(7097,2,11),(7954,2,12),(4775,3,3),(9059,3,4),(8379,3,5),(7866,3,6),(7558,3,7),(7098,3,8),(7221,3,9),(7848,3,10),(7810,3,11),(7837,3,12),(4237,4,4),(8360,4,5),(8193,4,6),(8053,4,7),(6985,4,8),(7760,4,9),(7795,4,10),(7701,4,11),(7828,4,12),(3995,5,5),(7780,5,6),(7681,5,7),(7569,5,8),(7780,5,9),(7962,5,10),(7854,5,11),(8034,5,12),(3802,6,6),(7266,6,7),(8707,6,8),(7357,6,9),(7976,6,10),(8362,6,11),(7923,6,12),(3813,7,7),(7938,7,8),(8067,7,9),(8220,7,10),(7598,7,11),(8263,7,12),(4314,8,8),(8157,8,9),(7433,8,10),(8943,8,11),(7971,8,12),(4124,9,9),(8309,9,10),(7391,9,11),(8038,9,12),(3930,10,10),(7668,10,11),(8065,10,12),(0xadc9a,10,53),(4410,11,11),(7641,11,12),(3876,12,12),(0x3ffa2,14,50),(0x4a196,18,47),(0x77bf0,18,48),(0xf883c,24,34),(0x1379a7,24,35),(0xc2086,24,44),(0x9ee70,24,48),(0x58928,24,51),(0x120b12,25,35),(0x5c719,25,49),(50887,25,51),(0x2c4d6,27,53),(0x698a4,29,51),(0x7ec98,31,34),(88083,31,49),(71049,32,51),(0x18c48a,34,36),(0x1437ea,34,44),(0x1f05ae,34,45),(0x6d6be,34,48),(0x105ad5,34,50),(0x16edd0,34,51),(0x4cbdc1,34,52),(0xfaf17,34,56),(0x59e00,35,35),(0x288f1b,35,44),(0xf9272,35,45),(0x155738,35,50),(0x295c53,35,55),(0x7d337,35,57),(0x30eef6,35,58),(0x22a29f,36,44),(0x222d8c,36,49),(0x139706,36,50),(0x64974,36,51),(0x184f49,36,52),(13149,40,44),(26240,40,53),(34047,42,53),(0x1f5a9,43,50),(0x2da2e,43,53),(0xe17bd,44,44),(0x3be01,44,52),(0x212d9,44,53),(0x1ea42,46,49),(0xdcdfe,46,50),(0x971d2,47,50),(0xd9165,47,51),(0x1dab33,47,52),(0x2e14d,47,53),(0xe43c5,47,54),(0x11eae2,47,56),(0x1a74d,48,50),(0x36a2e,48,52),(0xb4764,48,53),(0x6a9ff,48,54),(0x99f5c,48,56),(0x63797,49,53),(0x43603,49,54),(0xb5248,49,58),(0x4f472,50,51),(0xe018b,50,53),(0x1340d3,50,54),(69893,50,56),(0xbdba7,50,58),(82395,51,51),(0x1ec778,51,54),(0x1aa66,51,58),(0x18b5b0,52,53),(0xe8393,52,55),(0x82298,53,54),(0x151795,54,55),(0x55602,55,58),(0xc312d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(334,![34,-40,-12,-4,-8,15,2,34,14,1,10,-24,-24]),(805,![10,-4,5,-7,22,-6,-40,-25,27,-19,19,-10,3]),(2600,![12,-12,-26,40,24,9,9,-15,-13,-22,-8,12,-4]),(801,![27,11,-20,-20,-22,-10,20,-12,39,-10,-13,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t9428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9428

namespace W113Vega13.C00.N9429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb64dd8fc4f36a60c8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013902]⟩,⟨2,0xcc2f2f7049bc7139c,0x110010001211,[.raw 2 0x35f7f75 10 0x1320201390136013306]⟩,⟨2,0x7b2efc22708ad6030,0x120010001111,[.raw 2 0x37f7f55 23 0x13202013901350134023301310130012b022402220213]⟩,⟨2,0x46dce3ab07a0c7736,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x924db3d5cca5b3032,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x78631fa9071e9f178,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x25a200d7f154545fd6,0x20110101100,[.raw 2 0x3fd775f 25 0x13a02053805370a35053305320a300a23021d0413040e1415]⟩,⟨2,0xb4f562da8ec8c789a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x208969028a80ae9e2,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x548b44a248bff80dc,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0xde5972aabe3d91396,0x110101020011,[.raw 2 0x35ddff5 12 0x1350224020b060133020304]⟩,⟨2,0x3f9aa0b8d30dac24c,0x1000110121100,[.raw 2 0x1fd775f 12 0x13302240203060135020b04]⟩,⟨2,0x539c02c2d3ee37974,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b02053a05380f37053605350a330a320a240a220820021d1917]⟩,⟨2,0xcdee33f6998a632c,0x1121001010011,[.raw 2 0x177ddf5 25 0x53805370a35053305320a300a23021d0413040e1415013a02]⟩,⟨2,0x21ea61a8eb5515976,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a020c040135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9429.length) := [(0x3184d706997a36130,13,49),(0x38276f6ba1f779bb9c,13,53),(0x22ec53abcb71941f10,13,56),(0x20b2cecfb6c50d4600,14,44),(0xa8bc2cfc4c4de769e,14,47),(0x1716dea40b65d2913e,15,50),(0x5b0f0b80f111734bc,15,53),(0x206ddab851648bd40,15,55),(0x22ca60fa3676b935bc,16,54),(0x9bd0bfd0ce7e6c1c,16,55),(0x9ae31faabc4ca0c0,17,39),(0x53d039549264b0d5d0,17,47),(0x2a3ec8a62a678147c8,17,48),(0x1c970185405adf03de,17,51),(0x4e5bcfb6bacf62fa6,17,53),(0x104aacaa9ce3d7c88c,17,55),(0x1e25a2d678559b7f82,18,44),(0x4538f63b966f325ea,18,48),(0x3d90772cdb93c4431c,19,35),(0x1df077e31241fe423e,21,50),(0x329f185455a6d61b60,22,36),(0x948d62c4f438d0090,22,50),(0x263472a98110e1061a,22,55),(0x3996e7d875ad004f84,23,35),(0x507b1ebacb53ac817c,24,35),(0x1f128bbe9e39d366c,24,39),(0x129c4f326e613d89d4,24,48),(0x69a08b523c8c4170c,24,51),(0x160835805040afb2a2,24,53),(0x5f6f90b5edc5d660,25,35),(0x1155fc8618279a6ac,25,39),(0xa89c83907ec568cf2,25,44),(0x810a201e38ebc3832,25,49),(0x6b41961cb6d4ce672,25,52),(0x2ff845da56072194c2,25,58),(0x2384273133ab35dcb4,26,35),(0x4b2324e936f84a550,26,48),(0xea4ddc493e8841b2,26,50),(0x33de0f7a0f5c775e1e,26,51),(0xba95ef9e31515779a,27,53),(0x8e3cd3e99d188cd28,29,51),(0x4073091f4fffad892,29,53),(0x3b3053aa57007e2b22,29,54),(0x4b26e44932b8b3eb8,29,55),(0x44cfad30eacbda18b4,30,35),(0x1f69e9f53f24d46cb6,30,58),(0x995f0a156d1c106444,31,35),(0x7f8f125535b8172a0,31,53),(0x23b20548ed50b1321a,32,55),(0x99a4c0294034946a,32,58),(0x119ae6aa55e8cc2d1c,33,48),(0xed2147ed4150c10ae,33,50),(0xebf9154c2ea1a1ad8,33,55),(0x8e3e61a3931b12cfc,36,52),(0x16e11c005a0c8c8,38,53),(0x2901f5cd5cb777960,39,49),(0x5c24123e7914c01bc,39,51),(0xfc478265527b7418,39,54),(0xa220328e47514ab1,40,44),(0x135ec466116866647,41,56),(0x257d8a8b4f44671da2,44,48),(0x5d5284837544c15266,47,53),(0xb688287c2d8e372522,47,54),(0xa8367b0da5a4cc0b8f,47,56),(0x17bf0aa510aa3c4c22,48,49),(0x105c6605a52f773ba,48,53),(0x407de7e7748e7e2cb,48,55),(0x1a44e03fec4dbdd987,48,56),(0x592a34d00782c0e64b,48,57),(0x4e080b1e9d8c7e3a16,50,56),(0x16e5b582cd0edc14a9,51,51),(0x1d4b164dc8b78e656a,52,58),(0x470f4f964b77c45e33,54,55),(0x18c3a4dd60153556f0,55,55),(0x36f54e8b7cdf0a0c69,57,58),(0x75a139ac9461cdf8d7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9429

namespace W113Vega13.C00.N9430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,35439,0x110020001111,[.raw 2 0x35fff55 23 0x132020f380a3305300f2b1424021e0219041802171913]⟩,⟨2,0x3313f,0x210010001111,[.raw 2 0x3df7f55 8 0x132020138020c04]⟩,⟨2,35150,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013802]⟩,⟨2,22287,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,16678,0x110101000211,[.raw 2 0x35ddff5 8 0x136020133020304]⟩,⟨2,0x1b3f2,0x120100111100,[.raw 2 0x37df55f 16 0x137013501340133013202240c012b02]⟩,⟨2,57759,0x102101111000,[.raw 2 0x37dd57f 12 0x13802030401360133012c06]⟩,⟨2,0x23026,0x110101020011,[.raw 2 0x35ddff5 27 0x5380f3505330f320a30052e32240a23061d041323150133020304]⟩,⟨2,0x3292a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,18143,0x1021011000011,[.raw 2 0x1f75ff5 16 0x12b020137013501340133013202240c]⟩,⟨2,68578,0x121001010011,[.raw 2 0x377ddf5 31 0xf3805371e35053319320a300a23021d0413040e281501340133012c022408]⟩,⟨2,74603,0x1020110101100,[.raw 2 0x1fd775f 31 0x1340133012c0224080f3805371e35053319320a300a23021d0413040e2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9430.length) := [(1673,0,0),(3898,0,1),(4173,0,2),(4291,0,3),(3514,0,4),(3795,0,5),(4535,0,6),(4488,0,7),(3795,0,8),(3817,0,9),(3688,0,10),(3496,0,11),(4092,0,12),(0x2b3a9,0,35),(1869,1,1),(3723,1,2),(4119,1,3),(4154,1,4),(3980,1,5),(3705,1,6),(3746,1,7),(3964,1,8),(3891,1,9),(4050,1,10),(3780,1,11),(3498,1,12),(0x208e1,1,52),(1798,2,2),(3858,2,3),(4383,2,4),(4020,2,5),(3352,2,6),(3431,2,7),(4030,2,8),(3982,2,9),(4111,2,10),(3989,2,11),(3387,2,12),(1636,3,3),(3829,3,4),(3891,3,5),(3712,3,6),(3641,3,7),(3910,3,8),(3959,3,9),(3817,3,10),(4353,3,11),(4257,3,12),(0x357f0f,3,35),(0x4e6127,3,36),(0x252a3,3,44),(0x4692f8,3,48),(0x30ff2e,3,50),(0x65b478,3,51),(0x351c96,3,56),(1573,4,4),(3667,4,5),(4741,4,6),(4644,4,7),(3681,4,8),(3787,4,9),(3478,4,10),(3752,4,11),(4748,4,12),(1901,5,5),(4188,5,6),(4090,5,7),(3811,5,8),(3884,5,9),(3809,5,10),(3901,5,11),(4106,5,12),(1351,6,6),(2881,6,7),(4138,6,8),(4026,6,9),(4437,6,10),(4239,6,11),(3077,6,12),(1519,7,7),(4122,7,8),(4003,7,9),(4284,7,10),(4240,7,11),(3224,7,12),(1903,8,8),(3878,8,9),(3799,8,10),(3845,8,11),(4138,8,12),(1921,9,9),(3851,9,10),(3893,9,11),(3999,9,12),(1812,10,10),(3888,10,11),(4416,10,12),(1740,11,11),(3776,11,12),(1382,12,12),(0x1949d,14,53),(51026,18,36),(0x3481a,18,48),(24767,18,53),(0x3b296,18,56),(9065,21,44),(0x1fb48,22,44),(0x598c0,23,35),(45106,23,44),(19564,23,50),(0x72759,24,35),(6854,24,39),(4724,24,51),(0x80330,25,34),(0x226f0,25,44),(0x37487,25,50),(77128,25,52),(0x81133,26,35),(0x1f56f,26,48),(0x5bd97,26,56),(0x1f5a0,31,35),(0x9c62c,31,44),(62129,33,35),(0xe653a,34,35),(0x2a3bd2,34,36),(0x59afc,34,46),(90375,34,48),(0x109f05,34,51),(0xfada9,34,53),(0xfd819,35,36),(0x179293,35,44),(0x9fd1b,35,50),(0x147ad4,35,52),(0xe517a,35,53),(0x10edbb,36,36),(0x116d7c,36,45),(0x13363b,36,50),(0x40511e,36,52),(0x9524c,36,53),(0x196b3b,36,55),(73600,36,56),(11472,39,45),(19634,39,51),(42642,39,52),(0x92bc9,43,54),(0xaba81,44,44),(11577,44,52),(0x8d6f2,44,54),(0x2695a7,47,54),(0x9680d,48,50),(0xab7a2,48,53),(0xcbe74,48,54),(0x23977,48,55),(0x253d7,49,53),(0x12e072,50,50),(0xbd953,50,52),(0x1ba1f,50,53),(0x13697a,50,56),(0x665d8,51,52),(0x117138,51,54),(0x142b9b,52,55),(0x17834b,53,54),(0x42ff1,53,55),(0x18879f,53,56),(0xb9d94,54,56),(0xa74e5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57924,![1,4,1,-3,2,-1,-2,-4,-1,0,-1,4,4]),(810,![25,15,2,-40,-8,-1,-9,-12,-1,1,-7,30,30]),(661,![19,-9,-19,-3,31,9,-40,-33,9,5,18,8,-32]),(27016,![3,2,-4,1,0,0,3,-1,0,-4,2,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t9430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9430

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9430 : AffineWireTree.Solves t9430 goal := N9430.conclusion
theorem solve9429 : AffineWireTree.Solves t9429 goal := N9429.conclusion
theorem solve9428 : AffineWireTree.Solves t9428 goal := N9428.conclusion
theorem solve9427 : AffineWireTree.Solves t9427 goal := AffineWireTree.combine t9427 l9427 goal solve9428 solve9429
theorem solve9426 : AffineWireTree.Solves t9426 goal := N9426.conclusion
theorem solve9425 : AffineWireTree.Solves t9425 goal := AffineWireTree.combine t9425 l9425 goal solve9426 solve9427
theorem solve9424 : AffineWireTree.Solves t9424 goal := AffineWireTree.combine t9424 l9424 goal solve9425 solve9430
theorem solve9423 : AffineWireTree.Solves t9423 goal := N9423.conclusion
theorem solve9422 : AffineWireTree.Solves t9422 goal := N9422.conclusion
theorem solve9421 : AffineWireTree.Solves t9421 goal := AffineWireTree.combine t9421 l9421 goal solve9422 solve9423
theorem solve9420 : AffineWireTree.Solves t9420 goal := N9420.conclusion
theorem solve9419 : AffineWireTree.Solves t9419 goal := N9419.conclusion
theorem solve9418 : AffineWireTree.Solves t9418 goal := AffineWireTree.combine t9418 l9418 goal solve9419 solve9420
theorem solve9417 : AffineWireTree.Solves t9417 goal := AffineWireTree.combine t9417 l9417 goal solve9418 solve9421
theorem solve9416 : AffineWireTree.Solves t9416 goal := N9416.conclusion
theorem solve9415 : AffineWireTree.Solves t9415 goal := N9415.conclusion
theorem solve9414 : AffineWireTree.Solves t9414 goal := AffineWireTree.combine t9414 l9414 goal solve9415 solve9416
theorem solve9413 : AffineWireTree.Solves t9413 goal := AffineWireTree.combine t9413 l9413 goal solve9414 solve9417
theorem solve9412 : AffineWireTree.Solves t9412 goal := N9412.conclusion
theorem solve9411 : AffineWireTree.Solves t9411 goal := N9411.conclusion
theorem solve9410 : AffineWireTree.Solves t9410 goal := N9410.conclusion
theorem solve9409 : AffineWireTree.Solves t9409 goal := AffineWireTree.combine t9409 l9409 goal solve9410 solve9411
theorem solve9408 : AffineWireTree.Solves t9408 goal := AffineWireTree.combine t9408 l9408 goal solve9409 solve9412
theorem solve9407 : AffineWireTree.Solves t9407 goal := AffineWireTree.combine t9407 l9407 goal solve9408 solve9413
theorem solve9406 : AffineWireTree.Solves t9406 goal := AffineWireTree.combine t9406 l9406 goal solve9407 solve9424
theorem solve9405 : AffineWireTree.Solves t9405 goal := N9405.conclusion
theorem solve9404 : AffineWireTree.Solves t9404 goal := N9404.conclusion
theorem solve9403 : AffineWireTree.Solves t9403 goal := AffineWireTree.combine t9403 l9403 goal solve9404 solve9405
theorem solve9402 : AffineWireTree.Solves t9402 goal := N9402.conclusion
theorem solve9401 : AffineWireTree.Solves t9401 goal := N9401.conclusion
theorem solve9400 : AffineWireTree.Solves t9400 goal := AffineWireTree.combine t9400 l9400 goal solve9401 solve9402
theorem solve9399 : AffineWireTree.Solves t9399 goal := N9399.conclusion
theorem solve9398 : AffineWireTree.Solves t9398 goal := AffineWireTree.combine t9398 l9398 goal solve9399 solve9400
theorem solve9397 : AffineWireTree.Solves t9397 goal := AffineWireTree.combine t9397 l9397 goal solve9398 solve9403
theorem solve9396 : AffineWireTree.Solves t9396 goal := N9396.conclusion
theorem solve9395 : AffineWireTree.Solves t9395 goal := N9395.conclusion
theorem solve9394 : AffineWireTree.Solves t9394 goal := AffineWireTree.combine t9394 l9394 goal solve9395 solve9396
theorem solve9393 : AffineWireTree.Solves t9393 goal := N9393.conclusion
theorem solve9392 : AffineWireTree.Solves t9392 goal := AffineWireTree.combine t9392 l9392 goal solve9393 solve9394
theorem solve9391 : AffineWireTree.Solves t9391 goal := AffineWireTree.combine t9391 l9391 goal solve9392 solve9397
theorem solve9390 : AffineWireTree.Solves t9390 goal := AffineWireTree.combine t9390 l9390 goal solve9391 solve9406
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
    have v9390 : Valid t9390 x := by
      refine push_valid 38 t9274 ⟨negLinear l9274, true⟩ x v9274 ?_
      change 0 < evalLinear (negLinear l9274) x
      rw [evalLinear_neg, e9274]
      exact neg_pos.mpr (hneg 6572 (by decide))
    exact solve9390 x (fun j => hw.nonneg _) (weights_mass w hw) v9390
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
