import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14849 := AffineClosure.positive t14848 l14848
def l14849 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14850 := AffineClosure.positive t14849 l14849
def l14850 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14851 := AffineClosure.positive t14850 l14850
def l14851 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14909 := AffineClosure.negative t14851 l14851
def l14909 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t14910 := AffineClosure.positive t14909 l14909
def l14910 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1]
def t14911 := AffineClosure.positive t14910 l14910
def l14911 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14912 := AffineClosure.positive t14911 l14911
def l14912 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t14913 := AffineClosure.positive t14912 l14912
def l14913 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14914 := AffineClosure.positive t14913 l14913
def l14914 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t14915 := AffineClosure.positive t14914 l14914
def l14915 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14916 := AffineClosure.positive t14915 l14915
def t14917 := AffineClosure.negative t14915 l14915
def t14918 := AffineClosure.negative t14914 l14914
def t14919 := AffineClosure.negative t14913 l14913
def l14919 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14920 := AffineClosure.positive t14919 l14919
def l14920 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14921 := AffineClosure.positive t14920 l14920
def t14922 := AffineClosure.negative t14920 l14920
def t14923 := AffineClosure.negative t14919 l14919
def l14923 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14924 := AffineClosure.positive t14923 l14923
def t14925 := AffineClosure.negative t14923 l14923
def t14926 := AffineClosure.negative t14912 l14912
def l14926 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14927 := AffineClosure.positive t14926 l14926
def l14927 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14928 := AffineClosure.positive t14927 l14927
def l14928 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t14929 := AffineClosure.positive t14928 l14928
def t14930 := AffineClosure.negative t14928 l14928
def t14931 := AffineClosure.negative t14927 l14927
def t14932 := AffineClosure.negative t14926 l14926
def t14933 := AffineClosure.negative t14911 l14911
def l14933 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,1,-1,-1,1]
def t14934 := AffineClosure.positive t14933 l14933
def l14934 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14935 := AffineClosure.positive t14934 l14934
def l14935 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t14936 := AffineClosure.positive t14935 l14935
def t14937 := AffineClosure.negative t14935 l14935
def l14937 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14938 := AffineClosure.positive t14937 l14937
def t14939 := AffineClosure.negative t14937 l14937
def t14940 := AffineClosure.negative t14934 l14934
def l14940 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14941 := AffineClosure.positive t14940 l14940
def l14941 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14942 := AffineClosure.positive t14941 l14941
def t14943 := AffineClosure.negative t14941 l14941
def t14944 := AffineClosure.negative t14940 l14940
def t14945 := AffineClosure.negative t14933 l14933
def t14946 := AffineClosure.negative t14910 l14910
def l14946 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14947 := AffineClosure.positive t14946 l14946
def l14947 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14948 := AffineClosure.positive t14947 l14947
def l14948 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14949 := AffineClosure.positive t14948 l14948
def l14949 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14950 := AffineClosure.positive t14949 l14949
def t14951 := AffineClosure.negative t14949 l14949
def t14952 := AffineClosure.negative t14948 l14948
def t14953 := AffineClosure.negative t14947 l14947
def l14953 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14954 := AffineClosure.positive t14953 l14953
def l14954 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14955 := AffineClosure.positive t14954 l14954
def t14956 := AffineClosure.negative t14954 l14954
def l14956 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14957 := AffineClosure.positive t14956 l14956
def t14958 := AffineClosure.negative t14956 l14956
def t14959 := AffineClosure.negative t14953 l14953
def l14959 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14960 := AffineClosure.positive t14959 l14959
def t14961 := AffineClosure.negative t14959 l14959
def t14962 := AffineClosure.negative t14946 l14946
end W113Vega13.C00

namespace W113Vega13.C00.N14916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x87efb6cd2d8b32a04e70f0,0x120010000111,[.raw 2 0x37f7fd5 21 0x13b02053a0a360a2e0a2302190414021202110f11]⟩,⟨2,0x8a454e53d59551ac987fee,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053a0539021d021a0219021802110a0f]⟩,⟨2,0x7b83796043dea8e701f1e,0x1120010001110,[.raw 2 0x17f7f57 27 0x139020f3a4b36012a32220e20041c0a1904170416041302125517]⟩,⟨2,0x308f3def36f2cee61bc792,0x10010201110,[.raw 2 0x3df7f57 25 0x13a020a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0x22373ef6fd86f475183148,0x1021010101110,[.raw 2 0x1f77757 33 0x1963a19364b356431192e192b032702260a190a180a160a14141101e11b013402]⟩,⟨2,0x1e42779ddc9e26d5d8e86,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3b053605350533052e1422062004181411]⟩,⟨2,0x5fbe8bc647ddac8a0ad9e,0x120100111100,[.raw 2 0x37df55f 21 0xa3b053605350533052e1422062004181411012b02]⟩,⟨2,0x3448b0e52e0fde08b8158c,0x120101001110,[.raw 2 0x37ddf57 23 0x13302023b013601350334012e042b0623042202180413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14916.length) := [(0x15d5be6b59843c0af975fc,0,40),(0x3e9210a700da0b85d3a42,3,40),(0x5b92831f4eb8b49be0fd2,12,40),(0x2fa2e41988aea6c43968f0,13,36),(0x13dc1f6520cf0aea9ea1c,14,29),(0x1d451517f9a4dec463e12,14,39),(0xc39b0e160bd133034c158,14,46),(0x5dcf8cf13da451368f4f34,14,53),(0x3132c13ab0e3c76014214,17,24),(0x20c584e9320cc1039c200,17,39),(0x770c09c96411922b17d7d2,17,47),(0x172c97dac9957c9ec1dede,17,53),(0x385be78c11f1c90cb60392,17,56),(0x8dd110774c5ede1f7ece00,18,35),(0xa9db1ec9fa7145072aa1e,18,38),(0x56a5eddfeeb0a3779cda2,18,39),(0x9bb1dd3d45b48d72191448,18,53),(0x982a62fa862808e72e27c8,20,47),(0x19d75f5e277dd8d8a629d0,20,59),(0x4d0ca6122392d06a3c49e0,21,47),(0x122130c0716cbcc9033986,21,53),(0x51ccaf89699aa4ccff3814,21,57),(0x85c32099245e06b61adce,22,40),(0x5d4268b171a8d1ac85f46,22,57),(0x1fc0b6bf8fbe2d04b04368,23,46),(0x542effa4a170bb1ff1d2a4,24,24),(0x81c85592d19c846a8d204a,24,25),(0x27f08c737e962bf72e1b0c,24,26),(0x58000da5a36f524c2cfc38,24,33),(0xf94b2f52d694dacc5fa50,24,39),(0x915264adffd5e4fbb746,24,47),(0x6a9503ee0b9f32a387d8e6,25,25),(0xd68ad521316204393196,25,26),(0x1757f7ca6b9e1ec4a958e4,25,27),(0x16e8ad31f9eac53ae04436,25,31),(0x1df9d87332267d4eb13d66,25,33),(0x41809488f0393657aa7c1,25,42),(0xcab4ef5c02906ea51319c,25,56),(0x7191f7e3725277688c1a2b,25,59),(0x92f675f5328767713b754,26,44),(0x2713f55af60c071df5c1c8,26,53),(0x1070f0b6cd4307c9f38a9a,26,57),(0x2e75b9b163e6f361425dca,26,59),(0x10ea73da27e7dc7c9a4104,27,47),(0x97ce31f8d1fb48ea00cd14,29,44),(0x9b07c6d751facf45f9518,29,48),(0xb8c36d433b143bacd5a624,29,49),(0x1cb6c4f039dc0016300e62,29,51),(0x269915ee153594c8309b96,29,54),(0x24ed46702c04f0c59982d4,30,54),(0xc00d97e04f155ed54de520,31,35),(0x9e41ef2bb69d554bc6c236,31,46),(0x3fc8b9e8b070bba07ed2ae,31,54),(0x6028bd6545f5f5293910f6,31,58),(0x3b9fa5699004c365a72df6,32,58),(0x5c6775cb78004affa5ea5c,33,47),(0x3671a3f1d32d2d5ddc3b2e,33,57),(0x2476bccee8440f5ae1427e,33,59),(0xe44a2957b9e47bedeebe4,35,40),(0x2f704d38eb62d38803c17a,36,38),(0x52cc8962072fe5fc06300,36,40),(0x64e4b93b721561ccc294,36,41),(0x8b1d094915cea9c914e1d,38,44),(0x1aaace72a9af09b7ff65c,38,51),(0x2be492acc7d426c63420,39,42),(0x5dfe2f8708c8bba0d8f00,39,44),(0x135846581f05f5a467bc45,39,49),(0x5068b77ba93bac049d1ee,39,54),(0x41f4d5490d5b186359932,39,59),(0x7e9cb27e2cc82240f091c,40,43),(0x1382fbb8ccb614db2cf98,40,48),(0x2299766973a74ebe832147,40,54),(0x4024d2591274a6fc6981f,40,58),(0x19d8664b0c5f4e2b91e064,41,51),(0x11ca94df89383de6c41db,41,54),(0x2917458bd21bd483fbfa7,42,46),(0x11bdf1fe7f86768c734ce5,42,58),(0x64b776b826dbccb7e1b22b,43,56),(0xb44738eb35d347c1983645,44,53),(0xf5029be17a218a0bd9e76,44,58),(0x3ea75bbe02d788257c1d2f,46,52),(0xc584a5c3f559c4a358e7ea,46,59),(0xfeb14d26bb22c0febdd12c,47,54),(0xa0eb744dff2b6203d1bc2e,58,59)]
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
theorem conclusion : AffineWireTree.Solves t14916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14916

namespace W113Vega13.C00.N14917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7e488e7f2dbc942ec7a0d6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013b02]⟩,⟨2,0xb534c9e596419ca67e190e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013b02]⟩,⟨2,0x14be84033b530052cc6b26,0x120010001111,[.raw 2 0x37f7f55 21 0x13702023b01360131012f012e012c012b04220211]⟩,⟨2,0x255665a4c5410a18ab6c6e,0x120101010001,[.raw 2 0x37dddfd 25 0x13402193b413a1935323101270126061606140611060d6915]⟩,⟨2,0xb5c7ee194320d01109c254,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053a0539021d021a0219021802110a0f]⟩,⟨2,0x4fe0971f071311d81a2f0,0x1021010000111,[.raw 2 0x1f77fd5 23 0x13102053b0f3a0a340a2f052e0a22021d021806120f13]⟩,⟨2,0x26b7adf88df2a6ed94a28a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13b02012d02]⟩,⟨2,0x5e9bfc936b787390ad608,0x1120010001110,[.raw 2 0x17f7f57 27 0x139020f3a4b36012a32220e20041c0a1904170416041302125517]⟩,⟨2,0x37f01b4e4bc55c386dce2a,0x1001010121110,[.raw 2 0x1f77757 19 0x53a0539021d021a0219021802110a0f013402]⟩,⟨2,0x34ef20b66f662fca6f30da,0x10010201110,[.raw 2 0x3df7f57 25 0x13a020a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0x18c52f9a8910abebdb16a,0x1021101110000,[.raw 2 0x1f5d5ff 21 0x23b01360131012f012e012c012b04220211013702]⟩,⟨2,0x1087b1bc0a041ac21c46c4,0x1101101210001,[.raw 2 0x175ddfd 25 0xa340a310a2c05250a220219021804130a12020e2315013a02]⟩,⟨2,0x19d0fbbfb74be1a5251b2c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x742b1166ec31cb003541a,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a3905370a36053505340533052c1e22062004181915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14917.length) := [(0x2bdd40e0d52619870eaac6,13,55),(0x378ccbe68e16ea3aa0b118,15,58),(0x3da7943707273a0f2d1c0c,17,34),(0x31294ce5d404d678be0e9c,17,56),(0xaf3373d009774e7f4d9ebc,17,57),(0x8f4b03359c880680a36f88,18,18),(0x474baebae70cf622b46319c,18,35),(0xd04bb95243c7667e493f5a,18,46),(0x843ad9b8a34d7d66d21ca4,18,53),(0x4f11cd9cd0250f017f9154,19,29),(0x875baeead2ee447484c04,20,24),(0x4aca43928b035268ec6f6,20,56),(0x159d25d404ed917ae790b4,21,24),(0xe410afb1dd07085f8f58c,21,34),(0x1c7ad65f01e93f67d818e2,21,47),(0x1360c36e731fd5910d2419c,22,34),(0x42f80945ef7ebb221d192,22,40),(0x46fd6d352061b52e9a9132,22,47),(0x58ddefecb251bd2ab98878,22,55),(0xab41f8e6034a9b4ac4716,22,57),(0x388b914770cf0374586478,24,24),(0x95d6b34c2899ed99d64d18,24,25),(0x649e51ab74053388ec3e6c,24,26),(0xabf297fc702850d3d316e4,24,44),(0x1cd596d4179a0a2c37f43e,24,47),(0x1ef4cc1bfc58631446211b6,24,51),(0xb5ed90d94863acd6ff5fe,24,56),(0x6705a9fb9f4a9efa75d0fc,25,25),(0x23fbf25d3e83fed1a2ff28,25,26),(0x814bac34ed17a820d22b8,25,27),(0x2896b19abcd41794250f8,25,31),(0xb486905657805df54137f8,25,49),(0x11c08a2a86a346b5f1a165a,25,54),(0x164eb5d8be0ffedde5bb64c,25,55),(0x14ca96c6436f4137c796c0,26,29),(0x1b6cabce7b4f5f6cdbc945e,26,47),(0x2810a81e336681f8dd58a66,26,55),(0x1f599a8122d3863698ac866,26,56),(0x16972f6d9bf158d07764d34,29,44),(0x170ecf2165be57d73505c32,29,48),(0x160ea106f512a555e42d4d4,29,49),(0x17b091c37ffdbef5a280010,31,58),(0x75ccb83dadf343edf7fd7c,32,34),(0x54305f5abf02551d1d2e60,32,44),(0x73dfed71c7e64c17fc5386,32,52),(0xc07658b043c9ab1833066,32,57),(0x3b493979dec190dabc5e56,32,58),(0x1bbfa33cc9481946d47e09e,33,47),(0x1af3fe5a1e26c3fe802640,34,42),(0xc5a490161cda18ebfdb9dc,34,48),(0x334a3b2ad47b19acaae50,36,38),(0x3dce5e9dd76bfb5e7e489a,36,40),(0x273723886a57192ce0305c,36,41),(0x13d686e62877092687cc2,38,44),(0x36c98301335c4ed8dfd0,39,42),(0x9abd6baa2be16029a346d,39,44),(0x62737d9d481b753e2f93e,39,49),(0x1508895facc740540c8ffc,39,54),(0xcb4a58c97d8a35cb3408a,40,48),(0x2350bfbbfb718dccabce14,40,49),(0x88f83cebaa11c1240f78f,40,51),(0x397477b971e833769ab250,40,54),(0xaa3cd83f34145a1a72c97,40,58),(0x41ac22eca3d495e7f60c6e,42,47),(0x13da87977acc003e1b061a,42,57),(0x44ac7f67b971a22566214,42,58),(0x49e9dd532bf61a49077364,46,46),(0xa6ea1effef7dff8dacde5b,47,48),(0x1ec544cdea503a50cc1e9f,47,49),(0x2f44349af0f03fe0c99994a,48,57),(0x50448eb277371494e0a3ee,49,53),(0x19c27909095a229e79d33eb,49,55),(0x939c3b91db04c1275906cb,49,56),(0x13220ec425104d3cf1116f3,51,56),(0x4cfaee44db15786533bb801,52,55),(0x4c6614a7ed5810837d6ba6,52,58),(0xf131893116fafbd977f1db,53,54),(0xcaa9bc40fe5612de4d2580,54,55)]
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
theorem conclusion : AffineWireTree.Solves t14917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14917

namespace W113Vega13.C00.N14918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3e839,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053905330a23021d021a021904180a0f]⟩,⟨2,85929,0x120101010001,[.raw 2 0x37dddfd 25 0x134020539053605350533052f052b14230418021604141415]⟩,⟨2,0x335c8,0x120101001110,[.raw 2 0x37ddf57 25 0x13302053a0a3905370a360f340f2b1e231e22021908181415]⟩,⟨2,52530,0x1021010101110,[.raw 2 0x1f77757 25 0x539053605350533052f052b14230418021604141415013402]⟩,⟨2,0x262eb,0x1120010001110,[.raw 2 0x17f7f57 34 0x139020a9436192c092a01273224642307e82201b420641e01be196416641209fb19]⟩,⟨2,0x3a479,0x210011000110,[.raw 2 0x3df5fd7 10 0x12f02013a0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14918.length) := [(4407,0,0),(6669,0,1),(5978,0,2),(5914,0,3),(8257,0,4),(5886,0,5),(5617,0,6),(6007,0,7),(4759,0,8),(6040,0,9),(6165,0,10),(6384,0,11),(5043,0,12),(3236,1,1),(7575,1,2),(6981,1,3),(6778,1,4),(5691,1,5),(5579,1,6),(6078,1,7),(6567,1,8),(6635,1,9),(5872,1,10),(6611,1,11),(6820,1,12),(3294,2,2),(5066,2,3),(7381,2,4),(6286,2,5),(6606,2,6),(6997,2,7),(6345,2,8),(5709,2,9),(5721,2,10),(6188,2,11),(5527,2,12),(2919,3,3),(5397,3,4),(7612,3,5),(7515,3,6),(7095,3,7),(5512,3,8),(6391,3,9),(7481,3,10),(6642,3,11),(5391,3,12),(4509,4,4),(5111,4,5),(4872,4,6),(6096,4,7),(5835,4,8),(6094,4,9),(4886,4,10),(5577,4,11),(6066,4,12),(3390,5,5),(6665,5,6),(6195,5,7),(6780,5,8),(6931,5,9),(7111,5,10),(6774,5,11),(7182,5,12),(3301,6,6),(6183,6,7),(7241,6,8),(7170,6,9),(7019,6,10),(6569,6,11),(7681,6,12),(3115,7,7),(7006,7,8),(6696,7,9),(6264,7,10),(6513,7,11),(7180,7,12),(3834,8,8),(6240,8,9),(6259,8,10),(5915,8,11),(6965,8,12),(2923,9,9),(6817,9,10),(6918,9,11),(5748,9,12),(0x30c36,9,34),(3787,10,10),(7067,10,11),(6578,10,12),(3349,11,11),(6257,11,12),(2996,12,12),(0x2f96e,12,58),(0xa274e,17,34),(0x10a2ff,18,35),(0x1bb22,18,49),(0x23d84,18,57),(0x284f7,21,34),(19298,23,35),(4525,23,44),(95044,23,47),(24274,23,54),(57202,24,24),(0x37677,24,36),(0x28ad3,24,44),(0x61579,24,55),(0x8144e,24,56),(51506,24,58),(0x1bcfc,25,25),(0xe474e,25,34),(0x18ceb,25,43),(0xde6ad,25,47),(0x48aff,25,49),(20415,25,56),(0x37271,25,58),(0x7e7c4,26,34),(0x26a52,26,55),(0x7c76a,26,58),(0xe3d1c,27,34),(0x2a191,27,54),(0x36806,29,35),(8686,29,42),(0xa4678,29,44),(0x390e5,29,47),(0x34422,29,49),(0x3db63,29,54),(13857,30,34),(0x5f4d5,31,34),(0x587c1,31,47),(0x66f061,34,35),(0x14d0ff,34,44),(0x1258e0,34,45),(0xec035,34,48),(0x3a03b4,34,51),(0x525877,35,36),(28732,35,39),(0x350f8e,35,55),(0x19b981,35,58),(22947,36,40),(0xdb1ae,36,47),(0xdbccc,36,52),(0xc4fe8,36,54),(0x1b0b8b,36,57),(0x772d6,36,58),(630,39,39),(12293,39,54),(1100,40,44),(3440,40,49),(20329,40,51),(0x195c0,40,54),(8377,42,43),(67708,42,57),(0x5630f,43,44),(0x560ff,43,51),(46974,43,56),(0xa7ae8,44,55),(85666,44,58),(0x4b8eb,46,58),(0x145076,47,51),(0x6f88a,49,55),(0x8aa04,51,52),(0x290d97,51,58),(0x111939,53,58),(0x26b6e,54,54),(0x243a17,54,55),(0xcce89,54,56),(83054,54,58),(0x1f747,55,55),(0x25db5a,55,57),(0x924a3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(574,![12,22,29,-21,40,-24,-24,2,-4,-7,-31,-9,-8]),(17643,![3,2,-2,-1,0,1,1,-1,-1,-1,-2,0,4]),(25717,![1,-2,3,4,-1,-2,-3,-2,1,2,0,0,4]),(23,![10,-24,30,40,-8,-18,-27,-20,13,21,-5,3,36]),(834,![34,7,-5,17,0,0,-12,-8,-40,8,15,17,-23]),(727,![3,-15,-7,24,19,-4,10,-9,12,-40,-9,20,-11])]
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
theorem conclusion : AffineWireTree.Solves t14918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14918

namespace W113Vega13.C00.N14921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1b149b33680,0x120100111100,[.raw 2 0x37df55f 25 0xa3a0a37053605350534052e0a231422042006181415012b02]⟩,⟨2,0x61c7afa21e0,0x120101000110,[.raw 2 0x37ddfd7 25 0x13a020f370a36053505340a2e0f2b1e231422081802171415]⟩,⟨2,0x1bcc82f0f4e,0x110010001112,[.raw 2 0x35f7f57 8 0x137020139020c04]⟩,⟨2,0x22713e26d40,0x110210001110,[.raw 2 0x35f7f57 8 0x13b020139020c04]⟩,⟨2,0x11e92028560,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xbf921a9fc0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2789a1d3a60,0x1110010001112,[.raw 2 0x15f7f57 8 0x137020c04013902]⟩,⟨2,0x2269270832,0x120010001111,[.raw 2 0x37f7f55 25 0x137020f3a05390a360f2e0f2b14231e220219061802111415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14921.length) := [(0x30cfb21a3f12,1,47),(0x61c6327ca88,3,40),(0x11049bb45d06,3,46),(0x4fc966f5c9c0,3,47),(0x2f6be4f82760,9,58),(0x44b277f878c,13,54),(0xae0d9b46738,14,34),(0xe56d286808,17,34),(0x301abeb0cc6,17,53),(0x6d972c616d0,18,49),(0x4967105b1c4,20,24),(0x6a59a8090ee,20,55),(0x88f382a7bf8,21,34),(0x189de3756fe,23,46),(0x44ed0e199b8,24,26),(0x50747c580,24,28),(0xbf0ae17764,24,30),(0x90ac7a3a98,24,31),(0x14252dfdd88,24,33),(0x10d0cece66c,24,51),(0x3f4de42b630,24,53),(0x2ebf0327f88,24,55),(0xab29bded7f0,24,59),(0x22bf8168340,25,25),(0xeeaeb7c19f8,25,34),(0xef928cc62a0,25,35),(0x3096cf48b48,25,46),(0x6bb72701b40,25,47),(0x869ef954ad2,25,54),(0xa1016453e10,26,34),(0x10b7c92978,26,40),(0x8f3ed647000,26,46),(0x72625fa09d6,26,47),(0x17090d7cdc6,26,53),(0xf01523d676c,26,55),(0xcc6d9515c,27,34),(0x23ef9289ee,28,54),(0x2c64b22a920,29,35),(0x16001d4bd60,29,54),(0x30dff620e0c,29,55),(0xde15cf5be0,29,58),(0xd96806fec2,30,46),(0x1bddaf4f23f8,32,34),(0x64cd2da500,32,46),(0xf4ea488e6c,32,53),(0x42f2adb0864,32,55),(0xbeeea4bf304,33,34),(0x2a8ee86105c,33,55),(0x15e6949f719a,34,44),(0x3a7471ef7c0,34,45),(0x2a52efe808d4,34,57),(0x52f12b276fe,35,46),(0x5d9f740c820,35,47),(0x4c2d7b8824e,35,53),(0x575c5ee16ba0,35,59),(0xc2651d7248,36,40),(0xd9ab3792b00,36,43),(0x4cf151766e,38,54),(0x2c802139f8,40,49),(0x3681f5b1a0,40,51),(0xdf4935b331,40,54),(0x29b333cd64,41,54),(0x122273f3ab,42,54),(0x11a84be7130,43,43),(0xcb4b0ea0b98,43,49),(0x1b285d81a8a8,44,46),(0x554656845e8,44,54),(0x1220120cfaf,46,47),(0x1208fd1c9a3b,46,51),(0x3c9db823243,46,57),(0x10881d2e4bd0,47,51),(0x43abafed80c,47,54),(0xd503ea57837,47,59),(0x886f8869449,49,53),(0xe7e9fe12c84,49,55),(0x18515f514d98,49,59),(0x407440f257c,51,53),(0x196424239753,51,55),(0x27f24d8235e0,52,59),(0xe79f22972d5,53,53),(0x4d258bf7c53,53,54),(0x52460d9e8c7,53,55),(0x509962d8ab7,53,58),(0x651dc71eab0,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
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
theorem conclusion : AffineWireTree.Solves t14921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14921

namespace W113Vega13.C00.N14922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5c7a76945f3da7b8e4fa,0x110102000110,[.raw 2 0x35dffd7 23 0x13a021e3b0537192f0128081a021902180a173c033713]⟩,⟨2,0xd39dc03550566ce4de80,0x110101000210,[.raw 2 0x35ddff7 32 0x13a0201dc3b01dc373234012a03281e200a1f501a76180a160a121e0e02f219]⟩,⟨2,0x8054912f8f44c3ebd25f,0x110010001112,[.raw 2 0x35f7f57 32 0x13702643b053a0539283605310a30012a5a241018061706141013081201a01b]⟩,⟨2,0x2ef635af79a4f0a8886f,0x110010001211,[.raw 2 0x35f7f75 19 0x13702503b503a01290a212a180a150a11690f]⟩,⟨2,0x1e7be3bef805a70192e4,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d013b02]⟩,⟨2,0x194e11f64016104580,0x110110001112,[.raw 2 0x35d7f57 19 0xa370a24011d011b0118011401120a0f013b02]⟩,⟨2,0x6e9cea13e1cabfdb8d4e,0x111001020011,[.raw 2 0x357dff5 25 0x1360135012f06053b0537052f052e1e240a23021a08181411]⟩,⟨2,0x16edeb157b48ba3796b8,0x120010001111,[.raw 2 0x37f7f55 36 0x1370201fa3b4b3a019636642f01af2e0329022701fa2214200a1d14192818461402c51b]⟩,⟨2,0x329d3e9add812a87745e,0x1001012111001,[.raw 2 0x1f7757d 23 0x1e3b0537192f0128081a021902180a173c033713013a02]⟩,⟨2,0x49baffc6fc3e6c1dd68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7f33a18897d41c288146,0x1000110121100,[.raw 2 0x1fd775f 25 0x53b0537052f052e1e240a23021a0818141101360135012f06]⟩,⟨2,0x5829aafeba8ae5221e82,0x21101010001,[.raw 2 0x3f5ddfd 23 0x13602053b053705350a2f052e0a230218021606101413]⟩,⟨2,0x35c090cb6baa5c345048,0x11101020001,[.raw 2 0x3d5dffd 23 0x13602053b05371435192f052e1e240a23021a08181413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14922.length) := [(0x1539aa8a3ef26faa5202,3,38),(0xadcd7eb401091a2ace84,3,40),(0x1ac4fac85ec38eca210c,13,43),(0x17db8123622b3094929de,13,51),(0x40e3e69cc45ccbeb1e2a,13,53),(0x3eae0742d1b3bb55e322,14,46),(0x71d8f2476435accc6ea4,14,53),(0x136f07b0fad1a17c3fd9d,15,55),(0x6701615fdd6004a43e2,16,47),(0x101c28f8eb0c30c2876d5,16,55),(0x5c67ea51bd2ed71af266,16,58),(0x145e584a0209d8e2ddc08,16,59),(0x4cd517307b893763a18c,18,24),(0x1ffa430c1c5e5a0b791a,18,46),(0x46d7b64d0f7fdd30bcca,19,46),(0x16cdf89e717437c8f9f9a,19,47),(0x3c46f78450fec85286a6,19,58),(0x2f17f50eca16d2fe020,20,39),(0x859bb44d3d1df8fd250,20,40),(0x20d8d1d16f238b291e184,20,47),(0x3335c2cec08524134a48,20,55),(0x19aaf6f32074a0954a30c,21,55),(0x13580157ae99a07b5078,22,24),(0x2b376d657878a4cefe08,22,53),(0x248f8488907939885c5d0,23,34),(0x1476c3eec9647f5ec60ae,23,47),(0xcd512b5e8731512a2224,24,24),(0x58601dc2547a782da06,24,39),(0x4c235b7d862f95cc134,24,40),(0xbbc7c1fd9dccac3139e,24,42),(0xd99c95ce22766624625e,24,59),(0x1c6bd3899445fe06bd6,25,40),(0x190a226b1577879f021ac,25,43),(0x874bc60efa2bc1dc273a,25,47),(0xdaeccbf0021d6c3d169c,26,34),(0x115e29994196e7731175,26,55),(0x434990387bb15eee47f2,28,46),(0x2429af5a602a17a87c14,29,29),(0x1c03c69b5c6d98e7e1bd8,29,35),(0x8c759f8976ce834eabda,29,51),(0x1a1b1b0d02ffe9d73aa4a,29,54),(0x14d61b28ea06e05c2185c,29,59),(0x3c7983fa8946e1457fa0,30,34),(0x354391fea170680ba0bc,31,34),(0x8ad17934e8bb05b03f0c,31,47),(0x77ac3372b0a4da1e7ed2,32,46),(0x40a680074b49b83266ba,32,53),(0x273573e6379b784d52388,33,34),(0x3780ef77ff2021d72f66,33,46),(0x3304a1bcc00a0c1cb981,33,55),(0x13296a0c2b94bec0a4848,33,58),(0xf2b31aa4bbb9fe93060,34,38),(0xbcb2b85b1af79c502da,34,39),(0x38d61b616571484a2d42,34,41),(0x4781ef7dbf3f3a1f2eca,34,42),(0x3f7fb386c844f6dd6146,35,39),(0x65d63e38869bdcf61c5e,36,38),(0x5c7564855b59b5aafb56,36,40),(0x15e4ab10467d69a45c12,36,42),(0x5713aa1b001bcbc971d,38,43),(0x13aef481fbe83d210c,39,39),(0x199ad5c558cf29e9d7a2,39,51),(0x17b0082ee94bdf8a66b0,39,54),(0x1f277b34338bf347f30d,39,58),(0x23a57852afc831ddcf06,39,59),(0x2a218cb345f421574950,40,43),(0x4f470c3f1cc72eefac6,40,54),(0x5eedc192b16eadf1c1b,41,55),(0x7f2de5ec35965ad2ba4,41,58),(0x6c7098d117d02767c3ab,41,59),(0x148457d15132d8bfc2cd,42,46),(0x977223b17901c041603,42,55),(0x184689495cfe8bba604f,42,58),(0x17c62cbdabad86096648,44,46),(0xde4c2565fd827741bf24,45,46),(0x2abc15f376ed528147130,47,51),(0xf98f43a7ead30639bccb,49,49),(0x7fab7fd600804f746fde,49,55),(0x212625fc4842c1659a9cd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14922

namespace W113Vega13.C00.N14924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x90d12a3eac64185d466ca6,0x110010001112,[.raw 2 0x35f7f57 8 0x137020139020c04]⟩,⟨2,0x2387a035abbe3895d317f2,0x1110010001112,[.raw 2 0x15f7f57 8 0x137020c04013902]⟩,⟨2,0x556c8d43bb08264e08bbf8,0x1110010201110,[.raw 2 0x15f7f57 23 0x53705350a2f052e14230218021606100a0c1913013902]⟩,⟨2,0xd9ca4006f71415e3b777a4,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053b05350533052f0219061802160a0f]⟩,⟨2,0xdd4fcadba8da7d18d5920,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xcc0dc5c10528415e84250,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x1d0b9f30bb706ed799204a,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013a02]⟩,⟨2,0x823efeb06b65996f4f78ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013a02]⟩,⟨2,0x245543fb3464ec1097cc7a,0x1021010000111,[.raw 2 0x1f77fd5 14 0x131020139012f012e022202030a]⟩,⟨2,0x125a110a73002ec79ddca8,0x1001020111001,[.raw 2 0x1f7f57d 28 0x13a0208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x294a9d78166956746692a6,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x139020c04012f0222020306]⟩,⟨2,0x4a0bf2e03063ed81e5a7a,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x28600674d541495823e9e6,0x110001020011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x19b87e028358dd7d95690e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14924.length) := [(0x4e428235fca617e2594a30,14,24),(0x5308a1f4f08e1a1f535656,14,53),(0xa17e7a7754f65a3838b4,15,51),(0x1668c91afd59662b611cdc,16,46),(0x15a4dd455e0be70d1ab3538,17,53),(0xdaa0b736adefa654083890,17,55),(0xad548c4dd7e6bbfba39a2e,17,56),(0x1c58779519135bb3e091d0,18,20),(0x98052f697d306b0022d630,18,24),(0xb6963a298ad061e2a93aa8,18,34),(0xbf2629d039520a37a16ac4,18,46),(0xd902ab8a06a3da9a061a4a,18,59),(0x1f614065a41476411e6b4e,19,47),(0x18231e06be7d96fbc63bf16,19,59),(0x155ff1e25d34e8be1fbe0e0,20,47),(0x151c1012e0dc6ae20137e38,20,52),(0x1385e6749a302c0704a9af6,20,56),(0x19c17c8e9e04fbe68e21ee,21,56),(0x27639ad95c43b95551b140,22,46),(0x30c5fd91e0821cf6b1b6d2,22,47),(0x20f155e2b96b345c5105b1c,22,55),(0x376d1cb52161919d1b812c,22,56),(0x355705a4a5f3be7679c764,23,47),(0xb8c8fa3537e2931007ab9c,24,24),(0x3e925eb107791ce0fa36ac,24,25),(0x88a60a08dedaa4a3ebae4,24,31),(0x4cd4d6e9f077a1c2fbd340,24,55),(0x40d74613040cfd57fc507c,24,58),(0x259a799a75b8ad0aacbdf4,25,43),(0xe635f2b281d2c43eca2b82,25,47),(0xb807a8df61decc6190be4,25,49),(0x9c74ff39285b9443f34008,25,54),(0x1488983bbcda14dbf20a268,25,56),(0x5757e813a7590b0a1d14f4,25,57),(0x4af95f121c3d6afa8bfb4,26,47),(0x256e0f44d36bfe3a6b2024,26,56),(0x1938ba01332ba2f4a2f5438,29,35),(0xf692ee70aeb8d968d05646,29,44),(0x1b1b56e1140b93fe682d284,29,49),(0x1f9641b8f1d69197218b282,29,51),(0x8402da420d85dae34b1974,31,34),(0x127cf78c7ac6f5fff30512a,31,46),(0x1a0c6c279d28acef510998,31,47),(0xd7acba30a679dda4d3ad8,31,49),(0x178820d09f5084282f66a4c,32,34),(0x147163e193960c057f79df8,32,36),(0x1379de18acd2ac469506bea,32,55),(0x3271e10f5a8c1ef8a70cfa0,33,47),(0x15a0a995c9d8a474585ca22,34,52),(0x2936067cd63d00153f25e,35,39),(0x42368db8b0a62a6ec027e6,35,40),(0x19ddaa56f580c1b51c3dde,36,38),(0x10733f30166a4aee95edc82,36,54),(0x38c016aedaef6072d4eca1,38,51),(0x1e3582ece7b28cf3e7c63c,38,55),(0xd1f65506a257f227a17a,39,39),(0x90b093aa559f7d9a7e96,39,42),(0x1a6df25b5a3ec651c6c41b,39,44),(0x603153b278f61dae89017,39,51),(0x7c8a15e1dc3d34f985cf5,39,57),(0x1a8656b2042e84e8d61ed,40,46),(0x53afeb7b2f011efd5ce0bb,40,54),(0x319fa4c8ceaea693740b8,41,51),(0x84f425f230952bb314b23,42,43),(0x56731ddb65d7551d0ef25,42,46),(0x1ddefbf12a264b608e7f255,43,43),(0x110ac997b0144473102ee10,46,55),(0x2cfa895f8bed48425c6476,47,57),(0x1aad0ed38307959324d9b76,49,53),(0x17502d9b4701975f5fafeeb,49,55),(0xfe251f1511e21cc058c1b2,49,56),(0x8be9061482652aeb34d5cc,51,56),(0x187de1dd35fe6fce8f01b83,52,59),(0x40f9c866a51a0fee978ed0,53,53),(0x1ec17dd1084f5b3fbaa678a,53,55),(0x4b9402bd39f2d8083ca61b,54,57),(0x28f953d5c9331bec365036c,55,55),(0x1ce61221b4ae929e5872b8c,56,59)]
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
theorem conclusion : AffineWireTree.Solves t14924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14924

namespace W113Vega13.C00.N14925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ebf1080496f6153ec0a88,0x110201010001,[.raw 2 0x35fddfd 8 0x13402013b020104]⟩,⟨2,0x2fc23cdbee37deec8ffd6c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013a02]⟩,⟨2,0x1af03f3b4aadb809a27662,0x110010001112,[.raw 2 0x35f7f57 8 0x137020139020c04]⟩,⟨2,0x2d06e2b86037947ec0925c,0x210101010001,[.raw 2 0x3ddddfd 10 0x13402013b0135012f06]⟩,⟨2,0xa62b44b69f36ae118d730,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013a02]⟩,⟨2,0x2c007ac10806501c5fdc0,0x110102001110,[.raw 2 0x35dff57 10 0x13302013a012c012b06]⟩,⟨2,0xa166c0ee8de90ab8f5252,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x563da23274dd3d7dbe27c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8ce8a119ad0ddfdb483f2,0x1001020111001,[.raw 2 0x1f7f57d 28 0x13a0208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x124cac4c0c6978e50e552a,0x1002110101100,[.raw 2 0x1fd775f 10 0x13b0201360135012f06]⟩,⟨2,0x140d08596945a5fb939640,0x110010201110,[.raw 2 0x35f7f57 12 0x12f02220203060139020c04]⟩,⟨2,0x88eeb40ddb86490ddd2ca,0x1110010201110,[.raw 2 0x15f7f57 23 0x53705350a2f052e14230218021606100a0c1913013902]⟩,⟨2,0x72d865d9d55193ad7b98,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14925.length) := [(0xbe0ce2bead49742f2bf32,14,46),(0x1a6005e0b169c3f1d9d92a,14,55),(0x3d987cf5b2e02586c50fbc,15,51),(0x55354fc8b2089364ffc4e,15,53),(0x60bbef95b1ffcc02d1ff52,15,59),(0x9660a2224a15dd7204bd78,16,35),(0x1f0972beaf4f844227e9c,17,24),(0x78473e30ff3accb34e6a40,17,36),(0x80b1f034c431ae7d5ef3d4,17,53),(0x1fa40744a3f287a9d52506,17,55),(0x36acf586e6b6c3e2cd28de,17,56),(0x6280c33288e96fc74bda34,18,34),(0x2e58c0480280f8bccee632,18,46),(0x629252a567847a8bf2720c,18,54),(0x2ba305c39762e78276e8e0,19,34),(0xa7f1f5099e300b6337f02a,19,47),(0x624e2e3955419413f62722,20,47),(0x208865966ddb9784d32cdc,20,56),(0xdf9f61343a6ae9b57d240,21,34),(0x348053129371112393c8,22,34),(0x3b63bdb838d25629c2cb2c,22,55),(0x32fd98a46f4a9e1a33ee08,22,59),(0xf3c1b3259a4b32c144cec,23,49),(0xd6ae168748ec18f9a6484,24,26),(0x1ccf69cd4cb5d5cada2ae4,24,53),(0x70a47702fc5bbac06a7e3c,24,59),(0xc69ab1a6f399d061fe910,25,34),(0x2723a2493dbf55cc661d86,25,44),(0x204d84dfa74e9c94d5a2de,25,46),(0x21cef080636a78880d5cde,25,47),(0x1c8e578847eba3387c6f98,25,49),(0x8ddd52afcd808ee34fd66,25,54),(0xed8bdd308b0b58fdd1122,25,56),(0x3fcabb6116e17a029fc0cc,26,34),(0x63eee4eee5ea3219da416,26,46),(0x8c1b622ba0d2b1423bf50a,26,47),(0x1887f7c6f2d0073b1b632c,26,56),(0x5126d334dea43d7a331700,29,35),(0x2a4ee1230423898f9d345c,29,44),(0x1597e816ac2a32cef36564,29,47),(0x3e9146fb24d66217de214c,29,49),(0x36fb09f7bf823e46df206a,29,51),(0x9e0cf47c90752717b987e,29,56),(0x2c15271d7541f62d6246b0,31,34),(0x2921d3399c03c31c6459d4,31,35),(0x52141367feccae5081f5a0,31,46),(0xfa61d562530b76c9fe398,31,54),(0x83c38aaf47997df3756678,32,55),(0x1686a7a51cb8b3d753260a,32,56),(0x657d060a0a261d03787240,33,47),(0x5620e4a41f54ec896ce2,34,39),(0x74950373b71467a713e22,34,42),(0x703175e966a2acf7afd54,35,39),(0xf01a56a10507a2194fb7a,35,40),(0x1d3f6bd9ce41a64a2fe2,36,42),(0x3a186569a0f5e62208389,38,51),(0x2a67e235b33d33726ab45,38,55),(0x6122f9ec676de42829d41,38,59),(0x48f01be45783a5d2f6afd,39,43),(0xa84932d79d20191bab3b3,39,47),(0xcb52687874a342c7bfb,39,49),(0x16cc0db7882fc24f84db10,39,51),(0x7dc601bce05fe7fe10bbb,39,54),(0x173f815c1c91dd41e340d,40,43),(0x14bd7582b059a1f61d08,40,57),(0x638886255abe1299292dd,42,43),(0x2b49b442c323d998d639fd,43,43),(0x7d983eebc712d58595f667,44,51),(0x5264bd5be410e0007251be,46,55),(0x18b2063376924e1bb4fd3b,46,56),(0x2a7025edb29816ee173b0a,46,59),(0xcffc57eb4211a871f9614f,49,53),(0x1024617ead706082baffd0a,49,55),(0x5062babdaaa3e64b616e5c,49,56),(0xa34e28de0cfe7de2b0c39,49,58),(0x7f0697c46daf00527ef3be,51,56),(0x726aeca693bcc45e045b35,53,53),(0xcfa7672adf6255a1357063,54,59),(0xea883ec501eb9cfae0f082,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14925

namespace W113Vega13.C00.N14929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x73c1ba0b8b3f8c3bb380c,0x10010001112,[.raw 2 0x3df7f57 25 0x13b020a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0x4bec17a91af20aa3e1696,0x20010001111,[.raw 2 0x3ff7f55 27 0x13b0214360531142f192e0a2b0a255022021d041902130c112817]⟩,⟨2,0x638f2fb6a061b3de5d38c,0x120101010001,[.raw 2 0x37dddfd 30 0x1340205391938193519312d2f142e01276423081a0a1806162614018c19]⟩,⟨2,0x23839d6439b365d7e52e0,0x111001020011,[.raw 2 0x357dff5 36 0xa380a3505310a2f052c0a23081d020d1e1105390537052e052c14240a23021908181411]⟩,⟨2,0x25ff3032871bf8d51bda2,0x110101020001,[.raw 2 0x35ddffd 27 0x1340205380a35053305310f2f052e1423041a02190e1828012317]⟩,⟨2,0x192a1881403fa6b5c8128,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x99c64fec2d0b372121c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5aa6f4958b527e91e96a,0x1120010101110,[.raw 2 0x17f7757 30 0x1e390a3723350531282f0f2e01276e2306181a10080f020e018219013602]⟩,⟨2,0x8460d8b8362c54bce81e,0x1120010100110,[.raw 2 0x17f77d7 29 0x12f0222020c06053b0a380a3605330532021d02180217021402121915]⟩,⟨2,0x200b7e443c000272cac8,0x110021000110,[.raw 2 0x35fdfd7 21 0x12f02053b053a0534052b0a220219041804120a11]⟩,⟨2,0x154831d70d9591bf1ce44,0x120110001110,[.raw 2 0x37d7f57 10 0x13a0201360223020c06]⟩,⟨2,0x26a099bb838699d12364a,0x1000110121100,[.raw 2 0x1fd775f 36 0x5390537052e052c14240a230219081814110a380a3505310a2f052c0a23081d020d1e11]⟩,⟨2,0x19e341b502dfc11528fe4,0x120011000110,[.raw 2 0x37f5fd7 21 0x12f0205390f360a2e1e22021a0216021404121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14929.length) := [(0x1830a4d322402aa042340,12,41),(0x7b701e3a1d271fef3d6c,13,25),(0xce5a506c26fb35343e50,14,16),(0x1ee84b178072156cbe8c4,14,25),(0x46a5d7bec571f664478,14,39),(0x3b7cc8270f104e140c502,14,46),(0x604d9e999e0ba950dbc7a,16,47),(0x430c7312aedac4efa0e84,17,47),(0x84590fae2fde9a7deacd8,18,24),(0xce4fa913c1d7e853ed264,18,34),(0x1205b23720a48573f3e490,18,35),(0x3e72626fc111fdd75804,18,41),(0xf45504028541727de1580,18,46),(0x4ebb6db819b5bca61de5e,18,47),(0x61361f8785d28c1fd3ec2,18,56),(0x6e604cb0f487fc758e70,19,25),(0x34640f5c0d053d6e2ad20,19,29),(0x3c3753da9f0d1d841d48,19,41),(0x4856f42f2fddd8d83614c,20,44),(0x286d30fe94ad02de2ed0,20,52),(0x12f4170722ec050766720,20,55),(0x1078052c3570a30e590ea,21,58),(0xa46545d713590f8b58bb4,21,59),(0x527cddfa257556cb145a,22,59),(0x9b7df90f9cb8518f1ef70,23,47),(0x503dfdd9eb727159a2984,24,24),(0x59e8de93799f359a376ac,24,25),(0x24156d3a38cc8ca9c3fc,24,27),(0x3b67008bef3808e1b2da0,24,31),(0x8123229ca6db5a544fbc,24,39),(0x190a34dc032d4daa05f8,24,40),(0x10255314ba39c405b1b52,24,47),(0x2783d81854ed909edbe54,25,25),(0xbc94af3649dbc76e4f0,25,40),(0x106b5d0bbc23d95593984,25,42),(0x93bf0f86edcd7920835de,25,52),(0x525197109ee1467eccae8,25,53),(0x9597c9109d2d924a64952,26,47),(0x88dbb91a722c99e77c8,27,43),(0x2b06a330ca031c57dcb40,27,46),(0x4da714b8308bfc1a76806,29,44),(0x70b91359167abe607e2e8,29,54),(0x10af0c837afa11779bf440,31,34),(0x1a9097bdd4190be1c28c8,31,46),(0x37848f77ddefc5749c9a8,31,49),(0x85a65205d1b3d447ba1ba,31,56),(0x455691eecf0f2b8c81b52,32,44),(0x872bac31788cadf34db84,33,34),(0x11fa4641bbf99e163219b6,33,47),(0x478c3d7adc028a47f48a8,33,52),(0x37d32ad1e567102c1a410,34,42),(0x1f135856bd4a42f49bc2e,35,40),(0x28fa6eb504047fe1bec8e,36,38),(0x616d25f9a6901dded018,38,58),(0x162518aea349928e2eb93,38,59),(0xf764b3d0cb73d555fb3,39,39),(0x1a75ca4df7fed4be09e8,39,42),(0x6fafe6ef6553ec2a57c9,39,44),(0x319c71038432db7b618f,39,47),(0x80ef9ef1f8b379ffb15e,39,49),(0xc95cdf32e45e62091f4a,39,52),(0x473a7ed508c9d02f779a,39,54),(0x13c02f28c9f982f28ac9b,39,56),(0x2deb5ceccb4f74dda43b,39,59),(0x1eda5732776bc98efc45,40,46),(0xdd9e19585d9ffd46a332,40,56),(0x4b2bd131e606c862f10e,40,57),(0x92ee7180d36f91c7d3f8,40,59),(0x7b3496450b3d17e6cdfb,41,44),(0x1ca2a54ef0af2e7daa006,41,52),(0x40c9da07b97cc6eb180e,41,53),(0x9fbea833cf4b0ce05577,42,43),(0xb4b72edddeb9774c00d5,42,46),(0xd7424ba7550d002422a9,42,47),(0x126b40f984449bfa84050,42,53),(0x70a53498e39e92481cb7,42,58),(0x1957a928771e992a2c56,42,59),(0x4866c4b6cc73f5b448377,46,55),(0x586195008a7e37e46a5c1,55,57)]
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
theorem conclusion : AffineWireTree.Solves t14929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14929

namespace W113Vega13.C00.N14930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x16e2c0bea34e96033af5c7e,0x2010010001111,[.raw 2 0x3df7f55 6 0x13902013b02]⟩,⟨2,0x371771f5ff9fdc8e46f2b78,0x210010001111,[.raw 2 0x3df7f55 6 0x13702013b02]⟩,⟨2,0x1877889228e786d8225e60,0x111001020011,[.raw 2 0x357dff5 36 0xa380a3505310a2f052c0a23081d020d1e1105390537052e052c14240a23021908181411]⟩,⟨2,0x21dc71b09740f70bb25d8e2,0x120101010001,[.raw 2 0x37dddfd 30 0x1340205391938193519312d2f142e01276423081a0a1806162614018c19]⟩,⟨2,0x1794e60000752c1ff9bda5e,0x110101020001,[.raw 2 0x35ddffd 27 0x1340205380a35053305310f2f052e1423041a02190e1828012317]⟩,⟨2,0xb416acb2c479a9a28cb248,0x120011000110,[.raw 2 0x37f5fd7 21 0x12f0205390f360a2e1e22021a0216021404121411]⟩,⟨2,0xb89257f55be0d430e8ed9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13951010273150fd448ba8e,0x120110001110,[.raw 2 0x37d7f57 10 0x13a0201360223020c06]⟩,⟨2,0x9704501183a3c2e149c6f4,0x1000110121100,[.raw 2 0x1fd775f 36 0x5390537052e052c14240a230219081814110a380a3505310a2f052c0a23081d020d1e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14930.length) := [(0x23305945984dfcba8d5088,13,57),(0x16de03c8e64a65e1d9787b8,14,53),(0x3316d84e5837711f557040,16,55),(0x1e4a1e65e668dff6ce84c98,17,24),(0xa48a34e8d587fbe9e5445a,17,59),(0x20006e65732344e8969c6,18,34),(0x543d71dc6e736642cc0a050,18,35),(0x2a63a57f4342b7bfa3d8af,18,39),(0x42a7ec187d5c62df114751,18,46),(0x45ea6847bf002f610cf0f0,18,47),(0x11f4a738018f0145ef2cdd3,18,56),(0x53d5eec230aced93fdd6f79,18,59),(0xb454b1ecb0f0c7b966f754,19,29),(0x9016419ce4532b5d453df6,19,49),(0x1773de88fdce180a7c0b6,19,59),(0x1c140529f1cb63122b03cfc,20,44),(0xc322d5cd89eada7cce9ff0,21,36),(0x2050f918c8b8da7d7cae8de,21,58),(0x39bfa1f7f35851638885c02,22,47),(0x75d9c82fa78b42eb7ce8c4,23,24),(0x34c9372b009a88cdf46a90,24,24),(0x3ba345c827008b1daff5c,24,26),(0x10ae5bafdae1314061fe82c,24,30),(0x261f8e659187a9971d7438c,24,31),(0x22eaf364f09887dba72590,24,39),(0x31877baf10904db6d32d80a,24,47),(0x710548f3e37b1966664efa,24,56),(0x2418464f2fe4668921f647c,25,25),(0x2c3d9730ad486a68717772,25,42),(0x23a2affafaea921dfc6ab8c,25,44),(0x2c881123bfb59f00712d23e,25,49),(0x6bdad8b4e1dc3bc32ed926e,25,52),(0x39a2e3d2e882a7d2e72dcd4,25,55),(0x42b1d475a6a6173964e2bb8,26,34),(0xf77d7e91adcf81763019de,26,47),(0x17178d36682e7aff96a304,27,34),(0xbad18729b20896fdb07854,27,46),(0x6994274303606f4183aed44,28,34),(0xd1dd39597384ad7f753dc2,29,44),(0x1768448383204e5e1d1249e,29,49),(0x4b59ea52df084858f154b08,29,52),(0xbad18729b20896fdb07854,29,54),(0x110aaf0656d17cf47717401c,31,34),(0xa04fdd7581723bf0f1186fa,31,47),(0x4f038bd6a5e74ec26bd1d94,31,56),(0x2812168cfc36e09ce0c0436,32,44),(0x1869d3e4d44a0bdae5d6996,33,52),(0x3a9f8d9200b73c2572519c,34,40),(0x20385eb443c1399b4748d64,34,42),(0x7c961992ea47b2ba010992,36,38),(0xb96f95c02460d48f928c5a,36,40),(0x280028e7dfd191205b6d2,39,42),(0x20c6870b3aa54697988230,39,44),(0x3e569a0c59756d098dadad,39,49),(0x2254c646cdff3e54af9cc,39,55),(0xa0567322e50021018dc8d3,39,56),(0x56401b49991bc89d2e8432,40,55),(0xfc3bc570d2e47a2b6d9fc2,40,56),(0xde4c7deeef7059f89a4c1f,40,57),(0x3b30915ee081ada3e71e63,41,44),(0x397948de26f26d313ea74c,41,57),(0x9a6e4c48f0246f58a30285,42,43),(0x4139bbf7a5d01b28f54410,42,46),(0x11e182dda7d889916c852e,42,47),(0xc50e39db3b6836f8fad91a,42,51),(0x21d9d30d7a1141a9d12c5,42,56),(0x11af13adb689b05b88036,42,58),(0x5efa02e20947a416843b6a5,44,46),(0x6e7b9ad448905686a3a1588,44,53),(0x917e411d8334a8d06112b5,44,56),(0x8f95422a73a3d404c61a61a,46,48),(0x18660329e815dc57da543a,46,49),(0x3f7e301f40971029a0b5c61,46,55),(0x106f5a0647e44fa9c83f476f,47,48),(0xd45e0dce14454b58cca202,47,57),(0x5e1d02f9ed803040bf81482,48,59),(0x3ac6dbc071526dfc17fc7eb,49,53),(0x34672f384fe449781ae06b,51,54),(0xcbe1d19620b7f44ae6e242d,51,59),(0x374cc32afa7942c548ab64f,52,53),(0x9187a8ac2cd29a430f15bd5,53,59),(0x8b1a0edee0764bcfff5e6a,56,58),(0x4c2a45662eedba674db148d,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14930

namespace W113Vega13.C00.N14931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a2dc1fbf2467b8c3330ba0,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d013a02]⟩,⟨2,0x3d092e22b418f3dad6c0004,0x110112001110,[.raw 2 0x35d7f57 29 0x1e371e331e2f142e01270a240e1f081e0a1d0819121804175f19013a02]⟩,⟨2,0x692321b2fb7c1cfccc8eab2,0x110010001211,[.raw 2 0x35f7f75 32 0x137025f3a0f3641334131142e552c01270a24041d081924180814061301821b]⟩,⟨2,0x5b8cc4723a99ca030f9612,0x110102001110,[.raw 2 0x35dff57 27 0x1330201963a32371934322f322d012a0428321932180a1701fa15]⟩,⟨2,0x2d08580cd3e95ab715576f6,0x1000110121100,[.raw 2 0x1fd775f 36 0x5390537052e052c14240a230219081814110a380a3505310a2f052c0a23081d020d1e11]⟩,⟨2,0x33dd80084a181b385151f22,0x120101010001,[.raw 2 0x37dddfd 23 0x13402053a05380a35142f052e0a23041806160a142313]⟩,⟨2,0x2b9b90f2b487d270d5c5d10,0x110101020001,[.raw 2 0x35ddffd 25 0x13402053a05380a35142f052e0a23061a0c18021428012315]⟩,⟨2,0x6b002fdf545f5eaa575756,0x120010001111,[.raw 2 0x37f7f55 39 0x1370206a03a03f43603a92f04f12e01c82c03290727642406d222461d3219461802981407e81b]⟩,⟨2,0x2d7016f8047bf8ff1cb7246,0x111001020011,[.raw 2 0x357dff5 36 0xa380a3505310a2f052c0a23081d020d1e1105390537052e052c14240a23021908181411]⟩,⟨2,0x1ee8bcc1181cf825ecbe4a,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x143a05361424021b02180214021302121911012f0222020306]⟩,⟨2,0xb0aa20cea31170ec4c11fa,0x1001010121110,[.raw 2 0x1f77757 25 0x53a05380a35142f052e0a23061a0c18021428012315013402]⟩,⟨2,0x4a16e750a57836d9578354,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13a0205370a22041e021d021802100f0d]⟩,⟨2,0x12b9f2391af922f7d994a8e,0x1001010121100,[.raw 2 0x1f7775f 52 0x2f73a7d3901af3801e13702c5351931048d2f322e0127042603902303fe18089a19053905350534052f14240220061d02191411]⟩,⟨2,0x121bfadb4e9e8a9257b551c,0x1001100111201,[.raw 2 0x1f5f57d 23 0xf3a0a370a3305310a240a22021d061802120a13012f02]⟩,⟨2,0xd0fc4b73f32c34f4c6bb2a,0x1001002111001,[.raw 2 0x1f7f57d 30 0x13a02030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x121cd791bc03aaedee64ec2,0x1021100111001,[.raw 2 0x1f5f57d 29 0xa3a0f391e360a350a320a2e32220218021608140612020f2d19012f02]⟩,⟨2,0x149a4cdfd7e396a0f733a02,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b0205380a37053305310a2e0a2c28220420021d04181915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14931.length) := [(0x5b8896e8c39dd777eb1b850,11,22),(0xa2056b81201b6f69e2832bc,11,32),(0x13e57caf06341a406599c5e,13,57),(0x1cc83a9ed4cc9adabe54464,14,53),(0x531e03b0313dd6e46e685ac,14,57),(0x286c545948f09229fdc28c8,15,51),(0xacdcb501eb31764a1a2f732,15,55),(0x33417ed73a891125e04aa24,16,29),(0x676ee2e9c568cbf4613366,17,24),(0x4346d34343c30844297ad6,17,44),(0x278ee75dd5af9d349e4c0c2,17,46),(0xb98872d58aba25d4262f02c,17,53),(0x30ae4927a2224ac009945c,18,32),(0xc19b4810e2b236d36d16e64,18,34),(0xddaaf5a9314a044c4640468,18,35),(0x995e31f7e92a1df072c29ba,18,46),(0x515893c03a2da4f52d63498,18,56),(0x59d9f7de8ff1612f32d4a5a,19,46),(0x248c40e65d762d75ad38260,19,47),(0x507fbe05d217c56d8e452e2,19,49),(0x11dfbd30af1dffc6486f8a0,19,53),(0x8d456b5074f9b6291f59c30,20,47),(0xbd003586d8c0bd824f95a4,20,52),(0x62b8d57e72ad1cfe1aa6832,20,55),(0x4e18864c8b3c0140ed18814,21,47),(0x218f980022a64c7a072e880,21,55),(0xce311fa2a5108908e4c15a,22,24),(0x751b99fbb32e9389f6d0a86,23,24),(0x138d8b78a0a0259e2adf614a,23,47),(0x5c83e51b8b900d55b3702ca,24,24),(0x313ce5a61b27a17aad1e0b8,24,32),(0x28f498974b9f3c201032f2,24,38),(0x9d68e0a48281447df89a0e,24,39),(0x10e14a5c2ed7e744ae7527,24,42),(0xae1077fcb4561678d33e98b,24,58),(0x1867902f7e13de9cb247384,25,43),(0x4b3385576cd5c91fdf93ce,25,47),(0x392ab03ad75edf5d36eaacc,25,49),(0xc9adebcc314a514ca4d000,27,56),(0x1bd22e0fd59ea885c3d4b2,27,57),(0xd88120e9bef6379e6a696e0,28,36),(0x6432da4724f00230c3abd4c,29,29),(0xdf465ed4ac62a657adfc30,29,34),(0x31f11ffd6081f2b0e29bf84,29,36),(0xd59c80692cd67bb230cda6,29,51),(0xb2dd7742d1dc36ae9679274,29,58),(0x563a69cc79406f506923060,31,34),(0x1131e963b00fe6355bc56edc,33,34),(0xe773571c810a74955acfae4,33,47),(0x1ffcff452b398c1b8fdf636,34,39),(0x18208dcd20dee03ad5fbb8e,34,40),(0x2ee94e5a014d1f6a0286db8,34,41),(0x9a084d16bc02f7765c5c8c,34,42),(0x42fb856d131bd06f8942ff8,36,38),(0x1c5622734259975ad65db12,38,51),(0x12a5848befdfd6d84e2eb2,39,39),(0x5fd5cb97d4b2ad4ac7fa4,39,42),(0x55212bffe741253479b183,39,44),(0x1804fd85d35f8196fc2f1ba,39,47),(0x61d56166807cd01259f478,39,49),(0x156b20e79a611ecb8ac22d8,39,54),(0xe63af0884d9713ff5678ad,39,58),(0x23a9eaf1d2c7fa4a39c1b89,40,56),(0x1974064ef72921d0d2ee06c,40,57),(0x394e0e8b203261bab9df3b,40,58),(0x27050849b41b80843f5a6a9,41,58),(0x1df7622c834acc9e425a9f,42,46),(0x18d722d51e7f6f451f457,42,47),(0x18306cc18e2540dadc92aa,42,51),(0x11ad72fc6a69e68334e852b,42,53),(0x6adb4e3f71684cd1d55338,42,56),(0x5ad3ba1968971db99a8949,42,57),(0x1c88e16fa36f96fe4e57813,46,53),(0x1820cb5b16dd6e4fed063b6a,51,52),(0x131f6f36e86520c13f7f6826,55,57)]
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
theorem conclusion : AffineWireTree.Solves t14931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14931

namespace W113Vega13.C00.N14932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21eb7710ef25f395d87e50,0x210010001111,[.raw 2 0x3df7f55 8 0x137020139020c04]⟩,⟨2,0x1fec5a6c8ff4384d4d63a2,0x110020001111,[.raw 2 0x35fff55 36 0x1370201c83932364b2f4b2e4b2c01e12b03280227322502de243223641901a018048d1b]⟩,⟨2,0x1208a183ecbc8a8c552de0,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013902]⟩,⟨2,0x2d9ceb5a795d23f98ad956,0x110101020001,[.raw 2 0x35ddffd 27 0x1340205380a35053305310f2f052e1423041a02190e1828012317]⟩,⟨2,0x1660cbf6beb2a2dc456668,0x120101010001,[.raw 2 0x37dddfd 21 0x13402053805350a2f0a230218021606140a0c1411]⟩,⟨2,0x1195264131ee306a982416,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b5bb612840dd81b1e94,0x110001021011,[.raw 2 0x35fdf75 33 0x1380135012f0224080a3905342831052f1e2c01290a240a2202191e180a0c4b17]⟩,⟨2,0x2a4021e1770adc706b6fe,0x100120111100,[.raw 2 0x37df55f 21 0xf391937052e052c14240a23021908181411012b02]⟩,⟨2,0x452a31b73a184ca4d7266,0x102101111000,[.raw 2 0x37dd57f 8 0x139020304013102]⟩,⟨2,0x5ddd63c90474f6d55bcf2,0x101101210000,[.raw 2 0x375ddff 21 0x1390205380537052f28241423021a0816140c1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14932.length) := [(0x2f1b47bab0ba27c623d5de,13,49),(0x21c396be501b1de9d65f22,13,55),(0x3297fc430f8ef6f008ed34,14,53),(0x26f52dc38c3f0e979247b6,15,55),(0x153e904bee2f50ceec8b2a,16,55),(0x9617abad7724494b6eb4a,16,56),(0x1817e9399a6c8883c3f00e,17,46),(0x24e3b80bb1832d7f4984f2,17,47),(0x34fb1a9385d5a3cb5ca410,17,57),(0x1379222dcb02d63f055b28,18,24),(0x4b42ebcefc9610ff380ff4,18,34),(0x8cafeffaa96c38199bfe,18,39),(0x4ebf308cf76e11e5e15b54,18,46),(0x6beaf6613856bda202264e,18,47),(0x2a3acd8559895b498758cc,18,53),(0x10ab215409140a58640514,19,19),(0x3341efb08445939864a94,19,25),(0x29586b4d26a1d079c2e4c,19,53),(0x1b144795b7e083eeba90ca,19,57),(0x2e36d073f5d39bee73a846,20,44),(0x1acbd67f9cbc143321223a,20,52),(0xd88a24b28a19f0301fc58,20,57),(0x2d16a758d8bfad46ea4bb8,21,36),(0xae524c1e2ffef9c2491b4,21,47),(0x3167b2b303cf1faa1609b8,22,36),(0xe4aa41db8b99af075219c,22,47),(0xaf1d6adb31a570956de9e,22,57),(0x524212bda9767efd6b348,23,24),(0xa7dd6be7c5ef45bfccbd8,24,24),(0x1678de9bad560194378748,24,25),(0x26c443a5a287050e0f37cc,24,26),(0x22c8b32a02390bd2e9ce40,24,31),(0x5d6e8d6b930a3904dafca,24,39),(0x23d3e4b75fd23578e0b32a,24,46),(0x5d83edd7b03154832df680,24,51),(0xa3df59fe8174a7dc7c064,24,53),(0x190ba00addb29190b81928,25,25),(0xff0e053abd93f9418d5f0,25,27),(0x2bded67dc4b19113a260c,25,29),(0x16ca1110a585933e8c1c44,25,36),(0x18bb3b02ccd20f9c6cec72,25,49),(0x33cdceacb08607fc0f7758,25,52),(0x1cc25bbb74ea6c26fb4978,26,36),(0x39b83ba6584f2777669396,26,57),(0x11ba7065c3ce9f17115770,27,46),(0x433daad214a256134cccc8,27,47),(0x31c07f161ebb0ce9f11b14,28,34),(0xad7f7a6a4805b11834de4,29,29),(0x39974a6bfc5f4f077bcff8,29,52),(0xf1148eeacf38f4ecbc78c,30,56),(0xa018ba40b16fc06f3ee3b0,31,34),(0x96e0c8313aeba7d05291c,31,46),(0x836acd7902bcec60679fd0,31,47),(0x19b141d2c55268b6c5b244,32,36),(0xc556ed8d674f6e9f6bf4c,32,44),(0x50719f64a5793dfde12a9c,33,47),(0xc9f7c6c42c7c72e2925ae,33,57),(0x19ec8099029f69d9a02b16,34,42),(0x1678665f9e03a12bdecc3e,36,38),(0x2196f24643db79d99983be,36,41),(0x9d8d178a7d9c820b6460,38,51),(0x450eb1660b33c9486d8d,39,42),(0x6c25f1dd4bdbb51b283f7,39,49),(0x3b6d488b995bd7a38d3a8,39,51),(0x2ec5305aeb72428108e4f,39,56),(0xaace9ff20369dc80407a,40,49),(0x5ef4aa61ae238b08b2f19,40,55),(0x107fc4c923ee9f662859c5,40,56),(0x26cc6724406fac8080ad,41,49),(0xc7d4fa41e1fea834f092,41,55),(0x8ac5b1f3fb836870cfbd1,42,43),(0x9eb60260d0127fd8414e,42,46),(0x18ce3f9a2c32b0204764f,42,47),(0x69cc7ee4ad34cdf203f52,42,51),(0x314ff8a8ee9713afb18d0,42,53),(0x851b68c622d76281a7edc,42,56),(0x206a20ccee60e62306479b,43,43),(0x176c29ea769f25cb485b4a,44,46),(0x71c028b2c1b452d4e98784,44,53),(0xc0c585791f56817bc48a81,46,48),(0x4bfbc28a8b7b004d2502e,47,48),(0x740c1360bcfa050622a504,53,55)]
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
theorem conclusion : AffineWireTree.Solves t14932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14932

namespace W113Vega13.C00.N14936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2246f,0x110101020001,[.raw 2 0x35ddffd 23 0x13402053905360a350f2f021a0219041802140a030f13]⟩,⟨2,0x21530,0x110101021001,[.raw 2 0x35ddf7d 25 0x1320205390537053505310f2f0a22021d021a021904180f15]⟩,⟨2,35675,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1390201360135012f020708]⟩,⟨2,44511,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,64879,0x1001100111200,[.raw 2 0x1f5f57f 8 0x139020904012d02]⟩,⟨2,19561,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,50118,0x1000110121100,[.raw 2 0x1fd775f 12 0x13902070401360135012f06]⟩,⟨2,0x3dad5,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x1d44e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,40988,0x1001010121110,[.raw 2 0x1f77757 23 0x53905360a350f2f021a0219041802140a030f13013402]⟩,⟨2,76141,0x1001210101110,[.raw 2 0x1f77757 10 0x13a0209020306013402]⟩,⟨2,18718,0x1020010101110,[.raw 2 0x1ff7757 16 0x139012f012b022202030a0136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14936.length) := [(2695,0,0),(5701,0,1),(5128,0,2),(5571,0,3),(5737,0,4),(5924,0,5),(6060,0,6),(4440,0,7),(6200,0,8),(4538,0,9),(6025,0,10),(6272,0,11),(5747,0,12),(0x7787b,0,43),(0x419b89,0,47),(2871,1,1),(5397,1,2),(5466,1,3),(6080,1,4),(5591,1,5),(5637,1,6),(5297,1,7),(5833,1,8),(5111,1,9),(5740,1,10),(6047,1,11),(5586,1,12),(2890,2,2),(5722,2,3),(4863,2,4),(6042,2,5),(5930,2,6),(5280,2,7),(5410,2,8),(6306,2,9),(5803,2,10),(5569,2,11),(6075,2,12),(2887,3,3),(5769,3,4),(5692,3,5),(5677,3,6),(0x431dae,3,7),(5754,3,8),(5432,3,9),(5656,3,10),(0x454e8c,3,11),(5635,3,12),(0xd31c5,3,24),(0x311164,3,36),(0x251975,3,49),(0x76ed9,3,50),(0x686b9,3,52),(0xc4741,3,53),(0x25999f,3,57),(1582,4,4),(6758,4,5),(6722,4,6),(5065,4,7),(5507,4,8),(6527,4,9),(6338,4,10),(4885,4,11),(6424,4,12),(2559,5,5),(5051,5,6),(6426,5,7),(5672,5,8),(5377,5,9),(5247,5,10),(5660,5,11),(5218,5,12),(2561,6,6),(6448,6,7),(5694,6,8),(5325,6,9),(5277,6,10),(5688,6,11),(5160,6,12),(1676,7,7),(6184,7,8),(4748,7,9),(6305,7,10),(6519,7,11),(6245,7,12),(2842,8,8),(5610,8,9),(5657,8,10),(5287,8,11),(5495,8,12),(2903,9,9),(5491,9,10),(6590,9,11),(5775,9,12),(0x129637,9,58),(2681,10,10),(5579,10,11),(5318,10,12),(2470,11,11),(5676,11,12),(0x2a9da,11,25),(0xae8bd,11,29),(0x5932a8,11,34),(0x46757b,11,35),(0xf3d92,11,43),(0x28edaa,11,47),(0xfef0f,11,57),(2686,12,12),(85578,18,29),(19498,18,43),(0x3fc25,18,46),(0x1d7fc,18,55),(0x36f5e,18,57),(14944,22,40),(0x2b5c0,22,58),(0xd7b22,24,34),(0x91e4f,24,47),(0x956de,24,53),(0x94346,24,58),(9526,26,53),(0x8658e,26,58),(0x3792a,27,47),(21850,29,52),(21887,29,58),(0x1bf37d,31,34),(86848,31,46),(0xc5429,31,47),(3354,34,40),(0x1feba,34,47),(0x7857e,34,49),(0x3532ac,34,52),(0x27bf31,34,56),(0x18bb9b,34,57),(0x83232,34,58),(54314,35,40),(0xab5bf,35,43),(0x67bd4,35,46),(0x1976d9,35,53),(0x761c8,35,58),(26210,40,43),(2327,40,51),(27832,40,54),(40766,40,57),(0x6153d,43,53),(29858,44,46),(0xeb0bc,46,51),(58790,46,56),(0x14806c,47,49),(46355,47,53),(0xc0153,47,56),(0xd2dff,47,57),(0x1899f5,47,58),(0x8e2bc,49,53),(0x82181,51,52),(0xd1f8c,53,53),(0x6672a,53,56),(0x545fd,53,58),(0xc1c19,54,58),(0x1907c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41417,![3,-3,2,0,-1,-1,-1,0,-3,-3,2,0,4]),(440,![19,1,13,0,40,-24,-24,40,-3,-4,-17,-4,-19]),(376,![31,20,-10,1,-40,6,6,36,-14,34,1,-34,2]),(0x25170,![3,-3,-3,0,1,0,0,-1,0,1,4,1,-3]),(940,![2,-21,-4,40,5,0,0,-4,26,2,-8,-26,9]),(77276,![4,-2,3,0,0,-2,-2,4,-3,0,-1,0,1]),(32370,![4,2,-3,0,0,0,0,1,2,-4,1,-1,-1]),(338,![39,20,-29,1,5,1,5,15,15,-40,6,-10,-13]),(689,![20,31,-20,-23,-12,-3,-2,2,-13,40,2,6,7])]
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
theorem conclusion : AffineWireTree.Solves t14936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14936

namespace W113Vega13.C00.N14938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8250693a5514e694bf1ac,0x110210001110,[.raw 2 0x35f7f57 8 0x13b020137020004]⟩,⟨2,0x10d5109308a45327cad9a,0x1000100111200,[.raw 2 0x1fdf57f 17 0x13902053a052f0a23061b021a020e140d]⟩,⟨2,0x3839489168e91d9635b64,0x120110001110,[.raw 2 0x37d7f57 25 0x13b020a3a0539143714340a31052e1e230219061602151e15]⟩,⟨2,0x349e3337d828635114148,0x110101020001,[.raw 2 0x35ddffd 27 0x13402053b0f3a143914350533232f021d081a0a190c1808143217]⟩,⟨2,0x714b130235460eace0896,0x120101010001,[.raw 2 0x37dddfd 23 0x13402053a053905350a2f052b0a230218021606141413]⟩,⟨2,0x23a93020cab70865c3cb4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xc1b8f3806d15211633ba,0x1021010000111,[.raw 2 0x1f77fd5 12 0x13102013b01370132022308]⟩,⟨2,0x54432f923a38494e773e0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x3cd0ea50167c8aedb5aa6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x1dfd596c1219b9e6caf92,0x2100100111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0x139e28d4cbfa8784615c2,0x1001010120110,[.raw 2 0x1f777d7 25 0x5390537053505310f2f0a22021d021a021904180f15013202]⟩,⟨2,0x8d15bdfcd0b20be60cf8,0x1021001110001,[.raw 2 0x1f7d5fd 25 0xa3a0539143714340a31052e1e230219061602151e15013b02]⟩,⟨2,0xedd29a95f1a35c291a2a,0x1020010101110,[.raw 2 0x1ff7757 14 0x13b0139012b0223080136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14938.length) := [(0x582d9cf3385fd0913178a,3,40),(0xa36e262a714a0399ff964,11,29),(0xc9bcd54ca9f1e09b954dc,14,35),(0xa16836be770f8aa4bad10,14,43),(0xcfa4c321881eb28b8620c,14,47),(0x5998480c74e3b69950ca,14,51),(0xc3bde5774f801eea3aa04,14,53),(0x15daad75ef7c65663a3e0,14,56),(0x1738fba0693736edd8b98,15,53),(0x2794d197a2126804f2242,15,57),(0xd60c3052962d8714eb54,16,53),(0x22bcfeb73970a4c7e6090,16,57),(0x3399ff66eabb63d4ec9b6,17,53),(0x325835e9a71f19f0f4004,18,29),(0x1bdae0fee0c37eb0323d0,18,49),(0xca5706a06a4dc81bde58,18,54),(0x1ce96e85d3a6249228458,18,55),(0x32d41f1a87e4470ff37a8e,18,57),(0x1b94e3cad593a26683842c,18,58),(0x1929a7f32b6f011c36fc,19,29),(0x7c611f6f726825eb64188,19,34),(0x122b858a42e6744cc67758,19,47),(0x2db849edd23cbdc8a8c7a,19,53),(0x28e9c8ea835bb6073e320,19,55),(0x2686470f0f5319ca9da1e,20,47),(0xc0c13826b2af243e0640,22,31),(0x62d8a4e7d1ced9e651cf6,22,45),(0x1656fba19ed3dce0cc9a04,23,35),(0x3634754d4bab7ffe14012,23,47),(0x3636d3b24f60e2284b214,24,25),(0x7b9d247dd8fe6710578c8,24,31),(0x49380e2e0396d542f8934,24,34),(0x1f446c69e1f32202870e,24,44),(0xc22e6476089c2041a88a,24,59),(0x8167d4f4dfbe2d1cbed8,25,25),(0x191545cdc92cbdedb6e,25,40),(0x2d1d5c190748e3d416c66,25,52),(0x1f8c5fc386a714105f174,26,31),(0x32d6f90eadd367974367a,26,45),(0x743e32c7c5cab721d546,26,47),(0xd9b7763d7655cf86ad6c6,27,47),(0x6378175628a99a25dde,29,42),(0xc748369b2382ebf982c90,29,44),(0x6f00312794052d346d2be,29,52),(0x93b786429f414239098d8,30,57),(0x9e0c05c94ad58456b373a,30,59),(0x52e0a5f006af1255c0d00,31,35),(0x11c6ae143b89aa80051c40,31,47),(0x4fc7c73779c1454144dd6,31,52),(0xabeaccb7b334876e6196,31,54),(0x4a7456e4406934562be66,31,58),(0x495cc1b1710440cf29fd8,32,36),(0x2126d88694bd918ef6edc,32,59),(0xc60b28d05055edcfe06a4,33,34),(0x68dbe69a5e9727da1de12,33,47),(0x8b89acac9e8a6059bb28c,33,52),(0x1ccbee3803be4a199633c,34,39),(0x1189f99e13a016c37def4,34,41),(0x39d8407b64acdc3d12d56,34,42),(0x30f34c12aaa27b1754d96,35,40),(0x400456dafbc7553c27f4,36,38),(0x1482bc9656e0f296cda7d,38,57),(0x401551d529fa6ad2a216,39,55),(0x6f78b222c4369fe19cd9,39,56),(0xd0c1c349d6c42ef0fbea,40,43),(0xba94c72ae354f050ea0,40,50),(0xbf4a8c5fe132c36276d1,40,51),(0x1a8f9c8fbf14be377b387,40,54),(0x35bc7f0f54eff482d962,40,57),(0x52e92db9c70e9a757590,41,47),(0x64899f043bf388a0d522,41,52),(0x18e3cdc76b9715bd7e29,42,47),(0x2b4d56353c534d878f3f,42,49),(0x87e75544e4fac40f96e8,42,53),(0x26a00ffdf15812c169888,42,56),(0x1116910b5893ed537a83c,42,57),(0x2703bc0e17abbb28c5b6b,42,58),(0x2535c6bf7d5ed75e3a97e,43,58),(0xe8d1f1f94c5a23b7cc08d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14938

namespace W113Vega13.C00.N14939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10e64e1fbf9f575c,0x110112001110,[.raw 2 0x35d7f57 30 0x1433462f142e01270a24221f081e121d08191a1808106403019b19013b02]⟩,⟨2,0x104fc4fa684644eb78,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053a0f390a3805350531052f0a22041d06181913]⟩,⟨2,0x60b5fcb6fd5fb8f06,0x110102001110,[.raw 2 0x35dff57 8 0x13302013b020704]⟩,⟨2,0x9671c07f98cf5d404,0x1000100121100,[.raw 2 0x1fdf75f 23 0x139020a3a232f01280a22101d0c1a0219020d1e073213]⟩,⟨2,0xa71e4e4002678a44a,0x1001100111200,[.raw 2 0x1f5f57f 23 0x53a0f390a3805350531052f0a22041d06181913012d02]⟩,⟨2,0x1726a1aa67e80b6a08,0x110112000110,[.raw 2 0x35d7fd7 28 0x193901c82f022a012902270196241e1f281d281801fa13013b020304]⟩,⟨2,0x12777c3df8305c601a,0x1000100111200,[.raw 2 0x1fdf57f 17 0x13902053a052f0a23061b021a020e140d]⟩,⟨2,0xc75e92a5552ada4ba,0x120101011001,[.raw 2 0x37ddd7d 27 0x13202053a05391437053519311e2f052b14232822021808142d17]⟩,⟨2,0x1b0e2b1488def1a786,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013b02]⟩,⟨2,0x17d8c918d023eaffe2,0x120101010001,[.raw 2 0x37dddfd 23 0x13402053a053905350a2f052b0a230218021606141413]⟩,⟨2,0x10160375f86e74d140,0x1001012110001,[.raw 2 0x1f775fd 8 0x13b020704013302]⟩,⟨2,0x1a1f9bbec64e95de34,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0xe4d39384ee1894160,0x111001020011,[.raw 2 0x357dff5 23 0xa3a0539053505310a2f0a23081d021919110139020704]⟩,⟨2,0x4f8eda225582ba6be,0x111011020011,[.raw 2 0x3575ff5 23 0xa3a232f01280a22101d0c1a0219020d1e073213013902]⟩,⟨2,0x5b7e14361320b2180,0x121101010001,[.raw 2 0x375ddfd 16 0x136020b040139012f012b022202030a]⟩,⟨2,0x39140bf298a5b9f2,0x1001102111001,[.raw 2 0x1f5f57d 19 0x5390536053302190217021604120f0f012f02]⟩,⟨2,0x12ca0e3cc4d29f64d0,0x1001010121110,[.raw 2 0x1f77757 23 0x53a053905350a2f021a0219041802140a010f13013402]⟩,⟨2,0x15c47df939cf19202,0x1020010101110,[.raw 2 0x1ff7757 16 0x139012f012b022202030a0136020b04]⟩,⟨2,0x8d093e0a70e6931ac,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14939.length) := [(0x85a3e4b67d03a04110,3,16),(0x1466bdf6adb6cb5c58,3,40),(0x1570ea92a1692b13b8,11,29),(0x20534f94d7eafb29fc,11,33),(0x1437924b068e6a4a038,11,51),(0x2d195eb367e7ef9e204,11,57),(0x55d08e7dca8df9e158,13,34),(0x1e3ee79db938f837ce,13,53),(0x39cae81791214836f2,14,53),(0x31385e7adb114a0dec,16,34),(0x43ccb0e586503ef396,16,47),(0x1154b2c2aabfe427ea,16,53),(0x4c50d525b4c2f22934,16,57),(0x12bcf762ca185e1d46,16,58),(0xea1f4f5bdb13de924,18,34),(0x35443b22a28251e2e8,18,47),(0x2e49711fa03303f904,18,54),(0x19e5b5067361735944,18,57),(0x1ece80145875ff7cd4,18,58),(0x4f363fa3bb079b3ac2,18,59),(0x12bb5d126b3a67c090,19,47),(0x83f30388aaadf3f38,20,34),(0xf1772f9209183d800,22,49),(0x1ff27b57f020171a4,24,24),(0xdf5612907f41b0c84,24,25),(0x136a0d48f7d5a5396c,24,55),(0x25c61e3b4bcc8e7698,24,57),(0x9ef03b9de5accd54,25,25),(0x18a98bb78acaa94728,25,43),(0x40a08798f77b357540,26,34),(0x16d343c7981e553c40,26,36),(0xb12d2c9970845de5dc,27,34),(0x5efd4fc9914a75c5aa,27,47),(0x1264a1b0a8e3d72b38,29,29),(0x10859d138927a4834,29,39),(0x1849886d1777effec6,29,44),(0x2a276c195af2bb7ce4,29,47),(0x1519b3f5b5971e41b2,29,51),(0x44f35dd25f1432ea2,29,53),(0x3950e65ec91bb648c,29,56),(0x1b1a4ede5b1399be9a,29,58),(0x3feaaaa556fb1dc834,31,34),(0x5df0fea9b84374a2dc,31,47),(0x61655b04870a34caf8,31,49),(0x8c991db34ada11a44c,32,36),(0x879d351cad3297116,32,53),(0x2a920952c7ee51a94,33,34),(0x18278e2481f21d8fb6,34,39),(0x162dfd0a077d741e22,34,40),(0x58aa470c839f69dda,34,41),(0x12f21763ab9fd0357a,35,43),(0x18283dcaf03ca038e3a,36,58),(0x485789f435f83ede5,39,47),(0x3b747fbe261441fc3,39,49),(0x580d885b646e5c2d0,39,56),(0x396781920ba4b10bc,39,58),(0x93df50b2de43aa1c0,40,43),(0x539cb618b4c98ba1ae,43,43),(0x125f9b01040a17cf160,43,47),(0x600e8380de049e2c44,43,59),(0x1d7b73b3cd43322302,46,53),(0x2cea7196d7eb1abd7c,46,58),(0x6f635008397203341f,47,49),(0x5777854741f1e17bc4,47,53),(0x212107b65e37d4d2bd,49,49),(0x29551a9b1551ad2155,49,53),(0x7bfa5648083d1f7cbe,50,50),(0x4c1ef290739e3a8f45,51,51),(0x1ea1bf851451c4a4d6,51,58),(0x70c390a469982fec5a,53,53),(0x219b54d7a5ec49ef46,53,57),(0x1a535da5569dec35d8,53,59),(0xbe176a07ec30bec1c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 94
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
theorem conclusion : AffineWireTree.Solves t14939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14939

namespace W113Vega13.C00.N14942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x42bd2,0x120101010001,[.raw 2 0x37dddfd 14 0x13402013b01370131022302030a]⟩,⟨2,0x28e93,0x120101011001,[.raw 2 0x37ddd7d 12 0x13202013b01370131022308]⟩,⟨2,0x41c79,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,17535,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,0x2575d,0x110210001110,[.raw 2 0x35f7f57 8 0x13b020137020004]⟩,⟨2,56149,0x1021010101110,[.raw 2 0x1f77757 14 0x13b01370131022302030a013402]⟩,⟨2,62513,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14942.length) := [(2176,0,0),(3036,0,1),(1945,0,2),(2316,0,3),(4042,0,4),(1981,0,5),(2526,0,6),(3131,0,7),(3228,0,8),(2725,0,9),(3071,0,10),(3347,0,11),(1304,0,12),(0x460b6,0,26),(0x1486fb,0,34),(0x28ea19,0,46),(0x51e8de,0,47),(369,1,1),(3209,1,2),(2872,1,3),(3510,1,4),(2528,1,5),(2601,1,6),(3601,1,7),(2743,1,8),(1992,1,9),(3869,1,10),(2881,1,11),(2794,1,12),(0xa6fcf,1,36),(1722,2,2),(3099,2,3),(3225,2,4),(3293,2,5),(3740,2,6),(2582,2,7),(3877,2,8),(1842,2,9),(1372,2,10),(2256,2,11),(2593,2,12),(1426,3,3),(2772,3,4),(3418,3,5),(2787,3,6),(2207,3,7),(2848,3,8),(2779,3,9),(2859,3,10),(3367,3,11),(3230,3,12),(2282,4,4),(1898,4,5),(2941,4,6),(3637,4,7),(3220,4,8),(2069,4,9),(1427,4,10),(2385,4,11),(1562,4,12),(1682,5,5),(3397,5,6),(3506,5,7),(2912,5,8),(2909,5,9),(2694,5,10),(1686,5,11),(3594,5,12),(1126,6,6),(2105,6,7),(1984,6,8),(3003,6,9),(3075,6,10),(3923,6,11),(3623,6,12),(899,7,7),(2841,7,8),(2584,7,9),(2708,7,10),(4322,7,11),(2249,7,12),(794,8,8),(3112,8,9),(2970,8,10),(3534,8,11),(3572,8,12),(1657,9,9),(4451,9,10),(3235,9,11),(2919,9,12),(1944,10,10),(2786,10,11),(3223,10,12),(506,11,11),(2549,11,12),(0x162e9e,11,26),(0x743ed8,11,35),(0x39b23,11,49),(0x17b651,11,51),(0x2aa3c9,11,53),(0x2cbcca,11,54),(0x1a3d85,11,58),(2014,12,12),(0xf51d0,12,58),(0x94b16,12,59),(0x31388,18,34),(0x98c07,18,46),(0x43f87,18,47),(0x4c666,18,54),(0x88aca,18,58),(0x2922a,24,31),(26471,24,34),(71843,24,45),(0x53a89,24,47),(0xbcb3f,24,58),(0x25677,24,59),(0x1c67f,25,34),(55906,25,36),(28488,25,58),(0x363a5,25,59),(88963,26,36),(0x8f123,26,52),(0x8454a,26,57),(86085,27,47),(40007,29,47),(0x1178a9,31,34),(0xe76dc,31,47),(0x2a341,31,49),(0x250ec5,34,49),(0x61807,34,53),(0x4702f8,34,56),(0x60637,34,57),(0x2025b9,34,59),(0x2c4c36,35,36),(11357,35,42),(0x22a734,35,57),(0x76e82,36,46),(0x1d2579,36,47),(0x29e247,36,53),(0x39d6e6,36,54),(0x1908c6,36,59),(0x9fafc,43,58),(99939,43,59),(0x6890c,44,53),(99572,45,49),(0x6c4f8,45,54),(0x9480e,46,56),(0x3daae,46,57),(0xe9e1a,46,59),(0xc53e4,47,49),(0x143418,47,52),(0x4e6e6,47,54),(0x3a253a,47,58),(0x119231,47,59),(0x84014,49,53),(0xef1d7,49,56),(0x19295c,49,57),(0x5ac4e,49,59),(0x632ab,52,53),(0xbecc9,52,54),(0x693cb,53,56),(0x18910,53,58),(0x30258,54,57),(0xa4ba0,55,58),(0xf6308,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26,![27,11,-19,-2,8,2,-3,22,1,-40,4,-16,2]),(155,![5,-40,34,-5,26,6,-31,5,-32,-21,14,24,14]),(1436,![6,19,32,18,-22,-7,-5,40,-38,26,-18,-40,36]),(951,![22,-3,15,-7,40,-8,-7,8,0,-22,-26,3,-35]),(141,![30,2,-40,-10,-2,-19,-4,8,7,17,28,4,-24]),(567,![3,-9,-3,7,-9,32,-21,40,-27,-3,6,-18,-8]),(2074,![21,-2,7,-7,40,-18,-16,10,-3,-27,-5,11,-2]),(19063,![1,0,-3,0,1,-4,3,-4,3,2,1,3,-4]),(1205,![8,0,-31,2,15,-36,32,-40,29,20,9,30,-38]),(432,![4,-36,-12,10,-5,-22,21,38,19,-10,14,-40,-11])]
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
theorem conclusion : AffineWireTree.Solves t14942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14942

namespace W113Vega13.C00.N14943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x40a71,0x110102000110,[.raw 2 0x35dffd7 10 0x13a02013b0207020306]⟩,⟨2,0x4bc24,0x120101010001,[.raw 2 0x37dddfd 14 0x1340201370131012f022204030a]⟩,⟨2,0x2e874,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,8867,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,50897,0x1021010101110,[.raw 2 0x1f77757 14 0x1370131012f022204030a013402]⟩,⟨2,32981,0x21101010001,[.raw 2 0x3f5ddfd 12 0x13602012f0222020c020308]⟩,⟨2,36384,0x21101011001,[.raw 2 0x3f5dd7d 12 0x136020304012f0222020c06]⟩,⟨2,54618,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013b02]⟩,⟨2,2468,0x1001101210001,[.raw 2 0x1f5ddfd 37 0x2c03b233801aa36042a02d4240621361814170e1606144413141204bf19012f0222020306]⟩,⟨2,48080,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14943.length) := [(15567,0,0),(31361,0,1),(31074,0,2),(31539,0,3),(31042,0,4),(31176,0,5),(31149,0,6),(30365,0,7),(30875,0,8),(31086,0,9),(30977,0,10),(31553,0,11),(30796,0,12),(94308,0,46),(15904,1,1),(30983,1,2),(32282,1,3),(31089,1,4),(31363,1,5),(31412,1,6),(29412,1,7),(30628,1,8),(31003,1,9),(30776,1,10),(32230,1,11),(30493,1,12),(15663,2,2),(29665,2,3),(32152,2,4),(30486,2,5),(30517,2,6),(32763,2,7),(31251,2,8),(30622,2,9),(30509,2,10),(30280,2,11),(30740,2,12),(16141,3,3),(31695,3,4),(31609,3,5),(31634,3,6),(30272,3,7),(30201,3,8),(29638,3,9),(30452,3,10),(0x327ac9,3,11),(31077,3,12),(0x303187,3,36),(0x893dd,3,46),(0x56ae15,3,57),(15300,4,4),(30986,4,5),(30995,4,6),(29313,4,7),(31177,4,8),(32206,4,9),(31175,4,10),(31951,4,11),(30130,4,12),(15655,5,5),(31341,5,6),(30597,5,7),(30776,5,8),(30651,5,9),(31037,5,10),(31423,5,11),(31194,5,12),(15654,6,6),(30570,6,7),(30748,6,8),(30667,6,9),(31018,6,10),(31411,6,11),(31225,6,12),(15581,7,7),(32010,7,8),(33141,7,9),(32226,7,10),(30139,7,11),(31209,7,12),(15663,8,8),(31180,8,9),(31082,8,10),(30360,8,11),(31199,8,12),(15043,9,9),(30543,9,10),(30023,9,11),(31248,9,12),(98800,9,58),(15531,10,10),(30286,10,11),(31685,10,12),(16040,11,11),(30636,11,12),(0xade22,11,24),(0x133746,11,26),(0x118bcd,11,29),(0x248b6,11,31),(0x6863d3,11,34),(0x45fd7d,11,47),(0x214d5c,11,49),(0x1dea26,11,51),(15896,12,12),(0x510b2,14,34),(87659,14,53),(0xf309a,16,34),(0x1ebd6,16,49),(0x553fe,18,46),(66272,18,47),(13923,18,53),(0xfd858,24,36),(0x20580,24,43),(0x26a93,24,46),(55470,24,47),(0xcc30b,24,52),(56053,24,56),(0x8b81d,24,57),(0x9a6ef,24,58),(71249,24,59),(0x2c33c,29,47),(0xc751f,29,52),(0x111114,31,34),(0x49864,31,46),(0xf0a11,31,47),(0x357d7,31,49),(0x1b364,31,53),(3345,34,40),(0x215e6,34,46),(0x30117,34,47),(0x203d2,34,49),(0x7dada,34,52),(0x3766cb,34,56),(0x2e9c27,35,36),(0x2bbf4c,35,57),(0x18d7fb,36,46),(0x40b822,36,47),(0x6ea79,36,49),(0x2d4816,36,50),(0x677b9,36,53),(0x10ae30,36,54),(0xdccb8,36,57),(0x220be7,36,59),(4068,40,57),(77858,43,53),(0x15229e,43,57),(0xa0cee,46,53),(0x18143b,46,56),(0x2a3fa,46,57),(0x1cd667,47,49),(0x33c8d0,47,52),(0xc07ca,47,53),(0x27b694,47,58),(0x41ac6,49,49),(0x19e21,49,56),(0xbcecd,49,58),(0x161f8f,52,52),(0x1ad25f,52,53),(0x52584,53,53),(0xe61ef,53,58),(0xf1f69,53,59),(0x4f484,54,57),(0x4cc69,55,57),(0x8b437,56,57),(0x17c8e4,56,58),(0x12a152,57,59),(24172,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(852,![6,12,34,-15,32,-15,-15,-5,4,10,-21,12,-40]),(433,![7,14,-28,-17,35,-1,-1,40,-8,-40,-19,-12,7]),(55184,![4,0,1,3,0,-3,-3,1,2,-3,4,0,0]),(121,![12,31,-21,39,11,14,14,-40,-19,-21,-13,35,-9])]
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
theorem conclusion : AffineWireTree.Solves t14943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14943

namespace W113Vega13.C00.N14944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,81829,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013a02]⟩,⟨2,0x1936c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x13a0208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x32347,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0133012d06013702]⟩,⟨2,38915,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013a02]⟩,⟨2,19621,0x1021010101110,[.raw 2 0x1f77757 16 0x23a013702330131012f02220c013402]⟩,⟨2,0x5dbb1,0x120101010001,[.raw 2 0x37dddfd 16 0x13402023a013702330131012f02220c]⟩,⟨2,17672,0x21101010001,[.raw 2 0x3f5ddfd 14 0x13602013a0133012f0222020c0a]⟩,⟨2,0x24687,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0137013306012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14944.length) := [(3651,0,0),(6934,0,1),(5339,0,2),(5398,0,3),(6292,0,4),(5675,0,5),(7177,0,6),(6013,0,7),(6113,0,8),(7267,0,9),(6633,0,10),(6059,0,11),(6314,0,12),(0x5b47d,0,46),(2987,1,1),(6357,1,2),(6730,1,3),(6816,1,4),(5923,1,5),(6003,1,6),(6755,1,7),(5977,1,8),(6135,1,9),(6609,1,10),(6535,1,11),(6076,1,12),(3602,2,2),(6555,2,3),(6259,2,4),(7074,2,5),(6028,2,6),(6266,2,7),(6843,2,8),(5893,2,9),(5720,2,10),(6414,2,11),(6533,2,12),(3009,3,3),(5822,3,4),(7033,3,5),(6667,3,6),(5895,3,7),(6862,3,8),(6466,3,9),(5963,3,10),(6169,3,11),(6704,3,12),(0x165e5a,3,36),(0x3723f7,3,57),(3097,4,4),(6395,4,5),(6709,4,6),(6045,4,7),(6474,4,8),(6686,4,9),(6121,4,10),(6189,4,11),(6462,4,12),(3400,5,5),(5738,5,6),(6624,5,7),(6533,5,8),(5687,5,9),(6206,5,10),(6580,5,11),(6361,5,12),(3071,6,6),(6744,6,7),(5881,6,8),(6283,6,9),(6854,6,10),(6521,6,11),(6057,6,12),(2994,7,7),(6605,7,8),(6663,7,9),(6100,7,10),(6150,7,11),(6573,7,12),(3202,8,8),(5877,8,9),(6281,8,10),(6552,8,11),(6292,8,12),(3230,9,9),(6859,9,10),(6441,9,11),(6088,9,12),(71136,9,49),(3311,10,10),(6165,10,11),(6461,10,12),(3137,11,11),(6479,11,12),(0x15ce2d,11,26),(0x5b6184,11,34),(0xa7f90,11,35),(0xe7835,11,46),(0x384fb7,11,47),(0x113041,11,49),(0x319c88,11,51),(0x26d294,11,53),(0x3b1564,11,54),(3138,12,12),(0x1b2db2,12,53),(0x2a916,16,51),(0x356fa,18,46),(0xdcd6a,18,47),(0x30fca,24,34),(0x105247,24,36),(0x55996,24,47),(16756,24,51),(0x88118,24,52),(0x42908,24,53),(0x93f35,24,56),(0x39535,24,57),(0x36ec6,25,52),(0x263c5,26,36),(0x3d271,27,47),(0x99722,29,36),(0x73de0,29,44),(0x40084,29,47),(82720,29,49),(0xc3734,29,52),(18656,29,55),(0x521e5,29,58),(0x8fbd4,31,47),(0x2862f,31,51),(0x6ae5e4,34,36),(80312,34,39),(51840,34,47),(0x1054d8,34,49),(0x5d70b,34,53),(0x7c5a3,34,55),(0x39e66f,34,56),(0x2b7ca8,34,57),(0xc669b,34,58),(0x41b2f,35,57),(0xb0e05,36,36),(0x2992db,36,46),(0x52daa3,36,47),(0x139436,36,50),(0x19e4aa,36,54),(0x2944c3,36,58),(2455,39,49),(20011,39,51),(0x2cc8a,44,53),(6435,46,49),(0x1da652,46,56),(0x24ccf,46,57),(12413,46,58),(0x115d46,47,49),(0x6f090,47,51),(0x130ed4,47,52),(0x13f7e1,47,57),(0x46f1a,49,49),(81223,49,53),(0x1fba6,49,55),(0x40014,49,56),(0x15032d,49,57),(26974,51,51),(0x3e78c,52,52),(0x1e2790,52,53),(0x11f674,52,55),(0x41c7a,53,53),(0xa980a,53,55),(0x736f8,53,58),(0x12f490,55,57),(0xdd95a,56,57),(24500,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(778,![14,14,26,-23,34,-13,-4,1,2,-3,-40,1,-12]),(6034,![3,-3,1,4,3,-2,-4,3,-2,-3,2,2,-2]),(1937,![26,-34,10,40,26,-20,-35,32,-21,-26,19,16,-17]),(1930,![40,7,-33,-17,6,-28,17,-1,-17,23,17,-5,-6])]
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
theorem conclusion : AffineWireTree.Solves t14944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14944

namespace W113Vega13.C00.N14945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a488,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,84663,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,50974,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201370131012f022202030a]⟩,⟨2,45950,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0x24e1e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x29c70,0x120101010001,[.raw 2 0x37dddfd 14 0x1340201370131012f022204030a]⟩,⟨2,64654,0x110101020001,[.raw 2 0x35ddffd 23 0x134020538053705350a33052f052b0a23041a06180f13]⟩,⟨2,3513,0x1001102110001,[.raw 2 0x1f5f5fd 10 0x137020004012f020304]⟩,⟨2,0x1e391,0x1021010101110,[.raw 2 0x1f77757 14 0x1370131012f022204030a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14945.length) := [(6166,0,0),(11909,0,1),(10596,0,2),(11253,0,3),(10950,0,4),(10311,0,5),(10177,0,6),(12348,0,7),(10498,0,8),(10567,0,9),(10500,0,10),(9698,0,11),(12083,0,12),(0x536d90,0,56),(5283,1,1),(10773,1,2),(11632,1,3),(10811,1,4),(10518,1,5),(10045,1,6),(11469,1,7),(10390,1,8),(10374,1,9),(11333,1,10),(10493,1,11),(12500,1,12),(5791,2,2),(10171,2,3),(10328,2,4),(11635,2,5),(10868,2,6),(10598,2,7),(10965,2,8),(11031,2,9),(10652,2,10),(11042,2,11),(11179,2,12),(0x34e528,3,3),(11451,3,4),(10133,3,5),(11102,3,6),(11423,3,7),(11040,3,8),(10866,3,9),(10653,3,10),(10459,3,11),(10226,3,12),(0x7b2b40,3,36),(0x28bc42,3,49),(38742,3,56),(5719,4,4),(10196,4,5),(11023,4,6),(10898,4,7),(10876,4,8),(10822,4,9),(11212,4,10),(11054,4,11),(10419,4,12),(5968,5,5),(10943,5,6),(10299,5,7),(11040,5,8),(11097,5,9),(10784,5,10),(11222,5,11),(11177,5,12),(5562,6,6),(10078,6,7),(10937,6,8),(10973,6,9),(11413,6,10),(11603,6,11),(10386,6,12),(6085,7,7),(10461,7,8),(10407,7,9),(10798,7,10),(9864,7,11),(12343,7,12),(5436,8,8),(10845,8,9),(11193,8,10),(11269,8,11),(10798,8,12),(5456,9,9),(11171,9,10),(11305,9,11),(10842,9,12),(0x84fc0,9,49),(5261,10,10),(10877,10,11),(9709,10,12),(5856,11,11),(9471,11,12),(0x135555,11,26),(0x71eb8,11,35),(0x43c5b8,11,51),(6016,12,12),(0x21b468,12,34),(83187,18,34),(0x14e527,18,35),(0x240a7,18,49),(0x809de,18,51),(0x27f25,18,53),(0x3b8d8,18,54),(0x4fa2c,18,55),(0x1d742,18,56),(0x2dfbc,19,34),(0x2e8d4,19,55),(61291,23,56),(0x62580,24,34),(0x690be,24,35),(0x14686d,24,36),(0x5c1d9,24,45),(12578,24,48),(0x29b39,24,49),(0x62fcc,24,51),(69998,24,53),(0x1f296,24,56),(0x4c2d0,25,36),(0x52e47,25,49),(0x43bc5,26,34),(574,26,39),(2118,26,42),(0x4b101,26,47),(44815,26,56),(0x56d63,27,35),(0x562f2,27,49),(24281,29,36),(96969,29,44),(0x67437,29,47),(0x44ccd,29,55),(0x2ceb2,30,36),(0x9c1b6,31,47),(0x35bcf,31,54),(0x3d9c1,31,56),(0x1ad229,34,36),(0x1c316,34,39),(8261,34,42),(0x1fe2c8,34,49),(0xddbcd,34,51),(0x51cbb,34,53),(24024,34,55),(61357,35,39),(0x7da4e,36,44),(0x181d61,36,47),(0x20ab56,36,51),(0x18bf27,36,54),(0x713a9,36,55),(25990,39,49),(16473,39,54),(68366,43,54),(0xfc7da,44,47),(0x13f781,44,56),(0x48f1a,45,56),(0x549d4,46,53),(0x2fbc50,47,49),(0x15d166,47,51),(0x4247f,49,53),(34750,50,56),(0xb2e35,51,52),(0x1cb2e,52,53),(56138,53,53),(0x49c66,53,55),(0xed85b,54,56),(0x80006,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(541,![4,-40,1,24,-3,-3,-17,-13,-13,-12,31,15,35]),(505,![3,-10,-33,11,-40,32,17,11,3,1,33,-36,-19]),(0x1a9a0,![0,2,-4,0,0,-1,2,-4,2,2,0,0,4]),(139,![7,0,-35,32,34,-40,7,5,-1,-4,13,1,-30]),(575,![40,26,-6,10,-2,-13,-21,40,-10,-11,-10,-33,39])]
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
theorem conclusion : AffineWireTree.Solves t14945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14945

namespace W113Vega13.C00.N14950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x69ce978782f200f99c704,0x110101001120,[.raw 2 0x35ddf5f 19 0x13302053a05380a22021d0419021802120a0f]⟩,⟨2,0x99152fec9d4b68440450a,0x210010001110,[.raw 2 0x3df7f57 25 0x13a020a340a310a2c05250a220219021804130a12020e2315]⟩,⟨2,0x18e4793e0c24e6d413ad8,0x110020001110,[.raw 2 0x35fff57 25 0x13a0201e1340b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x2bd0184931b7606536a04,0x1021010101110,[.raw 2 0x1f77757 29 0xa3a05330531052e052b1e23021d021904180416061402111e19013402]⟩,⟨2,0xafacc0fbfd2224aa364e,0x1001010121110,[.raw 2 0x1f77757 31 0x193a0a3805350a33052e14230220061d081a0c190c18041406112d1b013402]⟩,⟨2,0x35fb9b306097d4f4e0cc2,0x110101020001,[.raw 2 0x35ddffd 31 0x13402193a0a3805350a33052e14230220061d081a0c190c18041406112d1b]⟩,⟨2,0x61e3e0c4c44d72cc90952,0x120101010001,[.raw 2 0x37dddfd 29 0x134020a3a05330531052e052b1e23021d021904180416061402111e19]⟩,⟨2,0x16e1f429b8015ab1051be,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5f70c8f1b8e7bb184c636,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0x108dab5f6e27e8d4f5824,0x1001120111001,[.raw 2 0x1f5f57d 19 0x53a05380a22021d0218041702120a0f012f02]⟩,⟨2,0x50882f17fdb273059608,0x100120111100,[.raw 2 0x37df55f 33 0x1873a283914371e3505327d2c01283c2446220c1d26182817021201a01b012b02]⟩,⟨2,0x2068bb92da3d8e8b2e582,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x36a1e6ad7d4bb58a230da,0x1001010110021,[.raw 2 0x1f775fd 19 0x53a05380a22021d0419021802120a0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14950.length) := [(0x12069915186ca6ec9e604,3,38),(0x10270e230766ada7c6464,13,29),(0x5984e780bda26307ea6b2,13,57),(0x812b38908fcc5bd431a4,14,53),(0xb37bd00b806d596fd158,15,26),(0x9421fd785845b2c65b3a4,17,19),(0x1ee293c034cbc78849b38,17,24),(0xfddfe71593069f36a0e70,17,53),(0x4b4c352a49ebe2d636674,18,32),(0x3d5af624c58148671e5e,18,38),(0x6ca2f590e4705e9d81538,18,46),(0x6924c49586410cd7060b6,18,56),(0xd3da000dbc4c60fe65ef4,19,49),(0x8695323e78c5fff2cef1e,19,56),(0x7451ee149c44d56e961c,20,24),(0x21d820bbdbe9960ab7dcc,20,27),(0x57de0f10332e5e477b4,20,42),(0xe4949c729c3071db4770,21,24),(0xfdec89433da53590a8f88,21,34),(0x1081b16aff1e8f1b1e218,22,40),(0x745099b96ecdae111b70,22,42),(0xa679544930b926ca8113a,22,57),(0x88cc6adfbb4e2f8359de,23,38),(0x56734b86ae3611229afa2,23,43),(0x3682960b9a1b9db364c10,23,49),(0x2c3aae7e134744f75bf84,23,56),(0x1ec06673bc24cff48b5c0,24,24),(0x2b0c3a49a9a5fe2104040,24,26),(0x364ad9a87b3774299cca4,24,30),(0x556e538d76bf38c660318,24,32),(0x4c0febaaff3833e0af1fc,24,33),(0x12c534c7271d5bb195b54,24,39),(0x8f8297e520630c86ddd4,24,42),(0x46390954a5cde160327d4,25,25),(0x617a3901192ba98af676,25,41),(0x639faaa173ca1c3ba57e,25,42),(0x23336abfcedfe91a224ce,26,44),(0x2cf47d5edf3070cbdcf7a,26,53),(0x2126a7853c8db2948a432,26,54),(0xc35386142b88fdb041618,26,56),(0x169523a822cc9b704d5216,26,57),(0x2c3aae7e134744f75bf84,27,43),(0x15a065d94346ba7b3af3e,27,46),(0x30969a9728c230329c0ea,27,51),(0x8a68f23b482b0fe1794c,28,28),(0x193191982766e50ca0480,28,32),(0x29edb4099aad735951a4,29,38),(0x3e859fb58a72dd9ef1d8,29,39),(0xf11849750966724550b2,29,41),(0x275d4f9b09d8cfc0264e4,30,58),(0x157f24ca6fead5bca894c,31,32),(0xcaa2a1ca07c6837e15a0,31,43),(0x1311c20b25ce9f670e0690,31,46),(0x4c9f407ed6bdc3436bda,31,47),(0x12c920d7f5925b53c71090,31,58),(0x1dcd72faf23ece5a4de38,32,44),(0x31643da8a364b94ed6d68,33,44),(0xfaba7fc5c9a9038980ac0,33,52),(0x45e4060e750a9bc8e0f8e,33,57),(0x30c35d7008a3ccec5be6a,33,58),(0xd314cb8a98f6a83e4a06,34,38),(0x5490b3b3701b1a5e0ef6,35,40),(0xf6a89bc6bdec6d809976,35,41),(0x278fecae6ea946ec0d6f4,35,42),(0xf24f1bb9cd5f41e04b6c,36,38),(0x1d3214e9c621727ffc036,38,58),(0xb5eb95dcdb900d655ba2,39,44),(0x6cffbd7e98fe16083f8f,39,51),(0x2551521927da6ee3a830,40,43),(0x4f43fef58f07a731199a,40,51),(0x327dc2e37d2faa4a17dc,40,56),(0x277b4d2b86cb067aa66b,40,58),(0x2349b5f886848c732fdc0,41,44),(0x49285e00415181c585d,41,58),(0x15fe064f5189ff3b4538d,42,43),(0x47112c54f00c19d94b4c9,42,51),(0xc0781d1a5a2007a0c4a3,42,56),(0x20c239f025731b5fb0e4e,42,58),(0x247544c4a34146bc67658,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14950

namespace W113Vega13.C00.N14951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xdd578ec8bee1f6,0x110010000112,[.raw 2 0x35f7fd7 8 0x13902013a020304]⟩,⟨2,0x97065a0d5709e,0x110010001112,[.raw 2 0x35f7f57 6 0x13702013a02]⟩,⟨2,0xea73b144ca945c,0x110101020001,[.raw 2 0x35ddffd 23 0x13402053805350533052f0a23021d021906180a030a13]⟩,⟨2,0x60e166b4e25cc4,0x1001010121110,[.raw 2 0x1f77757 23 0x53805350533052f0a23021d021906180a030a13013402]⟩,⟨2,0x222243f7a7d668,0x110010201110,[.raw 2 0x35f7f57 10 0x12f0222020306013a02]⟩,⟨2,0x5d745541130e82,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012c0209020306]⟩,⟨2,0x12ae9f6008c812,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x235c2b201a3d6,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14951.length) := [(0x2ebcfb3d3f42e74,3,23),(0x21479c700503dc,3,31),(0x5f4146593d460,3,42),(0x53bd0a067c4dd44,3,44),(0x6c4d0f2e75895a,3,58),(0x33bcd5d09a254c,14,29),(0x198c5fc42f06e0,17,29),(0x92c2d740ae2fa0,17,34),(0x184cf631656c81c,17,54),(0x107c0a457302f8,18,25),(0x8c001b20d0ddd0,18,29),(0x8bb2d62a554fbc,18,35),(0xddb11de48a401c,18,46),(0x70344d8f8be1f4,20,23),(0x31fee0fdbd81e0,20,27),(0x1548424baa527c,20,44),(0x13c5e77ae2b9f3c,20,52),(0x6290b1bed54496,22,47),(0xd5c6f6b63825ee,23,43),(0x11fc3d0d49eaa0,23,46),(0xe52338dbe9f76,23,56),(0xf88f2e3167e834,24,24),(0x13d6f2825f0c704,24,25),(0xc8d4798a0e0d8,24,26),(0xb69498074471e4,24,27),(0xac098ef03c4d68,24,29),(0x3809b60b9665e4,24,30),(0x87308ac207a468,24,31),(0x1120b3235fe6f2,24,44),(0xb30a5e69c10b58,24,47),(0x35c1b84637f1e64,24,51),(0x116b3e7142bb148,24,54),(0x8c7db9520949c0,25,25),(0x3c93aefa125b64,25,26),(0x14601ed848460c,25,27),(0x83c8af7834d3c8,25,29),(0xf6336a7daf0502,25,54),(0x26de1790696ca46,26,54),(0x1a69bb5c1872c78,26,57),(0xb142b74bc27024,27,29),(0x34df1acf38be628,27,35),(0x6b482334594e52,27,43),(0xbd8413ec7548aa,27,46),(0x449e55b131c74a,27,47),(0x1078340e32d08d4,27,56),(0xa236a2ca4f11b8,28,34),(0x2eb531ea192558,28,35),(0x1d1e62c1715dcc,29,29),(0xcd4e531129872e,29,49),(0x254017f5cf6b0e8,29,51),(0x3eeb6c515f315a,29,54),(0x488ce70fea4b6c,30,51),(0x2b9b1a0ce76c44c,31,35),(0x192eeef9657677e,31,43),(0x3b2bf92be41dea,31,46),(0x24fe0e308bf752,32,55),(0x26c10107f05aa6,32,57),(0x199d348d186dcc,34,38),(0x6fd9aa83ac6a,34,39),(0x22541e2a1a7d5a,34,42),(0xe8e8998f6f5d92,34,58),(0x420526df92bebc,35,40),(0x30e2563784390,35,42),(0x34a9c8703b09e32,35,52),(0xede59bd002884e,35,57),(0xdc84e770d6a85,39,51),(0xeb362e8139626,40,56),(0x2e0def90e92047,41,51),(0xe60a75c6a2fd,42,43),(0x359e0e95a99b00c,44,47),(0x7b899dbcd489d8,46,57),(0x23849ab2029e367,46,58),(0x30eb5eacbe51320,47,48),(0x15ccf4de587f0e0,47,49),(0x3be98db1c8fb7e8,47,51),(0xb39380e04b1024,47,56),(0x224ce8d9ccbeb9c,47,58),(0x396d1d1faaf2610,49,54),(0x2cac6a70a9677bb,50,50),(0x6c5420bfd8aa2c0,51,54),(0x491ba6f1ee4e2e1,51,55),(0xfde2066ea73861,54,58),(0x1cdb7c9615e2c50,55,56),(0x4a0c66fcccf7a9,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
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
theorem conclusion : AffineWireTree.Solves t14951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14951

namespace W113Vega13.C00.N14952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5bfdfd4ab6c2d0f74,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1360134013106013902]⟩,⟨2,0x258f530b9d9646068a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0x779e7a349152c3186,0x2010010000111,[.raw 2 0x3df7fd5 8 0x138020139020b04]⟩,⟨2,0x134632a1ad15a290b8,0x110101020001,[.raw 2 0x35ddffd 23 0x134020f390538053705350f2f0a22021d041a04180f13]⟩,⟨2,0x1186510b09a0f74a1a,0x120010001111,[.raw 2 0x37f7f55 14 0x13702023901340131012f02220a]⟩,⟨2,0x1826283fb50cede55e,0x1001010121110,[.raw 2 0x1f77757 23 0xf390538053705350f2f0a22021d041a04180f13013402]⟩,⟨2,0xd82b3948ab0ea3e54,0x1020010101110,[.raw 2 0x1ff7757 16 0x23901380137012f02220a0134020904]⟩,⟨2,0x121876397cc68c60b0,0x120101011001,[.raw 2 0x37ddd7d 12 0x1320201390131012f022208]⟩,⟨2,0x62e7c77a5adb44c86,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0xa8dda29e7d66e0c4,0x1001101211001,[.raw 2 0x1f5dd7d 10 0x139020004012f022204]⟩,⟨2,0x92dc8c135d76c8fc,0x2101101111000,[.raw 2 0x375d57f 8 0x139020b04013802]⟩,⟨2,0x684405f72e3a60c7e,0x100102111100,[.raw 2 0x37df55f 10 0x1390137012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14952.length) := [(0xd6812a930a6cd89a,0,40),(0x4b6b95c48cdb4631c,3,40),(0xa799dd98e1faf1f04,3,41),(0x3996736520180597fa,13,56),(0x19de13ff58654faa4c,14,29),(0x15616e6b85c52b5f34,14,34),(0x4a18888c2d0832018,17,29),(0x64f3b9584a427e47e8,17,54),(0x199af2179b70b41140,18,29),(0x4cc8fd6fc64782a178,18,34),(0x6bb5ee89e48e4d870,18,53),(0x538d89f61263a0ed7c,18,57),(0x17e94103e4e0bce144,19,29),(0x157e449af67a6ad194,19,51),(0xf3ea9074f56a31900,20,24),(0xa60fff7184d9c65c,20,25),(0xe86d620789ea8873c,20,44),(0x33b3019467d0ab02e8,21,34),(0x661d61e9f1d9d5698,21,47),(0x3a3bb0b4fe31af612,21,55),(0x132301b41925399b6a,22,52),(0xfa4ced35bc1b28d10,22,54),(0xff16e39fe30ada8a4,23,43),(0x165baa0deeb5455be8,24,25),(0x1e0367a94b00d01f68,24,26),(0x20b941cfa648b726cc,24,27),(0x140e80bc08ef61f92c,24,29),(0x2956d7514e3df6bb58,24,30),(0x46ca38b3d136ef50,24,31),(0x1e5ede25db133c7fd2,24,33),(0xaa71c1bcb9e50513,24,39),(0x95d476aed3bb6713c,24,47),(0x25fb51f69d4fba837,24,51),(0x1792218af940b0f458,25,25),(0x21d5ac4114bebf8d4,25,26),(0xae107e90b2387aaec,25,29),(0xb477735905c631d3c,25,31),(0xd55d2eb77f713e2e2,25,55),(0x24f05cdd232aa8ff6,25,56),(0x9c1171470c2d00ac8,26,29),(0x11ef3a21f2b242ba88,26,34),(0x486e90a26ecf658fc4,26,47),(0x1e5c1b0aaa429ddde8,26,52),(0x5b4eced018f0e64374,26,54),(0x275d20315609a1a484,26,56),(0x10eb30074a8a3f7804,27,29),(0x6a3b4d5e086b33edb0,27,34),(0x59f21df8202b31cc36,27,43),(0x60333141d732588e36,27,47),(0x80d04ffe4077c1d34,28,35),(0x4c194fb210ec831698,28,52),(0x378d62586c556c1ff6,28,55),(0xa1a3721cad79504a4,29,29),(0x15ea315af61450465a,29,51),(0x7e91fa5fe9f615be2c,31,34),(0x2038f36fc875054b2e,31,47),(0x3d2bffad2e75e6bd56,31,56),(0x2335381ece1a3000ec,33,54),(0x88a935639ad24e51a,34,42),(0xa0187e1f9c67d571a,35,40),(0xc756ce597b5cad3ee,35,42),(0x2ca392c49b00d6792,39,51),(0x7927437c2640a2a65,39,56),(0x20e3013ba8c512cf9,39,57),(0x3043b75844524afbf,40,56),(0x3a22e4d5b7278337d,40,57),(0x43a8cd26b166a9481,41,51),(0x67c359a8ab7cbddf1,41,56),(0xaba406911638c945,41,57),(0x198b14fa4aef9e76c,42,47),(0x27a1d35029e41b314,42,54),(0x553daef1238f12809,42,57),(0x2dd9780d29f1574d4a,44,46),(0x8e251bfe24c6ca501d,44,47),(0x34672c927c387cc7d9,44,53),(0x5d4d6939bb8a3b1945,46,48),(0x1443d96744e5d20e7be,47,48),(0x77c819dbec7d9e2b,48,54),(0x919038832b0b1baa9e,49,54),(0x27a39e6889be3c4366,50,50)]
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
theorem conclusion : AffineWireTree.Solves t14952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14952

namespace W113Vega13.C00.N14955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x991e5ba9928e92d2e55e,0x110201000110,[.raw 2 0x35fdfd7 23 0x13902053a0537053505320a2b0a241422061804171413]⟩,⟨2,0x446f7c70056012c1c4962,0x210101000110,[.raw 2 0x3dddfd7 27 0x13902143a0f370a36053505340a2e0f2b1e231422081802171417]⟩,⟨2,0x5b61aecff5e7efbcce32c,0x210101010001,[.raw 2 0x3ddddfd 10 0x1340201380136013106]⟩,⟨2,0xad35f367c03c40e4cb74,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x226535dd31b46f8ccb0da,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd9bcceb6be7a663d841e,0x1201010101110,[.raw 2 0x1f77757 10 0x1380136013106013402]⟩,⟨2,0xfb982a6e20954958b62e,0x210010001111,[.raw 2 0x3df7f55 25 0x137020f3a0f3905360a2e0a2b142314220219061802120f15]⟩,⟨2,0x1f5cacb10e369ec19bf7c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013802]⟩,⟨2,0x4f3487801c741831798a,0x1011010001112,[.raw 2 0x1d77f57 12 0x131020304013a0224022306]⟩,⟨2,0x54ec6274ad6e309ef6ce,0x1010210101110,[.raw 2 0x1df7757 19 0x52f052e1e240a23021a02160614140f013a02]⟩,⟨2,0x18cc70919992bc58ea38,0x101201010001,[.raw 2 0x377ddfd 19 0x13a02052f052e1e240a23021a02160614140f]⟩,⟨2,0x3597f1b8e67071e080e0,0x101201011001,[.raw 2 0x377dd7d 29 0x13a0203040f390a31052f052e0a2b282414231e220219061802141917]⟩,⟨2,0x1da7bfc662668a0646696,0x101101010002,[.raw 2 0x375ddff 12 0x13a02013102240223020308]⟩,⟨2,0x1057b176959e9b67fb06,0x100120111100,[.raw 2 0x37df55f 25 0xa380f3705360a34052f052c0a240a22021908181415012b02]⟩,⟨2,0x8f73deaefe6eb70ec8dc,0x1201010111001,[.raw 2 0x1f7757d 27 0x143a0f370a36053505340a2e0f2b1e231422081802171417013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14955.length) := [(0x25b94f7228817bf524d5e,3,38),(0x242cfebff53b502a3e066,3,40),(0xea25318adf10ab7324c4,3,41),(0x11355605741a93931bdf8,13,25),(0x16d4b23fc11753bd737c8,13,26),(0x2aa9342fc5ee57b9a3c58,13,43),(0x19c861aa49b6962365084,13,51),(0x113fd5aa2387df007d6d0,13,54),(0x46aff79e0f615ac00e5ca,14,43),(0x40fe135955dd1e1bc9be0,14,49),(0x546faae082fbb4cf6d7fc,15,54),(0x2238d73fc7c70a5ea8f84,15,55),(0x21666d64c4c8472bcee7e,15,58),(0xd54bf91a8cdf3a9ff5fc,17,29),(0x19f3574e348f2b8417108,17,34),(0x3657c501a9bd51eec9440,17,53),(0x62ec43b055d34b29038,18,25),(0x1278807c06c82a123b050,19,24),(0x1874a17a7082d9acbd70a,19,46),(0x223661ba40164628cbd52,19,47),(0x274fe40c59bcbda064a60,19,54),(0x391890682a2634ae1860,20,24),(0xb1c99081df6ea11e1464,20,44),(0x5e7f50998fc86269ea42a,20,47),(0x20fb38ea99fc0a486d978c,21,34),(0x17eece14d798b3b247a8,22,38),(0x1c11af28711200ab883e,22,40),(0xd1621a7395c3c6ea2748,22,47),(0x6ba2fed28bd891193f18,23,25),(0x81a438fc038a010000c,23,29),(0x18f13a7f2a59d7010d4b0,24,24),(0x1e92e0cb653461f84dc8c,24,26),(0x470eb6936454ac5b8100,24,28),(0x193360b55a89480982ba8,24,32),(0x31c51c01774f3d4a38d0,24,38),(0x618789c18a681c6156bc,24,39),(0x10b29f91f4efd17d4014,24,41),(0x593003afdf965842f568,24,42),(0x26eefaa38ca65f88b2204,25,25),(0x1f97ac62743ac94cb3bc,25,26),(0x9c71a1691e7146b8fe04,25,33),(0x106257fd41d8b314c0ae,25,39),(0x350681f822a8c5c2e048,25,40),(0x3f24bdc9c8fdd5ee6c6b2,25,46),(0x253dee1185c431ca5bb0,25,53),(0x40f501367e0080ab88dfc,25,56),(0x11b1877acc843b7a00944,26,26),(0x71eb914fe48b5732c831a,26,54),(0x5c9990352cbf60f34a38e,26,55),(0x2f25b6098d3a0509142,26,56),(0x189aa7afc7397169b5550,29,31),(0x9ce719ef5020a903f52f8,31,35),(0x39ba72924e85474dc0038,31,46),(0x55cb68f1a2c0171b26474,31,47),(0x8b2058ad9c7927b85e36,32,55),(0x94a091a52aa90312fb36,32,56),(0x8c33b7899186c51d19716,33,54),(0x23a3d8997ce8a61d3de2,34,38),(0xe49c1abd1346a391905a,35,39),(0x987e8a9b98c3a2919092,35,42),(0x2cbd6ec9ce9ab6d0033be,36,38),(0x93049a10615c36ad1fc,36,40),(0x4b7b5866a1b982658c32,38,54),(0x190e856ff705159d1f79,38,55),(0xa67da669f3ff87afd3ae,38,58),(0x6c17d04f82153a8a7a67,39,43),(0x4d3480a7162940f16d1d,39,46),(0x5d9f6bc6aaf91507f961,40,55),(0x70575a5138c282c2cd1,40,58),(0xb67935e19d8af34daae,41,54),(0xe86b2f061137c4e2e979,41,58),(0xaeb7947871ee2c0ab77a,42,46),(0xb84334c56c9b30691a8f,42,47),(0x17b7d91515b13e8df235,42,55),(0x603012d240e41321fc2c3,43,43),(0x663f3668d7e2b9021df00,44,53),(0xeed6d531578dc2cfb7bd,45,55)]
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
theorem conclusion : AffineWireTree.Solves t14955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14955

namespace W113Vega13.C00.N14957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x708cd6cf1ab4612200,0x210010000111,[.raw 2 0x3df7fd5 23 0x13b020f3805360a2e0a2b0a2202180213021204111e13]⟩,⟨2,0x917282c52ff5af2adc,0x110020000111,[.raw 2 0x35fffd5 19 0x13b020538052e052b021e0219041802170f0f]⟩,⟨2,0xa9e6f51225cc08854c,0x120101010001,[.raw 2 0x37dddfd 10 0x13402013a0138013106]⟩,⟨2,0x40e10adbaec4f9c2d6,0x1021010101110,[.raw 2 0x1f77757 10 0x13a0138013106013402]⟩,⟨2,0x22203b9782959b4f38,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013802]⟩,⟨2,0x315ae0fb4eb0aefb02,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14898c796ebc60ba2,0x1020010101110,[.raw 2 0x1ff7757 10 0x13a0201380134013106]⟩,⟨2,0x32ff4bfec751fd2af6,0x210101010001,[.raw 2 0x3ddddfd 10 0x1340201380136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14957.length) := [(0x4b879cd0a259b248e6,3,42),(0x27584e04b2ef227aa8,13,36),(0x1d813c1919c40c8ce0,13,49),(0x3454856f4a830bc61a,13,57),(0x13e03709bc086619528,13,59),(0x1149094c1a4e808ac8,14,25),(0xa222f9186a2aa28684,16,57),(0xbfa2f6b59ea92b21c,17,25),(0xfd6f23a0a4fe739a4,17,53),(0x3e1bb2ebc076922636,17,57),(0x72db27828a8f1d2560,18,29),(0xe49caeee1e8cfb8500,18,46),(0x6857b9242f422b968e,18,47),(0x123148447c6ee77e3e0,18,53),(0x41d461ece630f0f5ca,18,58),(0x7f0027c6d05dab4b4,19,24),(0x36ad0a3078fe527958,19,29),(0x9c6fc23ac89c034062,19,57),(0x44bc97f8c4bfcf24,20,24),(0x2235575457f98b6150,21,25),(0xc807ed8c5156286238,22,34),(0x8aec6eef78593e998,22,39),(0x98502b6b1be60a6ab4,22,54),(0xf35f821885b6bb385a,22,56),(0x71bc549676d77c4d4c,22,59),(0x9ab91ceb2a93c4fdc8,23,24),(0x7d11907c0efe627b38,23,25),(0x82406fe7a775bcf084,23,43),(0x96371aa52121b2b040,23,56),(0x1c800d0fbe00f19b1ae,23,58),(0x2f4aa60a691ec35008,24,24),(0x22ba3bc53fca776fb8,24,25),(0x3607cad69386a14a5c,24,29),(0x2ce9b53043253b6514,24,32),(0x98b3c70bf55c568788,24,33),(0x125ac865f53546a34,24,39),(0xbd577b3146274ac84,24,41),(0x182e724a9bf69c696,24,42),(0x14b21d97762c043fb48,24,57),(0x967baea83b016f1274,25,29),(0x8183b7c87c2b676470,25,33),(0x347b8fa1799df4c692,25,49),(0x109603d41b4f362280c,25,52),(0x14ba4cc09fa6b0404d4,26,46),(0x3dcde83869993503c0,26,47),(0x1002b407b918a96bcda,26,54),(0x7cd1f390cf8666a0c,29,29),(0x6f35062aa9b06373cc,29,31),(0x3f7b7fbadd5b14abf8,29,36),(0x45642237c45e2d71c2,29,49),(0xb877a1de766f8a66,29,52),(0x134bb0661e2c1deeb2e,29,57),(0x466b7e4dd4962eacb4,29,59),(0x1bb4e8ebccf5064854,31,34),(0x16e9d3c1ab82b7a11a,31,58),(0x24ad7691fb1cea960,33,52),(0x125787c41b22c17a274,33,59),(0x2aaa17c23d8a5b8eea,35,42),(0xa1cc27c9764798914,36,38),(0x5d47a487c4490aa328,36,46),(0x411dec1e5890e8d07c4,36,47),(0x19dbe11d5cffdeaf7b,38,57),(0x33a6ca2108e3350d25,39,49),(0xc519dd07159fa0726,39,57),(0x188dc744e3491813f,40,59),(0x63c610a918b26c517,41,49),(0xd691ff99c9eebb1e2,41,59),(0xd6c8187df45735ff8,42,58),(0xa813b3a7c4d35e1109,43,43),(0x1c3b9a10d401e31354,44,46),(0xd91a5b1c28bf1a614f,44,47),(0xc96e5d1fe5997871cd,44,51),(0x220d3fa856848ab69c3,44,54),(0x19354cc6fa664f0e3b4,44,56),(0x1be494bcf5e575c088,44,58),(0x1a2a67e58fd9377efd1,46,48),(0x2828445fba27bbfbc25,46,57),(0x19b82e9dc0e8857c95d,47,48),(0x29b9ee424cc5e0a4806,48,56),(0x376027a87831d94090d,48,58),(0x113477ea534e7148b6a,49,54),(0x3542076084a9186980f,50,50),(0x10e040a27098b29fac6,52,55),(0x148e76e5f6c77c88b19,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 96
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
theorem conclusion : AffineWireTree.Solves t14957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14957

namespace W113Vega13.C00.N14958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa2e7c9ea1adc75b2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013b02]⟩,⟨2,0xf755ad56f307de6c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013b02]⟩,⟨2,0x416926fa131b2ee8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1360134013106013b02]⟩,⟨2,0x663fd4e31a901aba,0x120101010001,[.raw 2 0x37dddfd 10 0x13402013a0138013106]⟩,⟨2,0x73c043ed786b21ba,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053b053a05350a2f021d041a04180f0f]⟩,⟨2,0x37d5906e7be766b8,0x120101011001,[.raw 2 0x37ddd7d 12 0x13202013b0131012f022208]⟩,⟨2,0x8e914c6343a7d248,0x120010001111,[.raw 2 0x37f7f55 25 0x137020f3b0f390f340531052e0f2b1e231422021d08181415]⟩,⟨2,0xfe0dc7063115c4e8,0x1001010121110,[.raw 2 0x1f77757 19 0x53b053a05350a2f021d041a04180f0f013402]⟩,⟨2,0x847a2e554e97e8d8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x12d13b0d3a71424,0x110010200110,[.raw 2 0x35f7fd7 10 0x12f022204013b020004]⟩,⟨2,0x7dce35c6c07a4e1a,0x210101010001,[.raw 2 0x3ddddfd 10 0x1340201380136013106]⟩,⟨2,0x5a36b83488803de,0x1001101211001,[.raw 2 0x1f5dd7d 10 0x13b020004012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14958.length) := [(0x43bb073d94c117d9c,0,29),(0x14267ea95cf98bbc4,0,46),(0x202b064c807c4d7c,3,40),(0x2759cda4bf95388d6,13,57),(0x28a29601994b0f054,17,34),(0x28afa5d609cf3a2a,17,54),(0x8f0a0a994effc1da,17,57),(0x253222a6bee7f49b8,18,34),(0x29c870d8f24d255f0,18,46),(0x170f15785abbebcfc,18,53),(0xf082d610d2bea4ba,18,56),(0x98a467c867282548,19,29),(0xfc36d435a47fb8cc,19,57),(0x10c06e7fc778e54ac,20,24),(0x189066009371cf0c,21,24),(0xc6f61610c4ce1f28,21,34),(0x86db5ce1a6dc8aec,21,54),(0xe6c72d3d69578c1c,21,55),(0x184fce1b2cf8db580,22,34),(0x113d3c8c1cb36682,22,40),(0x25755ef5aa5f15466,22,52),(0xc761a9234f643bc,22,54),(0x111e705386919358e,22,55),(0x280fb3fab75a55468,23,43),(0x387861c047f3a6b4,23,47),(0x10a9b222fd06e7ee0,23,58),(0x551965d40fffaeac,24,24),(0x18d8581bb187de4d8,24,25),(0x13a27ecedcf1770b8,24,26),(0x44a2ac91cbbd1878,24,27),(0x4cded67bd07fe540,24,30),(0xac980e99db6f08bc,24,31),(0xa8bc6912a85b87ec,24,33),(0x12db3a3bb9b5ec90,24,39),(0x128cc57e86865fc4,24,47),(0x372c7fa534f838a6c,24,57),(0xc635808d6d96793c,25,25),(0x833e5fcc93411de4,25,27),(0xa7a1a284cb6592fc,25,29),(0x416813b9cb636d74,25,55),(0x262dfa210edb40c78,26,47),(0x459bc3bde244f8708,26,54),(0xb57fc8951b33faf0,26,55),(0x78713b2903a880f8,28,34),(0x181ca755e9eba01c,28,52),(0x35e97196f4111ce0,29,29),(0x6cdca11c896f0f00,29,31),(0x10d8f37f2c4559060,29,36),(0x4269acbb15168f716,29,49),(0x6ae6991de0053d20,29,57),(0x375f969cf2876e7b4,31,34),(0xc733fd9dee964530,31,47),(0x18f0395dcc0a93a28,31,58),(0xd96f54417aa1f1c2,33,52),(0x284dbeb2dfaf2efce,33,54),(0x55f141e516ac994,35,40),(0x7d50e9e0ced90a72,35,42),(0x1cf91fd86579cc0,36,38),(0x43fbf3fdae0d5ae6e,36,47),(0x292d21d7ec3fb464,39,49),(0x8283e7f2c6f4d718,39,57),(0x2dfc6685d3530cbe,40,59),(0x280e4fcf6b275db7,41,49),(0x22d6adfd8f668f49,41,55),(0x27e31499887c98ef,42,58),(0x46a532cefb07107,42,59),(0x1f23c7c86d328747,43,43),(0x3e40c6cd98a4b28b8,43,49),(0x14f108613051b0f90,44,46),(0x108affb269afe527a,44,54),(0x32d4a0aa81f759ce7,44,56),(0x216e61b426cc54964,44,58),(0xa9669506c4606d28d,47,48),(0x11dd35bc4d6ae8489,47,49),(0xb0b52051bf45cd708,49,54),(0x21b22ed6fb64aeb58,50,52),(0x11404f539f844af20,52,59),(0x21ceea632b994a396,53,57),(0xce3f013515d12a69,54,57),(0x2834786f4961f676d,54,59)]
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
theorem conclusion : AffineWireTree.Solves t14958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14958

namespace W113Vega13.C00.N14960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x711b2723e319ba5b6b3c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013802]⟩,⟨2,0xcd47d3f036a03f138022,0x110102001110,[.raw 2 0x35dff57 10 0x133020139012c012b06]⟩,⟨2,0xb45d2f4148ba8b41f8e6,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013902]⟩,⟨2,0x2d64ec0b398fdef76756,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390133012c06]⟩,⟨2,0x1573ac914c728e5b7836,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013902]⟩,⟨2,0x63c17665774a710c6442,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201390131012c06]⟩,⟨2,0xdc184e0ef74f5e549312,0x210010000111,[.raw 2 0x3df7fd5 23 0x13a020f3805360a2e0a2b0a2202180213021204111e13]⟩,⟨2,0x994fb0ce978b7489c0e2,0x100102111100,[.raw 2 0x37df55f 10 0x1390133012c06012b02]⟩,⟨2,0xfffe6b7c7d1a566e2ca4,0x110020000111,[.raw 2 0x35fffd5 19 0x13a020538052f052e02190218041702140f0f]⟩,⟨2,0x78935cb92731776533b6,0x1201010101110,[.raw 2 0x1f77757 10 0x1380136013106013402]⟩,⟨2,0x8b7488f7ed1411d4095c,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1390208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x12aa27fa1c6befa6d122,0x100120111100,[.raw 2 0x37df55f 23 0xa3a0a380537053605340a240220021906180f13012b02]⟩,⟨2,0x33f6a98da6520c168a44,0x101101211000,[.raw 2 0x375dd7f 10 0x1380201310224022306]⟩,⟨2,0x52257156f7bf6c23aeca,0x120101001110,[.raw 2 0x37ddf57 25 0x133020a3914340a31052f052e0f2b1e231e22021d08181915]⟩,⟨2,0x169987fa79db358ab026a,0x210101010001,[.raw 2 0x3ddddfd 10 0x1340201380136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14960.length) := [(0x1294ba55914518d250ec4,13,49),(0x149ec6197f5f9acc1c5ec,13,58),(0x72a4e68edf89ed2a6758,14,24),(0xb6da073ce829fb4a5884,14,29),(0x1c35c362404f35d24682,15,58),(0xb59501e4318c788784,16,58),(0xa1a442ba9ab413cc95c,17,24),(0x23c938e7912c203de97b4,17,29),(0x3296b7b62b2a242087b60,17,34),(0x52560cccc3a429c8755fe,17,54),(0x261bcbc1596160c943acc,18,34),(0x1cfba9701193eb894c0d0,18,46),(0xa7dd76eea63507f82dc0,19,35),(0x12dfca697a0105e36cf36,19,47),(0xf7f66ae0eb9c291b2826,19,49),(0x101f021950a7e4964fe1c,20,21),(0x324dc4eb7c880cd63ff8,20,35),(0x165071726ecfcd035ce6e,20,44),(0x16e9f6460e557cf0fb532,20,45),(0xc16af033d7b819dadc08,20,47),(0x1f9413181c70ca79ac832,20,58),(0x804279603f22d8279198,21,24),(0x830517921d41650ce414,21,29),(0x35939871317df01565860,21,34),(0x165a0545686607b1507c0,22,24),(0x248ca3a2ff55881bae84,22,34),(0xd1ddaa11b2117950f34,22,39),(0x7739189595d33fc7bc4c,22,46),(0xb98476f2263649e3a358,23,43),(0x1d30d869e42e2cd646fa0,24,24),(0x41244f01baab1b7a6458,24,28),(0x69679eaceac95b682460,24,32),(0x927a695be9c17810848,24,38),(0x34018c7b99682fad9b2,24,40),(0x24302cd40d047e8335c,24,42),(0xa8fbd9f1c576e3552040,25,25),(0x950b37a77af2493a26b4,25,29),(0x306adb944750cba08d612,25,47),(0x118e5742dda54145b050c,26,29),(0x6a797da3fe932d1830ea8,26,34),(0x31b7e8802775321f76094,26,46),(0x6b6904ee521a356fc002,26,47),(0x3935a8a0442a3dfd72298,26,54),(0xffc3f48d49847c72692,26,58),(0xb1f4b1317fa22f55944,27,29),(0x1bce3bafbbf157655f2a,27,46),(0x3aa859d5fc2cf73176b4c,28,34),(0x11a582010340173ba2a24,29,44),(0x16e862e4dd77b14f958c,29,48),(0x69a184116851ca3b4e88,29,49),(0x37565c032119b0ce3f600,31,34),(0x11f67471f368800f30d48,31,46),(0x58eee4087aa93b107b22,31,47),(0x1be05530e78037084dd36,32,51),(0x21e51a2de38f9f63492a4,32,54),(0x348d96278bbea92211b8,34,40),(0x73ef632b4a4566908d36,36,38),(0x1bb03619c42af3fde564,36,47),(0x6158f21d64678e0a6954,38,51),(0x295585ebea03fc4fc083,39,49),(0x28b907ba5805fe4d2f1f,39,51),(0x76a2ad4fb3fabd96915,39,52),(0x246f1180307d81f3df37,40,43),(0x25765962b5680c616c60,40,57),(0x2ba0ac0fc5246a02779b,42,43),(0x2019a234a8b10da180b1,42,46),(0x33bed751b119a32f8526,42,47),(0xfb8bb1933c4fa72fe8b,42,56),(0x438944f69ff5f612c54a3,44,54),(0x490d5f645d13cac1655c4,46,48),(0x49968408d1e2448ac1891,47,48),(0x1bf2924ab48494394cd,47,51),(0x2c6a2200e4da334a6e0eb,49,53),(0x5ba5997c88e712b0ee387,49,54),(0x4797a5e75dd075374ef56,52,56),(0xfa66e8e0a0ce726a1e42,55,55),(0xa661e9ac2ef2610000f66,55,58)]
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
theorem conclusion : AffineWireTree.Solves t14960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14960

namespace W113Vega13.C00.N14961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbbc711539fb3de823824,0x1021010101110,[.raw 2 0x1f77757 16 0x13a013901330131012f02220c013402]⟩,⟨2,0x54edfeb1e9a95e3e2082,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013902]⟩,⟨2,0x11322943f1c622fc67e54,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013902]⟩,⟨2,0x697ccadf858bdace7d02,0x110102001110,[.raw 2 0x35dff57 10 0x133020139012c012b06]⟩,⟨2,0x78693f717d04c2e4d98a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013802]⟩,⟨2,0x1e4a76d588b82843f7a6c,0x120101010001,[.raw 2 0x37dddfd 16 0x13402013a013901330131012f02220c]⟩,⟨2,0x163e2cc0b369dc759af6a,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1390208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x16cebd0e7fe26004d6cc,0x110101001210,[.raw 2 0x35ddf77 10 0x1330201390131012c06]⟩,⟨2,0x14e649a676ecf50d93824,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013a02]⟩,⟨2,0x50c52870df05fedad6b0,0x100102111100,[.raw 2 0x37df55f 10 0x1390133012c06012b02]⟩,⟨2,0x69ae8c23b88a4c6b8320,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013a02]⟩,⟨2,0x1790085e031a3559cea,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1360134013106013802]⟩,⟨2,0x29414a215a09b5224c82,0x120010001111,[.raw 2 0x37f7f55 14 0x13702023a01340131012f02220a]⟩,⟨2,0x259f0873176fc4ac22e4,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13102013a0136013406]⟩,⟨2,0x3c4700b1c4aab947b2ec,0x100120111100,[.raw 2 0x37df55f 25 0xa380f3705360a34052f052c0a240a22021908181415012b02]⟩,⟨2,0x18647cb508bd773e1e48,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201390133012c06]⟩,⟨2,0xeb25be64d4aa99c4d222,0x210101010001,[.raw 2 0x3ddddfd 10 0x1340201380136013106]⟩,⟨2,0x6ef9c35ca711a019174e,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14961.length) := [(0x3e2f6e5d6fd508adb1f6,13,49),(0x18cfa58f8e967a817fd1c,14,29),(0x21a129f3e13983976a5c,14,34),(0x2f6e25afec53d1a55567a,14,49),(0xd255a19a9177341ccb30,15,55),(0xea88fc20be3e17612110,16,48),(0x98901b4c80329e393712,16,49),(0x8a2bd2f40886bffb4cf0,16,51),(0x5e65da9eeacf47ed7440,16,55),(0x818745ca6fe90c4530fc,17,24),(0x10a0afa0151c90c9080dc,17,29),(0x58e205638578e7b4a95cc,17,34),(0x3961be007fc290fd9f72,17,53),(0x51accf98f963b2376f600,17,54),(0x1721370de457ced3d42d0,18,29),(0x4275c6d1fb63f111473f8,18,46),(0x76a614f9de4b5c26555a,19,47),(0x952e9a111ca644b4944,20,22),(0x4df5b4ff356a8357a7e,20,42),(0x4402eb4cd228eb1b825c,21,34),(0x12546c1f100dcb6ec8b9c,21,54),(0x66ee753cd1236f4952eb8,22,34),(0xf28bfb1c54c9d9c3cd4,22,39),(0x388a9e84d80d0dd2d204,23,34),(0x3af4b7980670f56380b0,24,26),(0x10d8649ffe3d7bd69eab8,24,27),(0x58f76e2070d52a9f904,24,28),(0xa648573dc9d635b29e30,24,32),(0x1ed6aa31fad6604889bca,24,44),(0x5a2cf02284cf24708b9c,25,25),(0x1327e97b29a294a50f828,25,29),(0x55d83429ca05f45f762,26,46),(0x4db551505fd10b4d99fe2,26,49),(0x7920818df0f5cb231f008,26,52),(0x72182d5f9c4df4c3cdd20,26,54),(0x1a0d285f4186d91204dc,27,29),(0x613626b0df9a1fdd04070,27,34),(0x6ffe8a5d92f2714c7b2c,27,46),(0x15b11005200a34849970,29,29),(0x133bcf402c62509250f4c,29,33),(0x355d59b963e9c1fcee74e,29,44),(0x204460324d792dec4e50c,31,34),(0x13c45af79d3f10412d728,31,46),(0x44a2327b63939c3b1acf8,31,47),(0x88924930f0297dd74f5c,31,49),(0x1f7d3df61e053b52d3e2e,31,52),(0x4b1f9dc299e2fe8b5b28,32,36),(0x8a5ca2f225aed73f3dd8,32,51),(0x6b8d922e64e815de52bc,32,54),(0x1483b7a628a7e5999a534,33,52),(0x23a82add64a5ee5719824,33,54),(0x4610b798f2e605f17888,33,55),(0x45edd54dd8ce5f1eae,34,38),(0x13b17d66078ff15132f0,34,39),(0x2ebd29246abb363c434e,34,40),(0x29c4be22316630c22a4e,34,42),(0xccd4cdbc79a505d75d48,36,38),(0x331e2fe4de7a1084d45,39,42),(0x2b4e87b55966f5809ef3,39,49),(0x448a524ff8b189047c17,39,51),(0x7e8cfc045d31b9a536d6,39,58),(0x1c0a1bc5012ea9e058b9,40,49),(0x3735c91d94a54878d4fb,40,57),(0x10edd30cc89ceae2bba,41,57),(0xabe96cbb5f63e1b2734,42,43),(0xc3f7f491e774740d0134,42,47),(0x1a4a9f1382df69a6aea7,42,49),(0x373cacc13bfe79f00356,42,58),(0x13cebc6673c8272a07bdd,43,43),(0x3e29db279a43027c4ac79,44,46),(0x4279b34b9e1dd1c8314d7,44,53),(0x335fd50ff97a3292841d8,46,48),(0xb2080c835fdd7c90e6471,47,48)]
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
theorem conclusion : AffineWireTree.Solves t14961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14961

namespace W113Vega13.C00.N14962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x43497,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201370131012f022202030a]⟩,⟨2,41953,0x120101010001,[.raw 2 0x37dddfd 14 0x1340201370131012f022204030a]⟩,⟨2,0x45b66,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,69154,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013702]⟩,⟨2,35948,0x2110010001111,[.raw 2 0x35f7f55 10 0x1360132013106013702]⟩,⟨2,0x3ce05,0x1021010101110,[.raw 2 0x1f77757 14 0x1370131012f022204030a013402]⟩,⟨2,42447,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14962.length) := [(3087,0,0),(6198,0,1),(6647,0,2),(5434,0,3),(6594,0,4),(6610,0,5),(6423,0,6),(7789,0,7),(6749,0,8),(6131,0,9),(6234,0,10),(5122,0,11),(5287,0,12),(0x13c7d7,0,34),(0x1063fe,0,46),(0x447e56,0,47),(3326,1,1),(6382,1,2),(6064,1,3),(6548,1,4),(6198,1,5),(6431,1,6),(6554,1,7),(6573,1,8),(0x1c200f,1,9),(5995,1,10),(5982,1,11),(6549,1,12),(0x6552b,1,18),(0x2252a,1,27),(3200,2,2),(7079,2,3),(6515,2,4),(6101,2,5),(6100,2,6),(5669,2,7),(5799,2,8),(6356,2,9),(6403,2,10),(7349,2,11),(6782,2,12),(2507,3,3),(6342,3,4),(6817,3,5),(6264,3,6),(7384,3,7),(6478,3,8),(6755,3,9),(6387,3,10),(5163,3,11),(5761,3,12),(0x1cd02c,3,24),(0x1021e5,3,34),(0xe2d72,3,43),(0x241f0a,3,52),(0x69247,3,54),(3535,4,4),(5853,4,5),(6247,4,6),(6773,4,7),(6222,4,8),(6131,4,9),(5981,4,10),(6502,4,11),(6121,4,12),(3297,5,5),(6485,5,6),(6032,5,7),(6503,5,8),(5983,5,9),(6809,5,10),(6616,5,11),(6098,5,12),(3244,6,6),(6498,6,7),(6574,6,8),(6417,6,9),(6271,6,10),(5974,6,11),(6437,6,12),(3541,7,7),(6547,7,8),(5266,7,9),(6159,7,10),(6377,7,11),(5531,7,12),(3297,8,8),(6383,8,9),(6159,8,10),(5858,8,11),(6567,8,12),(3243,9,9),(6489,9,10),(7274,9,11),(7012,9,12),(0x2b58aa,9,34),(0x1c7438,9,49),(0xc3339,9,54),(0x8a3c8,9,55),(3377,10,10),(6418,10,11),(6352,10,12),(3063,11,11),(6648,11,12),(0x76712,11,51),(3555,12,12),(72217,17,29),(0x1fd3b,17,54),(0x1481bd,18,34),(0x1a81e,18,43),(1536,18,46),(63104,18,55),(0x68c62,20,49),(0x26de1,22,24),(5054,22,49),(67284,24,31),(0x11cbf8,24,34),(0x768df,24,36),(0x617a2,24,47),(73104,24,50),(0xf3f85,24,51),(0xcf2cd,24,54),(0x29e66,25,27),(0x79d93,25,49),(6553,26,27),(9727,26,40),(0x1b2d6,26,43),(0x1128b7,26,52),(0x6f695,26,54),(0x32d31,27,35),(65493,27,46),(0x624a7,27,49),(11176,27,53),(0x814a5,29,51),(0x4d9ba,29,55),(0x1ebc57,31,34),(0x7ed2b,31,46),(0x129df2,31,47),(0x61639,31,49),(0x39493,33,52),(0x1ce4f1,34,45),(0x14fe96,34,49),(0xb52be,35,36),(0x594ac6,35,54),(0x59f82,36,47),(0x2ff02,36,53),(10444,39,49),(7838,40,51),(17014,43,43),(0x29dc5,43,49),(0x306dd,43,51),(16514,43,54),(0x57137,43,55),(0x6d5ce,44,47),(0x7481a,46,52),(56436,46,54),(0x14d554,47,48),(0xc96f5,47,49),(0xb729c,47,52),(0x187f2,47,54),(56249,49,51),(0x2f4394,49,54),(0x179169,51,52),(0x3b08ec,51,54),(0x5d188,53,54),(0x20fd09,54,55),(0xd0819,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1010,![7,16,9,1,40,-36,-5,10,-4,-6,-25,16,1]),(279,![23,-2,-11,0,6,8,4,40,8,-19,-4,-30,-31]),(519,![1,-32,29,3,11,12,-24,7,-40,-9,22,26,-29]),(0x25725,![4,0,0,-1,4,-2,-1,3,0,-3,-3,0,-1]),(24673,![0,4,-1,-1,0,0,0,-1,1,3,-3,0,1]),(1270,![25,9,-18,40,1,-16,2,-30,-3,-13,0,38,15]),(648,![35,-7,-29,11,-2,35,-10,12,-40,21,-7,-28,27])]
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
theorem conclusion : AffineWireTree.Solves t14962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14962

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14962 : AffineWireTree.Solves t14962 goal := N14962.conclusion
theorem solve14961 : AffineWireTree.Solves t14961 goal := N14961.conclusion
theorem solve14960 : AffineWireTree.Solves t14960 goal := N14960.conclusion
theorem solve14959 : AffineWireTree.Solves t14959 goal := AffineWireTree.combine t14959 l14959 goal solve14960 solve14961
theorem solve14958 : AffineWireTree.Solves t14958 goal := N14958.conclusion
theorem solve14957 : AffineWireTree.Solves t14957 goal := N14957.conclusion
theorem solve14956 : AffineWireTree.Solves t14956 goal := AffineWireTree.combine t14956 l14956 goal solve14957 solve14958
theorem solve14955 : AffineWireTree.Solves t14955 goal := N14955.conclusion
theorem solve14954 : AffineWireTree.Solves t14954 goal := AffineWireTree.combine t14954 l14954 goal solve14955 solve14956
theorem solve14953 : AffineWireTree.Solves t14953 goal := AffineWireTree.combine t14953 l14953 goal solve14954 solve14959
theorem solve14952 : AffineWireTree.Solves t14952 goal := N14952.conclusion
theorem solve14951 : AffineWireTree.Solves t14951 goal := N14951.conclusion
theorem solve14950 : AffineWireTree.Solves t14950 goal := N14950.conclusion
theorem solve14949 : AffineWireTree.Solves t14949 goal := AffineWireTree.combine t14949 l14949 goal solve14950 solve14951
theorem solve14948 : AffineWireTree.Solves t14948 goal := AffineWireTree.combine t14948 l14948 goal solve14949 solve14952
theorem solve14947 : AffineWireTree.Solves t14947 goal := AffineWireTree.combine t14947 l14947 goal solve14948 solve14953
theorem solve14946 : AffineWireTree.Solves t14946 goal := AffineWireTree.combine t14946 l14946 goal solve14947 solve14962
theorem solve14945 : AffineWireTree.Solves t14945 goal := N14945.conclusion
theorem solve14944 : AffineWireTree.Solves t14944 goal := N14944.conclusion
theorem solve14943 : AffineWireTree.Solves t14943 goal := N14943.conclusion
theorem solve14942 : AffineWireTree.Solves t14942 goal := N14942.conclusion
theorem solve14941 : AffineWireTree.Solves t14941 goal := AffineWireTree.combine t14941 l14941 goal solve14942 solve14943
theorem solve14940 : AffineWireTree.Solves t14940 goal := AffineWireTree.combine t14940 l14940 goal solve14941 solve14944
theorem solve14939 : AffineWireTree.Solves t14939 goal := N14939.conclusion
theorem solve14938 : AffineWireTree.Solves t14938 goal := N14938.conclusion
theorem solve14937 : AffineWireTree.Solves t14937 goal := AffineWireTree.combine t14937 l14937 goal solve14938 solve14939
theorem solve14936 : AffineWireTree.Solves t14936 goal := N14936.conclusion
theorem solve14935 : AffineWireTree.Solves t14935 goal := AffineWireTree.combine t14935 l14935 goal solve14936 solve14937
theorem solve14934 : AffineWireTree.Solves t14934 goal := AffineWireTree.combine t14934 l14934 goal solve14935 solve14940
theorem solve14933 : AffineWireTree.Solves t14933 goal := AffineWireTree.combine t14933 l14933 goal solve14934 solve14945
theorem solve14932 : AffineWireTree.Solves t14932 goal := N14932.conclusion
theorem solve14931 : AffineWireTree.Solves t14931 goal := N14931.conclusion
theorem solve14930 : AffineWireTree.Solves t14930 goal := N14930.conclusion
theorem solve14929 : AffineWireTree.Solves t14929 goal := N14929.conclusion
theorem solve14928 : AffineWireTree.Solves t14928 goal := AffineWireTree.combine t14928 l14928 goal solve14929 solve14930
theorem solve14927 : AffineWireTree.Solves t14927 goal := AffineWireTree.combine t14927 l14927 goal solve14928 solve14931
theorem solve14926 : AffineWireTree.Solves t14926 goal := AffineWireTree.combine t14926 l14926 goal solve14927 solve14932
theorem solve14925 : AffineWireTree.Solves t14925 goal := N14925.conclusion
theorem solve14924 : AffineWireTree.Solves t14924 goal := N14924.conclusion
theorem solve14923 : AffineWireTree.Solves t14923 goal := AffineWireTree.combine t14923 l14923 goal solve14924 solve14925
theorem solve14922 : AffineWireTree.Solves t14922 goal := N14922.conclusion
theorem solve14921 : AffineWireTree.Solves t14921 goal := N14921.conclusion
theorem solve14920 : AffineWireTree.Solves t14920 goal := AffineWireTree.combine t14920 l14920 goal solve14921 solve14922
theorem solve14919 : AffineWireTree.Solves t14919 goal := AffineWireTree.combine t14919 l14919 goal solve14920 solve14923
theorem solve14918 : AffineWireTree.Solves t14918 goal := N14918.conclusion
theorem solve14917 : AffineWireTree.Solves t14917 goal := N14917.conclusion
theorem solve14916 : AffineWireTree.Solves t14916 goal := N14916.conclusion
theorem solve14915 : AffineWireTree.Solves t14915 goal := AffineWireTree.combine t14915 l14915 goal solve14916 solve14917
theorem solve14914 : AffineWireTree.Solves t14914 goal := AffineWireTree.combine t14914 l14914 goal solve14915 solve14918
theorem solve14913 : AffineWireTree.Solves t14913 goal := AffineWireTree.combine t14913 l14913 goal solve14914 solve14919
theorem solve14912 : AffineWireTree.Solves t14912 goal := AffineWireTree.combine t14912 l14912 goal solve14913 solve14926
theorem solve14911 : AffineWireTree.Solves t14911 goal := AffineWireTree.combine t14911 l14911 goal solve14912 solve14933
theorem solve14910 : AffineWireTree.Solves t14910 goal := AffineWireTree.combine t14910 l14910 goal solve14911 solve14946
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v14849 : Valid t14849 x := by
      refine push_valid 38 t14848 ⟨l14848, false⟩ x v14848 ?_
      change 0 ≤ evalLinear l14848 x
      rw [e14848]
      exact hpos 5767 (by decide)
    have e14849 : evalLinear l14849 x = signedMass w 3417 := eval_mask w 3417 l14849 (by decide +kernel)
    have v14850 : Valid t14850 x := by
      refine push_valid 38 t14849 ⟨l14849, false⟩ x v14849 ?_
      change 0 ≤ evalLinear l14849 x
      rw [e14849]
      exact hpos 3417 (by decide)
    have e14850 : evalLinear l14850 x = signedMass w 3406 := eval_mask w 3406 l14850 (by decide +kernel)
    have v14851 : Valid t14851 x := by
      refine push_valid 38 t14850 ⟨l14850, false⟩ x v14850 ?_
      change 0 ≤ evalLinear l14850 x
      rw [e14850]
      exact hpos 3406 (by decide)
    have e14851 : evalLinear l14851 x = signedMass w 4782 := eval_mask w 4782 l14851 (by decide +kernel)
    have v14909 : Valid t14909 x := by
      refine push_valid 38 t14851 ⟨negLinear l14851, true⟩ x v14851 ?_
      change 0 < evalLinear (negLinear l14851) x
      rw [evalLinear_neg, e14851]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e14909 : evalLinear l14909 x = signedMass w 6715 := eval_mask w 6715 l14909 (by decide +kernel)
    have v14910 : Valid t14910 x := by
      refine push_valid 38 t14909 ⟨l14909, false⟩ x v14909 ?_
      change 0 ≤ evalLinear l14909 x
      rw [e14909]
      exact hpos 6715 (by decide)
    exact solve14910 x (fun j => hw.nonneg _) (weights_mass w hw) v14910
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
