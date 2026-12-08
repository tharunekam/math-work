import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1472 := AffineClosure.negative t1216 l1216
def l1472 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1473 := AffineClosure.positive t1472 l1472
def l1473 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1474 := AffineClosure.positive t1473 l1473
def l1474 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1475 := AffineClosure.positive t1474 l1474
def l1475 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t1476 := AffineClosure.positive t1475 l1475
def l1476 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1477 := AffineClosure.positive t1476 l1476
def t1478 := AffineClosure.negative t1476 l1476
def l1478 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1479 := AffineClosure.positive t1478 l1478
def l1479 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1480 := AffineClosure.positive t1479 l1479
def t1481 := AffineClosure.negative t1479 l1479
def t1482 := AffineClosure.negative t1478 l1478
def l1482 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1483 := AffineClosure.positive t1482 l1482
def t1484 := AffineClosure.negative t1482 l1482
def l1484 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1485 := AffineClosure.positive t1484 l1484
def t1486 := AffineClosure.negative t1484 l1484
def l1486 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1487 := AffineClosure.positive t1486 l1486
def t1488 := AffineClosure.negative t1486 l1486
def t1489 := AffineClosure.negative t1475 l1475
def l1489 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1490 := AffineClosure.positive t1489 l1489
def l1490 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1491 := AffineClosure.positive t1490 l1490
def l1491 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1492 := AffineClosure.positive t1491 l1491
def t1493 := AffineClosure.negative t1491 l1491
def t1494 := AffineClosure.negative t1490 l1490
def l1494 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1495 := AffineClosure.positive t1494 l1494
def t1496 := AffineClosure.negative t1494 l1494
def t1497 := AffineClosure.negative t1489 l1489
def l1497 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1498 := AffineClosure.positive t1497 l1497
def l1498 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1499 := AffineClosure.positive t1498 l1498
def l1499 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1500 := AffineClosure.positive t1499 l1499
def t1501 := AffineClosure.negative t1499 l1499
def t1502 := AffineClosure.negative t1498 l1498
def l1502 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t1503 := AffineClosure.positive t1502 l1502
def t1504 := AffineClosure.negative t1502 l1502
def l1504 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1505 := AffineClosure.positive t1504 l1504
def l1505 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t1506 := AffineClosure.positive t1505 l1505
def t1507 := AffineClosure.negative t1505 l1505
def l1507 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t1508 := AffineClosure.positive t1507 l1507
def l1508 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1509 := AffineClosure.positive t1508 l1508
def t1510 := AffineClosure.negative t1508 l1508
def t1511 := AffineClosure.negative t1507 l1507
def t1512 := AffineClosure.negative t1504 l1504
def l1512 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1513 := AffineClosure.positive t1512 l1512
def t1514 := AffineClosure.negative t1512 l1512
def l1514 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1515 := AffineClosure.positive t1514 l1514
def t1516 := AffineClosure.negative t1514 l1514
def l1516 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1517 := AffineClosure.positive t1516 l1516
def l1517 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1518 := AffineClosure.positive t1517 l1517
def t1519 := AffineClosure.negative t1517 l1517
def t1520 := AffineClosure.negative t1516 l1516
def t1521 := AffineClosure.negative t1497 l1497
def l1521 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1522 := AffineClosure.positive t1521 l1521
def l1522 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1523 := AffineClosure.positive t1522 l1522
def l1523 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1524 := AffineClosure.positive t1523 l1523
def t1525 := AffineClosure.negative t1523 l1523
def t1526 := AffineClosure.negative t1522 l1522
def t1527 := AffineClosure.negative t1521 l1521
def l1527 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1528 := AffineClosure.positive t1527 l1527
def l1528 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1529 := AffineClosure.positive t1528 l1528
def t1530 := AffineClosure.negative t1528 l1528
def t1531 := AffineClosure.negative t1527 l1527
def l1531 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1532 := AffineClosure.positive t1531 l1531
def l1532 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1533 := AffineClosure.positive t1532 l1532
def l1533 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t1534 := AffineClosure.positive t1533 l1533
def t1535 := AffineClosure.negative t1533 l1533
def t1536 := AffineClosure.negative t1532 l1532
def t1537 := AffineClosure.negative t1531 l1531
def l1537 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t1538 := AffineClosure.positive t1537 l1537
def t1539 := AffineClosure.negative t1537 l1537
def l1539 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1540 := AffineClosure.positive t1539 l1539
def t1541 := AffineClosure.negative t1539 l1539
end W113Vega13.C08

namespace W113Vega13.C08.N1477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x245a68ecced203852,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,0xa6e0bc90727a3fae0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x9c2ac884ea83d3252,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x81554f74a3a6bf93e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x49ee84464113c62da,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb11020ed363f1588e,0x1000120111100,[.raw 2 0x1fdf55f 28 0x46353c2e3c2d032b7824022102200219381806101a0d01cd17013102]⟩,⟨2,0x42fe7b71f573da04c,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x14270e2bcdde4cb0,0x110020000101,[.raw 2 0x35fffdd 25 0x1340205360535052d052c041d02190218020d0a030a010a15]⟩,⟨2,0x121d8b0d224addcbe,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1477.length) := [(0x27218cdaf423fb33cc,1,13),(0xc5a03501b518f6648,1,17),(0x494c204dbac239be00,1,18),(0x39ee754bc75a8a7e,1,38),(0x17590e6c9a04ffff80,3,14),(0xa36f5fd8458ee814c,3,19),(0x65ccabf102cafda74,3,26),(0xcb53828dff82aff30,3,31),(0x59fd70c70ac541d5c,3,40),(0x282159da73a4ae20,3,41),(0x1afebeff21f850b8,3,42),(0x1aaf5cf10176984a74,12,33),(0x2c86de5d3a0c76f4,13,33),(0x2d83a2cbf63fd9da,13,43),(0x3b66f85c7e4a5bc38,13,50),(0xe20e2b6aacad497c4,15,45),(0x26906b7b8f8f56074,15,54),(0x6010d5e8395e9aa8,16,33),(0x11cbf2bbe23695db8,16,43),(0x183b20d9acc41eec4,17,19),(0x117b5ac88a9add264,17,25),(0x315daec19551b226,18,43),(0x345aa1630ba05161e,18,44),(0xaa80f5883cfa69952,19,44),(0x11128e3e8c851f930,19,46),(0x13a66cc8344d2313e,20,53),(0xac2f07c59cb10fe32,20,54),(0x6995c3a71c77e1c,21,21),(0xadc63e002944a59f4,21,29),(0x11e163a2aa4d220254,21,45),(0xa50e8c29aa9299416,21,49),(0x7dc2b83481edad4c,22,22),(0x1674eb79b67834430,22,25),(0x33593a1f702d7dcac,22,29),(0x12f8bfe0ac9e142e8,24,25),(0xe9d4794ad8c9dfb90,24,54),(0x5fd5d417c1307dd8,25,32),(0x1177f67d2efa5620e,25,43),(0xcd646a31fbdff04c,25,44),(0xba93d2925ec279fac,26,29),(0x301961067303486b48,26,45),(0x2d6ec6494da30c6114,26,54),(0x27ea21748de7788f8,27,29),(0xf269cf5ea1c966e72,27,45),(0x1c35c4b34c5b9a0f8,27,53),(0x90d7be18e046e6238,28,35),(0x3b1580181202c0ce0,28,54),(0x9820fec1d022a537c,29,32),(0x64823c8ce7c1063ac,29,33),(0x313217275c8324dc14,29,39),(0x31302ada0fd9fdaee,29,43),(0x1940573288ed072692,29,46),(0x1d7dcadfc622c0f7e6,30,45),(0x201a899415dfefe096,30,54),(0xfe4f2d414ee00177a,31,49),(0x116b85d197fc7f52fc,32,35),(0x7afb5bf6e93175bfa,32,39),(0x1bcfafc6d5ed92ae8,32,52),(0x2b2dfa715cc4e9c542,32,54),(0xd3e3db5b8b1fc4e02,33,45),(0x496e49dce194a1064,33,54),(0x277c71f2094d41e2,36,43),(0x577d089d39ea21acc,36,46),(0xcb79b69b99d540e5,38,45),(0x35eba96873157024,38,50),(0xd264cda4f6b92995,38,54),(0x192b62794c20e670b7,39,39),(0x2d680fc85f13d480,40,43),(0x1d88471dd8836f2f,40,50),(0x117856626476a5001,41,54),(0x28450e9772d37cd18,42,54),(0x2969cd6f2b668d28,43,43),(0x3d4e9df04fae9859a,43,44),(0x5f00ddb288e452253,43,45),(0x2363195883c959e03,43,49),(0x78e1b38be3d36809b,43,54),(0x34e5a859095db7c6c7,44,44),(0xe64bfd27c14450cbe,45,51),(0x246948f9b4d1ac0d13,47,49),(0x20ffd831887c0cbd2,48,52),(0x166bd8920f272f8f0f,49,49),(0x1654128171514df006,49,52),(0xd2a9b0b6463bea69,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1477

namespace W113Vega13.C08.N1480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4902c,0x111001020011,[.raw 2 0x357dff5 29 0x13602053728351e2e232d022b4624022002192018021104100e0d7819]⟩,⟨2,0x2f8c0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,61512,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201360135012f06]⟩,⟨2,24525,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,12642,0x100101111200,[.raw 2 0x37dd57f 10 0x1360135012e06012f02]⟩,⟨2,47632,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1c5af,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x315e9,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,39401,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,2125,0x101121010001,[.raw 2 0x375ddfd 23 0x53805350a340531052c041d021904180a0c0a13012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1480.length) := [(15666,0,0),(29628,0,1),(30460,0,2),(30502,0,3),(30277,0,4),(29292,0,5),(28814,0,6),(30054,0,7),(28936,0,8),(29720,0,9),(28748,0,10),(29642,0,11),(31408,0,12),(15665,1,1),(30112,1,2),(29862,1,3),(29615,1,4),(29008,1,5),(30134,1,6),(30710,1,7),(31350,1,8),(31424,1,9),(29950,1,10),(29834,1,11),(29390,1,12),(14877,2,2),(29977,2,3),(30380,2,4),(29624,2,5),(29899,2,6),(30123,2,7),(30281,2,8),(30336,2,9),(29803,2,10),(29869,2,11),(29882,2,12),(0x17adc0,3,3),(29952,3,4),(29544,3,5),(29541,3,6),(30353,3,7),(29940,3,8),(30368,3,9),(29476,3,10),(29944,3,11),(30856,3,12),(0x2160c,3,25),(0x9084d,3,39),(0xe0681,3,44),(15158,4,4),(30375,4,5),(29773,4,6),(29463,4,7),(29080,4,8),(29049,4,9),(29814,4,10),(29958,4,11),(30230,4,12),(15855,5,5),(30919,5,6),(29136,5,7),(29508,5,8),(28626,5,9),(31262,5,10),(30456,5,11),(29153,5,12),(15495,6,6),(29703,6,7),(30454,6,8),(29750,6,9),(31096,6,10),(30374,6,11),(28908,6,12),(0x7c72d,6,29),(0x22cd88,6,49),(15372,7,7),(30679,7,8),(31132,7,9),(29603,7,10),(29887,7,11),(30460,7,12),(15648,8,8),(31312,8,9),(30282,8,10),(30054,8,11),(29504,8,12),(15952,9,9),(29484,9,10),(29836,9,11),(30351,9,12),(15642,10,10),(30422,10,11),(28851,10,12),(0x122b83,10,56),(15088,11,11),(29772,11,12),(15834,12,12),(64081,12,17),(0x1c805,12,25),(0x981c8,12,47),(0x50587,12,54),(76487,12,56),(0x2963a,13,45),(0x22c7b,13,47),(22357,13,50),(0x239da,13,52),(0xaf821,13,56),(43276,14,45),(24081,14,53),(0x3f100,15,53),(0x1fa88,15,56),(85230,17,53),(49681,18,25),(0x4b55e,18,53),(0x4a4f8,18,56),(0x2d206,19,56),(29493,20,25),(15454,20,43),(0x28099,24,25),(0x1e583,24,53),(37543,25,25),(6084,25,43),(0x1b2c4,25,47),(0x663e2,25,52),(0x539b9,26,53),(0x2efe8,27,53),(36045,28,53),(0x10bd13,29,45),(0x26d31,29,47),(0x9333b,29,49),(5670,29,52),(0x49ed6,29,54),(4733,29,55),(0x44c5a,29,56),(0x1d9a9,30,53),(0x279ef,32,56),(0x5779b,33,45),(47982,34,43),(17324,35,40),(0x102d88,36,52),(0x6450e,37,56),(1507,38,45),(39351,38,52),(0x716a4,39,49),(691,40,43),(2279,40,47),(29191,40,52),(11256,42,56),(60089,43,44),(31834,43,49),(61721,43,52),(10418,43,55),(32214,43,56),(0x1e9ce3,45,45),(0x5509e,45,47),(0x18423c,45,49),(0x9e3af,45,52),(0x37949,45,54),(0x4d62a,45,55),(0x16329b,47,49),(69076,49,50),(0x21841,49,52),(0x537c5,49,53),(0x4f5bc,50,55),(0x1198c0,52,55),(0x5b700,52,56),(42327,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56906,![2,-2,-2,3,0,0,0,1,1,1,2,-4,-3]),(676,![20,18,7,16,-9,-40,-24,23,11,34,-31,-10,28]),(10825,![1,0,0,2,-2,-2,4,-3,0,1,4,0,4]),(532,![37,-40,-8,12,23,6,-20,-11,-36,-28,-17,-2,31])]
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
theorem conclusion : AffineWireTree.Solves t1480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1480

namespace W113Vega13.C08.N1481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd57b0f1,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x9a201b9,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380224020306013602]⟩,⟨2,0x9e14c73,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x4ce6324,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x248887f,0x110120001110,[.raw 2 0x35dff57 30 0x1370201963801963519340196310d2b08260196190a170a15461204a615]⟩,⟨2,0x9c54204,0x120101010011,[.raw 2 0x37dddf5 10 0x1360224040138020304]⟩,⟨2,0x28cb588,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x1845862,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53728351e2e232d022b4624022002192018021104100e0d7819013102]⟩,⟨2,0x2d80d3c,0x121001010011,[.raw 2 0x377ddf5 10 0x1360201380224020306]⟩,⟨2,0x6cbd2e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x28dc4e8,0x1001021110001,[.raw 2 0x1f7d5fd 30 0x1963801963519340196310d2b08260196190a170a15461204a615013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1481.length) := [(0x1c5ef,0,0),(0x38644,0,1),(0x38692,0,2),(0x38881,0,3),(0x38a5b,0,4),(0x3881d,0,5),(0x3881a,0,6),(0x38b96,0,7),(0x382e4,0,8),(0x38837,0,9),(0x38527,0,10),(0x38744,0,11),(0x38968,0,12),(0x1c684,1,1),(0x3888a,1,2),(0x3880d,1,3),(0x3885d,1,4),(0x38691,1,5),(0x38cc8,1,6),(0x3854c,1,7),(0x38c2e,1,8),(0x386eb,1,9),(0x38a31,1,10),(0x3879e,1,11),(0x3882a,1,12),(0x2538a931,1,44),(0x1c4bf,2,2),(0x387ed,2,3),(0x385c7,2,4),(0x38747,2,5),(0x388ac,2,6),(0x38818,2,7),(0x38abe,2,8),(0x3875b,2,9),(0x38a41,2,10),(0x38884,2,11),(0x386d0,2,12),(0x1c400,3,3),(0x3888c,3,4),(0x387fc,3,5),(0x38818,3,6),(0x38801,3,7),(0x387f6,3,8),(0x38804,3,9),(0x38818,3,10),(0x38810,3,11),(0x92710af6,3,12),(0x1281f0fd,3,16),(0x19ea425f,3,18),(0x7031f2,3,20),(0x2d2d9448,3,29),(0x58397967,3,34),(0x27629336,3,37),(0x12c8ef5,3,40),(0xb994fb9c,3,44),(0xee26ed9,3,45),(0x1bb21092,3,49),(0x8c1c5d1,3,56),(0x1c6cb,4,4),(0x38904,4,5),(0x38a3f,4,6),(0x385e9,4,7),(0x386e5,4,8),(0x38770,4,9),(0x38522,4,10),(0x38679,4,11),(0x389e9,4,12),(0x1c505,5,5),(0x38573,5,6),(0x38737,5,7),(0x3877d,5,8),(0x3895a,5,9),(0x387d8,5,10),(0x387fd,5,11),(0x38793,5,12),(0x1c6e7,6,6),(0x3853a,6,7),(0x38a76,6,8),(0x38603,6,9),(0x38725,6,10),(0x38800,6,11),(0x38a56,6,12),(0x11c24a2,6,29),(0x1c791,7,7),(0x3806c,7,8),(0x38a19,7,9),(0x385ef,7,10),(0x38934,7,11),(0x3897c,7,12),(0x1c8b9,8,8),(0x386b9,8,9),(0x38a39,8,10),(0x38a10,8,11),(0x38910,8,12),(0x1c4a4,9,9),(0x3895c,9,10),(0x3876d,9,11),(0x38633,9,12),(0x1c43f,10,10),(0x38aeb,10,11),(0x38a35,10,12),(0x1c3a3,11,11),(0x38524,11,12),(0x1c23c,12,12),(0xfbca18,12,43),(0x45dde9,13,43),(0x2bf414b,13,50),(0x140c4d30,18,45),(0xa734656,22,45),(0x3d953c1,23,45),(0x13210947,24,49),(0x1d99d8c,25,32),(0x5f12808,25,44),(0xb3ed76e,25,52),(0xc82d682,25,54),(0x1106623a,26,45),(0x3aeab38,29,39),(0x880bd6,29,43),(0x1db686e7,29,52),(0x4ef2ba6,29,53),(0xddad5bf,29,55),(0xe2d0938,31,45),(0x5f81ff24,34,53),(0x5a690ae4,35,55),(0x2aee65f,36,43),(0x6867ee19,36,45),(0x48c92cf4,36,46),(0xaa6ae0c,36,47),(0x1f5eeb95,36,52),(0xea073f,36,53),(0x83ee066,36,56),(0x166d7dd,38,50),(0x182a279,39,53),(0x1c087c,40,43),(0x980373,40,46),(0x42e00d,40,50),(0x136bfe6,43,44),(0x36cce0,43,45),(0x332263e,43,49),(0x19272f,43,52),(0x64bd976,44,47),(0x5158c7d3,44,50),(0x15bf4c03,44,53),(0x2d8f8467,45,47),(0x3f5dbdf5,45,51),(0x33e0955d,45,52),(0x429da5f7,45,53),(0xcc0e34e,45,55),(0x6f11992,46,53),(0x2d04f307,47,49),(0x56879d9,49,52),(0x1a345aa6,49,54),(0xa2fba6,49,55),(0x1d5f99,50,53),(0x92aed41,50,55),(0xa809469,52,53),(0x379cd0a8,52,55),(0x261bdaa7,53,56),(0x2af3efec,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17dd55,![1,-2,-2,0,-2,3,-2,0,2,2,3,-4,-4]),(0x9c376,![5,-10,-9,0,6,1,9,15,12,-16,27,-25,-40]),(0x7bbb5,![28,16,-3,0,3,-32,40,31,-27,-9,-10,-6,12]),(0x51ce6,![14,-39,-3,0,-9,14,-37,38,-40,11,-11,1,-7]),(0x9ef534c,![1,-1,-1,0,4,1,0,-2,0,-1,-2,-1,0]),(0x136c32,![11,-12,-10,0,40,13,3,-17,-4,-13,-23,-13,4]),(0x1afb0,![2,-7,14,0,4,-9,1,-17,-13,-9,-15,21,40]),(0x1da8ce,![17,29,1,0,-22,-40,35,18,-4,6,15,1,9]),(0x136fc1,![22,6,-20,0,19,6,-5,12,-40,14,-9,-11,4]),(0x2688d07,![0,2,-2,0,0,1,4,2,0,0,2,-2,-4]),(0x128738,![38,-12,13,0,-14,-40,5,32,-18,-19,-1,4,4])]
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
theorem conclusion : AffineWireTree.Solves t1481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1481

namespace W113Vega13.C08.N1483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1cba24fb55ddd2469c6,0x110010000112,[.raw 2 0x35f7fd7 23 0x133021e371935012b02210a1d02170c140c1232033c13]⟩,⟨2,0x279c4ba3bd0bdb56ae4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x976e206bc5aca8eb50,0x1000110121100,[.raw 2 0x1fd775f 21 0x2d383235022b0221021928181410020f6911013602]⟩,⟨2,0x9c123f86f34de72d2c,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x1167e0aeee12ef67d74,0x121101010001,[.raw 2 0x375ddfd 35 0x7d37643501e134022b012806260a2001dc1d14181e141e12320c01fa0303a91b012d02]⟩,⟨2,0xa0d1fcf2b0234d3590,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xab11185156adf72cca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x138ebd65040f9fde5c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xcc8c2dbfdc4d0829b2,0x1000120111100,[.raw 2 0x1fdf55f 21 0x2d383235022b0221021928181410020f6911013102]⟩,⟨2,0x1e6aea5d7d70bc62ed6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e107d8cfa665d8c1be,0x120001010011,[.raw 2 0x37fddf5 35 0x138027d37643501e134022b012806260a20321d141801c8141e12320c01fa0303a91b]⟩,⟨2,0x1f5ab4b72812f74c7d0,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x28853cb8c90b94d3c0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0x10a403b37a505e528ce,0x110110201110,[.raw 2 0x35d7f57 23 0xf330a2c0a27041e021d021c021a021808102313013702]⟩,⟨2,0xabaec50ebc52a9eafe,0x1000100111102,[.raw 2 0x1fdf55f 14 0x137012f012e022402030a013102]⟩,⟨2,0xe932ed8774e7ee432,0x110110201100,[.raw 2 0x35d7f5f 27 0x53546342d2e142c02280f270220101e141406107d150137020104]⟩,⟨2,0x3026386ab572d5561c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x137020f330a2c0a27041e021d021c021a021808102313]⟩,⟨2,0x27b5bf959db4b399ac,0x1000100110102,[.raw 2 0x1fdf5df 14 0x137012f012e0224080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1483.length) := [(0x238f70b5ad256605b10,1,17),(0xddf91b8e0029f86c2,1,38),(0x96d6f1cac6843102bd8,3,13),(0x84575e504245ac6c98,3,14),(0x702bd307c47be528acc,3,26),(0x1ffcb3c7edcfa8158b2,3,40),(0x7585f39eb74c1b3590,3,42),(0x327e91db2ec84814c4,3,43),(0x2bc9481071e3614091c,12,19),(0xe462a8e4f101ea6de4,12,43),(0x102ad6e18d6fc71344,13,43),(0x2c129172a339ce40784,13,50),(0x261ae3b80660d9b352,13,51),(0x28474a75b3bb6dac92,13,55),(0x233f201205a8fe54b8c,13,56),(0xad0791f6cca67d766c,14,14),(0x1c6673fb501ed534518,14,51),(0x42ee0838713a9b50e84,14,56),(0x18b17c84a553ef83cf8,16,36),(0xff8f13b73d068448,16,43),(0x4ae471b09df46b1d444,16,45),(0x4ca5c10fa78f8bb53da,16,46),(0x73a4a43f67e3bc3c07e,16,50),(0x6ecb43f1fa75fcda372,16,56),(0x1ae713bc19bc072b02c,17,17),(0x845f97c824043ece18,17,44),(0x21fc6d6253bcb00cfa4,17,46),(0x13d74cf3c8257ad00a0,17,53),(0x12a2cf3d98fbced7b3c,18,18),(0x207a8ebf192d6fed69a,18,46),(0x48c2b6416bc81ca3536,18,56),(0xa9542a8c786a47d9ba,20,52),(0x386a71cf362289895b0,21,49),(0x8762123d93f7d43cc0,22,49),(0x114465894eb55cb84ee,23,53),(0x199adcd371e5367543c,24,25),(0x7e148198edbf4ff42,24,43),(0x761d38968063330702,24,46),(0x393c899dcd518ade85a,24,51),(0x6ae90ae03a32b899d18,24,52),(0x650707421ed11150f9e,24,53),(0x38e58122aea23cd5e8,25,25),(0x47e297475b92bba480,25,43),(0x22fd179c3d88a25024e,26,53),(0x1d34281c8f2f3d7d168,27,52),(0x4c548c8433195e55e9a,27,53),(0x5fbcc05e7282d7366de,27,56),(0x451bb15bc7226c8048,28,53),(0x4f99d4bdaee2ff47df8,29,44),(0xd8ac39061435dad1ea,29,46),(0x2ad8831ba55385cdda,29,52),(0x1effd7ffab89d64e190,29,56),(0x6449c868efb17b3c40,30,53),(0x1f09aa9e39ba78dd8a,31,45),(0xccc690260774bdf3e2,31,52),(0x39c799425412bbefeda,31,56),(0x8fefd22af297bffada4,32,36),(0x52e0f8bd2af79b01b6,33,44),(0xf52470dc8285cc1310,36,43),(0x22c04791a66479c1e22,36,45),(0xb6df14c4bbb292c84,38,51),(0x13f60c7276ce033b1a,38,53),(0x420e65fb23c6e018bba,39,39),(0x3669a436b6ad57eb93,40,55),(0xe14e03f919a85281c,40,56),(0x462edd3e7a426cee2,41,53),(0x406479517ed7d83224,41,55),(0x16b54bb3e937ce6889,42,53),(0x12b5ef29add936c1194,43,44),(0x952b6fe62a4d6dbc07,43,52),(0xda4660d92b6c310965,43,56),(0xa4bd18964ad387510cf,44,50),(0x27c1bba532c2999b14e,44,55),(0x36bb9a148e5c3990b63,47,52)]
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
theorem conclusion : AffineWireTree.Solves t1483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1483

namespace W113Vega13.C08.N1485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10146f4fc6a4ac4da,0x110010001112,[.raw 2 0x35f7f57 27 0x13901380133064b371935012b012a3224141d0a180a140a126413]⟩,⟨2,0x3b9b8d75a261f9916,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013602]⟩,⟨2,0x2f086e95341da2a5c,0x110010000112,[.raw 2 0x35f7fd7 25 0x13302193919381e371935012b02210a1d02170c140c123c15]⟩,⟨2,0x50a9b9d98090555de,0x1000110121100,[.raw 2 0x1fd775f 28 0x46353c2e3c2d032b7824022102200219381806101a0d01cd17013602]⟩,⟨2,0x68e9f0de1095115aa,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x155ec49ec6ae61814,0x110201010011,[.raw 2 0x35fddf5 27 0xa39053705330532052e052d322402200c1d0219040d2d17013802]⟩,⟨2,0x6c045c179295668ca,0x112001010011,[.raw 2 0x35fddf5 6 0x13602013802]⟩,⟨2,0x1ad51546f61696f98,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xc9263ca24ddc9ff0,0x1000120111100,[.raw 2 0x1fdf55f 28 0x46353c2e3c2d032b7824022102200219381806101a0d01cd17013102]⟩,⟨2,0x6aea5be696a6186e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x31a7d83e7410159ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2c9b209b125764098,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xfb6d844fe2397fd2,0x1000100111102,[.raw 2 0x1fdf55f 16 0x13901380137012f012e02240c013102]⟩,⟨2,0x4364abb9c4da9958a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x496f5b07e5a87da78,0x121101010001,[.raw 2 0x375ddfd 34 0x643902933801af37323501e134022b052807261e211420028e1d640c04bf19012d02]⟩,⟨2,0x3ef5a770ae2545182,0x110110201100,[.raw 2 0x35d7f5f 27 0x5382334142e0a2c01280a270220081e0814041041150137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1485.length) := [(0x10812a6e3ced5c194,1,13),(0x19264bdc4ea969f64,12,19),(0x135ece703d025a061e,13,51),(0x4ac89bcc9eb8e6c44,13,55),(0xb32b7fa2898b9389e,13,57),(0x2f6357f5c91ad85a8,14,14),(0x273f9ad77e6580c7a,14,53),(0x55968a867b94336a,15,57),(0xb97a6be7db562e95a,16,45),(0xd17fc2f238687bdca,16,46),(0x13690fc840c5fc1610,16,50),(0x6f8cf800f0cd573c4,16,55),(0x50366903f715bf6a8,16,57),(0xa87e72e3911a4b194,17,46),(0x3aad6471e05ea8f00,17,53),(0x5407d2eb3db39b946,17,57),(0x46b099c8ba099152e,18,46),(0xbbf0f7c39e901c524,18,57),(0x4f2d09f3d84ff3bc8,19,46),(0x8e2643f932b8d555c,19,55),(0x469128f32e7ba0bfc,20,52),(0x41ddb66e4f4220da2,20,53),(0x211782f661716f214,21,53),(0x20c6986d050ec1f04,24,25),(0x4812bc92408cf0,24,43),(0x2e8d57f689a2f3968,24,52),(0x4a482e4f4e6d34bcc,24,53),(0x435da82c93ffee918,24,55),(0x1e814f850f8b3ed2e4,24,56),(0x50eb09c00a127f6a8,24,57),(0x5e405dbf275fdcec,25,25),(0x10f91a86b2f39c65c,25,43),(0x1aa4f49ad74791be6,25,45),(0x4e6438989dfdf8858,25,47),(0x37bc4b71568bea7d0,25,53),(0x13f8687228a5ca4810,25,56),(0x122cbc568306c51658,26,53),(0x12cc4d2dd5972b6ad0,26,57),(0x61b747499a9451ff8,27,53),(0x100461abd8ee05fda,27,57),(0x1130fcf8755ae9b536,29,44),(0x6ff4ff9b537a361f0,29,55),(0x6d7566334b9997e8a,30,53),(0xfe5f12f56122eeb58,32,36),(0x29785770fd8b50a62,33,52),(0x19bae88b82861fe9a,36,43),(0x56982c10198f11e08,36,45),(0x1ad3c87a44b7ea72ca,36,46),(0x1b78619d52fc9632b4,36,50),(0x153034c6c57870e8,38,51),(0x15a0f927888c36be9,38,52),(0x14a55e6e60bb6cdc5,38,53),(0x1dfb7a94d8da79f960,39,39),(0x3751a32f4a14b7985,39,44),(0x36cdd4af377d20dc2,39,45),(0x1b42500888210a2b7f,39,49),(0x12c6bb7699f5314f7b,39,52),(0x2fc11d20214f4e57c,40,57),(0x13d89c4ae7c4daab4,41,55),(0x1eac1be4e33aa26e,41,57),(0x1993ab27d1886f26a,42,57),(0x245612dbae26b7416,43,44),(0x130d940b3a5682e5b,43,45),(0x27e1bd5df5589e5d8,43,52),(0xa43d3a7329f2ed20,43,56),(0x331b9148d78b310bb,44,44),(0x19aa03b19ffe4776a8,44,50),(0x18534a8e530412ebca,44,55),(0x82435bfc2239fa9f5,45,52),(0x20ba7f5ea02a7ad72f,45,56),(0x49c7d57dd6b41cff8,46,46),(0xbf1a0883157d9e44c,47,49),(0xf1f75ebb7e83952d,47,52),(0x1a199c2e39af329d26,49,55),(0xd17533857fbf14c55,52,52),(0x1ef93919927a646be5,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1485

namespace W113Vega13.C08.N1487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f47f,0x110010001112,[.raw 2 0x35f7f57 27 0x133020304193a19394b373235022b012a01281e1d0a140a127d15]⟩,⟨2,28153,0x110010000112,[.raw 2 0x35f7fd7 23 0x133021e371935012b02210a1d02170c140c1232033c13]⟩,⟨2,0x1d414,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,7545,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,63929,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013602]⟩,⟨2,37480,0x1001210101100,[.raw 2 0x1f7775f 8 0x138020136022404]⟩,⟨2,22904,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,37492,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x25342,0x1000120111100,[.raw 2 0x1fdf55f 28 0x53a2d35232e232d022b4624021e22180210020f100d018217013102]⟩,⟨2,61227,0x110201010011,[.raw 2 0x35fddf5 8 0x136022404013802]⟩,⟨2,0x18b82,0x112001010011,[.raw 2 0x35fddf5 6 0x13602013802]⟩,⟨2,90568,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,3835,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,23365,0x1020010101110,[.raw 2 0x1ff7757 35 0x12d0201af3801af37323501e134022b052807261e211420028e1d640c01c80304bf19]⟩,⟨2,22339,0x121101010001,[.raw 2 0x375ddfd 35 0x1af3801af37323501e134022b052807261e211420028e1d640c01c80304bf19012d02]⟩,⟨2,99573,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x137020f330a2c0a27041e021d021c021a021808102313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1487.length) := [(4985,0,0),(10256,0,1),(9598,0,2),(9795,0,3),(9495,0,4),(9669,0,5),(10230,0,6),(9662,0,7),(9735,0,8),(9817,0,9),(10234,0,10),(9988,0,11),(9936,0,12),(5081,1,1),(9178,1,2),(9791,1,3),(9489,1,4),(9417,1,5),(9894,1,6),(10216,1,7),(10093,1,8),(10271,1,9),(10596,1,10),(9084,1,11),(9626,1,12),(14059,1,38),(0xfbe60,1,45),(0x2a434,1,52),(4750,2,2),(9826,2,3),(10049,2,4),(10299,2,5),(9380,2,6),(9810,2,7),(10184,2,8),(9614,2,9),(10144,2,10),(9400,2,11),(9292,2,12),(0x11f350,3,3),(9794,3,4),(9815,3,5),(9799,3,6),(9791,3,7),(9803,3,8),(9816,3,9),(9821,3,10),(9845,3,11),(0x63e0eb,3,12),(0x10e66b,3,13),(0xc63ce,3,32),(0x17b2bd,3,36),(24030,3,40),(88316,3,43),(0x3ce76c,3,44),(0x93f1a,3,45),(0x21d750,3,52),(0x1750c0,3,53),(0x5532d,3,55),(4945,4,4),(10166,4,5),(9865,4,6),(9567,4,7),(9984,4,8),(9388,4,9),(9625,4,10),(10115,4,11),(9761,4,12),(4783,5,5),(9407,5,6),(10569,5,7),(10049,5,8),(9927,5,9),(8917,5,10),(9313,5,11),(9825,5,12),(4794,6,6),(10360,6,7),(9955,6,8),(10441,6,9),(10112,6,10),(8944,6,11),(9622,6,12),(0x56dc3,6,49),(0x88c1d,6,52),(4068,7,7),(8978,7,8),(9142,7,9),(10340,7,10),(11520,7,11),(10156,7,12),(4387,8,8),(9770,8,9),(9463,8,10),(11021,8,11),(10374,8,12),(4746,9,9),(10403,9,10),(10495,9,11),(9876,9,12),(4653,10,10),(9820,10,11),(10342,10,12),(3799,11,11),(9048,11,12),(0x87614,11,52),(4676,12,12),(82612,12,39),(26008,12,43),(0x7779d,12,46),(0x1c7bac,12,55),(0x14245f,12,58),(0x26c31,13,45),(0x71085,13,52),(0x81c67,13,55),(0x58234,13,58),(0x237af,14,45),(57359,16,45),(64482,16,55),(0x192f1,18,52),(37687,20,44),(0x4db9c,20,45),(0x5db35,24,45),(97734,24,53),(0x5b480,25,55),(0x112ccf,29,36),(0x64811,29,44),(0x35afe,29,45),(0x55890,29,46),(0x31928,29,58),(0x820a6,31,45),(0x29b95,32,44),(0x315aa,33,52),(4557,36,39),(0x41bc1,36,47),(0x170a4d,36,52),(0x2aa963,36,54),(0x21a55f,36,55),(0x249846,36,58),(7416,38,45),(2581,38,58),(0xbe411,39,53),(17910,43,53),(15726,43,56),(0x76843,44,47),(0x9b5d5,44,52),(0x59881,44,53),(0x107b96,44,55),(0x3ad2b,44,56),(0x17aa5e,44,58),(0x14c862,45,51),(0xa5133,45,58),(0x83a27,46,58),(0x1f6b65,49,54),(0x57873,49,55),(0x37c7e,52,53),(0x3f5d7,52,58),(0x3117b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(572,![4,-17,-21,0,5,2,-18,20,20,10,18,-40,-21]),(129,![4,-12,-9,0,-16,18,2,-40,6,-8,34,4,2]),(1204,![27,40,-19,0,-20,-30,18,5,-13,28,26,-7,11]),(983,![8,1,10,0,4,-28,-8,40,11,20,-23,-32,3]),(65337,![3,-2,-3,0,4,2,-4,0,-1,-3,0,-3,-1]),(954,![14,13,0,0,9,-6,-9,-9,-40,26,-5,10,17])]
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
theorem conclusion : AffineWireTree.Solves t1487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1487

namespace W113Vega13.C08.N1488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2b6b68e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x1411d61,0x1001210101100,[.raw 2 0x1f7775f 8 0x138020136022404]⟩,⟨2,0x217acee,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802013602]⟩,⟨2,0x4714eb1,0x110010001112,[.raw 2 0x35f7f57 33 0x1330203044b3902c53701af35092b022a0229019624641d46143212141103f417]⟩,⟨2,0x2c0d5fa,0x1001010101102,[.raw 2 0x1f7775f 14 0x138013701330203080136022404]⟩,⟨2,0x6cdb39b,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x3962ee6,0x110010000112,[.raw 2 0x35f7fd7 23 0x133021e371935012b02210a1d02170c140c1232033c13]⟩,⟨2,0x10503f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x607bbd3,0x110201010011,[.raw 2 0x35fddf5 8 0x136022404013802]⟩,⟨2,0x8e8baa3,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0x138aef6,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x1d70bfd,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x695f69c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x46353c2e3c2d032b7824022102200219381806101a0d01cd17013102]⟩,⟨2,0x721b59d,0x112001010011,[.raw 2 0x35fddf5 6 0x13602013802]⟩,⟨2,0x3f941,0x121101010001,[.raw 2 0x375ddfd 28 0x323a4b3819371934022b012801260a211420461d640c01af17012d02]⟩,⟨2,0x3346722,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x137020f330a2c0a27041e021d021c021a021808102313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1488.length) := [(0xd18db,0,0),(0x1a32a3,0,1),(0x1a3460,0,2),(0x1a3288,0,3),(0x1a3475,0,4),(0x1a33b6,0,5),(0x1a30d7,0,6),(0x1a2ef9,0,7),(0x1a3290,0,8),(0x1a2ff2,0,9),(0x1a31f8,0,10),(0x1a3528,0,11),(0x1a33a5,0,12),(0xd1a84,1,1),(0x1a345d,1,2),(0x1a3273,1,3),(0x1a311e,1,4),(0x1a3127,1,5),(0x1a34ca,1,6),(0x1a30e8,1,7),(0x1a3401,1,8),(0x1a31e1,1,9),(0x1a3207,1,10),(0x1a3405,1,11),(0x9940be7e,1,12),(0x783194c,1,32),(0x6bd7d8,1,38),(0xa0811589,1,54),(0xb2c2ad,1,58),(0xd1a78,2,2),(0x1a328b,2,3),(0x1a32d1,2,4),(0x1a319e,2,5),(0x1a3547,2,6),(0x1a3127,2,7),(0x1a2c14,2,8),(0x1a3438,2,9),(0x1a3008,2,10),(0x1a361e,2,11),(0x1a36a9,2,12),(0xd1955,3,3),(0x1a329a,3,4),(0x1a3299,3,5),(0x1a32a0,3,6),(0x1a3299,3,7),(0x1a329f,3,8),(0x1a32c2,3,9),(0x1a32a5,3,10),(0x1a32ab,3,11),(0xc011e269,3,12),(0x320158e2,3,13),(0x57f44f4,3,18),(0x31d684f3,3,32),(0x5af506fc,3,36),(0x4593e02,3,40),(0x38debdd,3,43),(0x71d87c71,3,44),(0x3d16f6be,3,52),(0x382c95c2,3,55),(0x60cc1805,3,58),(0xd1b13,4,4),(0x1a32d9,4,5),(0x1a2f26,4,6),(0x1a3210,4,7),(0x1a3119,4,8),(0x1a311f,4,9),(0x1a30b5,4,10),(0x1a30fb,4,11),(0x1a341c,4,12),(0xd194d,5,5),(0x1a307b,5,6),(0x1a33eb,5,7),(0x1a32b0,5,8),(0x1a3256,5,9),(0x1a3300,5,10),(0x1a3186,5,11),(0x1a312f,5,12),(0xd1b21,6,6),(0x1a324a,6,7),(0x1a35a9,6,8),(0x1a31e7,6,9),(0x1a332b,6,10),(0x1a3553,6,11),(0x1a3278,6,12),(0xd1ad0,7,7),(0x1a3791,7,8),(0x1a323b,7,9),(0x1a347f,7,10),(0x1a2ff1,7,11),(0x1a2c90,7,12),(0xd1acf,8,8),(0x1a372a,8,9),(0x1a34f4,8,10),(0x1a2a8e,8,11),(0x1a3139,8,12),(0xd1844,9,9),(0x1a3462,9,10),(0x1a3408,9,11),(0x1a2fb9,9,12),(0xd1a3c,10,10),(0x1a302c,10,11),(0x1a30e3,10,12),(0xd1caf,11,11),(0x1a37cf,11,12),(0xd1b89,12,12),(0x1ce1688b,12,46),(0x507dea3d,12,55),(0x4dcac24,13,45),(0x16ccdf34,13,52),(0x166ba20e,13,55),(0xbd3221,15,45),(0x73a6a3,16,43),(0x96eac45,16,55),(0xdafd006,24,45),(0xb8d1597,24,53),(0x5236ab7,25,52),(0x1750be94,25,55),(0x13b3bf3,27,45),(0x16eff5fc,29,36),(0xe4e186,29,45),(0x11aa5e52,29,52),(0x7c33c5e,29,53),(0x47e83d2a,31,45),(0xa8b212c,33,36),(0x5789a82,36,43),(0x255c0c4a,36,46),(0x596d0dce,36,50),(0x1f7bc6f4,36,54),(0x7aa2e67e,36,55),(0x37188a,38,45),(0x365964,39,45),(0xab1bdd,43,46),(0x39b651,43,52),(0x2cd3b,43,53),(0x8ba506,43,56),(0x1c04c8b,43,58),(0x5e5f8fb,44,47),(0x2583f1dd,44,50),(0xcd8ad43,44,52),(0x44026bcf,44,55),(0x35121caa,45,45),(0x4429120,45,47),(0x82a6c00,45,48),(0x2fc446d6,45,51),(0x3f72caf1,45,57),(0x136ffae3,46,46),(0x32d91d8a,46,53),(0x27331f6d,47,53),(0xc4d299e,47,58),(0x4791af21,50,58),(0x570fbe36,51,54),(0x144712f2,52,53),(0x14700533,53,54),(0xe88b96d,54,57),(0x2201916f,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x51c8f,![5,20,40,0,-5,-22,23,-22,-20,-5,-19,36,36]),(0xad956,![18,-27,7,0,39,6,-40,-9,-30,-8,-21,-9,15]),(0xc6374,![2,-17,4,0,2,-4,5,40,-9,7,-17,-19,-17]),(79438,![40,24,-5,0,28,-10,-5,-2,-13,-14,-33,-24,39]),(0x666e0,![8,-14,40,0,-6,-27,-24,3,32,-35,-10,13,-3]),(0xb63eb,![9,-5,15,0,-2,6,-4,-13,-38,-5,-9,40,7]),(0x27b62f5,![1,0,-4,0,3,3,-3,-4,-1,0,2,-2,2]),(0xc07ee,![39,-4,-14,0,6,-12,8,37,-40,24,-25,-34,22]),(0x199163,![18,40,-11,0,-4,-20,6,-6,-4,-2,22,7,-3])]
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
theorem conclusion : AffineWireTree.Solves t1488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1488

namespace W113Vega13.C08.N1492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3525e790ae36068e0b8d2,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xd18eed44bf5cd90a1ca6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x30fa6712518608dc6046c,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x100e614d915fd2d45cc50,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x862e6e006d78258e5958,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x453291c57cbc144914b8,0x111021000011,[.raw 2 0x357dff5 27 0x13102193719361934192d012b012664240a191e180a1132066417]⟩,⟨2,0x1b45fe4f08c1c7e9f026,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x936c223d4ba445633492,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0xec0dcd2bf9ce99c1acb4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xacc02bdb67aa6869c618,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193719361934192d012b012664240a191e180a1132066417013102]⟩,⟨2,0x11b733e7340b63fe9bc64,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x526ca131d35a5e3a6e84,0x110011000201,[.raw 2 0x35f5ffd 12 0x1340206040137012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1492.length) := [(0xd1139dad733541d7ac02,3,40),(0x1814b5e0b342308212460,6,13),(0x2a7d20145a03eeac63e00,6,26),(0xb689aeb08bb1a53310e18,6,27),(0x159067c044f0fb802cd9c,6,33),(0xdd47b9e5cdf5a61de528,6,38),(0xd78d35fa9ac201ff6042,6,41),(0x3df25d0c2aebdff92542,6,43),(0x2387abda263729c6e0848,12,17),(0xda0996477a9388f965994,12,55),(0x1b72b6875b4cc35a3d220,13,50),(0x4db06194ad8b87883db34,13,54),(0xe0c0246c42f70c5fbd6a,13,55),(0x11604ea7df50a7c33f874,14,14),(0x196b951dea3a082847fe,14,47),(0x133948be943632717ea06,14,54),(0x389f41d849c58305662e,15,54),(0x384f5844e8bdb42eacc8,17,17),(0x468e5325d9c9043491f7c,17,55),(0x12196115950014b93daa4,18,18),(0x3522f2df57cbfd57f1818,18,44),(0xa688c19357e5288e90c4,18,55),(0x45c2a18accbb1474f998,20,21),(0x479c4b3d1e5c56907800,20,25),(0x7f501ed8188ca77a311e,20,52),(0x32ac82441ab1945a18ae6,20,54),(0xe6283c5c9b480e2edbe8,20,56),(0x38cb35da13b490333800,21,25),(0x211d1424bb37c53e945d0,21,54),(0x786abf31fcb23246fcc,22,25),(0x2b0ac4e7c6d41daa0fa1a,22,56),(0x20ec67771a70c6c280c,23,43),(0x17a15634cb5c966e800a0,24,24),(0x22d163f145ebd6bfe0e78,24,25),(0x815359e920598388f72a4,24,52),(0xa929a6c46de6e22fbc8,25,27),(0xa9f54a0caeb0cca8bc,25,28),(0x5eeaa8f42ab56eeabc0,25,32),(0x30ad5b6bccc5ebdd704,25,42),(0x3a00fa6a9f370aca5d40,25,43),(0x166c55c67297003450514,25,47),(0x1d4d1d6a88bb193fb8db0,25,50),(0xf469d85f1e2d8256fae,25,52),(0x2fadce25312782e8e83ac,26,36),(0x24dfb761db9b7e93c9c42,27,54),(0xb572d5e6ace75cd138de,28,45),(0xae574342979547e2467c,29,35),(0x3cba82087b994cf146cba,29,45),(0x3328872032e14034e1e16,29,50),(0x15806d2624bd4e3860ef0,29,55),(0xb2d3a190db150cf5db5a,29,56),(0x541b23044272c84f81304,30,36),(0xd7639874165dba80d88,31,36),(0x4c2b8fd134e532b1ea34,31,47),(0x19f44abfbbd612029290,31,54),(0x9b7fa0c85f2a1c1fd04,32,56),(0x363b23b6b02d92827dada,33,54),(0x8b3e08adea9d26aacde,33,56),(0x20f7e9e66f0d9165b84,35,40),(0x33e86b15168dbdbc2930,36,42),(0x12ddcda478201e454aa7a,36,43),(0xd57ffd9c17ad77a87fb50,36,51),(0x87882b1b61c6434087774,36,55),(0x7702e524c48cc077f36d,37,43),(0x4db916d6ea365a0ef0cf8,37,50),(0x7b001f842291740e9501,38,50),(0x58210563b8dca193ef518,39,39),(0x1845c4e47d8467254387e,39,45),(0x1637e50a66e7846bdf7f2,39,52),(0x441825e80f0c80929e5,40,43),(0x3a30042277a45b211eb3,42,54),(0x5fb1aa2ea027cad6c488,43,44),(0xc203c0150f667cc4dd11,43,54),(0xa1f8ac9f8335a1a31379c,45,45),(0x117f0ef674fdb278a9a87,49,52),(0x1b69ef28a8c7074a3b106,51,54),(0x4f6a70dd0ca9ccb0673a,52,52),(0x15c2e16f4d0bd60031008,52,54),(0x1f2e371c13d2f38868f9e,55,56),(0xa40a27bb7eb2d1d3b72e2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1492

namespace W113Vega13.C08.N1493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1d1e4c56e3b5c5ccc3cb2,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x237a13b022ee8b6336b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x11bfaad1fb470116d5e56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x3166fbc20737b774784e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x142ace4dba42ee0f71fc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x8a3297a2b436f84fcf06,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xda3f3c683f725ab9a76a,0x112001010011,[.raw 2 0x35fddf5 8 0x135020604013802]⟩,⟨2,0xa4c9a2cae57c8453e130,0x110200010011,[.raw 2 0x35ffdf5 10 0x1350224040138020604]⟩,⟨2,0x2e6cc4c22958de5da5f2,0x110201010011,[.raw 2 0x35fddf5 23 0x537053605340a240220061d02190a0c0a060f13013802]⟩,⟨2,0x9a1a7004df08fe83c470,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x3a3f5a4aee5eabcdc6f4,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x4440d78a37da50ed09d8,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x43c80232a4ebd9393dde,0x1002110101100,[.raw 2 0x1fd775f 8 0x138020135020604]⟩,⟨2,0xaf36f27a3f9635c40618,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193719361934192d012b012664240a191e180a1132066417013102]⟩,⟨2,0x13f861cde31c3feb24714,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x4b05b8c625930772ff4e,0x110001010211,[.raw 2 0x35fddf5 12 0x13701350134040608013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1493.length) := [(0x17855554413efdc056afc,3,18),(0x7e31021226f37e6719c8,3,25),(0xb86f46014991e75a1950,3,40),(0x25fd84713d91c4955e4b0,6,14),(0x3fa5ad2813b857077db9c,6,20),(0x85e0b8b52b2f2c3cc50c,6,23),(0x143aa25ed39974d2c6788,6,38),(0xe91caf3cf6af9901f018,6,42),(0xa1a75e91530f049cd70,12,14),(0x180adc0262d37f2f88cbc,12,17),(0x7cae9531653ae548cde0,12,26),(0x72efaf8adeb9608e3be56,12,50),(0xa2945c35847d38cf695a,12,53),(0x117674634af1d9457a3662,12,55),(0x438600c1f91c2ba491084,13,54),(0x15aa0f0420e7a5d67895e,13,55),(0x110840612b6a09d431f78,14,14),(0x172040074ad40afc6645a,14,54),(0x18d3b92992a713fed9be6,15,54),(0x180e7fc5cb0a70f01be2,16,54),(0x307b2322f0c51a8b59680,17,55),(0x65a313b4f8e269ab6948,18,35),(0x68ea97e4f714ad00922,18,43),(0x269578dffada96a906250,18,44),(0xb4b8a63a939d094d2,18,53),(0x11cbcf1b01bf3cf83858c,18,55),(0x3e78ca7b6a630c2e8958,19,55),(0x65d186723f09c6c89f1c,20,52),(0x2f245696f7a800b27a718,20,56),(0x2738658e3ff0f527a569a,21,54),(0xd73557718e511ae245da,22,45),(0x86251edf94c60b101296,22,54),(0x28f8b8c14ade634442ec,23,25),(0xb507b92d505bba154c1c,24,25),(0x4088dae6e5f9460fa2f98,24,52),(0x1b4c38bdb6ff3f72d4d6c,24,56),(0x6e5f347fa813f72a355c,25,29),(0x21609ddfc36f74c6810c,25,43),(0x22bd09966c1005afb4ea0,25,47),(0x8ba237b22f34ff5103bc,25,55),(0x3a52432c009975fcc3fe8,26,36),(0x2229828414ea3b1420954,27,36),(0x7683ed6e769289c4944,29,43),(0x3eff62c1f94373999e758,29,50),(0xc430e7417246cf168ce8,29,52),(0x11c0f6ae2670562af93e2,29,54),(0x2f6f928df17be28416d30,29,56),(0x1404700c5cea0188917c,32,32),(0x73ec1e7caf5bd71a416c,32,35),(0x359197872863dde05c0,32,46),(0x4c5d6d3908a659ceb19a,32,50),(0xa9dbae38b6259ee84d60,32,55),(0x330a29129647ba3f7e798,33,54),(0x5d789040f59437ea7f5a,35,43),(0x214c4bdb1286ccf26bb10,36,39),(0x12f486db550dce88dd874,36,43),(0x7720bd7ff867671e029f8,36,46),(0x55017f8eb310583d5a326,36,48),(0x89f509957ccbc8b63f76,36,51),(0x26809dceb0e3d02bb93e,37,43),(0x129e554e38b5cc960a104,37,55),(0x514f42f72d81ee22baa,38,50),(0x64f49f6118b0200e7b100,39,39),(0x6692d03f8aed20e2d5b95,39,45),(0x3f91029fc141e20c437b,39,52),(0x3e8726543f12cf9b86e,40,43),(0x278a9d4ede93cec964ca,40,50),(0x7ccf6f2378e21a1374e,40,54),(0xc99f8b93b650ea10069,42,54),(0x795e3ef5be95d40ef84b,43,44),(0x2f140356faa414c641a2,43,45),(0x237366e7cdc84ad45cdc,43,54),(0x75ceab3ae92277041df45,45,50),(0x17fad98a5eafab2e66347,47,47),(0x49065adfeb93e6743e9d1,47,54),(0x5c2b46b20e083050f47b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1493

namespace W113Vega13.C08.N1495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x13ebc14aa4c9fe0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x2b01724b66da48,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x6c3e045d2f92c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x36decde5fecab8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1583c0262885578,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x414ea6ba70b9f8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x45694357f7af28,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2a7cb8d3fb2e20,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1495.length) := [(0x1616c189ecbf3b0,1,17),(0x19e8bffe7d80640,3,18),(0x1dba5dce47b0e50,3,20),(0x77e53244cee950,3,29),(0x180e2d57e22ea80,6,13),(0xc7f425cd5bc480,6,20),(0x20715c3feb40a10,6,24),(0x66d200a5db80d30,6,27),(0x22c4239dcc5f18,6,38),(0x1a62a20283f1a0,6,43),(0x1998b05ba8a81b8,6,47),(0xab274f80a0be80,12,17),(0x7feb89977e6670,12,43),(0x14d4c45d994868,13,25),(0x199ad16cdc3ed5e,13,54),(0x23c3c3c4af1b70,14,24),(0x2b602aa60f0828,14,25),(0x14b922deceebe40,14,47),(0xe5e26ecb7de80,16,36),(0x13309626f2c8058,16,50),(0x557879df53f8f0,17,17),(0x59fba1a02b948,17,25),(0xa625a1642bc9c0,18,18),(0xe945f4e111f660,18,44),(0x1c0abc6b4ee4948,18,45),(0x82f897e1b45fb0,18,56),(0x65c1d2a01f6d10,20,25),(0xc584711de61f8,20,43),(0x110ff83d206448,21,25),(0xb2daa9b718030a,21,54),(0x15ea6e3c0b4b248,21,56),(0x1faf2e9a976c00,22,44),(0x126f6cb949da5c0,22,56),(0x140c3f2123e670,23,25),(0x32895c1eb6b1c0,24,24),(0x145e4eb05dfc408,24,25),(0x44db268d20e6e08,24,52),(0x118f236c63bb10,25,29),(0x6cc14cf77e3958,25,33),(0x1b5e2db4a0a30,25,38),(0xe6cabda1992fc,25,42),(0x17506893a49308,25,43),(0x1d37baca3dad4a0,26,36),(0x1e4c6d7c3e2b380,27,54),(0x319ea2d283f50,29,43),(0x186556c06729558,29,50),(0x8702b40f9d1208,30,50),(0x112d1abc195928,31,52),(0x9c41124182aa9c,31,54),(0x3eeeb073822d68,32,45),(0x242063739bf71a,33,54),(0xe19613a3c081e8,35,56),(0x813b2b21f6848,36,42),(0x9a777f5b3c5e00,36,43),(0x42e345da62177c0,36,45),(0x2a2e8ca87e51fc0,36,46),(0x10ac565f369f210,36,50),(0xbf2c733acd5e30,36,51),(0x23d0dd8ed4fc,37,43),(0x8633af211d5a08,37,50),(0x362bbf60b89ee0,38,50),(0xaaa053bf213d2,38,54),(0x18a85af9921b2e0,39,39),(0xac9526ccb5702c,39,45),(0x14608e4048b5c99,39,54),(0x31c093d1473fd38,39,55),(0x203e60256a2aa0,41,50),(0xe7da00c0f8a10,41,54),(0x4ff09cf59025b8,43,44),(0x281ef2e6292c8,43,49),(0x34606be3cd9e19,43,54),(0x434cdbe85dd21c,43,55),(0x2b50f7488489c0c,45,45),(0x18822a647170298,45,56),(0x185040e93ee68ae,47,54),(0x80aaf7e3068ba8,47,55),(0x2dbdca8afce320,48,52),(0x14b4932fe99efa,48,54),(0xc68ad802718b04,50,56),(0x2af0c2d63f5ee4,51,52),(0xac418b6651d5b7,51,54),(0x2077eb8a8d414b5,54,56),(0x6ae7e289937cb8,55,55),(0x5a006aef98fa328,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1495

namespace W113Vega13.C08.N1496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6c677c9f0745f768f4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x3a9ec7bebfa028f4a0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x2303a9e863f9faa9f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x676a24c483c601059a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xb1e200d736b66ab86,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x8e67aa7b3a4146144,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1c3fdfb56808858fc,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x3f4c33b4688d7047a2,0x112001010011,[.raw 2 0x35fddf5 8 0x135020604013802]⟩,⟨2,0x56ed4e76a9d24ddee4,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013802]⟩,⟨2,0x20d7acd35c0e84d568,0x1002110101100,[.raw 2 0x1fd775f 8 0x138020135020604]⟩,⟨2,0x25bbba3ceabc7fca2c,0x1001010111002,[.raw 2 0x1f7757f 29 0xf380a37053605350f2d0a2c012b041902180212140c0a031919013202]⟩,⟨2,0x2df7cb9fc48437df0,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x56fd409f3e76d19640,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5073b213bcaeaf5ad8,0x110101000112,[.raw 2 0x35ddfd7 29 0x132020f380a37053605350f2d0a2c012b041902180212140c0a031919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1496.length) := [(0x3a44c9090c0549cee7c,1,14),(0x224c654f7b65661558,1,17),(0x40921385111c6f3e8fc,2,36),(0x8283863886c4823a678,3,12),(0x125cc72db3a98441830,3,18),(0x1104623de37ff56a,3,40),(0x162c636489615ca66c0,6,20),(0x1269971cd432919a728,6,30),(0x2ab9a0f3434d92c300,6,40),(0x228fc1b9d80d60d14c,6,41),(0x139daa436324ecaf6,6,42),(0x1c4d6ad7ed50ba42ba4,6,55),(0x325400aed966cb844b8,12,17),(0x1c66d83a3503475df4c,12,25),(0x3963920934ebebf34a,12,43),(0x13b7cf0b8185b025262,13,54),(0x4ca8a00709927fd52c,14,14),(0x77d7a38102c9576b5c,14,54),(0x30df1a6d9eecd1bd70,17,25),(0x161c307dccc0c4a5fa,17,53),(0x2796fa4839bde44c8,18,43),(0x35efbab13636a1736,18,54),(0x28cb550938a998603c,20,25),(0x560b48ee09159e1626,21,54),(0x24e64e6150fc9434c,22,25),(0x9899cc45bb795d8cd8,22,45),(0x42dee70c1cebbf5992,22,54),(0x1cd5613046c78bf2cc,23,25),(0x430a80ed23d37009d8,24,52),(0x1429851194933a69b3c,24,55),(0x10bf3e2835264652076,24,56),(0x73a365b6287065ca4,25,25),(0x7fa42269442dbd134,25,29),(0xb9056f89da4d6faa,25,38),(0xee2ea69c27547fb5c,25,43),(0x3de271ad7bf499997c,25,45),(0x2571ebf238983ba736,25,47),(0x7c2deadcf5cf8661b8,25,53),(0xf940ba982c8f69f390,26,36),(0x3995a890b562bc1874,29,35),(0x56d434cdde5ef31e2,29,43),(0x1b9c38d9b85e8483fc6,29,50),(0xdfa4de99c85303a39a,29,54),(0x6bf725c22368a9a2,29,55),(0x15341d8388c573dd3f0,29,56),(0xb57b71fd8ffd316194,31,45),(0x535b49b723ea401254,31,55),(0x9c18557ff3cc27f282,32,44),(0x5080f10e1061be234,32,46),(0x2bcf251c36847a3cd4,32,54),(0xa662cbba3478715f70,33,36),(0x43f9c10992c40e2e8c,33,54),(0x20d7164cd558a021ce,35,43),(0x2f58d54c4d09e84b6de,35,44),(0xda6cdcd0019067fd14,36,39),(0x4a984831868723d902,36,43),(0x2005510ebff7bff1076,36,46),(0x4206f9a38d44806db2c,36,50),(0x1f543969fdb0241fc1e,36,56),(0x25bbba3ceabc7fca2c,38,50),(0x97ced96c6f0d06373,39,39),(0x38041b4b773dd8fc424,39,45),(0x12c144ed3caa5f2ab1f,39,55),(0x1cf01f0c1e9cd497be,40,54),(0x29bc951f1e034c67a9,43,44),(0x1af55897496bddf8e7,43,45),(0xcd7ccd2579efd9bb0,43,53),(0x13d1817d850ea4c3f7,43,54),(0x280a5e74ce584f08db,43,55),(0x9ffc8d8f76aca61044,44,44),(0x2940b9518146efcfd06,45,46),(0xeeaa82f5e61485a9aa,45,54),(0x3916dcfd8d4a90bbf7,45,56),(0x12c2d8e529b11c8bb2f,46,46),(0x4ab224f561f83b37d5,47,54),(0x1101e7cecb7078fcdcd,47,55),(0x147ab0486fd3dc8a037,50,51),(0x82bc65ccce0e7e4d13,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1496

namespace W113Vega13.C08.N1500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7841922b159b8106a27c4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0x3ca77938878f09b67cd0,0x1201001010011,[.raw 2 0x1f7ddf5 21 0x139022334192e052d0a2c01280a240a1e0c143c11]⟩,⟨2,0x4202d7eb5f3f00f284334,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x71ff3e7e9085e2a8a724,0x110001021011,[.raw 2 0x35fdf75 21 0x1380137012c0605360534021d0219041802100a0d]⟩,⟨2,0x4b1f8f1c64001aff525a,0x1101001020011,[.raw 2 0x177dff5 11 0x13902012b192701261907]⟩,⟨2,0x5f5466b0a73c219970134,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x614422da331cec89c4de8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x2a2f3f397e8f902405c1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x2857d09193bda16f3b2b0,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x37ba1fc2fc8ae2a9e406a,0x110010000211,[.raw 2 0x35f7ff5 10 0x1330201380136012c06]⟩,⟨2,0x27f9a0e923ddc6adb5452,0x110010001211,[.raw 2 0x35f7f75 10 0x1380133012c06013602]⟩,⟨2,0x19f3f1948a3ac7016e28c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013902]⟩,⟨2,0x1561ee99b88e00cf3c0f8,0x1010010001211,[.raw 2 0x1df7f75 10 0x1380201360133012c06]⟩,⟨2,0xdb5fe6757ac3096e8ea6,0x200100111100,[.raw 2 0x3fdf55f 13 0x12e0201390138013101250209]⟩,⟨2,0x2a83f782a38c0aba1d7b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xe8d6a200dfac688a8070,0x1000120111100,[.raw 2 0x1fdf55f 30 0x193919381934192e322d192c012b01260196240a19281832067d19013102]⟩,⟨2,0x10ced1ad2980df6771292,0x1211011000011,[.raw 2 0x1d75ff5 13 0x1390138013101250209012e02]⟩,⟨2,0x10722bd94058775bafad0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1500.length) := [(0x260f4a650ab0c006b1d58,3,40),(0x8a5162f5d34a1f48d3784,6,13),(0x2a884be330407fd72966d0,6,24),(0x22a86047a531bb4acfe44c,6,27),(0xd68a327848c5f97d5eefc,6,29),(0x30115f718ae110681396,6,38),(0x4766514ffccafcf0b122,13,50),(0x8c52b081bf6d9659acea8,16,36),(0x261a1a1198d3f580bb08,16,43),(0x426d2bde52ecaf138d7d2,16,50),(0x20c5f7ba6bc2463f5158,17,45),(0xb05e80d8c26c727b9f47c,17,55),(0x10b59d3dc8c29aebff350e,17,57),(0xc778d5bd7fcfaeb6a298,18,25),(0x10526803589a35fefa2e0,18,29),(0x1f48dacde53a5c4c61db8,18,39),(0x653d14e109eaa8bc13316,18,44),(0x13b5c9716d5f593d595eb8,19,36),(0x4cbf2b3e13106a50088ba,19,55),(0x12a91fbf4f0968c5d1bc5a,20,56),(0x17d2f8a0974434f072e0,21,29),(0x6d9ad4d6cbb8c8f33765a,21,39),(0x2b74c1cfbc326d86aee2,21,44),(0x81c30e29ee83f9d323782,21,49),(0x13c0dd0777ea366435b8c,22,25),(0x115de9884d240012c0c10,23,39),(0xbb247c7f85254cef9f8c2,23,44),(0x3542fe628ab6ec9be5c16,23,49),(0x1c8f53b9985131f9e074,24,24),(0xae0d7856bc5cb120a988,24,43),(0xadb22ac1a00c3a5726e,24,52),(0xda36ecb8c304bcf604bf0,24,54),(0xe32ffda848a3f9e2076c,25,25),(0x14ea83e03708045c81b98,25,29),(0x123468195d2322c03f2a,25,40),(0x2f86b45dbb7b2eafd2aa,25,42),(0x59903f501fd708697386,25,43),(0x3eaa5a74308f96c321972,25,49),(0x3029259249f7179499a04,25,53),(0x378955ecb5038f67502c8,26,36),(0xe0c9bf47e97129a30224,26,56),(0x8e6a7d4c52056a75bcf30,29,49),(0x16442cb3be597c40aeb96,29,52),(0xa44b06ef185cfe48d347c,29,55),(0x28acdc18ce1e8f14c6a0c,31,31),(0xdf70f7cc4dcf20f7fb3e8,31,49),(0x8c3e82daae315e8c1a372,31,52),(0xfb98c1b7df2808e2ec530,32,44),(0x14a176c8d03114eae01f0,32,46),(0x43ec18852acea778dfe80,33,44),(0x66c9e2f2feb711d949afa,33,45),(0x105e07ebcd96cb0e9f7a8c,33,55),(0x115dabab831acf93a279e,36,42),(0x49ef8779f03c0465e8aa0,36,43),(0x4e9fbc8975bc82c6e9d9f0,36,46),(0x9e71e0bc1f2cff4e4cf8,38,56),(0xbc25e388fc8127b5b69a,39,40),(0x85ca88d736751813e6a0,39,42),(0x2ad3a2c12c1d662f0fda,40,43),(0xb4e4d22b2122d4c54ba8,40,50),(0x2351a3f0af2ff2bc5310,40,56),(0x1525032b79f572f832b07,41,56),(0xf32bf603c52e5ba22174,42,44),(0x1246a341c41efb0f23caa,42,55),(0x25883b2dd48208a0ec4df,43,44),(0x23ac29e95c4e1d164b03f,43,45),(0x29cf68cb989f4ef926ba8,43,49),(0x2f38b1346976b3fb816b9,43,52),(0x1eb06b4e83c288045d50b,43,56),(0x5013675159f63ad855bde,43,57),(0x305d29f8e37f1c83cb3ce,45,54),(0x1fa81ed7fc89ad57352a7,46,46),(0x1d01d9933f54eae451119,49,50),(0x290e9f5b8591473a242c3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1500

namespace W113Vega13.C08.N1501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x37040,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x19e35,0x110010000211,[.raw 2 0x35f7ff5 10 0x1330201380136012c06]⟩,⟨2,33577,0x110010001211,[.raw 2 0x35f7f75 10 0x1380133012c06013602]⟩,⟨2,49842,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,58655,0x1121001010011,[.raw 2 0x177ddf5 10 0x137020c020906013902]⟩,⟨2,0x21318,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,77016,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,59372,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53805370534052d052c14240219061802110f13013102]⟩,⟨2,61431,0x20110101100,[.raw 2 0x3fd775f 10 0x139020137020c020906]⟩,⟨2,25930,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,92154,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,2669,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,9483,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,62531,0x1020110101100,[.raw 2 0x1fd775f 10 0x139020c040137020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1501.length) := [(13181,0,0),(25892,0,1),(25704,0,2),(26008,0,3),(25857,0,4),(25973,0,5),(25742,0,6),(25666,0,7),(26054,0,8),(26110,0,9),(25884,0,10),(26266,0,11),(26528,0,12),(12970,1,1),(25909,1,2),(26020,1,3),(26013,1,4),(26119,1,5),(0xcb06c,1,6),(26009,1,7),(26098,1,8),(25846,1,9),(26025,1,10),(25918,1,11),(25786,1,12),(0x43cb2,1,17),(0x63e09,1,18),(0x27f58,1,35),(13091,2,2),(25984,2,3),(26105,2,4),(25955,2,5),(26023,2,6),(26458,2,7),(25786,2,8),(25886,2,9),(26058,2,10),(25682,2,11),(25162,2,12),(12957,3,3),(25987,3,4),(25941,3,5),(25959,3,6),(25948,3,7),(25912,3,8),(25970,3,9),(25946,3,10),(25924,3,11),(25934,3,12),(0x6fe5c,3,39),(80655,3,40),(0x1a861,3,43),(12976,4,4),(25976,4,5),(26038,4,6),(26065,4,7),(25963,4,8),(25871,4,9),(26051,4,10),(25919,4,11),(25967,4,12),(12968,5,5),(26070,5,6),(25495,5,7),(26179,5,8),(25865,5,9),(25947,5,10),(26127,5,11),(26595,5,12),(13043,6,6),(26709,6,7),(25730,6,8),(26056,6,9),(26084,6,10),(25668,6,11),(24889,6,12),(0x1d74d,6,24),(0x63f85,6,36),(0xccb89,6,45),(0x50f71,6,49),(0x84573,6,53),(12879,7,7),(25908,7,8),(26130,7,9),(25944,7,10),(26092,7,11),(26580,7,12),(13023,8,8),(25800,8,9),(25964,8,10),(25904,8,11),(25878,8,12),(13149,9,9),(25958,9,10),(26052,9,11),(25886,9,12),(12953,10,10),(25920,10,11),(26022,10,12),(12985,11,11),(25646,11,12),(12371,12,12),(0x1bb01,12,43),(0xd3c96,12,44),(0x7d001,12,50),(87507,13,50),(0x6829a,13,56),(0x25668,14,55),(38488,15,44),(3543,16,43),(87998,16,50),(0x3c278,16,56),(61454,17,53),(0x523f6,18,55),(0x2a4ca,19,44),(17434,19,55),(0x2eb41,20,56),(0x3e4e2,21,44),(0x19ede,24,25),(0x477ee,24,35),(0x23daa,24,50),(0x33014,24,55),(0x1e5b0,25,25),(5310,25,40),(77042,25,45),(0x5cb3b,25,49),(0x29f05,25,52),(0x3695f,25,53),(0x4b484,25,56),(0x31c2a,25,57),(72490,28,44),(98566,29,44),(10470,29,52),(0x21dc6,29,55),(0x2997e,30,56),(8104,31,55),(0x37553,32,44),(0x65b4e,33,44),(0x2828a4,35,36),(0x1a6d6,35,56),(0x2cc30,36,43),(79069,36,44),(0x880ed,36,46),(0x2c5022,36,50),(0x99446,36,54),(0x9efae,36,57),(32214,42,44),(21121,43,44),(3043,43,45),(40779,43,49),(35593,43,52),(6363,43,55),(0x6476e,45,46),(0x13eb80,45,50),(0x3686e,45,56),(0xbb0ea,45,57),(44617,49,49),(0x26b49c,49,50),(0xb0683,49,55),(0xe506a,49,56),(0xbb4e5,49,57),(0x5b074,52,57),(0xf68fb,53,55),(0x62f81,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(514,![34,1,-34,0,-9,17,-40,-26,14,-2,-5,14,25]),(1982,![7,-5,-14,0,-1,15,-22,23,-5,-3,3,-11,-40]),(1322,![29,-22,-5,0,-10,-26,6,11,-25,40,-6,18,-3])]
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
theorem conclusion : AffineWireTree.Solves t1501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1501

namespace W113Vega13.C08.N1503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ed53,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,22686,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,93176,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x21897,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,15419,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,25574,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,92515,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,64036,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,45658,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,73590,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x28f2b,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,65337,0x110001021011,[.raw 2 0x35fdf75 34 0x1370203041939193801963619347d33012a042932240a190182180a140a0d02c519]⟩,⟨2,5091,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1503.length) := [(2189,0,0),(4438,0,1),(3984,0,2),(4253,0,3),(3833,0,4),(4001,0,5),(4289,0,6),(3939,0,7),(4275,0,8),(4373,0,9),(4447,0,10),(4446,0,11),(4990,0,12),(1805,1,1),(3897,1,2),(4238,1,3),(4663,1,4),(4515,1,5),(0x2cc408,1,6),(4387,1,7),(4340,1,8),(4025,1,9),(3694,1,10),(3875,1,11),(3989,1,12),(0x3fb03,1,55),(1847,2,2),(4174,2,3),(4057,2,4),(5007,2,5),(4212,2,6),(4079,2,7),(4131,2,8),(4188,2,9),(4373,2,10),(4286,2,11),(3767,2,12),(2084,3,3),(4196,3,4),(4192,3,5),(4207,3,6),(4181,3,7),(4198,3,8),(4171,3,9),(4213,3,10),(4224,3,11),(4176,3,12),(0x8e4c9,3,13),(0x73737,3,29),(0x14cf98,3,37),(0x220c3,3,40),(0x195dc2,3,47),(0x847ee,3,49),(1827,4,4),(4386,4,5),(4719,4,6),(4432,4,7),(4091,4,8),(4319,4,9),(4744,4,10),(4359,4,11),(3351,4,12),(1808,5,5),(4385,5,6),(4508,5,7),(4141,5,8),(4121,5,9),(4072,5,10),(3963,5,11),(3633,5,12),(1869,6,6),(4217,6,7),(4157,6,8),(3998,6,9),(3805,6,10),(3962,6,11),(4221,6,12),(0x8024c,6,20),(0xe25cd,6,24),(0x43181,6,29),(0x8d739,6,30),(15480,6,38),(0x126c1c,6,44),(0x5b13f,6,56),(1333,7,7),(4270,7,8),(4294,7,9),(3830,7,10),(4931,7,11),(5910,7,12),(2169,8,8),(4237,8,9),(4141,8,10),(4201,8,11),(4320,8,12),(2064,9,9),(4062,9,10),(4096,9,11),(4296,9,12),(1853,10,10),(4121,10,11),(4980,10,12),(1835,11,11),(3598,11,12),(0x180b0c,12,12),(0x1d79d,12,18),(0x698d6,12,25),(52160,12,43),(0x43a0ff,12,50),(0x6de79,12,57),(18942,18,25),(0x29ade,18,57),(0x1d728,19,36),(0x1c073,20,36),(0x2b340,20,52),(72931,20,55),(0x60669,21,36),(0x655df,21,49),(0x5c34f,22,36),(31307,22,49),(0x65230,22,57),(0x1937f,23,25),(0x1893d,23,36),(81662,23,49),(0x34172,23,52),(0x78b51,23,57),(81717,24,50),(4232,25,29),(0x42faa,25,36),(6600,25,40),(0x6887a,25,47),(17144,25,52),(0x6b9db,29,36),(91914,29,45),(0x20a64,29,49),(0x2d3d3,29,52),(0xd268d,31,36),(0x47eca,31,45),(0x5c1ce,31,57),(51445,36,42),(0x275b0,36,43),(0xa60f4,36,47),(0xba91b,36,50),(20333,38,50),(0x125891,39,45),(8137,42,57),(69993,43,45),(0x1d882,43,49),(55362,43,56),(0xa0185,44,50),(0x11c8a2,45,47),(0x573ad,45,50),(0x41f0d,45,55),(0x1673aa,47,49),(0x34380,47,57),(0x225abe,49,50),(0x40036,49,55),(0x7f1fe,50,56),(0xf444f,50,57),(0xbf60a,55,55),(0xeca64,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(502,![5,1,7,0,-3,-16,2,38,1,0,9,-22,-40]),(2,![38,-5,-5,0,-22,-35,-6,18,5,4,11,0,40]),(205,![8,39,-35,0,-6,11,-16,9,40,6,-27,-3,-4]),(1228,![18,-40,-3,0,36,7,-37,6,1,-14,-30,-20,4]),(428,![3,11,39,0,19,-39,0,-19,-2,-2,-17,2,40]),(1709,![30,-7,10,0,-21,-33,0,40,-2,-2,9,-8,-11])]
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
theorem conclusion : AffineWireTree.Solves t1503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1503

namespace W113Vega13.C08.N1506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b40a16520494d4a79234,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x1678a939432ac7493ada0,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x10cc155e7db4768741d22,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x3564b0b2f85884f99d7f2,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x24722a0df4d635288d31e,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x1a86c2df2caafbef8543e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xef459e0fdffc45d9a67a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x29f07e5dc63e287336218,0x1101101210001,[.raw 2 0x175ddfd 22 0x19361934042b042a05290a133c122811029311013a02]⟩,⟨2,0x5ae16c920eb034890980,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013702]⟩,⟨2,0x5dc37d070dbd4977f984,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193b0f3a052e0a2d012b32240220021f0219181808113c17013102]⟩,⟨2,0x7139edf63927e2ea0e84,0x1210011000011,[.raw 2 0x1df5ff5 10 0x13b02012f012e012c06]⟩,⟨2,0xb0aa637bab16fd482a2,0x1210011001011,[.raw 2 0x1df5f75 12 0x13b0203040138012f012e06]⟩,⟨2,0xb6c3a1740e3932f158a6,0x10010201110,[.raw 2 0x3df7f57 22 0x13a0219361934042b042a05290a133c122811029311]⟩,⟨2,0xda4ddc65700e59cdeeba,0x1001112101100,[.raw 2 0x1f5775f 6 0x13902013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1506.length) := [(0x5da7e76898da67f5b4db8,1,17),(0x2f380d6dd9e209b404e3c,1,32),(0x1ddd5656b4413b54b22,1,38),(0x17a02bbfbbbc3149b4286,3,38),(0x16b8020cdf9da3f2af5aa,3,41),(0x3675ced34e7895f58a6b0,13,50),(0x12c861d097b2c013d4410,13,57),(0x2225a304e0f315ccdd068,14,47),(0x36636a9ae11510a67827a,14,59),(0x18e7bce2dfac7f2295998,16,36),(0x356cb142cacf82393048,16,50),(0x116e43045f7fc28629128,17,17),(0x2afaeb9c504c3df021174,18,18),(0x7aa0e6c53e35f861671c,18,29),(0x104f2245395cbe1decc92,18,53),(0x38c1117538093726fb1a2,18,55),(0x1f93a21e933819f25028,19,19),(0x1a3420b274dc948a97a7c,19,36),(0x19c7892c28afb2cad2d20,20,25),(0x1ac2a8c4f08530f61475c,20,55),(0xc2d5ff3b19b0359a2d876,20,58),(0x455fc73202192575fee8,21,29),(0x1025da0d778ffcb067ac6,21,49),(0x125047e3b472ea27f214,22,25),(0x77c41fb62485fd39c146,22,53),(0xd46c0b957101d341033e,22,55),(0x4d11c1f06ea2f04374f12,22,59),(0x35e9135d578d5019045a,23,43),(0x5ea29e8f888e0b120b884,23,49),(0x19aa7f09ee7b31caef8be,23,52),(0x19234ec251c4e6e0fdb8,23,56),(0x9fd3336dab11971919d8,24,25),(0xd085c7f7a41c94e5c460,24,43),(0x1eee17d15f953615c545a,24,50),(0x27d21c8a93be1bed7c348,24,52),(0xa772f047721b5bb78c5b2,24,57),(0xa4432d0c5cae0b79304c,25,25),(0x16753af81790df6ffb6c,25,27),(0x419bcc7bcd06d55d86a,25,40),(0x8b5f060de5a02061d592,25,58),(0x11c703aa6931742f0dc40,26,59),(0x2f8fb4e5e372de3f1e76c,27,58),(0x21b3e4a6c2356dc97bd60,27,59),(0x1db3fcd83c48a6780f218,29,49),(0x1e23d88fec9d219f56f0a,29,50),(0xb76ab817c42ce50b30ce,29,52),(0x924a0a3320fcecb347720,29,55),(0x38d836d2d478487fcce6e,29,58),(0xadbb380c8261282dbbcec,30,36),(0x250aab14d2b3aaaffd7bc,30,58),(0x1711d637b7550fa7411f0,31,31),(0xd891fb28c0f65af7cec,31,36),(0x4ab28803c698061f285c,31,59),(0x6b87fafe06bb4d365e2e,33,58),(0x3695e3d56736567c36736,33,59),(0xeffa12606496fc375ad2,34,43),(0x70fbb2d64ae0a7db40e8,36,42),(0x1e696dd886d0eb61c3ae2,36,43),(0x203c70fd9406ff02d46b8,36,46),(0x2b30bf8b02b5b7c498e6,38,50),(0x1ed0734fbf227187af0a,38,57),(0x7d59a09a8d536bc165ca,38,58),(0x5475514e2ebca8816e4f,41,50),(0x1a73a99e5978f972bfcc,41,58),(0xf7a111d6a1c812429197,43,44),(0x7b39d3026fb0b4c8554b,43,49),(0x10307d702b9f70a27f97,43,52),(0x9d448fa4cc9aaf1cd5c7,43,53),(0x1340ef465866f23b0f58e,43,58),(0x1f9b625d38aef50f1ed19,43,59),(0x3bd0f7b204ee80c939f9b,44,50),(0x52772e514cda93bc505c1,44,54),(0x3e6b169c2110a0fea0947,47,52),(0x72b8c9e621058afe948d7,47,59),(0x4bf3ab2c9dba1c0536291,49,49),(0x2b2128e4fb7910f796826,49,57),(0xb65b85c1d07dacc827fc5,50,56),(0x3f4cb5d7eba8f8e63abdc,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1506

namespace W113Vega13.C08.N1509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4436c3a5d3618c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x99dc6327e42d6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0x2d7e7cb51e2cb4,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390137012f06]⟩,⟨2,0x17b96cd73f3a30,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x12bf31dd06690a,0x1210010001111,[.raw 2 0x1df7f55 10 0x13c0134012d06013802]⟩,⟨2,0x2be6aa45352c56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x59e4910ebb296,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x3d360d6a60e628,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0xb5296e44a7a44,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x327f8c764cc1ec,0x110011000211,[.raw 2 0x35f5ff5 8 0x13002013b020c04]⟩,⟨2,0x26dc4adf60a7d4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x21c45c7e7ee94,0x102101110000,[.raw 2 0x37dd5ff 8 0x13802012f020304]⟩,⟨2,0xd36ee38fcdb8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x6d673bb1305180,0x110001020011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x29b253dd23375c,0x10010201110,[.raw 2 0x3df7f57 22 0x13a0219361934042b042a05290a133c122811029311]⟩,⟨2,0xfa9f7f740df50,0x1101101010201,[.raw 2 0x175ddfd 10 0x13c0136013406013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1509.length) := [(0x8264d8f9fad354,3,15),(0x9a0f41174fdd6c,3,27),(0x166aa6a83036948,3,29),(0x42905e4a707f26,3,38),(0xe3c37b18a2522,3,40),(0xe525eba227918,3,41),(0x52ab30b6f636a2,3,43),(0x11347bb6a96c1c6,3,53),(0x5ad408a3e6f3b8,12,19),(0x15fdfdcb4503080,12,33),(0x4e107bd3aca02da,12,50),(0x26058882aa86a66,12,59),(0x1d73aa5136c7b6,17,55),(0x2ae0abfbb67850,18,18),(0x906b50fe3c8e8,18,25),(0x5c45a989d4dcec,19,55),(0x40a2af4b53f8f8,20,25),(0x99f36c4c5d512e,20,36),(0x3d0eb7cedf0850,20,52),(0x1ab1ccd1ba6444,20,55),(0x8b562c3f4b39ce,20,58),(0x1a6ddc71f9b70,21,25),(0x1def2657017a36,22,49),(0x1ab1ef19887adc,22,52),(0x6b80c5ff1c780,23,25),(0x10093fe381970,23,40),(0x1582dd017f4a218,23,49),(0x3406328a1d4aec,23,58),(0xd72aef28bf46bc,24,36),(0x1a6ddc71f9b70,25,25),(0x2a4960b65c58,25,40),(0x1144ba539327d0,25,43),(0x3579c28f292740,25,47),(0x1f81d277bf4a4c,29,44),(0xb46d8221d517de,29,45),(0xd47c53beb10a4,29,49),(0x6066d3fba3e184,29,52),(0x15a2bd31e10b5d0,29,55),(0x5ba97d28588dce,30,36),(0x1210199c3178182,30,55),(0xae45798a214718,31,36),(0x724a8d9e9b8500,31,58),(0x97c694d41fd1c9,36,39),(0x503b173348578,36,41),(0x2e3db746df2d2a,36,42),(0x67c1538149f8d3,36,43),(0xfa908642c8d760,36,61),(0x7265f8c71f8e,40,43),(0x7cbec2d5f57fc,40,58),(0x11847f498e23ea,42,55),(0x14e7e060d52e28,43,44),(0x2c84b9671cc60,43,45),(0x15058f40f113ca,43,49),(0x1f962513b5e7ce,43,52),(0x155ed10a5d9e0,43,58),(0xf4c74cba45f7e,43,61),(0x126c3fa60d1ee8,44,47),(0x3c8867563076298,44,50),(0x99083b8a02786e,44,59),(0x1be360cd31d49a,45,47),(0x138d54ab467e4b4,45,50),(0x3ed80dc0ef1237,45,58),(0x1c707b205821e55,47,49),(0x579964df1cc5f2,47,52),(0x145b20c1d4735e8,47,61),(0xc52d0d880c16b9,49,49),(0x49ee7d8e55417a5,49,50),(0x686e195ea222b0,50,55),(0x10bfc32e5346ff4,50,61),(0x9e5fcbdda3d2b4,54,56),(0x2cdd5732c2d1b22,56,59),(0x1595d8988e3672c,57,57),(0x19801ab19959d04,57,61),(0x16308422844cf2e,58,58),(0xdd8b41caef0694,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1509

namespace W113Vega13.C08.N1510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x11fedc98655031b1bb6,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0xf698625c4714f8311e,0x110010000112,[.raw 2 0x35f7fd7 28 0x133026e3d2d3905360532022b64240221141d06171814181201af17]⟩,⟨2,0x3105df31d629cff4f8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102013b020c04]⟩,⟨2,0x52810cc7554b9e0a5a,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x9d9bc073872f7eb6e6,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xf8213156dde9f959d6,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390137012f06]⟩,⟨2,0x85fcc8c59f5f41353c,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x10e34b3f155bc79760,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xf2f028b7ecea13c6ae,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8f8b764dbf5515b194,0x121101010001,[.raw 2 0x375ddfd 26 0x4b3d193b19396434192f012804266424641d0a1201e115012d02]⟩,⟨2,0x21793a8b897767b46,0x1101101010201,[.raw 2 0x175ddfd 10 0x13c0136013406013a02]⟩,⟨2,0x361d467da41f54a802,0x1101111002,[.raw 2 0x3f5d57f 14 0x13d013b01310224080133020c04]⟩,⟨2,0x1026f067033a180b66,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013702]⟩,⟨2,0x128b15b38775856346,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13a0138012f022408013d020b04]⟩,⟨2,0xdb1cd50513e523f8e0,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013d01380133020c08]⟩,⟨2,0x1ca7503615ba4c7308,0x2100111100,[.raw 2 0x3fdf55f 8 0x13b020131020c04]⟩,⟨2,0xab95709eb44f114412,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020c04013102]⟩,⟨2,0xd280d9bb4b1f3e3472,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020c04013002]⟩,⟨2,0x1d779b16d6fef05d68,0x1001110120100,[.raw 2 0x1f577df 29 0xa3805371e36053419330a2f01290a2402191c18021046170137020304]⟩,⟨2,0x3d354d658deac18450,0x1000110121100,[.raw 2 0x1fd775f 38 0x5370534052d14240219061802110a030f11053d053b053a0a370535052c041d040e020d1913]⟩,⟨2,0x58fcb8198391303090,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xa15c77cef720169e48,0x110110200110,[.raw 2 0x35d7fd7 31 0x323a01e138643602c533012a042901af2732240a1d0a185a1003c217013d02]⟩,⟨2,0x1472d60dbd4c858c3ba,0x120001010011,[.raw 2 0x37fddf5 35 0x1370201963d7d3b4b3901e1343232322f072808260196240a1d01dc1401960c04d819]⟩,⟨2,0xbdfc33f36cd9308c0e,0x110001020011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x8e303ba0e4175ce66e,0x110002010011,[.raw 2 0x35ffdf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1510.length) := [(0x617e3c8c577a907ece,3,38),(0xff9b613e5bc9d4af4e,3,40),(0x113cee393b74475b528,3,43),(0xc07d81e53beef99e24,12,19),(0x3ee16417bd167d07aac,12,26),(0x1f2f8411d33bddd2cdc,13,52),(0x14efc8092d43a87cb20,14,52),(0x52e0fa2b36c8cc62c8,15,36),(0x1539cb0cdd5b513e2c,16,16),(0x6d9114a86aed3bf254,16,45),(0x58988cdc0cc650c6d5e,16,50),(0x38b68bded30f7537832,16,55),(0x2b0463e2e4f86d62,16,60),(0x1aaf1514033e3199db8,17,17),(0x134b2c1cfe862e4c2f2,17,46),(0x5bc12fd8a3194342e8,18,18),(0x6dc81388dab670ba4e,18,60),(0x819537b4297d2282e8,19,55),(0x2b86fc391fdeaafa3d0,20,36),(0xff7d078f11a39df378,20,52),(0x44707ea7f2c0f1ef81e,20,58),(0x5f6f53457ba35fa5b46,21,49),(0xf34f223286bb56bd1c,22,36),(0xb74b1bccaabbd88258,22,52),(0x1255ae9c744c78d6902,23,58),(0x72899346f7f59a7dc,24,24),(0xaa40187ee90bc58748,24,25),(0x729d403e67b1687e,24,43),(0x306db3e2888729cc6c4,24,58),(0xf74876a0ae7d884aea,24,61),(0x3e75e328ffd507af1e,25,43),(0x13300524839fcd7870,25,58),(0x8fcc7ea62e19d357a2,25,61),(0x41ea1cbce85d0391d4,26,36),(0x5470994081a028c4de,26,45),(0x815fa31b04d1d5a99c,27,36),(0x1f837277570150f859a,27,55),(0x357b12f977367a39c94,28,36),(0xe7c79a03d87251e30,29,40),(0x16c5096f54ac2d1324a,29,49),(0x41c47665fa40a568304,29,56),(0x2e16e61dc7a1cf5ee08,30,36),(0xbe468c25e36ea429d8,30,50),(0x13b3ef383e81c1ce89a,30,58),(0xcabfa10d5f2e35d948,31,55),(0x1d0f6159c13e9846666,31,58),(0x266eb8cf62b65fa4840,33,36),(0x1d4401e49820109bdb0,33,55),(0xff384c80259343ea12,36,38),(0x12ac04fccbc5f086b2,36,41),(0x578563e86691ea7f96,36,42),(0x176e5a7e8afee37e4b6,36,43),(0x1962b0839a17ae239a,38,59),(0xe5cf2a03ab87c4aa0,40,61),(0x301b9440c3f78b4f3f,41,58),(0x5dc91d6748cfde7f03,41,61),(0xdca527442b2fff057b,43,44),(0x64f6004d9258e45cd,43,49),(0xb650c45ec9e3fc0dd7,43,52),(0x5e2169c67e63aef10f,46,46),(0x407317dd9d740930fca,49,61),(0x66d7f3f75ce4f4c24f6,55,60),(0x5485326cbd8e9e1b9,56,59),(0x18d10420e8f22f50f1e,56,61),(0x596b9fe24b7f21fa9cd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1510

namespace W113Vega13.C08.N1511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x27e627521298164f0a770,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x2f4a636a2e99ca2f8e810,0x110011000211,[.raw 2 0x35f5ff5 8 0x13002013b020c04]⟩,⟨2,0x49f0bf71e90dc3719708,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x21e817bd3b3d594b6416c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102013b020c04]⟩,⟨2,0x146a13551fbc51a2336d8,0x20110100100,[.raw 2 0x3fd77df 44 0x9b03c01af3b4b394b380196340b2a04280ac624281f01aa1d6e181e170182140baa1b0137020c0209020308]⟩,⟨2,0x1a15416d0157ad66b8552,0x20110101100,[.raw 2 0x3fd775f 33 0x503c1e3b05390a34052c01285a240a1f041d021710146e0373190135020c020606]⟩,⟨2,0x2613f78c6234aefa3973a,0x1020110101100,[.raw 2 0x1fd775f 38 0x3c23c7d3b4b394b343232322f0828022605ee240a216e14089a0c06d20306871b0135020604]⟩,⟨2,0x18207d6e1a08deffee80c,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x138020c040133020304]⟩,⟨2,0x175da6cfb1e92957bdd1a,0x102101110000,[.raw 2 0x37dd5ff 8 0x13802012f020304]⟩,⟨2,0x40b79849920297bc4e4e,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x2a8029c655ed94ed38e0e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x203503bf3a986dec6bc2a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x298ce0e7f65e4b1253dc8,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x391c8f2c2b9fe56a3c4de,0x120101010011,[.raw 2 0x37dddf5 21 0x1e3701293c240a210c1d550b013c020c0209020308]⟩,⟨2,0xac4aac93e8535c43db5c,0x121101010011,[.raw 2 0x375ddf5 30 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013c020c020306]⟩,⟨2,0x16078ba51f55397f39d2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xabceb4c833d02b0a3f6c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020c04013002]⟩,⟨2,0x2b5b74c51202a00a6de0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020c04013102]⟩,⟨2,0xc3d57d38ee3bfb23e112,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9540f54a24f3ca32d9a,0x101101211001,[.raw 2 0x375dd7d 27 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013c020c020106]⟩,⟨2,0xffe209d0e53fe9f9482e,0x101101211011,[.raw 2 0x375dd75 21 0x53a052c021f021d021a021302120a0f013c020c04]⟩,⟨2,0x19872e542d51d0aadcf06,0x10010200111,[.raw 2 0x3df7fd5 13 0x193a012b012a1907012c020c04]⟩,⟨2,0xb2307a13e98e4bf0f3a0,0x1001100111210,[.raw 2 0x1f5f577 12 0x13b020c0201060134020604]⟩,⟨2,0x115923c4836304f1831b0,0x2100111100,[.raw 2 0x3fdf55f 8 0x13b020131020c04]⟩,⟨2,0x27a44ef64022f025a0166,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x2abcdce85a7e7fb751876,0x1001110120100,[.raw 2 0x1f577df 31 0x323c019636019633012a042932240a1d01a0181413140d02f7150137020304]⟩,⟨2,0x77c6b92251165c55fa7c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12e020a3c05320531021d041902140212140c14030a13]⟩,⟨2,0x1994d64f2983c69c36f04,0x10010200110,[.raw 2 0x3df7fd7 24 0x13c020104012802260a210a1f0a1a0a161413381201a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1511.length) := [(0x20209d619253ea1424134,3,38),(0x2e8d19a1b78f9230639e0,3,40),(0x1f77384abd0eb43387510,3,41),(0x4ad7831d338cf00322e68,3,43),(0x1e907e648be41d65c402,13,43),(0x224c59d6a9e294c3b0a58,14,14),(0x34ef24cb440c849454380,15,36),(0x5dd41d23f27d33cf1ac8,16,43),(0x256e19dab956fcdade46c,16,46),(0x4b709f56002928c366424,16,50),(0x315bce0fe628165286d30,17,17),(0xacd63bf119006116c92c,17,36),(0xa1d175add8aefabf60d0,18,25),(0x271ad41d4883031591476,18,56),(0x333fe1d6788718bb6a9b0,19,56),(0x287c26a11013a263bf960,20,25),(0xbaec510e015950a36590,20,58),(0x108675f73a7026c8f41fb2,20,60),(0xe44a53f76a715210f8b84,21,49),(0x2b626808822d10a70c0ac,22,25),(0x5182f94d7c3eeb038c478,22,60),(0x24000973286f9f9759dc,23,58),(0x2550b4524cd3d6d456944,23,60),(0x319f421b5852e91cb8d38,24,25),(0x4aad4897c3ff5b94c716,24,43),(0xb813dd6da60c354a8cb10,24,59),(0x710a884b2733a678169c2,24,60),(0x52af805694b4b6e412e2,25,42),(0x120b07c9766fdc3b99a46,25,43),(0x101fdc767b24fa9ff3f11c,26,36),(0x624153b02746019e7e9aa,26,45),(0x381237c9255c1091cf67a,27,55),(0xa151fa6f7f1516008a7c,29,31),(0x3afb9ec0bc6e161ce57d4,29,44),(0x3c1a6b5c2ee94c5e177f6,29,49),(0x11fd7b614a857e888ea040,29,55),(0x13ac61078db00524cbe3c,30,50),(0x17d7f07d5dd5d84f2a9c8,30,57),(0x46d19d30b38c188bafa0e,30,59),(0x3d86fe7cd2f7a47d8df1e,30,60),(0x2614a6f2f544a25468ec,31,31),(0x7dbfbe6b4db055f3554d4,31,49),(0xc125915755b78fc0e84d6,31,58),(0x29fe1702229a6e3b61d51c,32,36),(0x53ce1366d6bf74cad0a4,36,38),(0x3ada7f705fb879102f14c,36,42),(0x5d3891327125ae0acb31a,36,43),(0x3bb453b6e152f153bdba,40,52),(0x2a14f2282526bda0fe99,40,55),(0x3fd2ecc9be86f4298b75,40,60),(0x580529b258bdf38a19cd,41,60),(0xfbe126f68fbfcd08dd7,42,44),(0xb080be08ddd460f9dd13,42,58),(0x69e067944c008e003009,42,60),(0x1b29d51be81bce7bd8cfb,43,44),(0x1b1aad8bfc51935dc983f,43,49),(0x1d301cd2061ff4f42dc80,43,52),(0xb0493fb16c1d52ea0229,43,53),(0xfe9355b9dd923953561f,43,60),(0x7b75f8dfd354141b42d1c,44,50),(0xae3d082ca897122744eb4,54,56),(0x13075fb78f5bc5010adc5e,56,59),(0x6e542e239557836fe0a8,60,60)]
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
theorem conclusion : AffineWireTree.Solves t1511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1511

namespace W113Vega13.C08.N1513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x18d840e94e20fa89894,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x27b5f4763852550aac,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x89bd6e338929d20712,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x35fb5c628cac8124be,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x17c2d93997f79c9eb38,0x2101101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0x13c96617bc96da035c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x48d5d261721d601770,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x11f65f0b9d378aa474,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x4813e984d84f173780,0x110101000211,[.raw 2 0x35ddff5 10 0x13202013b012f012e06]⟩,⟨2,0x1d1b0444e5a4f3fca2,0x110101020011,[.raw 2 0x35ddff5 19 0x1e3701293c240a210c1d550b013b012f012e06]⟩,⟨2,0xd8302007061e96494,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x9017e475c63182ad20,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x1ee7fd45b9aab1edf6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1c91a8bf3844a3fac0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a022304]⟩,⟨2,0x2a53a510d00256839c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x8ee33f05b448dd6c2,0x10210101110,[.raw 2 0x3df7757 6 0x12702013a02]⟩,⟨2,0x68113e5bee539ef6a,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013a02]⟩,⟨2,0xb213de7c2696d1a70,0x1001112101100,[.raw 2 0x1f5775f 6 0x13902013702]⟩,⟨2,0x92fed9be08f3d0dea8,0x1001010111200,[.raw 2 0x1f7757f 10 0x13b012f012e06013202]⟩,⟨2,0x5a594eb48e0cf534b6,0x110002010011,[.raw 2 0x35ffdf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1513.length) := [(0x6285bd28171c3da8dc,1,14),(0xd2067ea2b8c0a7fe18,1,17),(0x827f1318e6d9fa542,3,40),(0x4b5380c923ccd42616,3,41),(0xe287889fbc5471462,3,42),(0x1cca5dd426ea29d080,3,43),(0xf2ba2bdf3a50fcbaa,13,50),(0xed40e008b9134f9b0,14,14),(0x52403317516525cfc2,14,58),(0xcd1efff2c57497b4cc,15,36),(0x2735a90ced09933284,16,43),(0x351d5c4ee18e465b0aa,16,50),(0x4dfacdad29e3d1faa8,16,52),(0xfce2f374cf3984cf0,16,55),(0xb872569f688480c014,17,17),(0x2c6aa81ff403db8994,17,55),(0x90a609a7afb360f4b4,17,59),(0x12ea82c2ccbfbc92004,18,18),(0x1ff946388e6818c70,18,43),(0x565f5dba506d72b09a2,18,55),(0x5e87fdc4e5e974f158,19,55),(0x786ab3d392f5e738a6,20,52),(0x1ae4e55f1c66662df00,20,55),(0x30bb818fa3f6fc40634,20,59),(0x1a7a6641f43d694ebce,21,49),(0x3ab3b7fe8b2b939a79c,22,45),(0x47f93853bd87287c8a,22,53),(0x1f8937f7abddcebd724,22,59),(0x4dfacdad29e3d1faa8,23,52),(0x7b7e4360ed17f8e844,24,59),(0x49326b990281a8ca48,25,25),(0xd73206cb4862d2b9e,25,43),(0xb6fe0cfe864425f9b4,25,52),(0x28d6576a5751fdabb0,26,45),(0xa7b418c7676df0db4,26,55),(0x344b8766f956ccbbb4,27,55),(0x25b837fa5228ca16fb2,27,59),(0x662cb1f7d31263efc6,29,49),(0x2980514b1e528a30ae8,29,50),(0xd58abd51d830685614,29,56),(0xdcafa7b8df73d1539a,29,57),(0x2c0babdc47e09828d90,30,36),(0x83969a68c83ecd2074,31,31),(0x92e0ddef0f69ce0450,31,36),(0x3a99b4048aca714666,31,49),(0x2d7c011a0c5eaa748e,31,50),(0x14e80ac7f9ca79fef58,31,52),(0x395de2296515937052,31,56),(0x8bb3f63c354c20295e,32,56),(0x297ebde7f1def4e5052,33,55),(0xb6de9f28eaa3d05e8a,33,56),(0x20161e86a2a70604530,33,59),(0x232347cf3e4bf086da,36,42),(0x65147e107a3ef8a32c,36,43),(0x466a75b0856e41b52,36,46),(0x1a586ac4e3540326d4,39,52),(0xdfb4069f933db557b,43,44),(0x1ba71ac48185c54b0,43,45),(0x7794fc91bed076b5d1,43,49),(0x3e25ff40eb6b976fbc,43,52),(0x465ededfd805edc51a,43,53),(0x69d27bd631cf5746af,43,59),(0x24a07576d08881407a,44,54),(0x668ad3e4553b24967b3,45,53),(0x5e16caddfc328be3c0b,49,49),(0x3879be866b57bfde1c9,49,50),(0xf232bdf6d232ba7fcd,50,58),(0x1b73c8a519ebeece4eb,54,56),(0xe1416dcc5278e34cb6,56,57),(0x16162f0b7d1aa69976a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1513

namespace W113Vega13.C08.N1515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x50525ac078f8c9067e4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x917d00006d92034f54,0x2101101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,0x18a33294734f60113b6,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x26d79cf554b49c5ad6a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x1f017f9bca1cae85788,0x1100201011001,[.raw 2 0x17fdd7d 10 0x13c020138012f012706]⟩,⟨2,0x29dec65f9cdc972a134,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x29a80353b148cb3456a,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x5919b13613c47dec57c,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x11382a69a69feb81c58,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x14852ab57c5520144da,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,0x3a4c95923e6509e1240,0x210010001111,[.raw 2 0x3df7f55 10 0x1330203040138020c04]⟩,⟨2,0x1bad6be139712712e,0x1010010201111,[.raw 2 0x1df7f55 23 0x643c01af2d082b032a281e50160a150a1002ac11013802]⟩,⟨2,0x2223dd2a2dbd9c04476,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013802]⟩,⟨2,0x4eddf8e624962a6231c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xa97e5a8ed140dcc5fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x5ab76df55050e6047e,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,0x14531681991cb225f24,0x1200101011001,[.raw 2 0x1fddd7d 12 0x13c0201380133012d020908]⟩,⟨2,0x58d3f64fbe07f45d29a,0x110002010011,[.raw 2 0x35ffdf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1515.length) := [(0xc54c056d88ac4192f4,1,17),(0x17a64c4573ba44bf6fb4,3,13),(0x40f5cfa9e5c388f0bc8,3,38),(0x1e49af6e679f94cc8d6,3,40),(0xd5db0e5f041c4dfb68,13,50),(0xe36d098c9e221f3b2c4,13,57),(0x25bd6b8c82e1d0afedc,13,59),(0x6f04387a49eb68edc10,13,60),(0x32a6916c0c4fe3c903e,14,50),(0x1583499c9caffc2cf70,14,57),(0xb815c2aea2f41cbb42,16,50),(0x5597c54419ce1225bfc,16,59),(0x320322348535a9ba4d8,17,44),(0x529ca592eea18ffa374,17,59),(0x22db68fba6b2dac792a,17,60),(0x2a723d2554c6e04c52c,18,55),(0x331b1c727323958fa44,18,59),(0xf36e05c1518cdf4588,18,60),(0x832b6dd107b8eeb2d8,19,44),(0xbf70a446d4ca6302dd2,19,55),(0xf82764c6038295e03e2,19,60),(0x4adb2490b8311d3a2c0,20,25),(0x168eb6bf6982692b8124,20,55),(0xd09524960948abdd072,21,49),(0x1732b552d78b908a694,22,25),(0x52f5ba317f898628be,22,53),(0xff9a2d930a9b8e025c,24,25),(0x57a0cba2495b38e82fc,24,31),(0x2bdf718dde5963eab14,24,36),(0x951559d7372a2d298c8,24,39),(0x6a72bd1d6c76ea28f6,24,43),(0xf45b70e894d4195e246,24,57),(0x45ec713ac7f99b967f8,25,27),(0x17ecafbb74e95ab6a86,25,43),(0xbe44e04b4ef391d112,25,46),(0x62a602b6c45620c97a,25,53),(0x17d4b26a4af03aef0ce4,25,56),(0x2860292326b7bb49e26,25,59),(0x1d78ee168513523257a,26,55),(0x60083d5d48f13ec3f02,27,55),(0x2a32ee69f878f897170,27,57),(0x366d58032a3bc3278f8,27,60),(0x8da0d2025cb7ffa5250,29,49),(0xa9152d39ab462de7c54,29,52),(0xa8b46df99ac1cfe7d6,29,60),(0xe2e6d2d0b6330e8a880,30,36),(0x3acfb884a2ed8521892,30,56),(0x2ee1c05f971afef7d10,30,57),(0x1d392f44dd02f14e054,31,31),(0xc9b6979eb9cb0fa2864,31,49),(0xb1d3df20101ae86d07c,31,52),(0x177145ad9f297edb192a,31,55),(0x409ff9d835993c87ca4,31,60),(0x99c529dbd70b16dc2d2,32,56),(0x641f601024eda4c602a,33,56),(0x33b54d7ebd04222b762,36,39),(0x104aa02393f6bd35168,36,43),(0x2bdd5438ddfc20154f6,37,59),(0x25f88c9577adbabedb8b,39,39),(0xb116b8d886a359204,40,43),(0x416b600eef3f2e1bdf,40,59),(0x5fb4aa72059dfe2d6a9,43,45),(0x33b87077be917a428e4,43,49),(0x309e736a516f038f938,43,52),(0x1fb34e38747bf08ec8a,43,53),(0x494106e16d7e3e385ee,43,56),(0x5236773197226c682d4,43,60),(0x26084e0d9f3f9555647,44,44),(0x1b30e028dda3366b3ff8,44,56),(0x2dd216d5e4f9c6bdc3b,46,46),(0x2ad91bc84aeee847c4d,46,54),(0x6d513ac4744c9a12449,49,49),(0x1f08ca056b36010b6267,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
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
theorem conclusion : AffineWireTree.Solves t1515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1515

namespace W113Vega13.C08.N1518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x220dde379e8e1280a92b8,0x1101001011021,[.raw 2 0x177dd7d 8 0x13e02013c022404]⟩,⟨2,0x143e200eedc62398280,0x1101201010001,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x35d3fd7d8d7b6c81d0e,0x10110100120,[.raw 2 0x3dd77df 8 0x13c022404013e02]⟩,⟨2,0x37a80d4f34bd2e6ad0f4,0x1101001021011,[.raw 2 0x177df75 13 0x13e02193c012b012632241909]⟩,⟨2,0x2bd7864045d34ca47beb6,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x8a0ec0101ea2d3cf4100,0x1201001011011,[.raw 2 0x1f7dd75 35 0x13e0202de3d3239058a3808e534032a072804d82702ac2532201e18141478100adf19]⟩,⟨2,0x2697a31395cb91955f512,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x1f742684c030bec4f5408,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3a8a5b91f0e12c6093fb0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xb4c39c3f51829fab909c,0x1210010000111,[.raw 2 0x1df7fd5 29 0xa3e053d053b1434052f052d0a2402190410020e020d0a0c1e19012c02]⟩,⟨2,0x1e316c89bbd54e196b678,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390137012f06]⟩,⟨2,0x1832d1d56cbfb3bd584a,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1390137012f06012e02]⟩,⟨2,0x3ba615a1872563a4a8d2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x100dfcc3f996bf7ccfc6,0x1012010001111,[.raw 2 0x1df7f55 8 0x12f020304013802]⟩,⟨2,0xad06604927ba04914338,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,0xe18b8ee6144a6bcc518,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013702]⟩,⟨2,0xdbd0d946a5abe65150a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0xb1d30207619e1fb4c438,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x58557b47c7e207ab0992,0x2010010101110,[.raw 2 0x3df7757 6 0x12d02013a02]⟩,⟨2,0x128d0c3f182970af76736,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xc836af2777d12d91912c,0x110002010011,[.raw 2 0x35ffdf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1518.length) := [(0x6c4d522c73cb14bdbf948,3,16),(0x2c03ab933f434eee0abe4,3,38),(0x1dbc51ba39cd302901ab8,3,40),(0x644a72457772ecf5afef0,6,27),(0x1df403661d596c065e880,13,57),(0xd14d9fd3047316c80c2e,15,55),(0x3b7f033ec480d7fcf8f64,16,36),(0x12a757388587e61c45282,16,55),(0x3b2f126a148b0aafa2d88,17,61),(0x307e12a368195c151ba56,17,62),(0xf9b513eac4059681a43a,18,44),(0x2c30ec8874420b3d5f4d0,18,56),(0x58c34d7fe8656530b58c,20,25),(0x40146d9a9136a39fe99a0,20,45),(0x4c9fd5ef1d911a840d454,20,55),(0x13450544bd1c4e86bbc56,20,57),(0x36a3c1665885825b44f9e,21,49),(0x15edd46e4451f5251aeb8,22,45),(0x337c2eaa5f15d74aab3a0,23,25),(0x2f14551f4450398a80f6,24,43),(0x880e97451e55453dffd7a,24,52),(0x4ecbfd966944e4eb18f2e,24,55),(0xc14c58286f446e3cf97e4,24,57),(0xc2ee303c928fd232dea4,25,29),(0xb4ac81afe4d48752ffa,25,43),(0x1e0284e1f6b48243a2ae2,25,47),(0x2d4a0bb9148f263acecee,25,52),(0x15ca89474ac16a674ca98,25,59),(0x33603e59b747f3c89e304,25,60),(0xd13bc4fb82a5b105ae16c,26,36),(0x1ce457098f3befef38a02,27,55),(0x2dafcb2ec533245e5ae72,28,55),(0xb9f4babef733dd420654,29,52),(0x284202ea59ecddd5ed4ee,29,55),(0x354b837875a84f302c2ee,29,57),(0x6b1c852b757154e0a4b10,30,55),(0x2c3f601823b9ccfa4d48,31,31),(0x10ff06573c3bc4288ccc70,31,36),(0xc59a4e157b96a2dc5b22,31,45),(0x646b31a47af5236b3f62a,31,52),(0x690a168a6c43c79122368,32,56),(0x14162e345688b38bac378,33,36),(0x35516fe114b5f959f33e6,33,62),(0xd0322380b20b03721ac,36,41),(0x153d0afa4a91e6f76d8c8,36,42),(0x25930ea41fdb1a9589a6a,36,43),(0x6c45b8452964923aa831d,37,59),(0xa35daec07a75566b679e,38,55),(0xb291cbdabb1fddfcb0b3,38,57),(0xfc256a87fbddca37b68,40,43),(0x5667dc941729b017d296,40,59),(0x1505467890564c50f032d,43,45),(0x100e0fb8e1838c0c359e7,43,49),(0x126ab03652f8288d55316,43,52),(0x5dcba4c30388264b7105,43,53),(0x1b62671e2e012c82bcd55,43,56),(0x1bd4a4a4a3a8edc63a626,43,62),(0x69a2d72a7761341a1dc3d,45,47),(0x8e89f497e1092f2605ba1,45,59),(0x9a98ec342f36b1b4e85c9,47,49),(0xcdc6e798c65087870b11d,49,49),(0x179c2612c037b646eaf75a,49,50),(0x57b1cb83c227cab9a6506,49,57),(0xc2750bbd93b289bddfe79,50,56),(0x1d9f2a5bca5c950bed87d,52,60),(0x51fc43ff9cd22ef719ce,52,61),(0x105dfce46fc2feaf2e0f65,56,57),(0xa6a0e1a26205ec9a42adf,57,60),(0x31e6cce3db925fc01a0a7,58,61),(0xa1d42bf48e66cec5e9e0b,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1518

namespace W113Vega13.C08.N1519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x523fda36c7182748cb42,0x1020110100100,[.raw 2 0x1fd77df 12 0x13e020c0401370209020306]⟩,⟨2,0x2b824692e8cc429a13e,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1390137012f06012e02]⟩,⟨2,0x1ade6e5165974e4cedc8,0x1011011001211,[.raw 2 0x1d75f75 19 0x1390137012f020308013d01380134012e0209]⟩,⟨2,0x9867c0a1c917cfd4196,0x1101001210011,[.raw 2 0x177ddf5 12 0x13a0223020106013e020304]⟩,⟨2,0x108e8791c3bd90b7ceba8,0x100100110200,[.raw 2 0x37df5ff 19 0x13d01380134012e020901390137012f020308]⟩,⟨2,0x79f7b169be1d23a7b8b6,0x110001020011,[.raw 2 0x35fdff5 26 0x13702012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x86a6f9120c7888dfc6de,0x1121001010011,[.raw 2 0x177ddf5 14 0x13901370135020c08013e020304]⟩,⟨2,0xce3168bf031a5b30cb4,0x1121001011011,[.raw 2 0x177dd75 12 0x137020c0209020308013e02]⟩,⟨2,0x4929e610b3deef5c34be,0x20110100100,[.raw 2 0x3fd77df 12 0x13e020137020c0209020308]⟩,⟨2,0xe6993bdf588ecdb14882,0x120101010001,[.raw 2 0x37dddfd 16 0x13e013a013702030801390135012d06]⟩,⟨2,0x1d787acfb21e6f9ac37a,0x1001110120100,[.raw 2 0x1f577df 39 0x1963e058a3d7d3c0293387d341a2b242a1426641b321906c8180a0e01d20d11b11b0137020304]⟩,⟨2,0xcdc0a122a8a574fefee,0x1200100110100,[.raw 2 0x1fdf5df 17 0x13d01380134012e040c020b0131020304]⟩,⟨2,0x820ba85e66eb270f074a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xa434daf53df90bb980,0x1001101110200,[.raw 2 0x1f5d5ff 8 0x136020133020304]⟩,⟨2,0x16727bbacc634c8b844aa,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x115426792ab858532fb4c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x88f3b1d1c2783437151a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1673879f259f31ac1b6c,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13e02013a02230203020108]⟩,⟨2,0x7144263679dcc5a34226,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13e020304013a0223020106]⟩,⟨2,0x5b820a5b955392dc98cc,0x200100110100,[.raw 2 0x3fdf5df 17 0x13d01380134012e02090131020c020306]⟩,⟨2,0x1bcfa77dd6b141340e4c,0x110011000201,[.raw 2 0x35f5ffd 16 0x1390137013406013d01390135020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1519.length) := [(0x8c636474cf83bd204234,3,40),(0x886c2565c9ead80198f2,3,42),(0x689e0d14e530d5b5f98,13,43),(0x28f258cebe866d467838,13,58),(0x72410808daea265258aa,14,57),(0x15713ef276c633d07b22a,14,58),(0x1742a5fd40c5d3d015232,15,55),(0x201f59ce093e7dd1e0ae,16,43),(0x2796c5e6c84a575a6f8e0,16,50),(0x983bc0798ad9c7abbc3a,16,55),(0x46db85f09b0e0dee238,16,57),(0x1bd7a4acd4284dd8fc924,16,61),(0x1e8bf24ccf03f3080cea6,17,58),(0x212ce8274bdb9c0736948,17,61),(0xcc062f8deb57fda9034,18,25),(0x492e1e1d06b16a1dfd7e,18,55),(0x16a0102320dcda944551e,18,61),(0x2a3e623c80cda8b157c4,20,25),(0x27961a84ff533e5e43cc8,20,36),(0x11f451136a5a2ee7e2316,21,49),(0x10e7ee9d27c83154b64a0,22,36),(0xce85490ac2634cf9e254,23,53),(0x25a586202724e441309a2,24,55),(0xf13328ba1d9fc5f76be8,25,25),(0x33d03ef5f76d471933d6,25,43),(0xf0e6fe7bcf1107865e9a,25,59),(0x16e5041680a35871c4a32,25,62),(0x5c08563378618788ac30,26,36),(0x1209b77611e44ea9cb502,29,49),(0x22d1ef06b3901a00a1142,29,55),(0xae07c161c199b80c20d2,29,56),(0x1cff1b3f5f827bb77340,30,31),(0x2397019a6ac7ae2920cf0,30,57),(0x10d3a8eb1cf66cc471fe,30,62),(0x1f1c6c7aed0b0241e34a,31,44),(0x4e4bd99188c9c5a07a40,31,45),(0x2b84b0a8b363c7d2866e0,31,49),(0x2969a06cb1c846219188,31,55),(0xb099500a81ae3320a0a,31,60),(0x5cffdff60de10a899ed58,32,36),(0xe59fd0223209229c2a4,32,44),(0x1a2d16e22e5f466672cfc,32,56),(0x2092ac09467ad32af0dee,33,44),(0x1cf8ce6a13ae9a8ec4b06,33,55),(0x1415ec0b81e5fbbd3b32a,36,43),(0x16349031fafe7f1ffb6fe,36,60),(0x4359305ae45a45cec2248,36,61),(0x1d3c73d710fa925d7e82,38,57),(0x271626d1d38033b54d53,42,45),(0x99e169d9efcbc6813779,43,44),(0x426fb1953afc26f8d2f0,43,45),(0x7201f6c68574e51346a4,43,49),(0xa2deb1c1af60534013ae,43,52),(0xf46472f2b3ff4f8aa77,43,55),(0x3fef7849234a515ea6cd,43,58),(0x176afce5de8c8c670acb7,45,52),(0x14e160e3b4b0d3fa689f7,45,59),(0x1e7fbc3b9b606c653c8bc,45,62),(0x90d3b14160a329609c8ee,49,50),(0x7f77b76b183a93419a42,49,57),(0x27f8bd943d2d6a5abb5e8,54,56),(0x2b5ce51db7143178717a0,55,58),(0x1ca38787a295c627d01a2,55,59),(0x18bc143bd306222c9dfde,56,56),(0x129ba3b5d7ab4b48b6fcb,56,61),(0x26a0fc10e73d2c187cfa0,57,60),(0x11afaf1ea5bdea0434f4a,58,58),(0x8ffb5ef8870860b91810,58,61),(0x54f88b9c7c66326ecbd1,61,61),(0x472d964c912a137cb50b6,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1519

namespace W113Vega13.C08.N1520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x337ec,0x210010000111,[.raw 2 0x3df7fd5 10 0x13302013a012d012c06]⟩,⟨2,17551,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13a0131012d06012e02]⟩,⟨2,64515,0x100100111200,[.raw 2 0x37df57f 10 0x12e0201390137012f06]⟩,⟨2,39969,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a012e012d06013102]⟩,⟨2,37853,0x1101001210001,[.raw 2 0x177ddfd 8 0x13a022304012702]⟩,⟨2,57058,0x121101010001,[.raw 2 0x375ddfd 23 0x193d193a19361934012b01280a201e1d0a146413012d02]⟩,⟨2,0x19d81,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e02013a0131012d06]⟩,⟨2,54630,0x2101101010001,[.raw 2 0x375ddfd 6 0x13a02012d02]⟩,⟨2,50325,0x1102101010001,[.raw 2 0x17dddfd 8 0x13a02013c020304]⟩,⟨2,0x1afac,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,38843,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a022304]⟩,⟨2,9840,0x110100000112,[.raw 2 0x35dffd7 35 0x13b0204bf3d04bf2d162b02260a210a20141a01f01901f017141201d2110a0e09b019]⟩,⟨2,30522,0x110100001112,[.raw 2 0x35dff57 32 0x13b020304323d193a323919384b364b344b2d042b032801265a190a12029319]⟩,⟨2,0x24bf9,0x110001020011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,21083,0x110002010011,[.raw 2 0x35ffdf5 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1520.length) := [(5777,0,0),(13557,0,1),(13534,0,2),(13557,0,3),(14036,0,4),(13966,0,5),(14754,0,6),(13709,0,7),(13813,0,8),(13923,0,9),(14712,0,10),(12941,0,11),(12243,0,12),(0x737df,0,55),(6446,1,1),(13151,1,2),(13598,1,3),(13719,1,4),(14177,1,5),(13354,1,6),(13068,1,7),(13620,1,8),(13574,1,9),(13435,1,10),(14060,1,11),(13630,1,12),(0x20a730,1,50),(0x819ad,1,59),(0x1037fd,1,61),(6105,2,2),(13646,2,3),(13200,2,4),(15366,2,5),(12839,2,6),(13277,2,7),(13215,2,8),(13199,2,9),(14002,2,10),(13793,2,11),(13687,2,12),(6805,3,3),(13558,3,4),(13586,3,5),(13533,3,6),(13568,3,7),(13590,3,8),(13566,3,9),(13555,3,10),(13555,3,11),(0x533e67,3,12),(0xd1737,3,17),(0x53e08,3,18),(0x42ee8,3,32),(24758,3,40),(0x133f2a,3,44),(0x34301d,3,45),(0x1d1bcd,3,53),(0x372301,3,56),(6645,4,4),(13860,4,5),(13434,4,6),(13597,4,7),(13300,4,8),(13448,4,9),(13682,4,10),(13565,4,11),(14021,4,12),(5655,5,5),(14177,5,6),(13979,5,7),(14001,5,8),(13999,5,9),(12808,5,10),(13457,5,11),(13745,5,12),(6229,6,6),(13426,6,7),(13282,6,8),(13215,6,9),(13115,6,10),(13942,6,11),(13904,6,12),(0x89199,6,16),(0x2544cb,6,49),(6552,7,7),(13537,7,8),(13507,7,9),(13471,7,10),(14006,7,11),(13836,7,12),(6734,8,8),(13368,8,9),(13624,8,10),(13701,8,11),(13840,8,12),(6660,9,9),(13632,9,10),(13621,9,11),(13828,9,12),(6311,10,10),(14037,10,11),(14125,10,12),(6562,11,11),(13126,11,12),(6104,12,12),(41964,12,43),(0x106c4e,12,59),(56806,13,59),(0x36237,15,36),(19725,16,43),(0x249d3,16,50),(67821,18,44),(0x64b42,19,55),(10952,20,57),(10633,23,55),(0x39dc2,24,25),(0x38289,24,36),(94293,24,52),(0x65497,24,59),(54617,24,61),(25887,25,43),(21855,25,53),(6825,25,58),(0x21ceb,26,55),(29847,27,36),(94826,27,55),(58071,28,55),(0x7add4,29,36),(7546,29,52),(0x3ccc1,29,61),(18077,31,55),(0x7f627,31,61),(0x5d81b,33,36),(0x18a8e,33,55),(0x21f26,35,56),(12762,36,38),(0x3bda8,36,39),(62105,36,43),(0x1582ef,36,46),(0x7dfa1,36,52),(0x1eb9a,36,60),(15457,41,55),(36937,43,44),(46724,43,45),(15312,43,55),(14651,43,56),(94686,43,61),(6397,44,44),(0xe318b,44,54),(47126,45,45),(0x96f92,45,50),(0x5d03e,45,57),(0x3309a,45,60),(0x825c0,47,61),(0xa90db,50,56),(10102,52,53),(0x6d094,53,55),(0x9fec2,54,56),(0x8d1b6,55,59),(0x2b78f,56,59),(0x797e6,58,58),(0x2ea26,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(374,![37,-16,-39,0,-14,40,-36,-15,-15,-15,-9,19,26]),(946,![10,5,-4,0,13,-1,-32,18,1,1,-14,-9,-40]),(496,![39,6,25,0,-1,-40,-7,2,2,2,-30,9,24]),(2322,![9,40,-4,0,-23,2,-2,29,-12,-12,18,-25,14])]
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
theorem conclusion : AffineWireTree.Solves t1520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1520

namespace W113Vega13.C08.N1524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e332,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x19906,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,51683,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,13011,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x39851,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x2003f,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x37edd,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,48392,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,62686,0x112001010011,[.raw 2 0x35fddf5 8 0x135020604013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1524.length) := [(2408,0,0),(4601,0,1),(4237,0,2),(4598,0,3),(4785,0,4),(4241,0,5),(4732,0,6),(5386,0,7),(4675,0,8),(4628,0,9),(4651,0,10),(3865,0,11),(4545,0,12),(2339,1,1),(4536,1,2),(4579,1,3),(4530,1,4),(4494,1,5),(4739,1,6),(4759,1,7),(4547,1,8),(4542,1,9),(4610,1,10),(4382,1,11),(4584,1,12),(2386,2,2),(4555,2,3),(4500,2,4),(4729,2,5),(4477,2,6),(4104,2,7),(4544,2,8),(4530,2,9),(4491,2,10),(4875,2,11),(4553,2,12),(2264,3,3),(4572,3,4),(4509,3,5),(4542,3,6),(4503,3,7),(4490,3,8),(4538,3,9),(4530,3,10),(4536,3,11),(4522,3,12),(0x3944c,3,14),(0x4980a,3,15),(60946,3,17),(0x1a281,3,27),(0x2c615,3,40),(12935,3,42),(0xcb9fc,3,47),(0x2e139,3,50),(0x26102b,3,51),(0x6b7cc,3,52),(0x1ff740,3,53),(0x1bf6a8,3,58),(2223,4,4),(4598,4,5),(4153,4,6),(4335,4,7),(4458,4,8),(4451,4,9),(4532,4,10),(4868,4,11),(4487,4,12),(2307,5,5),(4567,5,6),(4339,5,7),(4615,5,8),(4627,5,9),(4503,5,10),(4609,5,11),(4537,5,12),(2492,6,6),(4504,6,7),(4441,6,8),(4462,6,9),(4717,6,10),(4911,6,11),(4617,6,12),(21629,6,40),(0x3bb42a,6,44),(0x48eea9,6,45),(0xf42a4,6,49),(0x28b9d1,6,55),(0xf5cc0,6,56),(0x610c3,6,58),(2522,7,7),(4348,7,8),(4386,7,9),(4658,7,10),(4418,7,11),(4529,7,12),(28416,7,56),(2229,8,8),(4479,8,9),(4525,8,10),(4777,8,11),(4540,8,12),(2264,9,9),(4526,9,10),(4772,9,11),(4527,9,12),(2299,10,10),(4522,10,11),(4595,10,12),(2160,11,11),(4621,11,12),(2284,12,12),(0x48a73,12,14),(14553,12,43),(0x1997da,12,50),(0x5549dd,12,57),(0x36b24,13,56),(0xb4b50,20,56),(0x483f4,22,36),(0x19a03,22,52),(74759,23,36),(26509,23,56),(0x51f04,24,55),(81502,24,56),(47497,25,29),(0x37b42,25,36),(25347,25,43),(0x64fef,25,47),(0x22060,25,50),(0xd0e1c,27,36),(0x28a82,29,52),(0x6f03c,29,58),(0x31ebc,34,36),(6150,36,42),(0x3487a,36,43),(0x50183,36,44),(0xde016,36,49),(0xa5c08,36,52),(0x7ff24,36,55),(0x1da66b,36,56),(1077,38,56),(2604,40,57),(0x1bf1c,43,44),(97573,43,45),(39115,43,49),(56559,43,52),(11879,43,58),(0x42307,44,47),(0x51c58,44,54),(0x767b1,44,57),(0x26c86,45,45),(0x75f3d,45,47),(0x4094a,45,52),(0x1c6b7,45,56),(0x7d4b7,45,57),(0xe036c,45,58),(0x1cfd0d,47,49),(0x79cb6,47,52),(75074,47,58),(0x3b99e,49,50),(78706,49,52),(0x340ce,50,52),(0xb9fea,50,58),(46636,52,52),(69988,52,53),(0xccaa1,54,58),(0x3f899,55,55),(88403,55,57),(0x3cb50,56,56),(0x50876,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(136,![19,29,-14,0,4,-27,14,6,-30,-30,40,21,35]),(347,![32,9,-10,0,-27,8,-20,-20,-17,-17,3,40,-3]),(802,![40,8,-25,0,-1,-16,2,38,-5,-5,4,-23,0]),(2003,![4,-13,-2,0,21,2,-40,-4,1,1,-9,-9,-4])]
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
theorem conclusion : AffineWireTree.Solves t1524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1524

namespace W113Vega13.C08.N1525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x322c8e20c27f9dce1ac,0x110010000112,[.raw 2 0x35f7fd7 23 0x133020f3a05370a240221021d02170214021214031413]⟩,⟨2,0x503fbabb1f57213edf0,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x13f5b7196d709d888f6,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x2f059fe24d1f11482ae,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x234fcd9e4de33ea5670,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0xae0353f5fb5a98af88,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x120172374abbf74c95c,0x1001101111002,[.raw 2 0x1f5d57f 23 0xf3a05370a240221021d02170214021214031413013302]⟩,⟨2,0x325096ef4750bd6d6f2,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x430eeb1b0ac7ee24306,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x3a66265f516f1bdd4cc,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702013a020b04]⟩,⟨2,0x7a18b34b05784814c3c,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,0x125dc1f068c301e48fc,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,0x1e69447f118f5f7b000,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x3b909ccb7286c7b724,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x36f7eff8426729d6520,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1698ebdf19f153b1774,0x110110201110,[.raw 2 0x35d7f57 26 0x19351e33192e1e2c01283727141e0a1b0a1a201001a015013a02]⟩,⟨2,0x3b6036ac42c4a18ef44,0x1020010101110,[.raw 2 0x1ff7757 28 0x12d0201af3a7d3701af340328072664241e2101be1d01c80303a913]⟩,⟨2,0x1b8b98a4bded66698aa,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,0x1feae5db44f28124d3a,0x110001010211,[.raw 2 0x35fddf5 12 0x13901350134040608013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1525.length) := [(0xabe4f9346086100ca84,3,15),(0x4cf8ce97e24a5daba71c,3,16),(0x162c52c0f85468b95478,3,25),(0x5ebbdd7c34101f26160,3,26),(0x73fc2924d43904ba9ee,3,40),(0x1914a496499c5648e9c,3,42),(0x5cd2fa8c7e6b89787fc,3,43),(0x19e8d76932b1fa8bb6a0,6,31),(0x785f5e6fe946d9ee368,12,14),(0x3591ad62dc0507e28f0,12,17),(0x465db9ce518ccee834c,13,13),(0xab2fa8f0cb9498ca08,13,25),(0x15e87ef9d0936106014,14,14),(0x53aacef3fca8e40602c,16,50),(0x10f27ab9eccae1f62d10,16,52),(0x1f64c4ae58ee54fe794a,16,57),(0x16f1ed0f72d6fb679d2e,16,58),(0xf6187e3ea547f066ac,17,17),(0x8fa9695b954f651d946,17,57),(0x95c7a181688bd2d8df0,18,52),(0x318dde8b637cf8d52ee,18,58),(0x146a2dc958f3948d2024,20,36),(0x1e92f96387154b50712,20,52),(0x8f052d3e6c2612b0a50,20,55),(0x110281d2261226c2bb02,20,56),(0x1cb9b8c298cd1b8eb2b4,22,36),(0x701a0afa7f13b1f0784,23,55),(0x1d606b6d27dd01b0dae,23,56),(0x18448649cfafa045278,24,25),(0xa9a279982153558bec,24,49),(0x1b9c0ebdb050980e2a,24,56),(0xe1782f0f2f5cfe19b2c,24,58),(0x42fa9516b2dd779682c,25,29),(0xc0dbe677b2571e0f6a,25,43),(0x60cc1bef09e54881a14,25,47),(0x1ae423843c39afd2250,25,49),(0x60dc458cd5aeae08f6,25,53),(0x9ecbe391b92bcd97fee,25,56),(0x12ec9ccf732b0f537348,25,58),(0x7a9e6d7c084fdca9e48,26,45),(0xae7adb475be7c03375c,27,36),(0xb9cf758a30e7c60bbf4,27,56),(0x688d33fc8a8c23bbd90,28,36),(0x3433e5e24535e6e37254,29,36),(0xf5ef6c95dc04247106,29,37),(0x1afb4a0f9dad3808a2d0,29,44),(0x9b1f7b9d82a2d6d5140,29,49),(0x4e578456872b1fa03b4,29,52),(0x7da1125a666795f767c,30,56),(0x98096d81717fceaa00,31,52),(0x32856d5232a36841f9a,31,55),(0xd11ff905c77e416a046,31,56),(0x1f868b02722eb691dba8,32,36),(0x5f594c180afc652deae,32,44),(0x26a070a221c53e54214,33,44),(0x71d740106a8d86a1b36,33,52),(0x13ab674d84324fbb9a6,36,42),(0x69513cf1cefde4d8472,36,43),(0x261be0fde871a85622,38,49),(0x173eae1b1994a38ae01,38,55),(0x2ec59daf123b0f46f3a,38,56),(0x6ca63b95dd36b2923,40,43),(0x68f24225d1caf61c9c,40,58),(0x18c1402b0d55a6a5579,41,56),(0x21b7f71ae690023903,43,49),(0x1ad6d2317488cd71b55,43,52),(0x9e296bd6fc64e789c8,43,53),(0x2ba12b87178068c5780,43,56),(0x2ee9b69a8d9e458f12ec,44,58),(0x51b5fe8fdafed150c87d,47,49),(0x53821a321acbc2aba34,53,58),(0xe76724296d1627bdb90,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 99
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
theorem conclusion : AffineWireTree.Solves t1525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1525

namespace W113Vega13.C08.N1526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7c73600,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x4e99257,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x6047097,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0xb4306c7,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,0x6d4b041,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x3104a44,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x419a0d3,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x2ccd20e,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,0x44c9d52,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3cc1935,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x1aee5b4,0x1121101010001,[.raw 2 0x175ddfd 32 0x1af3901af371932192f082b01280226462001a01d0a1208fe0c03a917013802]⟩,⟨2,0x30f80ac,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1526.length) := [(8161,0,0),(15106,0,1),(14370,0,2),(14001,0,3),(13654,0,4),(11894,0,5),(14035,0,6),(15165,0,7),(13263,0,8),(13466,0,9),(14987,0,10),(14350,0,11),(15370,0,12),(7363,1,1),(14385,1,2),(14230,1,3),(14234,1,4),(13234,1,5),(0x12625a2a,1,6),(14361,1,7),(13921,1,8),(13897,1,9),(14314,1,10),(14233,1,11),(14488,1,12),(0xa81fd2c,1,57),(7049,2,2),(14244,2,3),(13569,2,4),(13786,2,5),(14511,2,6),(14593,2,7),(14109,2,8),(14040,2,9),(14614,2,10),(14431,2,11),(14215,2,12),(7115,3,3),(14024,3,4),(14252,3,5),(14159,3,6),(14197,3,7),(14223,3,8),(14166,3,9),(14206,3,10),(14206,3,11),(14204,3,12),(0x107e8532,3,15),(0x2f6b4f0b,3,19),(0x23e8b6c8,3,24),(0x142e4516,3,28),(0x37a5b661,3,34),(0x29cec87,3,40),(0x44b78,3,43),(0x2a0abda2,3,46),(0xb93f294,3,52),(0x1087ff18,3,53),(0x35d16c8,3,54),(7365,4,4),(14998,4,5),(14745,4,6),(13551,4,7),(14174,4,8),(14368,4,9),(13884,4,10),(14231,4,11),(13102,4,12),(8319,5,5),(14480,5,6),(12885,5,7),(15003,5,8),(14910,5,9),(13257,5,10),(13926,5,11),(12806,5,12),(6613,6,6),(13909,6,7),(14332,6,8),(14277,6,9),(13620,6,10),(13713,6,11),(14388,6,12),(0x14743cf,6,16),(0x330229b2,6,44),(0x1d616373,6,45),(0x3ab55bb1,6,49),(0x851ace23,6,55),(7506,7,7),(13829,7,8),(13810,7,9),(14696,7,10),(14127,7,11),(15335,7,12),(0x27d7a11a,7,56),(7300,8,8),(14484,8,9),(13959,8,10),(14162,8,11),(13913,8,12),(7232,9,9),(13895,9,10),(14054,9,11),(13867,9,12),(7165,10,10),(14119,10,11),(14840,10,12),(7082,11,11),(14499,11,12),(7376,12,12),(0x3723eb6b,12,25),(0x409b07a,12,43),(0x4e358779,12,46),(0xe53de97,12,50),(0x7d4a9859,12,55),(0x3e85b3c,13,25),(0x153c2e3,14,25),(0x80c4e60,15,56),(0x173fe1f,16,43),(0x16a7426,18,24),(0xde27958,20,36),(0x2d39270,22,25),(0x176028c2,23,56),(0x1e02e98,24,55),(0xaefcf3d,24,56),(0x465a85,25,26),(0x2543e25,25,28),(0xa16f559,25,29),(0x2bd47,25,42),(0x1f84ca4,25,43),(0x1885cfd6,25,47),(0x2cc701c,25,53),(0x28400e8,25,54),(0x13bccc58,26,36),(0x204009b,27,56),(0x13c5a53b,28,36),(0x20bac9d9,29,36),(0x92c1a3e,29,52),(0x1080e1bb,29,57),(0x794ea2e,31,45),(0xd1c2ad1,33,36),(0x2bde6522,34,36),(0x1b183af6,36,39),(0x5390869,36,43),(0x9568b6f2,36,46),(0x452d0a36,36,50),(0x3a8dcaf9,36,54),(0x4b452075,36,56),(0x2b77826,37,56),(0x2fe89f84,39,56),(0x48061,41,56),(0x3caf8ae,43,44),(0x4d47728,43,57),(0x1aa3a202,44,50),(0x2346a37,45,55),(0x55804d15,47,56),(0x2035db75,47,57),(0x13016dbd,50,57),(0xc923039,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9b53f,![30,21,-36,0,-13,-25,30,9,-19,-19,40,28,-29]),(0x10c330,![40,-2,4,0,-14,-39,-4,28,-16,-16,15,2,14]),(0x61119,![22,40,-3,0,8,-25,-5,-12,-15,-15,16,14,6]),(0x6f49e,![13,-6,21,0,-21,-17,-15,24,2,2,-6,-5,40]),(80140,![32,-10,-11,0,-17,-22,9,32,2,2,-1,1,-40]),(0xbc0bf,![20,-35,12,0,11,-6,-40,14,-4,-4,-14,-18,5]),(0x1042db,![31,15,4,0,-34,-40,8,36,4,4,11,2,11]),(0xae615,![35,31,-11,0,34,-20,-22,-30,-40,-40,26,22,8]),(0x1a62f9,![12,-4,-12,0,4,-4,6,5,0,0,-3,0,-40]),(8002,![40,16,1,0,-5,-35,-13,13,-16,-16,13,9,8]),(0xd2654,![6,-20,9,0,22,4,-40,-7,-4,-4,-12,-13,8])]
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
theorem conclusion : AffineWireTree.Solves t1526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1526

namespace W113Vega13.C08.N1529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3701e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,91250,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,2274,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,83607,0x110201010011,[.raw 2 0x35fddf5 33 0x1fa3a193201c83101fa2d0b2b012807b6245a20141e01d21d0a0d068717013702]⟩,⟨2,0x31300,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020138012d012c06]⟩,⟨2,31277,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,27629,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,71907,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x1edd1,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013102]⟩,⟨2,0x1ca44,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,21541,0x1001101110200,[.raw 2 0x1f5d5ff 8 0x136020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1529.length) := [(2864,0,0),(5664,0,1),(5718,0,2),(5771,0,3),(5524,0,4),(5567,0,5),(5685,0,6),(5982,0,7),(6020,0,8),(5914,0,9),(5858,0,10),(5396,0,11),(5590,0,12),(2888,1,1),(5736,1,2),(5683,1,3),(5634,1,4),(5537,1,5),(5715,1,6),(5948,1,7),(5850,1,8),(5884,1,9),(5824,1,10),(5456,1,11),(5704,1,12),(2772,2,2),(5640,2,3),(5787,2,4),(6176,2,5),(5687,2,6),(5108,2,7),(5290,2,8),(5312,2,9),(5444,2,10),(6277,2,11),(5744,2,12),(2837,3,3),(5785,3,4),(5676,3,5),(5697,3,6),(5665,3,7),(5640,3,8),(5693,3,9),(5716,3,10),(5697,3,11),(5683,3,12),(19136,3,15),(0x21436,3,21),(0x6e869,3,32),(0xab863,3,37),(0x1a3d2f,3,39),(0x1f1bd,3,40),(12854,3,41),(0x16ade6,3,45),(64617,3,48),(0xbd9f3,3,50),(0x25ba3,3,54),(0x66cd9,3,57),(2756,4,4),(6009,4,5),(5702,4,6),(5413,4,7),(5609,4,8),(5456,4,9),(5604,4,10),(6086,4,11),(5747,4,12),(2204,5,5),(5727,5,6),(6785,5,7),(6256,5,8),(6259,5,9),(5992,5,10),(4793,5,11),(5739,5,12),(2862,6,6),(5675,6,7),(5665,6,8),(5712,6,9),(5695,6,10),(5725,6,11),(5711,6,12),(0x10f2ad,6,24),(0x17752e,6,39),(0xeabb7,6,44),(0x1196eb,6,48),(0x3152cb,6,49),(0x6fd60,6,51),(0x6f730,6,53),(0x3e90a,6,58),(2444,7,7),(5321,7,8),(5416,7,9),(5578,7,10),(6207,7,11),(5578,7,12),(2749,8,8),(5628,8,9),(5687,8,10),(5815,8,11),(5567,8,12),(2881,9,9),(5766,9,10),(5754,9,11),(5574,9,12),(2871,10,10),(5652,10,11),(5622,10,12),(2755,11,11),(5909,11,12),(2887,12,12),(0x6bf2c,12,57),(0x1ced7,13,50),(15423,18,57),(14457,22,29),(0x1b307,23,39),(9459,24,43),(0x23ed7,24,55),(13680,25,29),(0x419c0,25,36),(8513,25,43),(0x1a37d,25,47),(19180,25,50),(33445,25,52),(0x203bb,29,50),(0x3cbff,29,55),(16476,31,52),(47815,32,35),(0x3f97d,32,58),(0x519b1a,35,36),(0x17e313,35,44),(0x22c309,35,45),(0x2a88f3,36,39),(0x1aa72,36,43),(0x4c914,36,47),(0x1c1ec1,36,50),(0x122a44,36,52),(0x300de,36,53),(0x747c2,36,55),(0xc3b62,36,57),(0x7697d,39,47),(0x5bf2b,39,49),(0xe7b81,39,52),(4198,40,43),(28190,40,57),(43963,43,44),(52434,43,45),(66125,43,49),(53045,43,52),(16820,43,53),(25302,43,55),(0x23ade,43,58),(0xf55ed,44,50),(59793,44,57),(29217,45,46),(0x184b68,45,47),(0xb0fe2,45,50),(81542,45,52),(0x4af2b,45,53),(78058,45,54),(0xbdf56,45,55),(0x7e791,45,57),(0x80eb8,45,58),(0xd969a,47,49),(0xb6db5,49,49),(7300,49,50),(0x4ac7a,52,52),(0xe7e77,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33,![7,7,-18,0,-11,40,-1,-31,-15,-13,-6,23,-3]),(249,![29,16,-34,0,-22,21,-1,11,21,31,22,-40,-19]),(0x2be2f,![3,4,-1,0,-2,-4,0,1,-1,-2,2,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t1529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1529

namespace W113Vega13.C08.N1530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2098e,0x210010000111,[.raw 2 0x3df7fd5 10 0x133020138012d012c06]⟩,⟨2,0x271d3,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,8056,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013a02]⟩,⟨2,63088,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380131012d06]⟩,⟨2,70635,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013102]⟩,⟨2,17287,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013a02]⟩,⟨2,29461,0x1121001010011,[.raw 2 0x177ddf5 12 0x1380135012d020608013a02]⟩,⟨2,68959,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0138012d060135020604]⟩,⟨2,35153,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,12194,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,77818,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0201380135012d020608]⟩,⟨2,0x1d58a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,9477,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,53153,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,36373,0x121101010001,[.raw 2 0x375ddfd 12 0x13a01380135020608012d02]⟩,⟨2,8034,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,12638,0x1020010101110,[.raw 2 0x1ff7757 12 0x12d02013a01380135020608]⟩,⟨2,83741,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1530.length) := [(923,0,0),(1372,0,1),(896,0,2),(1715,0,3),(2295,0,4),(1597,0,5),(2507,0,6),(1264,0,7),(2230,0,8),(2783,0,9),(1182,0,10),(1832,0,11),(1267,0,12),(430,1,1),(2004,1,2),(1746,1,3),(2059,1,4),(2275,1,5),(1411,1,6),(1686,1,7),(1700,1,8),(1541,1,9),(1164,1,10),(1256,1,11),(2459,1,12),(0x57f9e,1,50),(1369,2,2),(1765,2,3),(1057,2,4),(2394,2,5),(883,2,6),(2120,2,7),(1906,2,8),(752,2,9),(2154,2,10),(964,2,11),(2261,2,12),(864,3,3),(1654,3,4),(1724,3,5),(1748,3,6),(1746,3,7),(1739,3,8),(1712,3,9),(1716,3,10),(1745,3,11),(1736,3,12),(0x11325f,3,13),(0xb0449,3,18),(0x18e86a,3,35),(0x531f3b,3,36),(27151,3,40),(22817,3,41),(27805,3,43),(0x28f665,3,45),(0x17b7ae,3,48),(0x170f53,3,49),(0x84345,3,50),(0x345123,3,53),(93632,3,56),(907,4,4),(1123,4,5),(2276,4,6),(1829,4,7),(1628,4,8),(2214,4,9),(1847,4,10),(2041,4,11),(976,4,12),(886,5,5),(1070,5,6),(2136,5,7),(1370,5,8),(800,5,9),(2385,5,10),(1585,5,11),(1879,5,12),(1170,6,6),(1233,6,7),(1441,6,8),(2460,6,9),(1355,6,10),(2619,6,11),(1322,6,12),(0x22b877,6,44),(0x1a9456,6,45),(0x1e7abb,6,49),(0x16dfb0,6,55),(0x1612a3,6,57),(474,7,7),(1911,7,8),(1385,7,9),(1668,7,10),(1966,7,11),(2211,7,12),(436,8,8),(1302,8,9),(1859,8,10),(2171,8,11),(1948,8,12),(1249,9,9),(1488,9,10),(2808,9,11),(1048,9,12),(644,10,10),(1166,10,11),(2485,10,12),(715,11,11),(1335,11,12),(751,12,12),(28128,12,43),(0x1a7627,12,57),(0x1bb81,13,50),(0x21c27,18,57),(83011,24,35),(45432,25,25),(39163,25,36),(2555,25,40),(21007,25,43),(0x67772,25,45),(0x46db6,25,49),(7584,25,52),(0x3d375,25,53),(0x2e4f0,25,58),(0x377e7,29,51),(34429,29,52),(34634,29,55),(18479,29,57),(0x2a38e,31,45),(5639,31,49),(0x401123,35,36),(0x3e0cd,36,43),(0xa85fa,36,47),(0x2d261e,36,50),(0x2aec1,36,53),(0x1046b8,36,57),(0xd41da,36,58),(73299,43,44),(87414,43,45),(43770,43,49),(46990,43,52),(40848,43,53),(25094,43,55),(0x32d6c,44,50),(0x1c527a,44,57),(0x16e763,44,58),(0xa5e38,45,45),(0x122c99,45,50),(0x1013d5,45,52),(0x236fbc,45,55),(0xbd752,45,57),(0x260fb,45,58),(0x7fbe4,47,49),(0x16ddb6,49,50),(0x4fbf8,49,57),(0xd759b,49,58),(0x2277a,50,53),(43857,52,53),(0x9ba6e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37499,![2,0,-3,0,0,2,-4,0,0,1,0,-1,-1]),(220,![18,-23,10,0,19,-4,-22,-27,-40,-19,-13,34,32]),(1117,![14,-18,-2,0,-4,-5,7,40,-22,-1,-8,-18,8]),(430,![26,40,3,0,-23,-32,-7,14,-26,-22,39,26,-27]),(1625,![29,-10,-38,0,20,-25,36,-12,-1,40,-16,26,-23])]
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
theorem conclusion : AffineWireTree.Solves t1530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1530

namespace W113Vega13.C08.N1534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x43a9a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,19733,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,43686,0x120100010011,[.raw 2 0x37dfdf5 14 0x13502240401390136012d020308]⟩,⟨2,85671,0x120100011011,[.raw 2 0x37dfd75 14 0x135022402030601390136012d06]⟩,⟨2,12974,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,9727,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x28905,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,15328,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,61637,0x1001210101100,[.raw 2 0x1f7775f 26 0x137022d3c142e142d012b5a240a210a202e1d0a190210018c15]⟩,⟨2,47559,0x200100111100,[.raw 2 0x3fdf55f 25 0x12e020f3c0539053805350531021904140211020e0a031915]⟩,⟨2,14301,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,20695,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,98182,0x110201010011,[.raw 2 0x35fddf5 26 0x2d3c142e142d012b5a240a210a202e1d0a190210018c15013702]⟩,⟨2,59522,0x112001010011,[.raw 2 0x35fddf5 8 0x135020604013702]⟩,⟨2,39827,0x1101201010001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,27864,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1534.length) := [(2746,0,0),(5001,0,1),(4488,0,2),(4764,0,3),(4692,0,4),(4237,0,5),(4427,0,6),(5098,0,7),(4210,0,8),(5336,0,9),(5004,0,10),(4775,0,11),(4996,0,12),(2622,1,1),(4689,1,2),(4789,1,3),(4461,1,4),(4326,1,5),(4878,1,6),(4655,1,7),(4603,1,8),(5017,1,9),(5235,1,10),(5332,1,11),(4939,1,12),(70660,1,50),(0x24e6c,1,57),(2659,2,2),(4809,2,3),(4594,2,4),(4731,2,5),(4661,2,6),(4212,2,7),(5216,2,8),(4272,2,9),(5058,2,10),(5399,2,11),(4706,2,12),(2419,3,3),(4761,3,4),(4820,3,5),(4807,3,6),(4839,3,7),(4815,3,8),(4790,3,9),(4819,3,10),(4818,3,11),(4795,3,12),(0x4004d,3,15),(91893,3,40),(16511,3,41),(4172,3,43),(0x81c46,3,51),(0x1be43,3,60),(2550,4,4),(5381,4,5),(4739,4,6),(4750,4,7),(4838,4,8),(4660,4,9),(4502,4,10),(4451,4,11),(4870,4,12),(2974,5,5),(5278,5,6),(4987,5,7),(5269,5,8),(4409,5,9),(4055,5,10),(3922,5,11),(4525,5,12),(2602,6,6),(4537,6,7),(5027,6,8),(4585,6,9),(4827,6,10),(4916,6,11),(4787,6,12),(0x529ac,6,46),(0x56ee1,6,52),(0xb8425,6,55),(0x498c7,6,58),(2454,7,7),(4410,7,8),(5156,7,9),(4916,7,10),(4743,7,11),(5022,7,12),(2703,8,8),(4188,8,9),(4708,8,10),(4935,8,11),(4580,8,12),(2701,9,9),(5014,9,10),(4811,9,11),(5050,9,12),(2543,10,10),(5123,10,11),(4772,10,12),(2639,11,11),(4723,11,12),(2444,12,12),(0x7ea6f,18,44),(15233,18,58),(0x3bd89,22,53),(0x6b26c,22,60),(5640,24,43),(0x1f322,24,50),(6150,25,43),(0x4f599,25,45),(0x2b62d,25,53),(40480,25,56),(40556,25,58),(0x44241,25,60),(0x2c01e,29,35),(0x3a6c7,29,39),(0x381d5,29,50),(0x2b82b,29,52),(0x2c649,29,55),(0x565d7,30,45),(0x450e7,31,45),(0x51092,31,58),(42720,34,43),(0x12a53c,35,45),(0x231c75,35,53),(0x700e6,35,58),(0x87300,35,60),(0x61d25,36,39),(0x29f2f,36,43),(0x1869cf,36,45),(0x7bb05,36,50),(0x9f259,36,52),(0x153eb3,36,53),(1982,39,43),(0x5744f,39,52),(0xa9acd,39,57),(0x5dd91,39,60),(60478,43,44),(7128,43,49),(67217,43,51),(30545,43,53),(7583,43,55),(23623,43,57),(99912,43,60),(0x341e81,44,50),(0x60d9d,44,58),(0xaab1a,45,46),(0x99e68,45,50),(43852,47,57),(0x72fa6,47,60),(57475,49,57),(0xe709c,50,53),(0xfe1c9,50,58),(0x31c3e7,50,60),(0x3ea46,53,57),(0xd0d10,55,57),(0x289ce4,55,58),(26933,57,59),(0xeeb1b,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56,![1,19,34,0,6,-32,22,40,12,9,-20,-33,-25]),(505,![6,-40,17,0,21,7,-37,2,5,-14,-17,-18,-5]),(0x26e2a,![1,0,2,0,-1,-1,1,3,1,0,0,-2,-4]),(760,![13,2,17,0,-13,-9,5,30,14,1,-4,-24,-40]),(1065,![26,15,-4,0,-13,-40,-18,10,-24,23,18,14,9]),(1302,![15,-11,-40,0,14,25,-3,25,-24,24,-15,-33,9])]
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
theorem conclusion : AffineWireTree.Solves t1534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1534

namespace W113Vega13.C08.N1535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x7848a98370d53bb6,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x2dbbf9e607aaccba,0x210010001111,[.raw 2 0x3df7f55 12 0x133020304013a0138012c06]⟩,⟨2,0x46962e659ebdfa7e,0x20110100100,[.raw 2 0x3fd77df 18 0x13c013a01390224080135020c0206020308]⟩,⟨2,0x2d1c684df3aa79f8,0x20110101100,[.raw 2 0x3fd775f 16 0x13c0139012d0224080135020c020606]⟩,⟨2,0xe0fb9916facbf2a,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13c0139012d02240801380223020106]⟩,⟨2,0x3f706cbfcd7a0c8,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,0x3e98a8bc56b33cc8,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,0xbb92328e3b65004,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x65c78fd0833c839a,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x12272829ec9569a6,0x110011001211,[.raw 2 0x35f5f75 12 0x130020304013c013a013806]⟩,⟨2,0x149c509eaf121538,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13c013a0138060130020304]⟩,⟨2,0x71768341b026c432,0x120101010011,[.raw 2 0x37dddf5 16 0x1350224020606013c0139012d020c08]⟩,⟨2,0x9c3650bc31e577c,0x1121001010011,[.raw 2 0x177ddf5 16 0x135020c020606013c0139012d022408]⟩,⟨2,0x55f185875421d18e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x6a5a4b75b6335588,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2579264886ebd498,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13a0138012e060131020304]⟩,⟨2,0x1a91c4ef49e0cf88,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13c020c04013102]⟩,⟨2,0xa386b41e7f814e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x171c24374d7aa286,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x2904d79a49e0799a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x23444ccffc19b768,0x1101201010001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x432a04f4db16f3c,0x1101201010011,[.raw 2 0x177ddf5 14 0x138020104013c0139012d022408]⟩,⟨2,0x9b36e99e0d04b8c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x24f2dd530451ac04,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,0x4c8b72976385504,0x101201010011,[.raw 2 0x377ddf5 14 0x13b02013c0139012d0224020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1535.length) := [(0x3e5f93270cb2e878,3,14),(0xd548c05dc09644,3,15),(0xef3b3f3527a73cf0,3,26),(0x739a1cc73476685c,3,38),(0x1a40c61e1cca36a8,3,40),(0x648549a205b63b00,3,43),(0xc1f6714c3899961c,6,30),(0x83161ec2f2303fdc,6,59),(0x6440b1163dc749d6,16,45),(0x3b5325ba472a4f30,16,50),(0x9b7f122b44342f8,17,17),(0x1987ebe92c7ec668,17,56),(0x171961292d0e97e0,19,36),(0x12e78a5549b531604,20,57),(0x156eb9bceb06ccdd0,22,36),(0x6eacd112097102b6,23,58),(0xc15f448f9c11b034,24,45),(0x3469be62d875a32c,24,60),(0x59a79b5a218c4cb4,25,25),(0x1da992dd23952798,25,34),(0xb5d2209224d14ef8,25,39),(0x178a48584a6738e0,25,43),(0x7db36a7445080ec6,25,44),(0x61ad9cac8983f6da,25,52),(0x1ff845e3b1e1bebc,25,53),(0x78d08d300f832ee2,25,55),(0xe8555fd7e7dfb274,25,57),(0x8f55409615b71ee,25,60),(0x143cd09cde01bc50,28,36),(0x32361be1015de4fe8,30,36),(0xd873dac611599710,30,58),(0x28cb62dd5fd439950,31,45),(0x7dec3b6ceaeb3fc8,31,49),(0x1ee6e5294dac1492a,31,57),(0x3568dd516a79b82d0,32,36),(0x10480ae5b1c58a222,32,44),(0x5e349414b4d78f62,32,58),(0xb03fc532377d1418,33,59),(0x11000d54dc24d868,36,42),(0x1256fc16217d2651a,36,43),(0xc9e2a90956abf7ec,36,53),(0x9c7f7103f2cb95066,36,60),(0x10fa8640c23eca8dc,39,57),(0x1b44589a9ba2ddd2,39,60),(0x2d5db7c45584d569,42,45),(0x1e2215c248aa5f30,42,58),(0x18536882fbf4b3c3,43,44),(0x557757aa01938ea5,43,45),(0x2c5f74d2a36e0471,43,46),(0x1d5cff0b6f327901,43,49),(0x3d08c09f35dfe7a3,43,53),(0xc369b3e40ae9686,43,55),(0x4ffc3ae482445dac,43,57),(0x2937df12f95b7bc62,44,50),(0x3b5c44d8861740d6,44,54),(0x7ab9236df6f30db97,44,60),(0x37b32aaeaa674314,45,46),(0x59bae7bcf7c8c79b,46,46),(0x1b2a40098ba6e4e79,49,50),(0x16b3c22d0a9490e4f,50,59),(0x7ba95ce1d5e29580,53,56),(0x25aab20dda2ea7411,55,60),(0x29326e3036387ef1e,56,56),(0x228ba41574ea5b28b,57,57),(0x41f38565cf921eccb,57,60),(0x77bb657d21df1dbd9,58,60)]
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
theorem conclusion : AffineWireTree.Solves t1535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1535

namespace W113Vega13.C08.N1536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18b90,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x2bb39,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,17027,0x1001101110200,[.raw 2 0x1f5d5ff 8 0x136020133020304]⟩,⟨2,36489,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,42928,0x110101001112,[.raw 2 0x35ddf57 39 0x13202030402ac3b7d3901963802c53702ac35193401962e072b0129012801fa2401be1903f419]⟩,⟨2,0x19b13,0x120101010011,[.raw 2 0x37dddf5 14 0x1350224020606013b012f012c06]⟩,⟨2,97913,0x1020110101100,[.raw 2 0x1fd775f 23 0x3c3b0537193201283c24021d0a180a1455110135020604]⟩,⟨2,42008,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,2353,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,48771,0x20110101110,[.raw 2 0x3fd7757 12 0x12702013b01380135020608]⟩,⟨2,0x1dd79,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,74842,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,17976,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,583,0x1121001010001,[.raw 2 0x177ddfd 12 0x13b01380135020608012702]⟩,⟨2,42827,0x1101001210001,[.raw 2 0x177ddfd 8 0x138022304012702]⟩,⟨2,1932,0x1001010110002,[.raw 2 0x1f775ff 39 0x2ac3b7d3901963802c53702ac35193401962e072b0129012801fa2401be1903f4190132020304]⟩,⟨2,66618,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1536.length) := [(7322,0,0),(15425,0,1),(15305,0,2),(15461,0,3),(16361,0,4),(16593,0,5),(15136,0,6),(14712,0,7),(15704,0,8),(14703,0,9),(15165,0,10),(15518,0,11),(15126,0,12),(7708,1,1),(15504,1,2),(15512,1,3),(15588,1,4),(15482,1,5),(15467,1,6),(15389,1,7),(15443,1,8),(15320,1,9),(15420,1,10),(15403,1,11),(15361,1,12),(0x277c52,1,50),(7779,2,2),(15407,2,3),(15411,2,4),(15327,2,5),(15795,2,6),(15462,2,7),(15547,2,8),(15519,2,9),(15537,2,10),(15402,2,11),(15370,2,12),(7687,3,3),(15471,3,4),(15421,3,5),(15515,3,6),(15398,3,7),(15477,3,8),(15513,3,9),(15465,3,10),(0x486ff2,3,11),(15396,3,12),(33889,3,13),(0x54f6c,3,19),(0x30ebc,3,32),(0x165673,3,35),(0x11164a,3,36),(0x19416,3,40),(1416,3,41),(40293,3,43),(0x585d8,3,44),(0x112883,3,53),(7346,4,4),(14654,4,5),(15499,4,6),(16419,4,7),(15070,4,8),(15866,4,9),(15491,4,10),(15464,4,11),(15755,4,12),(7294,5,5),(15213,5,6),(16153,5,7),(15005,5,8),(16007,5,9),(15601,5,10),(15504,5,11),(15787,5,12),(8021,6,6),(15614,6,7),(15596,6,8),(15419,6,9),(15547,6,10),(15230,6,11),(15338,6,12),(0x4d396,6,36),(0x39d2f,6,53),(0x14771e,6,55),(0x1db26,6,57),(7454,7,7),(15683,7,8),(14733,7,9),(15220,7,10),(15325,7,11),(15028,7,12),(7688,8,8),(15785,8,9),(15628,8,10),(15455,8,11),(15621,8,12),(0x58348,8,59),(7639,9,9),(15459,9,10),(15514,9,11),(15367,9,12),(7760,10,10),(15459,10,11),(15446,10,12),(7742,11,11),(15477,11,12),(7694,12,12),(0x3a8c3,13,50),(11779,16,43),(12701,16,50),(87818,19,59),(32368,22,59),(0x39c24,23,59),(1911,24,25),(0x290e0,25,25),(5415,25,43),(0x26b12,25,52),(0x8552f,25,53),(24002,25,55),(0x3cee5,26,59),(19904,27,59),(0x1d9b8,29,44),(0x25e1b,29,57),(0x34f72,30,39),(0x239df,31,57),(0x303b3,33,44),(0x1fbdf1,35,36),(0x3351d,36,43),(0xbafe7,36,44),(0xda585,36,46),(0x1b0d68,36,50),(0xa3bc2,36,53),(0x1601cc,36,54),(0x138c12,36,59),(0x187e7,39,44),(0x20397,39,57),(47372,39,58),(0x60297,39,59),(1066,41,59),(20395,42,59),(51244,43,44),(24646,43,49),(25737,43,53),(20286,43,57),(9912,43,59),(0x5a50b,44,50),(0x19ce9d,44,54),(0x998c7,44,55),(13099,46,46),(0xba163,46,53),(37732,46,55),(1635,46,56),(0x3247b,47,57),(0x86aac,49,50),(66488,50,53),(0x618db,50,58),(0x3fe4b,51,59),(0x4ffb3,52,53),(0x2dacb,53,56),(0x15d7c7,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65823,![0,0,3,0,1,-2,1,-2,-2,-2,-1,3,4]),(381,![22,-3,-20,0,2,15,-40,-10,-10,0,-8,11,4]),(614,![20,9,-3,0,29,-1,8,37,-24,-40,-24,-15,-22]),(668,![40,3,0,0,-35,-38,0,33,-15,24,7,0,14])]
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
theorem conclusion : AffineWireTree.Solves t1536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1536

namespace W113Vega13.C08.N1538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17360841f60c2ec22,0x211011000011,[.raw 2 0x3d75ff5 8 0x13102012e020c04]⟩,⟨2,0x14281b38b223b0986,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x32ceee75e2542f25a,0x110010001211,[.raw 2 0x35f7f75 8 0x133020304013602]⟩,⟨2,0x42905f0a3bebec1b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x131020c04012e02]⟩,⟨2,0x853a244db26ced36e,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,0x7df041f2a4ce75b1e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x2e07872ecc409c250,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x507601b60d8f17d5c,0x110101001112,[.raw 2 0x35ddf57 13 0x132020304193b012b01261907]⟩,⟨2,0x87c50c9feb4890682,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x33492eeb452d293b6,0x1001010110002,[.raw 2 0x1f775ff 13 0x193b012b012619070132020304]⟩,⟨2,0xc66e2bcf7705b250,0x1001010111002,[.raw 2 0x1f7757f 13 0x193b012b012632031909013202]⟩,⟨2,0x5ec77e22b70f3ad8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020138022304]⟩,⟨2,0x4b1de936d6d07eba0,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,0x5abaed98cf3c35b90,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,0x6bba844baaf211cfe,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x32d6e97cbfa1899ba,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012e020604]⟩,⟨2,0x26448507745a4de2,0x10210101110,[.raw 2 0x3df7757 6 0x12702013802]⟩,⟨2,0x49f3e08ef017c419e,0x1001010101102,[.raw 2 0x1f7775f 16 0x13b0136013404030801350224020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1538.length) := [(0x3364cbf57ace89ea02,1,50),(0xe77732c03de6592ec,3,13),(0x2dd269156e1244da28,3,18),(0x175c305f5bbeda6c28,6,20),(0x377d61682f5b2361e,12,43),(0x369aa40684acb3ebe,13,50),(0xeead8d77dc7d7c8c,13,52),(0x1d6ac62e8eadabcca6,13,58),(0x6a1f1dceb0013a634,13,59),(0x55813e291a8e918e8,14,45),(0x151aaa2462fa309c00,14,56),(0x5c20f73bc36834b8,14,58),(0x17707e95099979e5b2,15,45),(0x23cf4803597ef167e,16,50),(0x1d0953681da7c1a63c,16,58),(0xfc7fcb22a03fc45f0,17,56),(0x1320bbbab6dd1084a,17,59),(0x2e12e1519eae9785e,18,58),(0x700978e0e3b17243a,19,59),(0x283178b87b56db89c,20,30),(0x260448b2cfda0b8c5c,20,36),(0x14426ee9863c80e870,20,44),(0x24522b8c35b7783fd2,20,57),(0x21bfd0724524262018,22,36),(0x3f73508b9ce891258,24,52),(0x3166ecc357e0ea148,24,55),(0xaba1464d5b801f9ca,24,57),(0x7b5a1eb2b21805228,24,59),(0x950599bcd21298,25,43),(0x161c590da24aabdd00,25,57),(0x161c590da24aabdd00,25,59),(0x3dcce6820291adfdf2,26,45),(0xa6d81c2d60384a158,26,59),(0x2292afbe5bfddbef8,29,30),(0xbe7ee93e15b675040,29,36),(0xfb1dc4d2236a3906a,29,49),(0x2ac359b0089a25752,29,50),(0x88938aaf7195e4f4,29,57),(0x2a3d9dfda1b6c6b6ae,29,59),(0x4e020c89804701678,31,31),(0x4c63ed3a7daab712e,31,45),(0x7535073fd3403cbea,31,52),(0x562cf6cc81ebb49c,31,53),(0x1348bee551df1360ce,31,57),(0x29842ecf99d8cd0294,32,36),(0x270d882aa3400df42e,32,44),(0x2bd3b030419ffe043c,33,36),(0x770688367ad2003b4,33,45),(0x394acf7b296ee3466,33,59),(0xcb4635db7dff4d1c0,36,43),(0xcbf88686ef0b88d2a,36,50),(0x611078df2ea24113c,36,53),(0x4962f14c02bc9740d4,36,54),(0xfc14c37bbf4ad0ab,38,45),(0x2e7bd417891b77756,38,59),(0x1a8afcc4587abfca4,40,45),(0x461170c89e12fc09c,42,45),(0x1f9a9fef1a899078,43,43),(0x853d243014f364fe5,43,44),(0x226c6023492a6919d,43,45),(0x1ef155292d69f1b92,43,53),(0x4c9525fdddb402142,43,57),(0x2b09650e11e72d8de,43,59),(0x3e832b002b5c144dca,44,54),(0x1607a706a0a0ff210f,47,57),(0x2b8ac9bd12b77d945,49,50),(0x47bc24398cb7a1991,50,53),(0x378c4b10ba8ba4118,51,56),(0xfd915c83ae115a427,53,56),(0x41eeafe9fc335fb3e8,55,55),(0x1d0e3c1a8b9e653979,57,57),(0x7c05e6b2da1cdeb13,57,58),(0x89fe7fe57b24248e1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1538

namespace W113Vega13.C08.N1540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x8692c09b793f19486074,0x1101001010021,[.raw 2 0x177ddfd 6 0x13c02012702]⟩,⟨2,0x633296c767c54914e64,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x13c020a39053719341e2e01280a270220081e081404104115]⟩,⟨2,0x764949be6c8b56939c50,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x239ccf975e6b2a09499c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x20433bf0e5b2bdb14c8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x560ddda9d89c6664624,0x1210010000111,[.raw 2 0x1df7fd5 21 0x283c2834142f142d012b282412100a0e5511012c02]⟩,⟨2,0x168505593af98fe14408,0x110101021100,[.raw 2 0x35ddf5f 22 0x13b02019637019635062b01290a1a78193c1002c50f]⟩,⟨2,0x3cc370784a9c1324f83c,0x110201010011,[.raw 2 0x35fddf5 30 0x2ac3c7d3902ac2d0c2b022906d2244620141f321e01f01d068715013702]⟩,⟨2,0x5ee4397ad53d5c1e3c94,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x2b9a39a0a18735ce9598,0x120100010011,[.raw 2 0x37dfdf5 14 0x13502240401390136012d020308]⟩,⟨2,0x49cdc505f5636498485c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x85c6c813d7d21328c1a8,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x297d790957d6a96ee168,0x1002110101100,[.raw 2 0x1fd775f 8 0x137020135020604]⟩,⟨2,0x1667aa7fe571a82d1d40,0x1001010120011,[.raw 2 0x1f777f5 22 0x19637019635062b01290a1a78193c1002c50f013b02]⟩,⟨2,0x7692f92dd63391b25b8,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x3b0e1ba23bd5d86ac264,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x45fd43e51e91799abb0,0x1210011000011,[.raw 2 0x1df5ff5 14 0x13c0139012d022408012e020904]⟩,⟨2,0x2e74340375342746014,0x101101011002,[.raw 2 0x375dd7f 11 0x13a02192d012b012a1907]⟩,⟨2,0x43cb2fe2cd72fd4e2140,0x120100011011,[.raw 2 0x37dfd75 14 0x135022402030601390136012d06]⟩,⟨2,0x16ac786b7c35c37bf6bc,0x1020010101110,[.raw 2 0x1ff7757 25 0x12d02193b1939193819361934012b01281e1d0a1c0a147d15]⟩,⟨2,0x37ab5f2a2f902e299aa0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1540.length) := [(0x1a6938d356646b7f985a,3,43),(0xd5eafb64868bdc3f8d3c,6,46),(0x182280df100be516a97e8,6,53),(0xe00ca8fef67091c32480,13,50),(0x127390fc69683b9df9c8c,13,58),(0xa9e1371d6cea2940f960,14,45),(0x12e525223af6b24960f60,15,45),(0x1b6566a7ab9346ca2d26,16,43),(0x9424035c63208b91c554,16,45),(0xcfe6c321cb7870acaf30,16,60),(0x8feb0f66ad87323286f8,17,60),(0xb2af54b3637f7b49c898,18,44),(0x35438f72379caeb11064,18,45),(0x2ef36be478411aa3c5c8,20,36),(0x1b75a4fa7f3afdcfa3b8,21,57),(0x80cbc6b63c920d37f474,22,45),(0x49d9bf836bc2c6571b8c,22,57),(0xcda29f7f3fcbbc799a8,23,39),(0x1526eb75f8539804baec,24,43),(0x1048a676809e7fc401bc,24,54),(0xe96fb2721e5e271d5714,24,55),(0x3ed3e5039ca36ba010f8,25,25),(0x835141f184746553cbfc,25,39),(0xbfb8262bd3c4d1b232,25,43),(0x1448df1cc033221bb4f8,25,50),(0x83f993adaad46c553138,25,57),(0x5c48edbab92d5d5d494,25,58),(0x16e4e64dd83cd28b4dd08,26,36),(0x9c71a9cdd48b5e6b1a54,26,45),(0x25ac288a1fbb8b46fb14,26,57),(0xa0f83f6030b6df7bbac4,26,60),(0xef915742f43438610d38,27,36),(0x131e94a1dac0c600b6b9c,27,57),(0x1bf226e47b44ae7b5e30,29,52),(0x498d32fc80fcc6ff6b4,29,55),(0x38d164aa5bccaa982498,30,50),(0xb44794ebfd4bd8eeb058,31,39),(0x3cc0e0cd6aef5cc7d3ac,31,45),(0x1531fa5f72ec17fa565ec,31,49),(0x1a9ebb2cb8860d1e5b94,31,53),(0x142741fbe7048356f4b08,32,36),(0x51199b5b08ba0d728d4c,32,44),(0xd1d52a77af226b0bce2c,32,46),(0xdae628af64d07fa21cfc,32,58),(0xa43fad1f78870e1e4204,33,45),(0x85c80a9d3170fa9a274c,33,52),(0x1ff99a08519863a4e3c8,36,42),(0xf1f922500bd0e69cd49a,36,43),(0x62a6e2d9d8be2288bd2b0,36,46),(0x894df198463b0a957da,38,55),(0x10eb062b54a886bc1276,38,58),(0x23db7a71a4aaa84d1fb3c,39,57),(0x40f47d493ab083447b,40,43),(0x24e45202c917ca2afd60,40,45),(0x113f9c8e0a4249d7d0e6,40,58),(0xdadafbe0723bde53ef2,41,58),(0x262cb13009bab091c294,42,45),(0x3e5619861fc8c08a374,43,43),(0x4a9d0ae06fa15fc88032,43,44),(0x6df218f986c9770223a0,43,45),(0x2bb6dce5c9052333e9d8,43,53),(0x2211ece8e2800182aa6f,43,55),(0x9bbb21bb9520bafec76c,43,57),(0x93020c5e829ead7521b8,43,60),(0x67717b90d9b61a66ad16,44,50),(0x44677247ce2570968402,46,59),(0x111588a85b81b400c9b9c,46,60),(0x58865d916454c64faac2,49,50),(0xbaa58b218c075a6c75a0,53,60),(0x16080c19a75053160d68e,55,59),(0xbe93f6de82dd985c71ca,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1540

namespace W113Vega13.C08.N1541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xdefddb,0x1101001210001,[.raw 2 0x177ddfd 8 0x138022304012702]⟩,⟨2,0xe8be75,0x1101001210011,[.raw 2 0x177ddf5 10 0x1380223020106013c02]⟩,⟨2,0x106fc3d,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020606013c02]⟩,⟨2,0x215658,0x120100010011,[.raw 2 0x37dfdf5 14 0x13502240401390136012d020308]⟩,⟨2,0xc7316e0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x376ce0f,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x7013c0b,0x110010000211,[.raw 2 0x35f7ff5 8 0x133020136020304]⟩,⟨2,0x320ad48,0x1020110101100,[.raw 2 0x1fd775f 10 0x13c020c040135020604]⟩,⟨2,0x4d54571,0x20110101100,[.raw 2 0x3fd775f 10 0x13c020135020c020606]⟩,⟨2,0x155c2b2,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370201350224020606]⟩,⟨2,0xb1a274,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13c0201380223020106]⟩,⟨2,0x29364ad,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x12d5f60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013102]⟩,⟨2,0x61b84bb,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020131020c04]⟩,⟨2,0x1a309eb,0x1001101111200,[.raw 2 0x1f5d57f 8 0x136020304013302]⟩,⟨2,0x47ac8f,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1fb70da,0x110101021100,[.raw 2 0x35ddf5f 22 0x13b02019637019635062b01290a1a78193c1002c50f]⟩,⟨2,0x994cf9f,0x110201010011,[.raw 2 0x35fddf5 10 0x1350224020606013702]⟩,⟨2,0x6b0287,0x120100011011,[.raw 2 0x37dfd75 14 0x135022402030601390136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1541.length) := [(0x6400b,0,0),(0xc7d25,0,1),(0xc8523,0,2),(0xc81e9,0,3),(0xc7f2a,0,4),(0xc842f,0,5),(0xc83d1,0,6),(0xc84d2,0,7),(0xc850e,0,8),(0xc8413,0,9),(0xc82d7,0,10),(0xc8327,0,11),(0xc824b,0,12),(0x63bde,1,1),(0xc84c0,1,2),(0xc804c,1,3),(0xc80e9,1,4),(0xc875e,1,5),(0xa6d6e054,1,6),(0xc8751,1,7),(0xc85f9,1,8),(0xc83e0,1,9),(0xc80a8,1,10),(0xc7f20,1,11),(0xc826a,1,12),(0x6c6c820,1,50),(0x4348be89,1,57),(0x63ea2,2,2),(0xc842e,2,3),(0xc82d9,2,4),(0xc8434,2,5),(0xc7ffe,2,6),(0xc824f,2,7),(0xc859c,2,8),(0xc8341,2,9),(0xc849c,2,10),(0xc80a6,2,11),(0xc8290,2,12),(0x640bd,3,3),(0xc8267,3,4),(0xc82d0,3,5),(0xc825a,3,6),(0xc834d,3,7),(0xc8351,3,8),(0xc82d0,3,9),(0xc8300,3,10),(0xc828a,3,11),(0xc82ca,3,12),(0x158febc41,3,36),(0x64152,4,4),(0xc86d5,4,5),(0xc8725,4,6),(0xc8734,4,7),(0xc81fa,4,8),(0xc84db,4,9),(0xc8127,4,10),(0xc80ff,4,11),(0xc7d53,4,12),(0x64052,5,5),(0xc84fc,5,6),(0xc8261,5,7),(0xc7d56,5,8),(0xc820b,5,9),(0xc81a0,5,10),(0xc8416,5,11),(0xc8218,5,12),(0x63e76,6,6),(0xc7d1d,6,7),(0xc83b5,6,8),(0xc81ac,6,9),(0xc8338,6,10),(0xc82de,6,11),(0xc85c8,6,12),(0x388b7d5,6,44),(0x629c190d,6,58),(0x63d60,7,7),(0xc812e,7,8),(0xc8143,7,9),(0xc8339,7,10),(0xc8635,7,11),(0xc873b,7,12),(0x64139,8,8),(0xc817d,8,9),(0xc8444,8,10),(0xc85ce,8,11),(0xc85bf,8,12),(0x640d3,9,9),(0xc827f,9,10),(0xc8379,9,11),(0xc8456,9,12),(0x64142,10,10),(0xc833a,10,11),(0xc8526,10,12),(0x63fb9,11,11),(0xc82c0,11,12),(0x83b1c3fe,11,45),(0x63eec,12,12),(0x7253462f,12,58),(0xec8b1bc,13,45),(0xdd3a9de,13,50),(0x1afcb5c2,13,58),(0xc71f59,16,43),(0x2ff99c0,18,58),(0x56ee1b2,19,45),(0xd97d83a,22,36),(0x6762706,22,45),(0x32fb27e,25,25),(0x102f040b,25,36),(0x985cdbc,25,44),(0x19fd843c,25,53),(0x7966571,25,56),(0xe3c194b,26,45),(0x1ff24510,27,45),(0x2298b5bd,28,45),(0xb73c5f8,29,52),(0xa3edb02,29,55),(0x8998c20,29,58),(0x38704b3,30,45),(0xb13f11,32,58),(0xbfed81d,34,45),(0xeb146b0d,35,36),(0x993f731a,35,58),(0xc05bfe5,36,43),(0x1fec9c59,36,47),(0x105e5b653,36,50),(0x239d7a14,36,55),(0x63e8ca79,36,58),(0xe3e2a80,36,60),(0xe980470,39,57),(0x1efde6b,43,44),(0x3444680,43,49),(0x10ede49,43,57),(0x5381923,44,46),(0x632d794b,44,50),(0x1ea0abda,44,54),(0x222d1115,44,55),(0x67742c84,44,58),(0x2ac3132d,44,60),(0x14d03ed6,45,49),(0x15d4f904,45,53),(0x36f01b79,47,57),(0x5d3adb00,49,50),(0x39d7012e,50,53),(0x3aac321,50,59),(0x95d6eb2,51,57),(0xbe9fb67,52,53),(0xa789e44f,53,58),(0x563118c,55,57),(0x26ffbedb,55,59),(0x213bd415,56,58),(0x291464c9,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x393334a,![4,0,-1,0,1,-1,-3,2,-3,-1,-1,0,-1]),(36268,![22,-17,1,0,-40,-33,-7,9,22,5,25,3,20]),(41420,![1,-40,-6,0,12,11,-5,14,4,-3,-19,-26,24]),(0x927e8,![0,17,20,9,4,-19,5,-37,-12,5,0,29,40]),(0x110a5c,![20,-8,11,-2,-18,-40,28,32,-17,0,12,-3,3]),(0xedce3,![21,40,-26,21,9,-1,6,2,-8,-1,-1,-2,-9]),(0x3f966,![14,-8,-40,0,-15,8,-27,-2,27,12,25,-19,8]),(0x7bff1,![33,38,0,0,-18,-40,13,28,-4,12,4,-9,-2]),(0x8f2cc,![24,32,-5,0,36,-14,-34,-40,-18,-18,1,11,28]),(0x44b9899,![2,-2,-2,0,2,1,-1,3,-4,0,-1,-2,-1]),(0xdd282,![22,-20,-16,0,19,12,-11,26,-40,4,-15,-17,-10])]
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
theorem conclusion : AffineWireTree.Solves t1541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1541

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1541 : AffineWireTree.Solves t1541 goal := N1541.conclusion
theorem solve1540 : AffineWireTree.Solves t1540 goal := N1540.conclusion
theorem solve1539 : AffineWireTree.Solves t1539 goal := AffineWireTree.combine t1539 l1539 goal solve1540 solve1541
theorem solve1538 : AffineWireTree.Solves t1538 goal := N1538.conclusion
theorem solve1537 : AffineWireTree.Solves t1537 goal := AffineWireTree.combine t1537 l1537 goal solve1538 solve1539
theorem solve1536 : AffineWireTree.Solves t1536 goal := N1536.conclusion
theorem solve1535 : AffineWireTree.Solves t1535 goal := N1535.conclusion
theorem solve1534 : AffineWireTree.Solves t1534 goal := N1534.conclusion
theorem solve1533 : AffineWireTree.Solves t1533 goal := AffineWireTree.combine t1533 l1533 goal solve1534 solve1535
theorem solve1532 : AffineWireTree.Solves t1532 goal := AffineWireTree.combine t1532 l1532 goal solve1533 solve1536
theorem solve1531 : AffineWireTree.Solves t1531 goal := AffineWireTree.combine t1531 l1531 goal solve1532 solve1537
theorem solve1530 : AffineWireTree.Solves t1530 goal := N1530.conclusion
theorem solve1529 : AffineWireTree.Solves t1529 goal := N1529.conclusion
theorem solve1528 : AffineWireTree.Solves t1528 goal := AffineWireTree.combine t1528 l1528 goal solve1529 solve1530
theorem solve1527 : AffineWireTree.Solves t1527 goal := AffineWireTree.combine t1527 l1527 goal solve1528 solve1531
theorem solve1526 : AffineWireTree.Solves t1526 goal := N1526.conclusion
theorem solve1525 : AffineWireTree.Solves t1525 goal := N1525.conclusion
theorem solve1524 : AffineWireTree.Solves t1524 goal := N1524.conclusion
theorem solve1523 : AffineWireTree.Solves t1523 goal := AffineWireTree.combine t1523 l1523 goal solve1524 solve1525
theorem solve1522 : AffineWireTree.Solves t1522 goal := AffineWireTree.combine t1522 l1522 goal solve1523 solve1526
theorem solve1521 : AffineWireTree.Solves t1521 goal := AffineWireTree.combine t1521 l1521 goal solve1522 solve1527
theorem solve1520 : AffineWireTree.Solves t1520 goal := N1520.conclusion
theorem solve1519 : AffineWireTree.Solves t1519 goal := N1519.conclusion
theorem solve1518 : AffineWireTree.Solves t1518 goal := N1518.conclusion
theorem solve1517 : AffineWireTree.Solves t1517 goal := AffineWireTree.combine t1517 l1517 goal solve1518 solve1519
theorem solve1516 : AffineWireTree.Solves t1516 goal := AffineWireTree.combine t1516 l1516 goal solve1517 solve1520
theorem solve1515 : AffineWireTree.Solves t1515 goal := N1515.conclusion
theorem solve1514 : AffineWireTree.Solves t1514 goal := AffineWireTree.combine t1514 l1514 goal solve1515 solve1516
theorem solve1513 : AffineWireTree.Solves t1513 goal := N1513.conclusion
theorem solve1512 : AffineWireTree.Solves t1512 goal := AffineWireTree.combine t1512 l1512 goal solve1513 solve1514
theorem solve1511 : AffineWireTree.Solves t1511 goal := N1511.conclusion
theorem solve1510 : AffineWireTree.Solves t1510 goal := N1510.conclusion
theorem solve1509 : AffineWireTree.Solves t1509 goal := N1509.conclusion
theorem solve1508 : AffineWireTree.Solves t1508 goal := AffineWireTree.combine t1508 l1508 goal solve1509 solve1510
theorem solve1507 : AffineWireTree.Solves t1507 goal := AffineWireTree.combine t1507 l1507 goal solve1508 solve1511
theorem solve1506 : AffineWireTree.Solves t1506 goal := N1506.conclusion
theorem solve1505 : AffineWireTree.Solves t1505 goal := AffineWireTree.combine t1505 l1505 goal solve1506 solve1507
theorem solve1504 : AffineWireTree.Solves t1504 goal := AffineWireTree.combine t1504 l1504 goal solve1505 solve1512
theorem solve1503 : AffineWireTree.Solves t1503 goal := N1503.conclusion
theorem solve1502 : AffineWireTree.Solves t1502 goal := AffineWireTree.combine t1502 l1502 goal solve1503 solve1504
theorem solve1501 : AffineWireTree.Solves t1501 goal := N1501.conclusion
theorem solve1500 : AffineWireTree.Solves t1500 goal := N1500.conclusion
theorem solve1499 : AffineWireTree.Solves t1499 goal := AffineWireTree.combine t1499 l1499 goal solve1500 solve1501
theorem solve1498 : AffineWireTree.Solves t1498 goal := AffineWireTree.combine t1498 l1498 goal solve1499 solve1502
theorem solve1497 : AffineWireTree.Solves t1497 goal := AffineWireTree.combine t1497 l1497 goal solve1498 solve1521
theorem solve1496 : AffineWireTree.Solves t1496 goal := N1496.conclusion
theorem solve1495 : AffineWireTree.Solves t1495 goal := N1495.conclusion
theorem solve1494 : AffineWireTree.Solves t1494 goal := AffineWireTree.combine t1494 l1494 goal solve1495 solve1496
theorem solve1493 : AffineWireTree.Solves t1493 goal := N1493.conclusion
theorem solve1492 : AffineWireTree.Solves t1492 goal := N1492.conclusion
theorem solve1491 : AffineWireTree.Solves t1491 goal := AffineWireTree.combine t1491 l1491 goal solve1492 solve1493
theorem solve1490 : AffineWireTree.Solves t1490 goal := AffineWireTree.combine t1490 l1490 goal solve1491 solve1494
theorem solve1489 : AffineWireTree.Solves t1489 goal := AffineWireTree.combine t1489 l1489 goal solve1490 solve1497
theorem solve1488 : AffineWireTree.Solves t1488 goal := N1488.conclusion
theorem solve1487 : AffineWireTree.Solves t1487 goal := N1487.conclusion
theorem solve1486 : AffineWireTree.Solves t1486 goal := AffineWireTree.combine t1486 l1486 goal solve1487 solve1488
theorem solve1485 : AffineWireTree.Solves t1485 goal := N1485.conclusion
theorem solve1484 : AffineWireTree.Solves t1484 goal := AffineWireTree.combine t1484 l1484 goal solve1485 solve1486
theorem solve1483 : AffineWireTree.Solves t1483 goal := N1483.conclusion
theorem solve1482 : AffineWireTree.Solves t1482 goal := AffineWireTree.combine t1482 l1482 goal solve1483 solve1484
theorem solve1481 : AffineWireTree.Solves t1481 goal := N1481.conclusion
theorem solve1480 : AffineWireTree.Solves t1480 goal := N1480.conclusion
theorem solve1479 : AffineWireTree.Solves t1479 goal := AffineWireTree.combine t1479 l1479 goal solve1480 solve1481
theorem solve1478 : AffineWireTree.Solves t1478 goal := AffineWireTree.combine t1478 l1478 goal solve1479 solve1482
theorem solve1477 : AffineWireTree.Solves t1477 goal := N1477.conclusion
theorem solve1476 : AffineWireTree.Solves t1476 goal := AffineWireTree.combine t1476 l1476 goal solve1477 solve1478
theorem solve1475 : AffineWireTree.Solves t1475 goal := AffineWireTree.combine t1475 l1475 goal solve1476 solve1489
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1472 : Valid t1472 x := by
      refine push_valid 38 t1216 ⟨negLinear l1216, true⟩ x v1216 ?_
      change 0 < evalLinear (negLinear l1216) x
      rw [evalLinear_neg, e1216]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1472 : evalLinear l1472 x = signedMass w 3399 := eval_mask w 3399 l1472 (by decide +kernel)
    have v1473 : Valid t1473 x := by
      refine push_valid 38 t1472 ⟨l1472, false⟩ x v1472 ?_
      change 0 ≤ evalLinear l1472 x
      rw [e1472]
      exact hpos 3399 (by decide)
    have e1473 : evalLinear l1473 x = signedMass w 3207 := eval_mask w 3207 l1473 (by decide +kernel)
    have v1474 : Valid t1474 x := by
      refine push_valid 38 t1473 ⟨l1473, false⟩ x v1473 ?_
      change 0 ≤ evalLinear l1473 x
      rw [e1473]
      exact hpos 3207 (by decide)
    have e1474 : evalLinear l1474 x = signedMass w 3205 := eval_mask w 3205 l1474 (by decide +kernel)
    have v1475 : Valid t1475 x := by
      refine push_valid 38 t1474 ⟨l1474, false⟩ x v1474 ?_
      change 0 ≤ evalLinear l1474 x
      rw [e1474]
      exact hpos 3205 (by decide)
    exact solve1475 x (fun j => hw.nonneg _) (weights_mass w hw) v1475
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
