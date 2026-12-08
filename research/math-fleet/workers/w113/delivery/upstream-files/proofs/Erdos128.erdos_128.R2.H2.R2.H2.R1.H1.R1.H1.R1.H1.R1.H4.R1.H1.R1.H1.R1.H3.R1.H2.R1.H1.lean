import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1082 := AffineClosure.negative t4 l4
def l1082 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1083 := AffineClosure.positive t1082 l1082
def l1083 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1084 := AffineClosure.positive t1083 l1083
def l1084 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1150 := AffineClosure.negative t1084 l1084
def l1150 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1151 := AffineClosure.positive t1150 l1150
def l1151 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1152 := AffineClosure.positive t1151 l1151
def l1152 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1153 := AffineClosure.positive t1152 l1152
def t1154 := AffineClosure.negative t1152 l1152
def l1154 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1155 := AffineClosure.positive t1154 l1154
def l1155 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1156 := AffineClosure.positive t1155 l1155
def l1156 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1157 := AffineClosure.positive t1156 l1156
def t1158 := AffineClosure.negative t1156 l1156
def t1159 := AffineClosure.negative t1155 l1155
def t1160 := AffineClosure.negative t1154 l1154
def l1160 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1161 := AffineClosure.positive t1160 l1160
def l1161 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1]
def t1162 := AffineClosure.positive t1161 l1161
def l1162 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1163 := AffineClosure.positive t1162 l1162
def t1164 := AffineClosure.negative t1162 l1162
def l1164 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1165 := AffineClosure.positive t1164 l1164
def t1166 := AffineClosure.negative t1164 l1164
def t1167 := AffineClosure.negative t1161 l1161
def l1167 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1168 := AffineClosure.positive t1167 l1167
def t1169 := AffineClosure.negative t1167 l1167
def t1170 := AffineClosure.negative t1160 l1160
def l1170 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1171 := AffineClosure.positive t1170 l1170
def t1172 := AffineClosure.negative t1170 l1170
def t1173 := AffineClosure.negative t1151 l1151
def l1173 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1174 := AffineClosure.positive t1173 l1173
def l1174 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t1175 := AffineClosure.positive t1174 l1174
def l1175 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1176 := AffineClosure.positive t1175 l1175
def l1176 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1177 := AffineClosure.positive t1176 l1176
def l1177 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1178 := AffineClosure.positive t1177 l1177
def t1179 := AffineClosure.negative t1177 l1177
def l1179 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1180 := AffineClosure.positive t1179 l1179
def t1181 := AffineClosure.negative t1179 l1179
def l1181 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1182 := AffineClosure.positive t1181 l1181
def t1183 := AffineClosure.negative t1181 l1181
def t1184 := AffineClosure.negative t1176 l1176
def l1184 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1185 := AffineClosure.positive t1184 l1184
def t1186 := AffineClosure.negative t1184 l1184
def l1186 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1187 := AffineClosure.positive t1186 l1186
def t1188 := AffineClosure.negative t1186 l1186
def t1189 := AffineClosure.negative t1175 l1175
def l1189 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1190 := AffineClosure.positive t1189 l1189
def t1191 := AffineClosure.negative t1189 l1189
def l1191 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t1192 := AffineClosure.positive t1191 l1191
def l1192 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1193 := AffineClosure.positive t1192 l1192
def t1194 := AffineClosure.negative t1192 l1192
def t1195 := AffineClosure.negative t1191 l1191
def t1196 := AffineClosure.negative t1174 l1174
def l1196 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1197 := AffineClosure.positive t1196 l1196
def l1197 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1198 := AffineClosure.positive t1197 l1197
def t1199 := AffineClosure.negative t1197 l1197
def l1199 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1200 := AffineClosure.positive t1199 l1199
def t1201 := AffineClosure.negative t1199 l1199
def l1201 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1202 := AffineClosure.positive t1201 l1201
def t1203 := AffineClosure.negative t1201 l1201
def t1204 := AffineClosure.negative t1196 l1196
def l1204 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1205 := AffineClosure.positive t1204 l1204
def t1206 := AffineClosure.negative t1204 l1204
def l1206 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1207 := AffineClosure.positive t1206 l1206
def l1207 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1208 := AffineClosure.positive t1207 l1207
def t1209 := AffineClosure.negative t1207 l1207
def l1209 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t1210 := AffineClosure.positive t1209 l1209
def l1210 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1211 := AffineClosure.positive t1210 l1210
def l1211 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1212 := AffineClosure.positive t1211 l1211
def t1213 := AffineClosure.negative t1211 l1211
def t1214 := AffineClosure.negative t1210 l1210
def t1215 := AffineClosure.negative t1209 l1209
def t1216 := AffineClosure.negative t1206 l1206
def l1216 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1217 := AffineClosure.positive t1216 l1216
def t1218 := AffineClosure.negative t1216 l1216
def l1218 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1219 := AffineClosure.positive t1218 l1218
def t1220 := AffineClosure.negative t1218 l1218
def t1221 := AffineClosure.negative t1173 l1173
def l1221 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t1222 := AffineClosure.positive t1221 l1221
def l1222 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1223 := AffineClosure.positive t1222 l1222
def t1224 := AffineClosure.negative t1222 l1222
def l1224 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1225 := AffineClosure.positive t1224 l1224
def t1226 := AffineClosure.negative t1224 l1224
def t1227 := AffineClosure.negative t1221 l1221
def l1227 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1228 := AffineClosure.positive t1227 l1227
def t1229 := AffineClosure.negative t1227 l1227
end W113Vega13.C00

namespace W113Vega13.C00.N1153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x12f7a1d01c1c0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x12e29c86ce574,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x26103a1c6904,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02143505330a2f052d05250a230c1d021b0419020e1915]⟩,⟨2,0x15d316082381c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x5745ef148cc0,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13502012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xe38edb7efb70,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩,⟨2,0xbb45e61f5e94,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0xb3a71b981740,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1153.length) := [(0x7e51b95832190,0,29),(0x3da73f46d808,2,18),(0x51c3cdaac6be,3,40),(0x17b6cbbdd8cf0,3,51),(0x1e4e7ee124e10,6,29),(0x16b90359bfcad0,6,34),(0x43ee36d708738,9,18),(0x5e14c11583d80,9,29),(0x1a26dad49d2250,9,34),(0x4ce054c517344,9,49),(0x8c68ae3124e08,11,43),(0x6ab638583b4f0,12,45),(0x6b63c48261f10,12,48),(0x6226894424580,13,35),(0x3a4be89db8374,13,44),(0x15e55b56c06e6,15,47),(0x50a1bcbf53a2,17,47),(0x1005026fee90,18,32),(0x27db6cd4b308,18,46),(0x1dc4fd7f85d68,18,48),(0x2dfdec9278fdc,18,49),(0x2741c68f0431c,18,52),(0x93bcdfc2f274,19,49),(0x4c6d3537889c,19,50),(0x1d8d6b684e2a4,20,35),(0xc5307d629260,20,47),(0x5ad5190b1bdec,21,53),(0x54483cb87a7c4,22,35),(0x2eb0fb9ea3484,22,49),(0x16852cc5b0b5c,22,52),(0x3cb5072b2037c,22,53),(0x2390d9dd43d8,23,53),(0x20e5d3322024,24,35),(0xe5926d40fd22,24,47),(0x3afab9781cfb8,25,35),(0x31572c5fbc110,25,50),(0x250d56fb910e4,26,35),(0x141439cd1d4dc,27,52),(0x3a87610ab71b0,29,35),(0xd0f6893fcd4ac,29,46),(0x9e847babd72e,29,47),(0x182c2286ecff8,29,49),(0xa94bb909cf3c,29,50),(0x12db2e11d0e6c,29,52),(0x4219dab8830,32,40),(0x1a0da6b3b3fe8,32,44),(0x339bedea3ff78,33,47),(0x26626b9d17354,33,53),(0x969a1bfa87d9c,34,45),(0x8639e38de69c0,34,46),(0x20a75d21236e28,34,48),(0x18375d0c7f658,34,50),(0x46f4aac191a6,35,40),(0x44c9051fc276,35,41),(0x77d3c125d4fee,35,44),(0x26380e2aaddcfc,35,46),(0x36b5ed065cc1,38,47),(0x728a8fabc2e0,38,53),(0x347091546a26,39,43),(0x100db84847a,40,40),(0x18dde6edb05a,40,43),(0x52f3d2750ebb,40,44),(0x33d27e08442,40,45),(0x26a6a1fe48a4,40,48),(0x48490af1924,40,53),(0x5f5f50f12dc7a,43,43),(0xe78de0c7bf784,43,44),(0xb1acd43d11312,43,49),(0xf00c758a72798,44,44),(0x54e9c48cca906,44,45),(0x3bdd54aedfcc0,44,47),(0x58ad932275812,44,51),(0x2d4e757a71c8,44,53),(0x4d28359334cf9,45,47),(0x1127078c7b005e,46,53),(0x16efe9c2c3e17,47,49),(0x11af2e9293ea0,48,52),(0x27a9528c991a6,49,49),(0x41c735986b4e6,49,52),(0xf6cd50c7f82a,49,53),(0x4fda363dfbe94,50,52),(0x35e3632e44f7a,52,52),(0x1fe5f843d6bdc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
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
theorem conclusion : AffineWireTree.Solves t1153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1153

namespace W113Vega13.C00.N1157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2de56,0x120101010001,[.raw 2 0x37dddfd 12 0x13802013301320131022308]⟩,⟨2,0x218b3,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020538053705360a350a33052f0a2302190418040d1415]⟩,⟨2,52169,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,28200,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,92223,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,79551,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x223cc,0x110210001110,[.raw 2 0x35f7f57 8 0x133020136020c04]⟩,⟨2,97614,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013702]⟩,⟨2,8649,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013002]⟩,⟨2,39109,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223020c06013602]⟩,⟨2,0x1daef,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013202]⟩,⟨2,7162,0x111011000211,[.raw 2 0x3575ff5 8 0x137020904012c02]⟩,⟨2,6971,0x1001010121110,[.raw 2 0x1f77757 16 0x133013201310130012b02230c013802]⟩,⟨2,1147,0x1021010101110,[.raw 2 0x1f77757 12 0x13301320131022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1157.length) := [(8476,0,0),(17077,0,1),(16970,0,2),(17041,0,3),(17033,0,4),(16938,0,5),(17167,0,6),(16792,0,7),(16968,0,8),(17113,0,9),(16940,0,10),(17109,0,11),(17432,0,12),(0x24bf0a,0,35),(8532,1,1),(17095,1,2),(16928,1,3),(17194,1,4),(16993,1,5),(16920,1,6),(16979,1,7),(16945,1,8),(16866,1,9),(16771,1,10),(17252,1,11),(17053,1,12),(8292,2,2),(16801,2,3),(17255,2,4),(16872,2,5),(17615,2,6),(16762,2,7),(16838,2,8),(17205,2,9),(16806,2,10),(17045,2,11),(17558,2,12),(8568,3,3),(17096,3,4),(16908,3,5),(17130,3,6),(16649,3,7),(16880,3,8),(17258,3,9),(17111,3,10),(17138,3,11),(17561,3,12),(0x4c1bd,3,35),(0x22011,3,40),(0x278287,3,44),(0x25082,3,47),(8477,4,4),(16930,4,5),(16754,4,6),(17043,4,7),(16938,4,8),(16950,4,9),(16921,4,10),(17198,4,11),(17103,4,12),(8546,5,5),(17217,5,6),(17192,5,7),(17150,5,8),(16995,5,9),(17080,5,10),(16682,5,11),(16689,5,12),(8034,6,6),(17661,6,7),(17213,6,8),(16602,6,9),(17199,6,10),(16822,6,11),(15771,6,12),(8571,7,7),(17222,7,8),(16941,7,9),(16826,7,10),(16555,7,11),(16726,7,12),(8548,8,8),(17025,8,9),(17048,8,10),(16636,8,11),(16719,8,12),(8491,9,9),(17213,9,10),(17136,9,11),(16927,9,12),(8632,10,10),(16905,10,11),(17194,10,12),(8872,11,11),(17839,11,12),(0x2313c4,11,44),(0x2849e,11,46),(0x143266,11,52),(0xfeffc,11,53),(8635,12,12),(40911,12,35),(0x7f24e,12,47),(51254,14,34),(0x65956,18,35),(0x2a9cf,18,44),(68568,18,46),(69324,18,53),(77518,19,35),(0x647f5,22,35),(0x2f38c,24,36),(0x47926,25,51),(0x2b1f0,29,35),(1583,29,39),(0x3f14c,29,43),(36738,31,51),(0x102e07,34,35),(0x1d7c8,34,38),(38938,34,39),(42532,34,43),(16733,34,52),(0x1a4558,34,53),(0x3a8626,35,36),(0x43efe,35,44),(0x1e9eb4,35,48),(0x181434,35,49),(0x27ad2e,36,46),(0x72521,36,49),(0x1fa647,36,51),(0x185b30,36,53),(21210,39,44),(2719,39,45),(37795,39,46),(45772,39,47),(24891,39,49),(72476,39,52),(12179,39,54),(18261,40,47),(34045,40,52),(0x1e0c5,43,44),(0x5755e,43,46),(73928,43,49),(0x1e1b95,43,52),(24587,44,47),(0x34ffb,45,45),(0x7a5c3,45,46),(0x28674,45,51),(0x2f453,45,52),(0x3f9fa,47,49),(0xa3c47,47,53),(0x713fc,47,56),(0x18401a,48,51),(0x19a768,48,56),(0x233c8,49,51),(0xe75f5,49,52),(0xeb1cf,50,56),(0x57ee8,51,51),(0x1f087,51,54),(0x177210,51,55),(0x523f0,52,53),(0x9fa6e,53,56),(0x1b844,54,56),(0x76561,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83042,![1,1,1,1,1,-2,-2,-2,-2,1,0,4,4]),(83,![11,6,7,15,9,-17,-22,-24,-17,7,0,37,40]),(171,![0,31,11,-28,18,-9,6,13,-9,-23,-40,17,-8]),(59781,![1,-2,4,-2,-4,0,1,0,0,1,-1,1,1]),(2539,![10,-2,22,10,-5,1,-40,12,1,-11,7,6,-26]),(1550,![5,-40,4,-5,28,14,0,-25,14,-22,-14,4,-3])]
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
theorem conclusion : AffineWireTree.Solves t1157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1157

namespace W113Vega13.C00.N1158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8e7da3d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0x4c0986d,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x1ab4fbc,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370132013106]⟩,⟨2,0x1e7c980,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x2239e5c,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013502]⟩,⟨2,0x7d349fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013702]⟩,⟨2,0x1a70ec8,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013002]⟩,⟨2,0x33d5d1e,0x110210001110,[.raw 2 0x35f7f57 8 0x133020136020c04]⟩,⟨2,0x2317317,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x136020c04013302]⟩,⟨2,0x2ef519f,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013202]⟩,⟨2,0x5dcdc,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020c04013602]⟩,⟨2,0x5760ab8,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404013802]⟩,⟨2,0x43fa863,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223020c06013602]⟩,⟨2,0x5782d5c,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020135022404]⟩,⟨2,0x1832da3,0x1000110101120,[.raw 2 0x1fd775f 8 0x138022404013502]⟩,⟨2,0x1aba6e8,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩,⟨2,0x1b478fa,0x111001020011,[.raw 2 0x357dff5 8 0x13502012c020704]⟩,⟨2,0xb92faa,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1370132013106012b02]⟩,⟨2,0x192eaa5,0x1011011020011,[.raw 2 0x1d75ff5 8 0x130020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1158.length) := [(0xbe2f9,0,0),(0x17c414,0,1),(0x17c284,0,2),(0x17c152,0,3),(0x17c7f1,0,4),(0x17c48f,0,5),(0x17c20a,0,6),(0x17c5be,0,7),(0x17c13a,0,8),(0x17c1d6,0,9),(0x17c07a,0,10),(0x17c43b,0,11),(0x17c276,0,12),(0xbe086,1,1),(0x17c4f0,1,2),(0x17c4fc,1,3),(0x17c155,1,4),(0x17c2c5,1,5),(0x17c6a4,1,6),(0x17bf22,1,7),(0x17c5e8,1,8),(0x17c5b2,1,9),(0x17c404,1,10),(0x17c439,1,11),(0x17c636,1,12),(0xbe191,2,2),(0x17c562,2,3),(0x17c627,2,4),(0x17c020,2,5),(0x17c62e,2,6),(0x17c516,2,7),(0x17c4ba,2,8),(0x17c0ad,2,9),(0x17c326,2,10),(0x17c431,2,11),(0x17c27c,2,12),(0xbe2f7,3,3),(0x17bf7b,3,4),(0x17c306,3,5),(0x17c268,3,6),(0x17c29e,3,7),(0x17c594,3,8),(0x17c47b,3,9),(0x17c75a,3,10),(0x17c45b,3,11),(0x17c4d8,3,12),(0x8147765,3,40),(0x563f9466,3,44),(0xbe027,4,4),(0x17c5ee,4,5),(0x17c445,4,6),(0x17bf53,4,7),(0x17c2bc,4,8),(0x17c646,4,9),(0x17c1a5,4,10),(0x17c5b0,4,11),(0x17c3cd,4,12),(0xbe35b,5,5),(0x17c369,5,6),(0x17c5b8,5,7),(0x17c0e1,5,8),(0x17c56e,5,9),(0x17c37b,5,10),(0x17c108,5,11),(0x17c46e,5,12),(0xbe024,6,6),(0x17c7fc,6,7),(0x17c474,6,8),(0x17bfa8,6,9),(0x17c20e,6,10),(0x17c3cf,6,11),(0x17bec2,6,12),(0xbde10,7,7),(0x17c49a,7,8),(0x17c8c5,7,9),(0x17c416,7,10),(0x17c363,7,11),(0x17c6c2,7,12),(0xbe2c6,8,8),(0x17c1c8,8,9),(0x17c55a,8,10),(0x17c417,8,11),(0x17c26c,8,12),(0xbe18b,9,9),(0x17c4da,9,10),(0x17c17d,9,11),(0x17c35b,9,12),(0xbe3c4,10,10),(0x17c223,10,11),(0x17c5fe,10,12),(0xbe2f0,11,11),(0x17c467,11,12),(0x66c77b8d,11,44),(0xbe246,12,12),(0x256957da,12,47),(0x72e0b01,14,52),(0xf0722dc,18,35),(0xe967021,18,44),(0xab11cde,24,35),(0x3be833d9,24,36),(0x140a1735,29,35),(0x3611dd7,34,38),(0x193fa1d1,34,46),(0x1d723cd1,34,48),(0x3b43ea8,35,40),(0x8eed2b6a,35,44),(0x9ef7f1c,35,45),(0x15801a2c,35,47),(0x8f7a61d4,35,49),(0x3f6d7188,35,50),(0xfc4d8cd1,35,56),(0xcb1a4986,36,46),(0x11db3481,36,48),(0x2c96f517,36,51),(0x393d6f4,36,52),(0x34450505,36,53),(0x1c62bdd,36,54),(0x3610dedd,36,55),(0x16744c01,37,47),(0x125647,38,44),(0xcde7ed,39,46),(0x1199a3e,39,47),(0x61a03e,39,52),(0xcd2648,39,56),(0x1e56fbd,40,44),(0x618d50,40,46),(0x3ce454,40,49),(0x13cf525,40,53),(0x13ab529,40,54),(0x3d8b45,40,56),(0x21e928,42,52),(0xabf5433,43,44),(0xb0228db,43,45),(0x17b9bbb8,43,46),(0x1bb027b,43,49),(0x281d6b6a,43,52),(0xe958f8d,43,55),(0x1c93e538,44,47),(0x158b5776,44,50),(0x4220699f,44,56),(0x55e1e6b,45,45),(0xefc9fc0,45,46),(0x103ad6e3,45,47),(0x14dfbe2,45,51),(0x6942dd1,45,53),(0x1abdcc,45,54),(0x2542dd3e,45,55),(0x2902a7fe,45,56),(0xaa767,47,49),(0x16fc57c3,49,56),(0xb589bc8,51,55),(0x1f76d561,51,56),(0x1407807,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcc451,![15,16,-5,6,24,-18,-21,-20,-18,-11,1,40,36]),(0x36d8b,![10,-11,24,-12,-32,7,8,-40,7,16,2,12,7]),(0x13a6436,![2,0,2,-3,1,0,1,0,0,-2,-4,1,-3]),(18838,![22,0,19,-31,14,-3,5,2,-3,-22,-40,14,-31]),(0x27bda5,![7,40,-5,-14,-30,-17,13,16,-17,0,31,21,-22]),(0x935f9,![10,-28,19,-12,-40,18,8,7,22,18,-15,-13,-22]),(0x58f30a3,![1,0,0,3,-2,-1,0,4,-1,-1,1,-2,2]),(20158,![4,-23,-19,17,-4,-7,40,-29,3,26,13,-8,32]),(0x4e8101,![3,-4,-1,1,3,-1,1,0,1,-3,-1,2,-2]),(0x5bcea,![21,-16,-28,-21,23,40,-15,12,-32,21,-14,-18,10])]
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
theorem conclusion : AffineWireTree.Solves t1158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1158

namespace W113Vega13.C00.N1159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x37f9bc09b16d1ece6cc40,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x7844e81e9cbf574f3ec84,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x6bbbf0349e2374392e1fe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x259e673bb7e103e172b6,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x8c9113ca32501232e400e,0x1001100112000,[.raw 2 0x1f5f5ff 12 0x1370201340130012d022308]⟩,⟨2,0x42a31191d231b394c7e40,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013002]⟩,⟨2,0x157904f45c199a17c3112,0x1001010112001,[.raw 2 0x1f775fd 12 0x1370130012d022308013402]⟩,⟨2,0x6ff0612acf7224e05855e,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩,⟨2,0x32e3c22c99788e765512a,0x110210001110,[.raw 2 0x35f7f57 8 0x133020136020c04]⟩,⟨2,0x1629c0e4be1e56c30ed4a,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x136020c04013302]⟩,⟨2,0x51ef45089ea0779dd6cc,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020c04013602]⟩,⟨2,0xfcd273a12dfcc514ec7c,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x4042ec997ce2a22a91744,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x27aba3db64c03dd9ffb2,0x1201110001,[.raw 2 0x3f7d5fd 8 0x136020133020c04]⟩,⟨2,0x27e00e0418822a3263820,0x1001011020011,[.raw 2 0x1f75ff5 25 0x1300205370a350531052e052d0a2b0a2206200210020f1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1159.length) := [(0x14171de7ed37d8ee0419d4,13,35),(0x49b73d9c26de761c0880a,13,43),(0x171743c6b3e852f98393d6,13,53),(0x4bdedbbc79f33684557e4,14,14),(0x4bc70e0fdb31a6c62deac,14,18),(0x10b74bbbc85dadfe4a23f0,14,44),(0x14ffba2b39cb8e0d63106,16,47),(0xe996b0299812d5d23921c,16,48),(0x176d2dc1551eb65842d7e,17,43),(0x1543c731d8971ad81d7d24,18,44),(0x60b959032d55e4317815e,18,45),(0x5abf6ef796f045abf73c0,18,49),(0xf53949c6c21e675ef043e,18,53),(0xf75e33380189f64f75de,19,46),(0x1f0863c7adeefa4cd13e,19,53),(0x2101fe39eb70402382e366,20,35),(0x40d5eec31717c2b0f9212,20,45),(0x1a2bced84542af794908de,21,35),(0x94d4f5683d3036301126a,22,44),(0x53fe2de46b4e98e199866,22,45),(0x22ccc1c04f2ce0090f9b6,22,46),(0x684bd7ec2167f758dea0c,22,49),(0x742c16ec8315eb3adc304,22,55),(0x6447967357d73221ec242,23,35),(0x9a2ad645d9a04c0b2dc0,23,45),(0x24100f6e14e30754d38308,24,34),(0xa2cde0b4c17fe154f3d6,24,42),(0x14778185f07b566469a3c,24,43),(0x90f8e1580338f3746f006,26,35),(0x4ddc9867cf727f0a83374,26,43),(0x13d9f2f840b2681343c3a2,26,55),(0x3b81c33956107b6455e64,29,29),(0x10b661838f73151585952,29,43),(0x54b1fdba04218d64c80b6,29,51),(0x4872be80488e1ac56e4be,29,53),(0x1d2e2a1d289e91e3d42be,29,55),(0xe96c816633b21f687c398,30,36),(0x3eecf676c7f221befa72a,30,51),(0x23ab35aa6b67e8ab70bbe,31,51),(0xddedba523650d2e810dcc,31,52),(0x19175b9615a2eba9f7174,32,36),(0x392ae3a73932815236654,32,52),(0x1a8bfaa8c22da1abcd0b3c,32,55),(0x2a135a8948e13b929388d4,33,35),(0xeb442f46b706c18c045ae,33,44),(0x23046ed90fc2626611a7b0,33,45),(0x1b80ec2b22045f22befd9c,34,46),(0x58bde2cafc9a9d3cb06ff,35,38),(0x2a3d0eb496ae83a30b21b,35,41),(0x176ffc9e4c058a1e76ffe,36,38),(0x50c7fc0d0d74d0c71c8a86,36,46),(0x1381cae286effe5db64fbc,36,47),(0x212e8417c89beeeccefa4,38,45),(0x117aae9aecd4d9b8e2433,38,52),(0x22e30cb28b9551602bd0,38,54),(0x502b9708c826cf819a06e,38,55),(0xe87d76af0e182ca87487,39,45),(0x17d5218934be7b0eba383,39,49),(0x28419ff8cedc918afe4bd,39,52),(0x1a9fbb14c35983022adb8,39,54),(0x110bd2d997d1817868a28,40,45),(0x90d314734346fd4dba12,40,47),(0x14d7f266bded31ffac21b,40,48),(0x10eb09e1cae8d6cd37b5f,41,47),(0xf43653b1de10acb32dc6,41,48),(0x606ed9acb7f8124c265d,41,51),(0x3065962b409f23392ae5,42,45),(0x1231c8cdb5e0cd2bfa7d5,42,46),(0x953c5ac2be052ebda92,42,51),(0x38bb452f3742d451328f9,43,43),(0x24cbeda13d383be5c17fcb,43,44),(0x3c6bfa2e371e78c5d4dc8,43,48),(0x323569a12aa7e09356dab6,44,53),(0xeeaec7e058982bcf82faa,46,54),(0x39e4b6c3e0379ffa657f7,51,51),(0x338e1bbd6a5b9a9f292d1e,53,55),(0x229db681e05d426e98ac7e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1159

namespace W113Vega13.C00.N1163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x81e00acf5da0e5967fb5a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x2cf51cecdb4758a1d3cf0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x9f1f6a2aadd87c767a180,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x5b5375328e47a832e2d72,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x3ca6bbd0de8c03310e5ce,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x57bee9696d12fc4d76e2,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x47c513bf9428377992746,0x110100001120,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x28a268b7b03a943ba5b18,0x110100121100,[.raw 2 0x35df75f 23 0x53905350a2e0a2b0a220220021c040f020e1e13013002]⟩,⟨2,0xc15a9c0ef86717ab366a2,0x110100002110,[.raw 2 0x35dffd7 12 0x1390201320130012d022308]⟩,⟨2,0xd2602798296373932630,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩,⟨2,0x6f41626925bd019f948ea,0x110010002111,[.raw 2 0x35f7fd5 12 0x1390130012d022308013202]⟩,⟨2,0x2c14f6ce81d9890524c44,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0xebede558e0e8b5f41824,0x1001011110021,[.raw 2 0x1f755fd 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0xdcc8d12e99ef3dfed1a4,0x1001011112001,[.raw 2 0x1f755fd 12 0x1320130012d022308013902]⟩,⟨2,0xedef1b62184b5971d780,0x110110002101,[.raw 2 0x35d7fdd 12 0x12d02013901320130022308]⟩,⟨2,0x2b6d3927fd38ebeaa432a,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1163.length) := [(0x1b233861afd167e4be12c,6,42),(0xbbfccf770afb32e51c8b8,13,25),(0xd259d644d6647edd7c8ba,13,43),(0x2d026796050beb91b37d0,13,54),(0x1e0d50d0277d7408c40f6e,13,57),(0x70ac711bcb431f8c9830,14,16),(0xd9150e22bd4f99a1ccaf8,14,18),(0x63fefb38c373f6f7404b8,14,54),(0xf293b348629b46dc4484c,16,49),(0x2af88078bd9d779b02122,17,45),(0x2eef9a731dd95ab999ea8,18,49),(0x269ac50b9419e9237bb82,18,54),(0x2c781792681e2df723664,19,54),(0x66026fb9aa337150dc60,19,57),(0x1db38e9df8036e31947918,20,35),(0x1143d740f5a47dcc643f06,20,45),(0x4a793cefc9a3735e2564,21,42),(0xb73997aef74578ad9d072,21,46),(0xa3ee1ecfb623507fb2c8,22,22),(0x8809303304150caa6c24,22,49),(0xfb7b0373589f68950364,23,28),(0x3d24ceaf32a56787a8344,23,32),(0x50cd70b746819733a1198,23,35),(0x59783873362f5d5b6326,23,40),(0x71ebb93f6107e35c02b94,23,45),(0xabea22b9bde3ac2ea966,24,42),(0x1150d5997c13f78b74866c,24,43),(0x104a9e21e66fc1eab91c8,25,25),(0x75e668a79a7a20aaad344,25,32),(0x2ebee01ba92e8bfdd7e,25,41),(0x30f2b7ec28112b81d4a50,26,43),(0x1bd38938c181a57bd222,26,45),(0xf2e7112f1206d616982ea,26,49),(0x56e618a9fad24ab6056ae,26,57),(0x113033637f0bc97134074,27,27),(0x82e3f4ff4bf5f88c65f6,27,39),(0x11aae093312e43541dcc80,28,44),(0x1a34cdbe6dbbac0bd5c76,28,50),(0x27023d6074e497e268804,29,29),(0x37f2ca2736debdfed2eb8,29,31),(0x44938cde26a9a395165e8,29,57),(0x43a957068cf7be48f7c9e,30,49),(0x481d1530db1328a01530,31,42),(0x8102a2ed291582fc7af22,32,44),(0x578246430559a63b0df54,33,34),(0x362b71e8d025e05f860d48,33,35),(0x15a987fef2ac9d7fd162ba,33,43),(0x1abb70c237e93dda9d9e40,33,45),(0x3828066913696566cd964c,33,57),(0x430be037413526c3154f2,35,38),(0x36f2214e3ace3347aa282,35,41),(0x19613ab72012433d13cf8,36,38),(0x83b6ce9e48c4f24900fa,38,44),(0x207b8c37bf2801e3dd18b,38,45),(0x65363eeeb7994838d432e,38,50),(0x42a36d1e03c02e201b309,38,57),(0xf9b6f70afaf30a1c09ac,39,46),(0x9bebf6f12604d582e10d,39,55),(0x61da9a4cfd6ab182dbe6,39,57),(0xe668e4fbfe29e406394,40,40),(0x465c18996b1763a505f61,40,45),(0x35db8cf2abc1520341c55,40,46),(0x5e8dc66546aa28e2fbc1b,40,48),(0x39a4e5ed3cf831ca38cc9,40,53),(0x23e0ff4ee895d9cb6385a,41,48),(0x20e02ab8cb0adf4b66c53,41,53),(0x70244fc5d9be890353d8,41,55),(0x15e1cce5355a4bd971a17,41,57),(0x572bd26a9ed540ce73ad,42,44),(0x17b5bf7258b50b4a35031,42,45),(0x1d2f8cb3693232abd2d74,42,46),(0xaa88c25e7720aec2b6f,42,52),(0x3c0ba023ab4f3cb4af51b7,43,44),(0x7d02a06e9bc7d071c111d,46,46),(0xcf81d9c8e75f1218004eb,54,54),(0x93f5fc6e133d12c215567,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1163

namespace W113Vega13.C00.N1165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3123227,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0xbe2c9a3,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0xd0235,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0139013806]⟩,⟨2,0x56113f2,0x110102001110,[.raw 2 0x35dff57 6 0x13402013902]⟩,⟨2,0x8d2d8be,0x110120001110,[.raw 2 0x35dff57 6 0x13302013902]⟩,⟨2,0x43dd736,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x52a3ca8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013202]⟩,⟨2,0x6bf305a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013a02]⟩,⟨2,0xd0c2e9,0x110100121100,[.raw 2 0x35df75f 24 0x6436643501c82e01c82b042a01281e1c1e0f02f711013002]⟩,⟨2,0x5e533fc,0x1000110121100,[.raw 2 0x1fd775f 19 0x536052d052c0a240220041904180f0f013502]⟩,⟨2,0x1929e71,0x110010200111,[.raw 2 0x35f7fd5 8 0x13a022204013202]⟩,⟨2,0x16b6b1,0x1001012110001,[.raw 2 0x1f775fd 6 0x13902013402]⟩,⟨2,0x5de4f13,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1165.length) := [(0x38c91,0,0),(0x715d5,0,1),(0x71426,0,2),(0x7188d,0,3),(0x71a31,0,4),(0x71533,0,5),(0x71667,0,6),(0x71512,0,7),(0x71697,0,8),(0x71755,0,9),(0x71850,0,10),(0x717fd,0,11),(0x7188d,0,12),(0x38c0a,1,1),(0x71a0d,1,2),(0x71650,1,3),(0x7137e,1,4),(0x71872,1,5),(0x715e8,1,6),(0x71935,1,7),(0x716ae,1,8),(0x717b6,1,9),(0x716a7,1,10),(0x7156e,1,11),(0x716ea,1,12),(0x38af9,2,2),(0x71783,2,3),(0x718c3,2,4),(0x715b6,2,5),(0x71773,2,6),(0x71458,2,7),(0x71743,2,8),(0x71596,2,9),(0x71268,2,10),(0x71d59,2,11),(0x7177d,2,12),(0x38c37,3,3),(0x7170e,3,4),(0x7148d,3,5),(0x7156a,3,6),(0x71713,3,7),(0x716fc,3,8),(0x716dd,3,9),(0x71751,3,10),(0x717b6,3,11),(0x7195c,3,12),(0x554daf5,3,40),(0x38a62,4,4),(0x71781,4,5),(0x716cc,4,6),(0x719f9,4,7),(0x71751,4,8),(0x717e4,4,9),(0x71b59,4,10),(0x7108e,4,11),(0x71702,4,12),(0x38e70,5,5),(0x71747,5,6),(0x71658,5,7),(0x715ab,5,8),(0x7191a,5,9),(0x7186b,5,10),(0x71428,5,11),(0x71363,5,12),(0x38d62,6,6),(0x7186d,6,7),(0x7188f,6,8),(0x71495,6,9),(0x716bf,6,10),(0x7157a,6,11),(0x71448,6,12),(0x38a1c,7,7),(0x716b9,7,8),(0x715c4,7,9),(0x71332,7,10),(0x71be5,7,11),(0x717db,7,12),(0x38c6d,8,8),(0x715ae,8,9),(0x71697,8,10),(0x71850,8,11),(0x714fe,8,12),(0x38cd5,9,9),(0x71933,9,10),(0x71698,9,11),(0x71645,9,12),(0xc0ee279b,9,34),(0x38d3b,10,10),(0x71725,10,11),(0x71461,10,12),(0x38a35,11,11),(0x71964,11,12),(0x38f58,12,12),(0x157334df,14,56),(0x50f95f8,18,44),(0x904d110,18,46),(0xbce0c59,21,54),(0x511550,22,40),(0xa5d6d53,22,54),(0x23d3859,23,44),(0x14efbc7b,24,35),(0xd4c357d,24,54),(0xceced66,25,44),(0x313a1c2,25,46),(0x24065b4,25,54),(0x3c5ed5f,27,54),(0x1c3493a9,29,36),(0x426578c,29,43),(0x6a9832,29,46),(0x2a24d70,29,47),(0x4d88dd5,29,52),(0x2574744,29,56),(0x47e371a,31,54),(0x5eda6673,34,35),(0xa94cc44f,34,46),(0x8dadfa07,34,48),(0x683adb03,34,49),(0x1503b4d8,34,50),(0x5173a7d,34,52),(0x2cf0043e,34,53),(0x9b75d3e9,34,57),(0xd373a0fb,35,36),(0x16c33e23,35,46),(0x2ab70620,35,48),(0x4da120e4,35,49),(0xf261a26,35,50),(0x52c96f03,35,51),(0x1f88b84d,36,37),(0x75a2701b,36,43),(0x14d1d00f,36,44),(0x498c50a3,36,45),(0x639bd4a8,36,46),(0x75e1be39,36,49),(0x251f0848,37,47),(0x434fc02,39,44),(0x4a45c3,39,49),(0x1f0c1f9,40,44),(0x47d3da,40,46),(0xddd5b5,40,52),(0xd9dd86,42,56),(0x53518e8d,43,44),(0x43cddd53,43,46),(0xce3586f,43,49),(0x5e382955,43,54),(0x4b0ce2f1,43,56),(0x14ead1b4,44,45),(0x103dc269,44,47),(0x1aeec7df,44,48),(0x1564d2,44,57),(0x144c3c25,45,45),(0x2c87810a,45,48),(0x255bb51a,45,51),(0x22741cb3,45,56),(0xe62f1d9,46,47),(0x27f99029,46,50),(0xc9b2519,47,49),(0xd6bde38,49,52),(0x14a6da1b,49,54),(0xd5b33d2,51,55),(0x1fb1941f,52,54),(0x8101ef5,54,55),(0x19fab2f3,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72962,![33,-12,-38,29,38,-24,-26,-29,-14,17,17,18,40]),(0x77ade,![21,-15,17,18,-36,-7,6,3,12,25,10,-40,24]),(80055,![10,-17,8,10,3,-40,21,-1,29,-23,0,12,-13]),(0x17e6ca,![0,9,-39,11,40,-6,-1,-36,-6,4,-11,37,10]),(0x63dc4,![6,-8,-22,-10,18,27,10,-13,2,14,34,-25,-40]),(0x3f80362,![1,-2,1,-1,1,-1,-1,1,3,-4,0,3,-4]),(0x54bb5,![13,-18,-17,-10,18,-1,40,15,-11,-31,-11,-24,24])]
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
theorem conclusion : AffineWireTree.Solves t1165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1165

namespace W113Vega13.C00.N1166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3a0367cfeb44ef4dea41c4,0x1001210111000,[.raw 2 0x1f7757f 8 0x13a020704013702]⟩,⟨2,0xc7d4ac05ebf4c969acf956,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13a0205370533052d0a240220021b0419020e0f11]⟩,⟨2,0x8060623e2cc28ed29c155e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x91f7c80d794ff79cf5f840,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0xbb65824f538174bf64ee1a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0xae6abcfa69b92272f81758,0x1001010111002,[.raw 2 0x1f7757f 12 0x13a0130012d022308013702]⟩,⟨2,0x52d62fae3458a3f6d469f2,0x110102001110,[.raw 2 0x35dff57 6 0x13402013902]⟩,⟨2,0x5a7581f1a7d6e1b552c930,0x110101001120,[.raw 2 0x35ddf5f 21 0x13402053a05360531052d052b0a22021d08190f11]⟩,⟨2,0x27ac001161723f2aa3404a,0x110210001110,[.raw 2 0x35f7f57 10 0x13302013a0139013706]⟩,⟨2,0x38c6d38159d7d023a16854,0x110120001110,[.raw 2 0x35dff57 6 0x13302013902]⟩,⟨2,0x496fce6cfb797787587272,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x28b62c7dae04d42d0f4640,0x1001021110001,[.raw 2 0x1f7d5fd 6 0x13902013302]⟩,⟨2,0x31db601b008166b8acee68,0x1001010110021,[.raw 2 0x1f775fd 21 0x53a05360531052d052b0a22021d08190f11013402]⟩,⟨2,0x793fef6d9e6d636d45abda,0x1001012110001,[.raw 2 0x1f775fd 6 0x13902013402]⟩,⟨2,0x31742b500442fd4f58f5ac,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x73fb6a2667e923db8f1f74,0x2110010001110,[.raw 2 0x35f7f57 10 0x13602013a0139013706]⟩,⟨2,0x294de99bd7930aa618d5c2,0x110211000111,[.raw 2 0x35f5fd5 21 0x5370533052d0a240220021b0419020e0f11013a02]⟩,⟨2,0x7e5559cc600a9513d78540,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013002]⟩,⟨2,0x5ef934073895d9214a388,0x1000110121100,[.raw 2 0x1fd775f 19 0x536052d052c0a240220041904180f0f013502]⟩,⟨2,0x17396800a5510bcc79f1da,0x110110001120,[.raw 2 0x35d7f5f 12 0x13302013a01370130022308]⟩,⟨2,0x399eeebe8cadbb8d9b3d6e,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1166.length) := [(0x35914240bfb8c16d90ed02c,13,35),(0x8bd7fc07efc03c7bcbc738,13,53),(0x136b1bfae28da18de240814,13,54),(0x18420a54fd5e3001d5589e6,13,58),(0xa81295727f88b1011ed886,14,43),(0x118af9c2903365d6445c93a,14,54),(0xe3d5221ee1a9a57fcf022e,14,56),(0xcb50f53968c25bf641e6a0,15,45),(0x1b639d042e42f3ce70c59e0,15,58),(0x56b5ca802abfe531accd5a,17,43),(0x2fa4ab39408bcde9871ae32,18,44),(0xda7bd1203b9e69182210b6,18,49),(0x185a8fc223a9eca20970fd8,18,53),(0xe7d4221e406b47e9b348b6,18,54),(0x5dd13d78c66613a8094264,19,49),(0x7fddc8ed008271d816246c,19,53),(0x30f564d5bd3f3a972d76f28,20,35),(0xae03c49dc40a371941241c,20,45),(0x1fce1186465681ab582f60,22,45),(0x20ca3075ab706283266436c,22,46),(0x15a97ddd35e2e5b96b764c,22,49),(0x2a53ba26c13ffe0fc1aaf58,23,35),(0x345fec8010658bdf5760d68,24,34),(0x1d71d2c71d0a897b12522e,24,42),(0x7f96f428c38c65ff714ace,24,55),(0xa1b0abf9aab8a898f9fc08,25,25),(0x3386a3443f5a40d1c4232,25,39),(0x116e6a0d919f8639fa78414,26,34),(0x22edc5b37a0ac51cccb6820,26,35),(0x8b25df49719ef15826b9e6,26,44),(0x355c8d2a9ee9dcab476d0,26,45),(0x3c6e4c947c3779c6e5ee38,26,49),(0x176a4ea0ca5a601f44bf1fe,26,54),(0x23464db71b305228fa5ad50,26,58),(0x82f81bce4bd5e34766d20,27,39),(0xb9fe8ef406a9e57570cdc,27,42),(0x2e52ecbeecb229f54a9678c,28,44),(0x133102fe64a488b8d1b8a7c,29,29),(0x198e95a0420b8f080fae66,29,43),(0x21e28edce500ac16426a68,30,30),(0x2fe1a1a5e97399b5ab81dc,30,31),(0x148bf71be6690cf7c361eca,30,46),(0x25eca07970915a5a7e5b70,30,52),(0x1b553bfa4ac02d30dc8d00e,31,45),(0x114e9cc57d222829dd3f666,31,46),(0x1795d4765273140c6c5a3d0,32,36),(0x1c1f18228f67380be86818,32,52),(0x20df136dea8a096fc0892c2,33,43),(0x133893b31a05d19a42b0486,33,45),(0x8daef485013146dab21b50,33,53),(0x1567b37630020b333e26106,33,54),(0xb91b35db526aaa386c3b00,35,38),(0x76aec78d5ba2c8ac129628,35,41),(0x221b03daf8668c8197b21e,36,38),(0x1dde771b11402991dbb290,38,45),(0x2985b61e0fc0bf3719ac9a,38,52),(0x1a829222730f91e7bfb4de,38,55),(0xce59c82331c9bdc7ea1a2f,38,58),(0x1babab40ed8e158797c1d5,39,45),(0x323913af90276783014c28,40,45),(0x5bc73f2c0ddf95acfd9b85,40,47),(0x6fb3c2da726da3abdc03cb,40,48),(0x2b06496f54cbeca564d69b,41,46),(0xbb3266692ddbc2c77d4c8,41,47),(0x2696e6ec60ba41231864cd,42,47),(0x2e8936831850be3c0f2600,42,48),(0x1ace6e6a9fd621be0d69ad,42,49),(0x51827a7fd79f7f7f3b820d,43,49),(0x1fd6b961ec8af0663ac33b5,43,56),(0x2c24b2e57900015fff6d296,53,54),(0x2801b00cd3b913c21b233ed,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1166

namespace W113Vega13.C00.N1168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6ac80b8ef95eb1130,0x1001010101120,[.raw 2 0x1f7775f 19 0x139020a38053605340a240a220221081d140f]⟩,⟨2,0x2396af09f9f1f1b50,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c022d385a352d33142f05250a230a22081b02191018040d5517]⟩,⟨2,0x5bce61d389d07b940,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a38053405320a310a30052f0a2e021d0214060d1915]⟩,⟨2,0x8163e1b77026e52d0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x81d2e3fef89a89e48,0x110120001110,[.raw 2 0x35dff57 8 0x133020138020904]⟩,⟨2,0x28aab6e8cd393fa4,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x29432cc15abd17410,0x110101010021,[.raw 2 0x35dddfd 19 0xa38053605340a240a220221081d140f013902]⟩,⟨2,0xb2d3496786828e94,0x1000110121100,[.raw 2 0x1fd775f 17 0xa380533052c022106180210140d013502]⟩,⟨2,0xcc9e85af50ce347c,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x138020904013302]⟩,⟨2,0x7ba356496cca6230,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020904013402]⟩,⟨2,0x6c41a662da9d680c,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1168.length) := [(0x19d3b71c0267d2580,13,56),(0x187caf322b6c679c84,14,36),(0xaf48545ac2f2e078e,14,54),(0xc5fbe7eee1cd44578,14,57),(0x4e00b11a4b9a61f08,16,43),(0x25894a544be18c210,17,44),(0x1ec8053f5882e0858,18,24),(0x535a6819bfbb37d0c,18,44),(0xaa60b6937e3e864f4,18,49),(0x51b919ab6053bab84,18,54),(0x80519f551b56bb5de,19,54),(0x24eb190032b62d354,20,56),(0x8c8d3bda54562e9e8,21,57),(0x5c2945d7677008690,22,35),(0x82ea653646f56b7d4,22,45),(0x2794c9a219aea054c,22,56),(0x28d6758eae0ce408,22,57),(0xb5cd817f75ff54e80,24,34),(0xbb7c28d0161becd44,25,56),(0x9baf620b2862c6348,27,34),(0xc1e5e80523d50ac38,27,36),(0x3159dfef7684d4bd4,28,45),(0x623e5297d2844d0d0,28,56),(0xc5936439e27fb8e28,29,29),(0x44b743c15b56cea0,29,42),(0xaffd3cf3e3f085248,29,43),(0x712a1cc561d628d10,29,45),(0x22c36b802503aba00,29,51),(0xa470b5e16b865e6c0,29,54),(0xf93205eea9a8ff7d6,31,54),(0x7bd745fb9e67d04cc,32,36),(0x8e95c6f17ff925c3c,32,52),(0x911df8d3fe0fcc1e4,32,56),(0xdcf96604a8e65faac,33,56),(0xb5c803cd2f424b846,34,46),(0xab77c076fe88fa514,34,48),(0x581d4997e8b67b62b8,34,49),(0x248b90e0ff9187c528,35,46),(0x4846f2b3fa70fd4698,35,57),(0x452daa3d8917e9db8,36,38),(0x1b5a2c98f00ae0d190,36,43),(0xee51e13a020273220,36,45),(0x365b903107abc1a57e,36,49),(0x65f8f817d71d8fcc,38,47),(0x19446583e858e7336,39,43),(0x12a320c3dbd86aa33,39,46),(0xeb9c9f356cfc6904,39,47),(0x9ef76610bc3d30d4,39,52),(0x44483cfc80af6d16,39,57),(0x8d916a509df18b4e,40,43),(0x2274d96ffcda75944,40,47),(0x10ea0d830313b7d66,40,57),(0x78545fe063ed656e,42,48),(0xd291ebd1e3e8f046,42,52),(0x13759989d95f22547c,43,43),(0x14956cf3982fab461e,43,44),(0x2c4fc0f9baabb0cea2,43,52),(0x3ec0c19f109306e7d6,43,54),(0x1bcb1a7a1b87ecdcd6,44,45),(0xe9e0b8e81f077156,44,47),(0x8b6436463b75f9af2,45,45),(0x2d7e3bdb4380bbe8c,45,46),(0x45c7b862fdc71d2c,45,51),(0x9f10fb6e1eb7ab802,45,52),(0x72982fd325aa2a7e6,46,46),(0x17cad3947dbbb83be2,46,51),(0x279f457beeb45b1e9c,46,56),(0x2e6e0186b7fa90f23c,47,49),(0x5357bdff374a248b2,47,56),(0x1b80c54566658eaaf4,48,54),(0xe1fcac5ac56a3c4c2,49,55),(0x1702ca6b2b67bbc74,49,57),(0xa62285c197b228208,50,56),(0x7c0f967817d5a05c8,50,57),(0xd55c350b214ef848,51,51),(0x88ac7178a5447a9fa,53,54),(0xe0f2f2184ff6c78ba,53,56),(0x6b3ece5330a6f72cc,54,54),(0x33a9d65769e23633d,54,55),(0x65256d9478e09683a,54,56),(0x516bf891c485a7238,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1168

namespace W113Vega13.C00.N1169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f11bb73f6b6d918854,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x609cc59164e1b2ee0a8,0x120101010001,[.raw 2 0x37dddfd 27 0x139020f3605350a340a3214310a2f052e3c23021906180c143717]⟩,⟨2,0x24191ce1127c7f7f502,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c022d385a352d33142f05250a230a22081b02191018040d5517]⟩,⟨2,0x81fa0d47c9eff1d2656,0x1021010000111,[.raw 2 0x1f77fd5 12 0x13102013901330132022308]⟩,⟨2,0xcd54daaffd64e5c8354,0x110120001110,[.raw 2 0x35dff57 8 0x133020138020904]⟩,⟨2,0x2764faf85afe3f05ef8,0x1001010121110,[.raw 2 0x1f77757 23 0xa360a350a34052b0a23041a0619081802141913013902]⟩,⟨2,0x822c7b6968838be266c,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a38053405320a310a30052f0a2e021d0214060d1915]⟩,⟨2,0x2dabaf3787f137bbcc4,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013402]⟩,⟨2,0x1ae1f4852eb9f08e3a,0x110010020111,[.raw 2 0x35f7fd5 14 0x138013501330131012b0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1169.length) := [(0x183baba6090610d96e2,3,38),(0x17af6390365fcac8dbf4,3,45),(0x675a27fbd5726d9a0b1a,3,57),(0x8abaef6d9b3d6f4ad18,9,18),(0x2632fa57c90e5726a44,14,18),(0x1f42a522430b3928960,14,25),(0x215e21216aa4feeb9cd4,14,34),(0x8bc7c092ff0f32c6786,14,44),(0xd9139d0b3359da83796,14,48),(0x7c19b9612f6b1d84838,14,54),(0xa056f23a9796c11e67c,16,43),(0xd1ff6fcd9b3f78a5a2a,17,44),(0x7c446c843b7d7251b30,18,43),(0x123a063e0765ebacb1f4,18,49),(0x4c9d43764214bba6aa8,18,54),(0x7fc9de33c7f38cf03e,19,43),(0x57fbff8d4413c31a698,19,49),(0x5d8061e6069cef00e0c,19,54),(0xa658e76b99d8d37dbfc,22,35),(0x20a5208b4091289884e,22,45),(0xac473409ae3937a2ca,24,39),(0x2935f9b98dcbfbe1b498,25,35),(0x2e64792ee0203cd54c,25,39),(0x97d685347c77ac5eaec,25,56),(0x141773a24253db4c682,25,57),(0x544a480a3761d05c9f4,26,54),(0x744473c0cce4eb75d98,27,34),(0x6625f2ce6a497e141a4,29,29),(0xebb482d0b5f2abe162a,29,43),(0x3d861f1c485d993416e,29,48),(0xcbf52285306467f400,29,51),(0xa40b5108f55b4ce6252,29,54),(0x91f9096f9b2291b097a,29,57),(0x1bcfc51e764c6146f30,31,35),(0x7bc33883288703e2a6,33,43),(0x2c0f00995b48cec71c2,34,38),(0x40629d1aadc72e117f44,34,46),(0x4285c43a5d4b43225ecc,34,49),(0x5addae321c78778330cc,35,36),(0x9a6ba87a8adc5478462,35,46),(0x24cada8c059109f169ae,35,47),(0x52ad0aa07dbfceb79a6,35,50),(0x1bc99383e23181065d92,35,52),(0xf8fa49d7b29b59b6410,35,56),(0x3f327cbe68bc2939710,36,38),(0x2dfba601e01a5d45be00,36,53),(0x30214431a0f3f0ef1be4,36,57),(0xf167b9726cab667c8b,38,47),(0xe02b170a90fa18fe9,38,52),(0x6a3ef07c6ef9a935d9,39,43),(0x3f7345ecc450372bb2,39,46),(0x367623b0f1a98c4e2bb,39,49),(0x1be390566ad960b2c8,39,51),(0x4dfc58e21f0ca26b18e,39,52),(0x20a2d9a5cae0a452ae6,40,47),(0x7b8c04e0264235987c,40,52),(0x64c4324acf92e84c2c,42,48),(0x1869a1484c82d87a990,42,51),(0x1341ecb0f2d836f70f2,42,52),(0x26a645e8fa6268eec0cb,43,43),(0x7c055f0b64e78af981d,43,44),(0x17bd064a3ef7a4e06703,43,51),(0x3f971429011fe8cc3ebe,43,52),(0x284da6a48a0368b005ed,43,54),(0x1ce852083b5cb47944f0,44,45),(0x327537f726431e2450f,44,56),(0x1a8473f6925b343ca043,45,45),(0x7661a2ccf188743f31e,45,46),(0x27ea90b8c749d116e151,45,50),(0x27795e2c94bba5900be8,45,52),(0x1c8df64b062984989e65,45,54),(0x3c19a2a3194bc2922ea9,46,56),(0xa65e47580e6a2dcbbde,47,54),(0x496c1c5e3e8abbf54ab,47,57),(0x2f2483940d894324f618,48,54),(0xbf33668d32a9d27ca11,49,51),(0x18bbabf4adc4a2f12efb,49,54),(0xace8dc2d0d17ab8966a,50,50),(0xe2903d90792ce364157,50,56),(0xd82f8d4bae545e97cbf,52,56),(0x1eb4dd555bbe94fa251c,52,57),(0xff755c7c3612e61715b,54,54),(0x267a7dfe7cd9d9fcee7b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 100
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
theorem conclusion : AffineWireTree.Solves t1169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1169

namespace W113Vega13.C00.N1171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x97dc55a443f4338cdbea,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0xd35e52f4fe3ad6c3b2d2,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370202040135022404]⟩,⟨2,0xc603b17f83ea279edfc8,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0xf704844d90cc138e0560,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x21908e4a23ab1b65b235c,0x110010002110,[.raw 2 0x35f7fd7 8 0x138020132020004]⟩,⟨2,0x5ce923f66badd8381c18,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137020538052d052b1e240220021f021d041b04190215040e1917]⟩,⟨2,0xe07dd6b71d7b597ce9d8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x4cf88d324d80b7bf1582,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0xd3def33dd42d6b574d32,0x110101001120,[.raw 2 0x35ddf5f 23 0x13402053805370531052d052c0a22021d061902130f13]⟩,⟨2,0x2f276b2baf27dbbceb9e,0x1001010110021,[.raw 2 0x1f775fd 23 0x53805370531052d052c0a22021d061902130f13013402]⟩,⟨2,0x36af11109305366ac036,0x1001101112001,[.raw 2 0x1f5d5fd 8 0x132020004013802]⟩,⟨2,0xcf64102f5816b90f9880,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013002]⟩,⟨2,0x251640fd5e7b087f74ba,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040137020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1171.length) := [(0x1ab2f2621b27a07b324c6,0,40),(0x6a311b4f21493fb58538,13,44),(0x3c117ae993bce90d98cb2,13,56),(0x36377532fbb4049c0e16c,14,18),(0x4309ba05fca08c5d891a,14,44),(0x3d90f68b503be8f8649c,15,22),(0x39c8422f4a783f3011bc,15,44),(0x97f5c972049285132474,17,36),(0x55290f5456594d023364,17,44),(0xf79550465b3383c65c74,17,56),(0x312d8d66619808ca192c,18,29),(0x7e5acb01e0084e1f412c,18,32),(0x7384a9dd40c448fd40cca,18,44),(0x16aae25aaddf72c564dac,19,29),(0x2d282595dafd99db1706c,19,44),(0xb56290cea3b478ab20,19,49),(0x2d4c523c53b74a8a3d62a,19,53),(0x39c7075e5a8fc2f76a6d4,19,56),(0x16c852aaff4ba70fd685c,20,35),(0x229e5ae9f8e7e0921fad2,20,43),(0x2e618bba2644504e66a4c,20,56),(0xe5ed8ea8d737417a55fc,21,25),(0x13f08f0d99dcdc4fc3544,21,34),(0x5ded7d018edf4733138a,21,56),(0x108e78f85960bdcd1338,22,41),(0x132fedcf827ce7cf58d4,22,42),(0x3ae9b1090202ec5aaf9ea,22,45),(0x8718c1120c760629c4a2,22,46),(0x1a382501e50abb770e150,22,49),(0x20ed0ad6503848400212,22,56),(0x13d00953c7c3e02701bc,23,42),(0x1c1aa0d2be092bd08a0bc,23,45),(0x887e77b640bd789ea01a,23,46),(0x1be094a869c04653d81c,24,42),(0xa0aefae9349054724a00,25,25),(0x1bc0da79bdeb19068616,25,39),(0xbdc89c7346b680aedcc,25,40),(0x996afca23f92762a2ba,25,41),(0x21b2e95544b6eea81b60,25,42),(0x243f14b556c9bac3c4e2,25,46),(0x1cf1bae8b383e07222bdc,25,55),(0x1bd27d5a57906072f38ec,26,34),(0x2784cfd6bc89f6699a15c,26,44),(0xbe428cf2f98496f8693a,26,46),(0x26310c62062e253b3944,26,49),(0xcbabd5251b418b36f9e8,27,36),(0x20f31bf0699f7dffa3c4,27,42),(0x1e90e687673bbe0fb7060,27,50),(0x2d64f1543a51551a9bb4,28,29),(0x91ac70903bb28a1f8b34,28,44),(0x19b7a7611622c1896aad8,28,46),(0x1e7f18a6c5397e502d44,29,29),(0x37b3b81ae7f7a7b6d254,29,33),(0x3a5a082084e5248678ec,29,40),(0x23c295bb7a6e92e2bc5d0,30,44),(0x27179dadb564584b74fa8,30,46),(0x1a6b87c2bf3a2b8237722,30,50),(0x84edf618f25024f35e0,31,40),(0x97ee4dfea0683c5ce1090,32,36),(0x2268b7026d4d1f90ec4e2,32,50),(0xc55514e2224540b74e40,33,36),(0x577cd9d91f826b5293da,33,44),(0xf36acd7fcd34ada7868,33,54),(0x8b0244524d8fa60ef2aa2,33,56),(0x18aea8daa0f422244c1a,35,41),(0x39a376244b0126372a46,36,38),(0xa9487ea0eebf601f00c,38,50),(0x56b9f78c393deee2d3b3,38,55),(0x46c18829bdbf0e5e30b3,39,45),(0x5021379f7585b036196c,39,56),(0x30b2c65430d0c270d5a7,40,43),(0x1d03aeb9324758171948,40,48),(0x99cb666fc82843275e38,40,50),(0x2e485bc1caa42919a407,40,52),(0xb44b6e07fc0c4d3d3a3,41,49),(0x1906c6491f85ad9844bf,41,52),(0x5ea1c22a6dea0b9f958e,42,49),(0xf7f2b16d0547d41920f,42,50),(0xc9b9727c4fa32baf2ee1,42,52)]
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
theorem conclusion : AffineWireTree.Solves t1171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1171

namespace W113Vega13.C00.N1172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x129cf9537f2222695e,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x179073f20384505ccc,0x110210001110,[.raw 2 0x35f7f57 6 0x13302013802]⟩,⟨2,0x31c4714ee47bc8585a,0x110101001120,[.raw 2 0x35ddf5f 8 0x134020130022204]⟩,⟨2,0x1f85fb72b5c7a3bcb4,0x1001010112000,[.raw 2 0x1f775ff 8 0x137020134020004]⟩,⟨2,0x2749468ec7fa7ce5e,0x1001010121000,[.raw 2 0x1f7777f 21 0x137020531052b0a2402210220021d0219020e0a11]⟩,⟨2,0x1493817dd9dd112a3e,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370202040135022404]⟩,⟨2,0x38269b032b9a132ece,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x379a91ca04acb87e12,0x2110010001110,[.raw 2 0x35f7f57 6 0x13602013802]⟩,⟨2,0xec4c1cbfac125b652,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x102bb7b49fd2130ab4,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1172.length) := [(0x9e0ba83ffc7989014,0,40),(0x7eb5a9ccc15608c8d0,13,34),(0x2ae531bbe1a0490ca8,13,47),(0x28df1e500a0b76503a,13,52),(0x20e3b3ca6005a73734,14,18),(0x1d8e9c0c224b98ebff0,14,34),(0xf21931a9b47de8bac,14,45),(0xb4f3c8c2c677db9c6,15,43),(0x24223d087ace0ebee,16,43),(0xc503b0e1b8eb2b78c,17,43),(0x15609402ab76796d68,17,44),(0x2cda5488b7ea80fe40,17,45),(0x18de648d705541a4c,18,29),(0x57547b67e5730c56c4,18,44),(0x111e4c9637776b1136,18,53),(0x6569dda87492f46f58,21,36),(0x4a972485ef3e81dd32,21,55),(0x1ab4b700ea201ab602,22,43),(0x7c60d517bc954d84ee,22,45),(0xe647bf2ce9167fe76,22,49),(0x2d39483a10bb3a61f0,22,54),(0x465aa3b2a1d73c2a4c,24,34),(0xc9c134595cb1b668,24,42),(0x4de0a8a579e5376e88,24,55),(0xc3eac1142b131a618,25,29),(0xe6c10fcd437a092160,25,34),(0x809b9317f33a0fcdd8,25,35),(0x306ddcb6deffa1bc8c,25,37),(0x5ac3beead5fcb2d4,25,40),(0xb0ce9799197ac5b78,25,42),(0x4060a597d1f2358282,25,46),(0x18abed7fa000d40702,25,55),(0x472a20bf24b50e74c,26,35),(0xe577bc74c349d7b0e,26,54),(0x812f3b3cb3ac2ad7c,26,55),(0x198fb7f6c2cae1c00,27,42),(0xe09849b069b2e268c,27,55),(0x1ac2707d6c10b47e44,28,44),(0xae47e2abd919e4cb0,28,55),(0x5133f1c577f368723c,29,35),(0x36162690d7a56e25a,29,40),(0xebde464216bfb793ae,29,43),(0x723f1a2dcfcae4aafa,29,53),(0x468a5801aaff55173c,30,46),(0x2b171b84ed921cc700,31,36),(0x305a3e9628baea52ee,31,46),(0x860e3b0f45c90f9f18,32,36),(0x9ddce2517cec3d780a,32,44),(0x7b5509678656a3d3a6,32,47),(0x1af773521348a19fc2,32,52),(0x1ecbd7e93225e7a448,32,55),(0x9df81654f60ede2208,33,36),(0x3588e18d825f62352c,33,54),(0x17b4669d922701c1662,34,43),(0x49fc8c984b942bcf03c,34,46),(0x7d789982ee4f47e4f6,34,49),(0x33737df77fbedc4344,34,53),(0xe98eb5751a0374fc,36,52),(0x62430ab3d4e8edd7,38,43),(0x5366c47a18a689,38,45),(0x139520ccdfc69daf1c,38,52),(0xba4229561593f7b5a,38,55),(0xd08e8c3c4d64e19ef,39,45),(0x4a15c31aba779770b,39,49),(0x69d220f99409ae977,40,45),(0x272e0cdc448e6c8c,40,48),(0x1546be7a04789da678,41,52),(0xaf123eef8433df663,41,55),(0x17324fad1030427b7,42,43),(0x15b3227dc7659c9826,42,49),(0x22154de70c556d2b99,42,52),(0x9b2a5fdeb664ab13e,42,55),(0xe16a516bf2dd4dd274,43,44),(0x18150ecf5f84069177c,43,54),(0x8ea016936b112b5011,45,45),(0x2f98a080e52ad89557,45,50),(0x5a9b8a5cf7f1892b4d,45,52),(0x9631f8a965cccd34fc,46,47),(0x627f0c2be89b8de6a2,47,54),(0x167eba5440659b3c0a7,53,54),(0xefb30936f5a3c93782,54,54),(0x27e3600a07920dde6e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1172

namespace W113Vega13.C00.N1178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22cf2f03f487bac19ff2410,0x1001200111000,[.raw 2 0x1f7f57f 19 0x139020538052b0a24021f021d0219040e0a0f]⟩,⟨2,0x754527471d4be77c1d76da,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x1239bdfca6f9085a06531f6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,0x23f2620a929fb6e52017b8a,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053805370535053205310f30052e021d0215060d1915]⟩,⟨2,0x35938a88688a3c947ed214,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x26131fdcb37e39d2a310010,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x9e81ea2a2a4b2117b6b772,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x1467e624461519d81e2dd1a,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x139020538052b0a241423021f021d0219040e0a11]⟩,⟨2,0x132cbc57d3e1cdd455a383a,0x1001010120110,[.raw 2 0x1f777d7 10 0x1360130012e06013502]⟩,⟨2,0x36f02f0812d954e61d5f08,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020130020b04]⟩,⟨2,0xe7db8e6fbb28bcd072b2c,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x134020604013302]⟩,⟨2,0x90c4cb98905c13f6732912,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x28f78a606e736eb7da0288,0x110120101100,[.raw 2 0x35df75f 17 0x1380133012d012b01250223030d013002]⟩,⟨2,0x5618e8958336838fab39e8,0x110011200111,[.raw 2 0x35f5fd5 21 0x538052b0a241423021f021d0219040e0a11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1178.length) := [(0x37a937caaec524f2e2b454,6,39),(0x7c8b0fdaa6fae00642e5940,13,35),(0x3929267d7b9d30b8f81d5aa,13,47),(0xd24bacb4b925208089c854,13,52),(0x30228e733a6e9fc36bc74b8,13,53),(0x79393c02d9158f3dced0766,13,57),(0x24a145b49f87a3728c9824,14,14),(0xdba218320e691a54911d48,14,18),(0x12c3208d732edf8921c65d4,14,35),(0xedc649e9b3b24a29d35ae2,14,53),(0x2818efc040652e0befc6fe2,14,54),(0xad8d6e048f0d5ad3f0dc5a,15,57),(0x36e3e3ddeb60813404c4310,16,43),(0xeffa338305f81896f08bc6,16,44),(0x7c60a17e08d01b39076df16,16,48),(0x2dcc742543977df28394afe,16,49),(0x22263cd31c006d6ffc63d50,16,51),(0x3c66e90952539683c3f280,17,54),(0x2327494268e5d3b7c0d8908,18,44),(0x1d54a6b2c9bff1e03f28602,18,55),(0x45beedd1f7ebd70fc3a4d06,19,46),(0x8b82be49ae4733a7af00e6,19,47),(0x33c77c9c301fb09d7bcd230,19,48),(0x4e8c45c61a3f5a2396e5ee4,20,35),(0x103ab31eb91324488c73b40,20,43),(0x2d99f3c31172059286a3898,22,55),(0x407f88a411fa43895bdb076,24,43),(0x1f55824bd091b0013c9bdd8,25,25),(0x104940ace2a6d4b64dcd73c,25,29),(0xfa0bbfb1901f869eb2f25e,25,47),(0x54612ff628b54b978eb7e32,25,56),(0x4b0824913c043c7044eff12,26,44),(0x16c1d9bd306f69e7b8490f2,26,52),(0xebd6f757c342525f6c2644,26,55),(0x239cee2ee7cde5a7ea87ce8,28,57),(0xfa6282630061fbc03f2be8,29,29),(0x1ff1dd49e9b14bdca634f56,29,52),(0x1fdea3c44da141b48685c4c,29,54),(0x3e25fceb4cc06bff70023e8,29,56),(0x1763eef896ec7f154a980fc,31,31),(0xfaa9bd100801f000836366,31,55),(0x1539d42c0bec39b2ace794f8,32,36),(0xe16622cfb71fa79461d7b0,32,54),(0xa10f60e3cee1fb84d9baedc,33,35),(0xbfb4df31944506b0720d10,33,45),(0x426261dd90819b8cea81b6,33,52),(0x29d9165bab806d7602b2224,33,54),(0x2284775ae1456d8748eca4a,35,38),(0x34f3fff73d831575e60bc0,35,39),(0x47a58cacaba7d48cc161f2,36,39),(0xfb88a9f3c94e5488c0735d2,36,47),(0x76d0b93e77a53a641082f4,38,57),(0x2212d2984a1b861d7e229,39,39),(0x1be805f34c82afe7410d6,39,42),(0xea98a08c0daafc35d7f5b,40,44),(0x248611d8ad7194c6fabb80,40,48),(0x3f26a5e395c674b96b8c2f,40,49),(0x1f76fd3b8beabfba53372e,40,57),(0x40b35218bc6893b6e062a8,41,47),(0x25862f10b41cf0fe51c637,41,48),(0x4c3b48a5d9792396ea5c86,41,49),(0x7f49fceae4b09cac384fac,42,43),(0xd6cb7ee863a4c27b99719,42,46),(0x49fc58bdcd113ae422cca2,42,48),(0x5b1468a7bcf7b40b05932d,42,51),(0x4c877abe4277626c7d0fe7,42,56),(0xcee0b792751db0e3667aa8,43,49),(0x9893e01406ddfea4e094f0,44,47),(0x369fe1f5c50fe437a70ea9c,45,51),(0xfc51a6fa462e9c45c729a,45,55),(0x20645e9543165b30bed2a75,46,57),(0x612fb687b074257b506975,47,52),(0x566fccb48a698f52313bfb2,48,52),(0x5b0b2b01d52e57a784a3b0,48,54),(0x1fe2bd8b61603ea46efe426,49,52),(0x87ed2500983dc15343b39c,51,52),(0xd08e4cc006d21471f585f4b,53,53),(0xb1c0c8c0b9b50ea8b5532a0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1178

namespace W113Vega13.C00.N1180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xeead27dfb8d89bb8140436,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,0x2998f6f880238711a4a7a2a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x47d252793b75ca0ac135570,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c0241390f36323423333c30502f372e282b02262823281d0c19160d01b41b]⟩,⟨2,0x1d77ef7263b9958dfae0092,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012b06013902]⟩,⟨2,0x10fadaa77825bde7a3f5a40,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053805370535053205310f30052e021d0215060d1915]⟩,⟨2,0x165c8633a710248c7ebc134,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1340133013206013902]⟩,⟨2,0x4f868603523d5ae13fecbac,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x399bf15ff06b086c3fe4a6c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013902]⟩,⟨2,0x17d9e832d1be19f6858a9b2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013202]⟩,⟨2,0x22160ea735a2bf1b3d99f24,0x110021000111,[.raw 2 0x35fdfd5 10 0x1390201340133013206]⟩,⟨2,0x2467e4fdaf618ea998e28e2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x1d7010549598962e287300c,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13802053a0530052b1423021d02130212040e0f11]⟩,⟨2,0xbb9acb22e92b3f7c2d8bd2,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020130020b04]⟩,⟨2,0x1efed4ba7b94c1dd976b334,0x1001010120110,[.raw 2 0x1f777d7 10 0x1360130012e06013502]⟩,⟨2,0x12a2ead6d212053d8c436a,0x110010200111,[.raw 2 0x35f7fd5 8 0x139022204013202]⟩,⟨2,0x16b5c79258a1de1bb5568e0,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x107a5e016c718c6c5a6f9ee,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013402]⟩,⟨2,0xbe0bd1fed6df73af44de4a,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1180.length) := [(0x51551df8e4f39fff9dd166e,13,43),(0x105140096822436a330a184,14,14),(0xf4a7b936f69d9b93f06fb44,14,35),(0x6bd5916c983f444e9b51078,14,47),(0x3fccc45991fe040832efb48,15,43),(0x3bd236645b29a60851787ee,17,54),(0xde9a48a5e5622f9d7d04e8,18,49),(0x585566389ecaad87c82f61c,20,43),(0x1505a93cb1092d6eea0d106,21,56),(0x5bc2b3734b1808a0a61020,22,22),(0x17d83e84431a268ca35c10,22,24),(0x1c2dcdda6af96cee90868c,22,26),(0x1d43614432d898ac885b890,22,47),(0x124a10a90f28c52ccdbb94fc,23,35),(0x23d35a50d68021d71fb6a42,23,46),(0x2011b269891eaf50acf6f8a,23,58),(0xb9b63aad45cb6bdb1093ec,24,35),(0x6a6aa88f70f02b7a5c8cb5c,24,52),(0x163ad128845394dbd4a2744,25,25),(0x1f63cf907623738046664fc,25,29),(0x34d1a1e3aa6436a9a5c0880,25,56),(0x36a19c8e807d70e29475d80,25,58),(0x152ff9cbb245a85735a88414,26,49),(0x53a4211761f6da2697337b8,26,54),(0x1b74ea6ed18d5d6300223ab8,26,58),(0x5137f51ce0787434a378c4,27,39),(0xa667967cdf5390c72f5ac4,27,43),(0x248fb924df05b0e12ce39a6,27,54),(0xacce5f936d4b92287ba61f0,27,56),(0x32c6e7e1a066397ec3dc128,28,48),(0x91b9fbc91c064dbb566051c,28,58),(0x38027fa646198fd61ebc360,29,29),(0x41bf63c3b16174faada930,29,39),(0x40bfefcdb9b4a9e880f66e,29,40),(0x2220ee6196cc2aaef8b40c,29,41),(0xa504568c49b898b965fefe2,29,52),(0xa253ca21a437f56ca96daf0,29,56),(0x3c1b9d9b0f92c7ca88affda,30,58),(0x667bc04893124ac67f937d0,31,57),(0x19a99a48ffee860e5b6a6c4,32,44),(0x110dc4e8e12acdd940bf7b50,32,58),(0xc522cbb759df52a66194904,33,43),(0x223a6d384a08092ec353c42,33,45),(0x1efa110861d2f05a18bca4c,33,58),(0x406506647cbb4e0f20b1524,35,38),(0xc6d44ca7d5f90ad48385e,35,42),(0xeb347458d6bde99ea6ba8a,38,43),(0x76c3fa6db097dc6941cee1,38,44),(0xa6cdc245b4086e3d87b281,38,58),(0x30f59f67bb8fa0df3d23b,39,39),(0x188927debc98c46238550fd,39,44),(0xd7bab4779dee01def69f93,39,48),(0x1c578b77805ec03c851626,39,49),(0xdb2277c49143c30020283a,39,57),(0x1675dce0a55a68b02d27d5,39,58),(0x39fe9246df695935eb8ff64,40,44),(0x108221cc39575dd2164dbff,40,46),(0x3941b3fc1530080e9b04e03,40,47),(0x1398dbf3a0d421b0429efca,40,48),(0x1140cfb94f578f96c5430f4,40,49),(0x3270067bea4898b461f58b,40,52),(0x2fb00fc1ae164b08ee0d9a,40,53),(0x116999107d7417f4a8f4ccf,41,47),(0xa7460ad1b8eb831016d576,42,46),(0x655a74ad53ebe74af6b54b,42,47),(0x2baa7ec2123e179e2130b4,42,57),(0x4e825242ecd2edd2b29eb45,45,46),(0x6eecbdd1a12316002576ea9,46,52),(0x4410638ba5b9033fb400089,46,56),(0x28fb433a1c90de18fdc0b23,47,49),(0xf5028f1b6551a473571e078,52,52),(0x7273afc78814297c109076d,53,53),(0x1d20b82609116799d6dbe30a,56,56),(0xe4157a78fefff5a17d87ae,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1180

namespace W113Vega13.C00.N1182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1237b287bb4a655818a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x2d04cc3d64ed43671c6,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020130020b04]⟩,⟨2,0x186ad94951a2487d06e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013902]⟩,⟨2,0x2a2e7be581bde3fafbe,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a0533052f052e052b021d0419040d0f11]⟩,⟨2,0x2aaab5eb9b47a1b9afa,0x1001010102110,[.raw 2 0x1f777d7 6 0x13b02013502]⟩,⟨2,0x1331bf54f9571580804,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x3c82f0515462e1852c,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1340133013206013902]⟩,⟨2,0x137dfad0206c6e2f876,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013202]⟩,⟨2,0xac957932c308fec4a,0x110010200111,[.raw 2 0x35f7fd5 8 0x139022204013202]⟩,⟨2,0x124a0591ba7aec329d2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0xef9eb204e59e5e452e,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013b02]⟩,⟨2,0x3f248bb46af3003bfe,0x110101021001,[.raw 2 0x35ddf7d 10 0x1350201360130012e06]⟩,⟨2,0x217fa93639d5810e7ac,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x393949dd65fb3bd08,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1182.length) := [(0x7d8ff23a5d61d0c2a0,13,13),(0xadaabd8ef75442786d0,13,35),(0x474871b0c3a441370a4,13,43),(0x67cf352eaaa81a4260,13,52),(0x3957b1e6f1cc487a988,13,53),(0x191da385c866745fb38,14,14),(0x2a54b5a36940e8fe00,14,43),(0x1824476a9b8fe699ac0,14,45),(0x443ba1f7d4ba548d246,14,53),(0x427a7d312f229094a5a,14,55),(0x100ebadd35df42e64e8,15,59),(0x58d50970d406686f546,16,43),(0x74cfbf6b81c4f41e65e,16,44),(0x321892c31867c115d60,16,47),(0x4c8f70072650a458ac0,16,49),(0x8b1c64ec0d891e4de74,17,35),(0x1e44d97a8e3471d1c0,18,32),(0x7fc10e78b2e63ffa0,18,38),(0x5bf52001af5338a9238,18,44),(0x24dbabaf65969e6a28e,18,46),(0x5046f7629f63c5f28,18,47),(0x178b5044814c5e54c,18,50),(0xa5e76cdce307fffeda,18,53),(0x40a27a70a13b7a9fc2a,18,55),(0x10d603f30d7586e7dce,19,51),(0x318242ed3901e16acc,19,58),(0xcab1c728c002ec016,22,47),(0x2c64e2b83a19c48b814,22,52),(0x3e9c8cfe60bb123d10a,22,59),(0x431a8652ed2727a5240,24,34),(0x30db0b6d3fd2e463904,24,35),(0xb475c7db632dcd7f36,24,52),(0xf8f3fe0b479229e840,25,29),(0x186844dd5a7c1a74b4c,25,48),(0x10959ece91e6860f8c2,25,52),(0x5709711a358a723bb0,25,56),(0x2f3f3bcf77b3fd21546,26,44),(0x8eab94b56d31a37a00,29,29),(0x974d0554b098df9468,29,36),(0x584a1751ceaee5471c,29,39),(0x276037aa96a015e880,29,42),(0x592a1b47135cd189b9e,29,51),(0x7da7c12458f156d5b5a,29,52),(0x194fe6849c5e46df15a,30,44),(0x167d08c0eacf503716,31,51),(0x272b38fbe776756e438,31,57),(0x10f2670fb0760a4a82ec,32,36),(0x1eabc5cc46af8c42de0,32,44),(0x3970595a55cda559ca6,33,44),(0x76e8af83c912aab9f0,33,45),(0x39fead172b1dd4f5018,33,51),(0x6ccb029df76428ddf2,35,38),(0x7948bd005598eabda30,35,48),(0xcd9e41e75c93faa22a8,36,46),(0xd7873d9e2a3e54a263c,36,56),(0x1a565e2a29088e3f2ef2,36,58),(0x2666998c304d440301,38,44),(0x88b5001e735b7fc594,38,59),(0x38445f8be9e42cfed,39,39),(0xef910341d7ef33071,39,44),(0x4b2e70573886ae0a83,39,59),(0x5dbf6def2c043a903f,40,44),(0x7bdf4b02a82bc81221,40,47),(0xff5938a73546914907,40,53),(0x2ef2f7d39d30e5652c,41,47),(0xafeaf8c89a967f5629,41,59),(0x1440246f1a7b67f18d,42,47),(0x29c6a85b7538a880ad,42,56),(0x619ca21aed83bab18,42,58),(0x55b33d9499032f69342,45,55),(0x22e1e5309615475330b,47,49),(0x42bc742d0b6f63df45c,47,52),(0x8515f2377dfd6ad59c1,48,52),(0x15ce7cfde6a09409b571,48,55),(0x4aac41bc984c58d272b,51,51),(0x45638a10c0e01d990eb,51,54),(0x900472a1163e85f7c51,54,59),(0x10086ab6b608803047b0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t1182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1182

namespace W113Vega13.C00.N1183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a222,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a0533052f052e052b021d0419040d0f11]⟩,⟨2,12081,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020104]⟩,⟨2,0x23303,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013902]⟩,⟨2,54558,0x1001010121110,[.raw 2 0x1f77757 12 0x1360130012e020308013b02]⟩,⟨2,15641,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013b02]⟩,⟨2,54698,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x21214,0x120101010001,[.raw 2 0x37dddfd 8 0x13b020137020904]⟩,⟨2,17554,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053805370535053205310f30052e021d0215060d1915]⟩,⟨2,52543,0x110010200111,[.raw 2 0x35f7fd5 8 0x139022204013202]⟩,⟨2,54666,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020130020b04]⟩,⟨2,87586,0x1020010101110,[.raw 2 0x1ff7757 8 0x13702013b020904]⟩,⟨2,0x1b36c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013202]⟩,⟨2,56979,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013402]⟩,⟨2,29818,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1183.length) := [(3518,0,0),(6770,0,1),(6672,0,2),(6929,0,3),(7092,0,4),(6932,0,5),(7099,0,6),(6475,0,7),(6924,0,8),(6848,0,9),(7158,0,10),(6783,0,11),(6935,0,12),(0x489088,0,51),(3951,1,1),(7042,1,2),(6051,1,3),(7646,1,4),(6651,1,5),(7243,1,6),(7547,1,7),(6647,1,8),(6334,1,9),(5984,1,10),(7387,1,11),(6429,1,12),(4205,1,38),(0x1d820,1,39),(0xe3947,1,58),(3461,2,2),(6897,2,3),(6850,2,4),(6970,2,5),(7121,2,6),(6817,2,7),(6984,2,8),(6882,2,9),(6920,2,10),(7013,2,11),(6937,2,12),(3858,3,3),(6107,3,4),(7159,3,5),(6544,3,6),(6486,3,7),(7175,3,8),(7465,3,9),(7707,3,10),(6572,3,11),(7358,3,12),(0x8b124,3,43),(0x83d3a,3,44),(3925,4,4),(6663,4,5),(7195,4,6),(7215,4,7),(6573,4,8),(6370,4,9),(6154,4,10),(7091,4,11),(6487,4,12),(3478,5,5),(6679,5,6),(6911,5,7),(6970,5,8),(7092,5,9),(7083,5,10),(6790,5,11),(7023,5,12),(3352,6,6),(7518,6,7),(6727,6,8),(6743,6,9),(6343,6,10),(7084,6,11),(6648,6,12),(3458,7,7),(6907,7,8),(6587,7,9),(6601,7,10),(7200,7,11),(6734,7,12),(3500,8,8),(7108,8,9),(7119,8,10),(6828,8,11),(7033,8,12),(3638,9,9),(7502,9,10),(6699,9,11),(7213,9,12),(3852,10,10),(6573,10,11),(7321,10,12),(3597,11,11),(6726,11,12),(0x121bb2,11,44),(3582,12,12),(75799,12,35),(0x43657e,12,44),(0x311d98,12,47),(18165,13,47),(0x2911e,14,51),(34285,16,35),(0x10a9d4,18,35),(25616,18,55),(0x5576d,19,35),(0x1a524,20,35),(0x303df,22,35),(2262,22,39),(66879,25,46),(15893,25,48),(0x1c7a1,26,35),(0x62a64,29,43),(0x190c6,29,51),(0x4a7e5,29,52),(0x407a9,29,59),(0x26e4a,33,51),(0xc9737,34,43),(0x268d4b,34,48),(0x56b45,34,50),(0x254ea,34,58),(0x281f0a,35,44),(0xf228d,35,45),(0x224891,35,49),(0x1c1661,35,52),(0xddd1b,35,53),(0x25f00,36,43),(0x1039d9,36,44),(0x35a950,36,46),(0xb9914,36,47),(0x27f950,36,48),(0x5ff8f,36,58),(1249,39,39),(67164,39,43),(4421,39,56),(24157,40,44),(0x8d5f4,43,43),(0x796f3,43,51),(0x7286c,43,53),(0x1eaf6,43,56),(0x149826,44,44),(0x18eea7,44,52),(0x28652,44,53),(0x29433,46,54),(0x497a2,47,48),(0x1190f3,47,50),(0x64c93,47,51),(0x1c137c,47,52),(0x6a1b8,47,53),(0x10a6df,47,55),(0x171768,47,59),(0x3a196,48,52),(0x42af3,49,51),(0x964e8,49,54),(33626,49,56),(22928,49,57),(0x2e8d4,50,50),(0x2bf00,51,57),(0xb0e02,54,55),(0x545f8,54,56),(0x5767c,54,57),(0xeeb1e,56,56),(10728,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28547,![0,1,-2,0,4,-2,-3,-2,-2,-1,3,3,3]),(524,![11,-9,40,4,-15,-16,19,-9,-16,-16,-4,14,18]),(433,![32,-12,13,1,5,-11,-40,29,-11,5,-15,-7,-6]),(576,![6,-40,-2,35,-32,10,-18,-20,10,24,36,-17,19])]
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
theorem conclusion : AffineWireTree.Solves t1183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1183

namespace W113Vega13.C00.N1185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,88121,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1f365,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,57964,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,56404,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,83725,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,36927,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013902]⟩,⟨2,0x3319c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013502]⟩,⟨2,23638,0x110101021110,[.raw 2 0x35ddf57 12 0x1380133012e020608013402]⟩,⟨2,0x24675,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,19046,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩,⟨2,0x1c03d,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,28700,0x111011020011,[.raw 2 0x3575ff5 21 0xa340a330a30052f0a230420041d020e0f11012c02]⟩,⟨2,4465,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1185.length) := [(3223,0,0),(5951,0,1),(5844,0,2),(6034,0,3),(6795,0,4),(6150,0,5),(5844,0,6),(6166,0,7),(6118,0,8),(6422,0,9),(5558,0,10),(6183,0,11),(6316,0,12),(3533,1,1),(6433,1,2),(6017,1,3),(6050,1,4),(5887,1,5),(5769,1,6),(6083,1,7),(6093,1,8),(5769,1,9),(6113,1,10),(7002,1,11),(5647,1,12),(3157,2,2),(6238,2,3),(5845,2,4),(6135,2,5),(6278,2,6),(6146,2,7),(6298,2,8),(5951,2,9),(6302,2,10),(6415,2,11),(5834,2,12),(3116,3,3),(5861,3,4),(6225,3,5),(6422,3,6),(6222,3,7),(6257,3,8),(6144,3,9),(6488,3,10),(5961,3,11),(6160,3,12),(3480,4,4),(6059,4,5),(5281,4,6),(6175,4,7),(5791,4,8),(6629,4,9),(5387,4,10),(6178,4,11),(6647,4,12),(3135,5,5),(6290,5,6),(6177,5,7),(6195,5,8),(6258,5,9),(6328,5,10),(5861,5,11),(6321,5,12),(3627,6,6),(6400,6,7),(6682,6,8),(5964,6,9),(7132,6,10),(5715,6,11),(5784,6,12),(0x28c30e,6,44),(3015,7,7),(6094,7,8),(6087,7,9),(6236,7,10),(6051,7,11),(6270,7,12),(3063,8,8),(6005,8,9),(6574,8,10),(5905,8,11),(6230,8,12),(3193,9,9),(5912,9,10),(5841,9,11),(6497,9,12),(3411,10,10),(6081,10,11),(5728,10,12),(3412,11,11),(5855,11,12),(3190,12,12),(59004,13,47),(0x323c6,14,34),(0x215db3,14,36),(0x37043,14,47),(0x42607,14,57),(56024,18,48),(77769,18,49),(0x2a469,18,51),(0x629fb,24,36),(1631,27,39),(0x611e7,29,35),(0x2f283,29,45),(60468,29,55),(16343,31,45),(51413,32,45),(0x2a0dc,32,53),(0xbcbfa,34,48),(0x50e1e,34,49),(44899,35,38),(0x3085d,35,44),(0x128539,35,45),(0xa7148,35,46),(0x197996,35,48),(0x5f4da,35,49),(61129,36,38),(16016,36,43),(0x3d73f,36,45),(0x2401d3,36,46),(0xfc3a2,36,47),(43036,36,48),(0x86044,36,49),(65113,37,57),(16540,38,47),(52945,39,43),(90160,39,46),(65330,39,47),(5893,39,48),(23983,39,49),(42369,39,57),(14197,40,48),(0x19f5ec,43,44),(0x4a29e,43,45),(0x7cf79,43,53),(0x13628c,43,55),(73795,44,44),(0x4f679,44,45),(0x364ad,44,53),(0x99679,45,45),(0x6452d,45,46),(0xf4f25,45,53),(0xc9605,45,55),(0x1ad152,46,52),(0x263fb,47,48),(0x5d952,47,49),(7728,47,51),(0xd16c7,47,52),(0x1cdd6,47,56),(0x4dfe4,48,53),(37752,49,56),(0x1e40ee,49,57),(0x370fd,50,52),(0x58621,50,57),(0x1dcec,51,53),(0x6c918,51,56),(85625,52,52),(0xd2cec,52,53),(0x1666b4,52,57),(0x4f234,53,53),(0x5dc91,55,56),(97043,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(447,![5,36,3,-11,25,-11,-40,-12,-21,-3,-29,35,-1]),(803,![22,-40,-21,-4,37,13,-26,-1,-9,31,-21,-33,32]),(0x19ea5,![0,4,1,-3,-2,-4,-3,0,3,3,-1,1,1]),(23983,![4,0,2,-2,-2,-1,0,-1,-3,0,4,-3,4]),(713,![40,1,18,-16,-19,-10,-3,-6,-33,-1,39,-28,38]),(430,![10,-40,-13,-6,-16,6,-13,40,37,20,19,-33,-18]),(575,![30,-17,-16,-10,40,-5,-25,1,-6,8,-39,-7,20])]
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
theorem conclusion : AffineWireTree.Solves t1185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1185

namespace W113Vega13.C00.N1187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1570ca596fc71018,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0xc1ae58ec0b957d9c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,0x112b13aba31f998a0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x76e2cd2f20720ec4,0x110101021110,[.raw 2 0x35ddf57 12 0x1380133012e020608013402]⟩,⟨2,0xb71b347547e1b198,0x120101010001,[.raw 2 0x37dddfd 17 0x139020137013601320131012f012e020d]⟩,⟨2,0x772fe5d6137b16f8,0x1001010121110,[.raw 2 0x1f77757 14 0x1360130012f012e012c0a013902]⟩,⟨2,0xee11f0c22c9ade9c,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0xe06e27275e637e08,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x76baeda84a8144ec,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013402]⟩,⟨2,0xaa768dfd0047864e,0x100101111002,[.raw 2 0x37dd57f 10 0x13a0224022306013102]⟩,⟨2,0x1a8f4d03a257a390,0x110010020111,[.raw 2 0x35f7fd5 16 0x139013301310130012b02230c013202]⟩,⟨2,0xcd30f758bdb234c,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1187.length) := [(0x122c9b166586928d86,1,56),(0x34993cc8c25e60114,3,44),(0x187d2dd8f225c363c,3,45),(0x30afcb6765693adb8,13,35),(0x28d80d6b1d42b72e,15,58),(0x1db1cc94aca51b58,16,58),(0x12fc7ef34e7bf45ec,18,51),(0x1e7a8578622f5ab4,22,56),(0x246d31711d8aa2f9a,24,58),(0x4339ff1e1166d7d2,25,39),(0x1a4106435627446ac,25,57),(0x25e2be4628cbe12,27,39),(0xfdefe2c990110a,29,56),(0x4128dd1a11c93930,29,57),(0x17a12d61849ca7b4,31,39),(0x15c6d9121e887fc2e,31,51),(0x2ab21381a1af54e30,31,56),(0x190dfab96206c2554,32,34),(0x63d2edfd1d1e46750,32,36),(0x1163c61f2f61e020,33,56),(0x2d299bb65df7ab6,34,38),(0x4dd63288a4493efea,34,47),(0x9ed9ecfa6b12e09d8,34,48),(0xbec2153651b7b8e4,34,55),(0x5b7b799ff62fd78,35,38),(0x4d957ac47d904ad6e,35,43),(0x6dc7e4061805fdae2,35,46),(0xa1492984aef000748,35,50),(0xe1c33d24c2048cf3c,35,51),(0x59b26461b86926cfc,35,52),(0x5fcae5866abe79166,35,55),(0x484a77b40ac3a154a,35,57),(0x8b69b6cfdfbd898a,36,38),(0x4d707e64118a2860e,36,46),(0x8abbdcc9f4fbe0424,36,48),(0x8b7ca04cf6367ffe,36,51),(0x3f488503f767066,39,39),(0x2d913e8ea597b149,39,43),(0x82328db130a18393,39,46),(0x7b73342edeea69c,39,48),(0x2136840d46c93428,39,51),(0x17127241bf8bc5f8,40,46),(0x5698a233e7f4211a,40,58),(0x2564a456d11aa1d,42,48),(0x4bae60f253dd023e,42,51),(0x2028db275dc27f4b1,43,43),(0x9a4b974eea64a4590,43,44),(0x764cef6142e92310,43,50),(0x3830d179cfc3a5103,43,55),(0x3683c8477a49d50ec,43,57),(0x4ab8b10778d2ac79,44,44),(0x792bfd0740f035108,44,49),(0x1936439742102add3,44,51),(0x2556eab42280f7667,44,52),(0x11bbd6ea3e4ccafe4,44,53),(0x98cf4e81cc284e4d,44,55),(0x137bec15f1e574de3,44,56),(0x11787b33134879692,45,47),(0x329e91ffb5b27001,45,48),(0x87bb4be232e68a27,45,49),(0x3f598e9be73909824,45,51),(0xac37f4ece2aedd5ac,45,55),(0x2e8a0d4519dc3db61,46,52),(0x49775868f6922d0d1,46,57),(0x1741c7e5b48398808,47,49),(0x44a6bccde89258caf,47,57),(0x532421c12a48f228e,48,52),(0x586bb2fffe85f4d8,48,54),(0x41876560232418f0d,49,49),(0x17a787d30a019b738,49,58),(0x5f7785f4eed6838fd,51,58),(0x59db10fd48103f868,52,52),(0xab893729f98fcb83,52,53),(0x629e1701a3d7b2176,52,55),(0x60e7c5c7dd3bc4506,52,58),(0x32a1d2bafc0df2966,55,56),(0x332f5e89cc376c77,55,58),(0x32c4ea57964aab652,56,56),(0x2eb82358a5cd7bfa9,57,57),(0x550c7186965dafa80,57,58)]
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
theorem conclusion : AffineWireTree.Solves t1187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1187

namespace W113Vega13.C00.N1188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,23724,0x120101010001,[.raw 2 0x37dddfd 17 0x139020137013601320131012f012e020d]⟩,⟨2,13516,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x23761,0x2001101111000,[.raw 2 0x3f5d57f 10 0x13202013a0138012d06]⟩,⟨2,0x27986,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a0138012d06013202]⟩,⟨2,0x19a9a,0x120101011001,[.raw 2 0x37ddd7d 8 0x13502013a020904]⟩,⟨2,7586,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,48774,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x1fbf5,0x1001010121110,[.raw 2 0x1f77757 14 0x1360130012f012e012c0a013902]⟩,⟨2,70704,0x100100121100,[.raw 2 0x37df75f 32 0x12b02143a0f3723350a32233178300a2f3c2e012801270a1d0a15180d019b1b]⟩,⟨2,80670,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,81629,0x110101021110,[.raw 2 0x35ddf57 12 0x1380133012e020608013402]⟩,⟨2,6549,0x120101111000,[.raw 2 0x37dd57f 12 0x13901330132022308013102]⟩,⟨2,88151,0x2101001010011,[.raw 2 0x377ddf5 10 0x13802013a0132012d06]⟩,⟨2,36115,0x2010110101100,[.raw 2 0x3dd775f 10 0x13a0132012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1188.length) := [(16420,0,0),(32780,0,1),(32683,0,2),(32635,0,3),(32749,0,4),(32606,0,5),(32749,0,6),(32716,0,7),(32676,0,8),(32646,0,9),(32683,0,10),(32797,0,11),(32612,0,12),(16394,1,1),(32719,1,2),(32583,1,3),(32787,1,4),(32660,1,5),(32701,1,6),(32622,1,7),(32628,1,8),(32664,1,9),(32631,1,10),(32817,1,11),(32686,1,12),(14514,1,38),(44191,1,39),(16351,2,2),(32680,2,3),(32766,2,4),(32698,2,5),(32688,2,6),(32685,2,7),(32664,2,8),(32697,2,9),(32690,2,10),(32722,2,11),(32733,2,12),(16394,3,3),(32676,3,4),(32724,3,5),(32708,3,6),(32685,3,7),(32768,3,8),(32751,3,9),(32800,3,10),(32552,3,11),(32699,3,12),(0x6a2f9,3,45),(0x111b98,3,48),(0x26c2e2,3,51),(0x3757a3,3,52),(0x34355,3,54),(0x7a537,3,58),(16275,4,4),(32611,4,5),(32728,4,6),(32791,4,7),(32683,4,8),(32675,4,9),(32698,4,10),(32752,4,11),(32685,4,12),(16367,5,5),(32729,5,6),(32733,5,7),(32701,5,8),(32746,5,9),(32715,5,10),(32721,5,11),(32749,5,12),(16326,6,6),(32687,6,7),(32649,6,8),(32689,6,9),(32704,6,10),(32676,6,11),(32719,6,12),(16353,7,7),(32685,7,8),(32698,7,9),(32669,7,10),(32659,7,11),(32708,7,12),(16371,8,8),(32732,8,9),(32793,8,10),(32551,8,11),(32697,8,12),(16358,9,9),(32715,9,10),(32639,9,11),(32726,9,12),(16432,10,10),(32544,10,11),(32653,10,12),(16441,11,11),(32723,11,12),(16379,12,12),(95240,14,34),(17155,14,47),(0x38081,18,46),(24268,18,48),(0x3f00a,22,58),(0x3dce6,24,34),(0x373a2,24,36),(0x31e17,25,50),(23866,25,52),(0x5fee3,29,35),(4522,29,38),(0x3d46a,29,57),(1775,31,39),(0x72058,31,50),(0xc3161,31,51),(0x550fc,31,52),(0x6a859,31,56),(0x4700b,31,58),(16601,32,47),(59856,33,47),(0x7e02a,34,48),(0x336de,35,45),(0xcb73d,35,47),(0x2a858b,35,49),(0x17011f,35,51),(73369,35,55),(0x1915e3,35,56),(0x4f9cd,35,57),(0x33e75,35,58),(22664,36,38),(0x21fc7e,36,46),(33755,38,43),(17165,39,44),(20641,39,46),(43054,39,49),(0xe7e40,43,43),(0xa5e72,43,46),(0x44984,43,47),(0x2cd09,43,49),(7900,43,51),(0x98648,43,53),(0x20b1b6,43,55),(0x11bf90,43,56),(0x4c45d,44,48),(14985,44,51),(0x1d357,44,54),(0xb835e,45,46),(0xd1c9a,45,47),(81020,45,51),(0x8ab1d,45,56),(32128,46,52),(9610,46,57),(0x64df6,47,56),(0xb6d40,47,57),(0xea677,47,58),(0x1304b3,48,50),(0x24d4f,48,52),(0x1d9834,49,51),(0x2873e,49,54),(0xbbf7e,49,56),(0xb15d9,49,58),(0x11e68b,51,56),(0xc0ec6,52,52),(0xe64f6,56,56),(0x978f9,56,57),(250,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21680,![4,-2,-1,1,1,-2,-4,-1,-2,-3,3,1,2]),(14133,![3,-3,-3,-2,3,1,0,4,0,-1,-2,-1,-4]),(1012,![12,22,8,-28,8,-5,-2,1,-28,-9,-37,40,8])]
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
theorem conclusion : AffineWireTree.Solves t1188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1188

namespace W113Vega13.C00.N1190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x722404e3597c2ff762ae0,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013701330131022302060a]⟩,⟨2,0x1d61fc6079ce9d6df3af0,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02053705340a330a30052f052e14230220021d021b040d1417]⟩,⟨2,0xa6021573ac97c0ed6f300,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x707b4aadd176fa3b1fe70,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x325df9d0d95f201c95c70,0x1001011020011,[.raw 2 0x1f75ff5 29 0x130020a380536053305310a2e052d0a2b0a230820061d0210040f2819]⟩,⟨2,0x2cb4960012a0b2afa0f78,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x24692dfd5421dc3fcec80,0x1001201110001,[.raw 2 0x1f7d5fd 23 0xa380f3705320a2c05251424021d021906151913013302]⟩,⟨2,0xee047efe92e455a23040,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13202013701330131022308]⟩,⟨2,0x1b7fc14f84187fb3ae30,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13202013701330131022402230a]⟩,⟨2,0x467853e75f260c9654ea8,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13102013701330132022308]⟩,⟨2,0xf59bce7134794a82a8d8,0x1001000111002,[.raw 2 0x1f7f57f 25 0x1380205370533053114240a230220021f021b0219020e0f15]⟩,⟨2,0x9b1b8887b70bbb255680,0x1011011020011,[.raw 2 0x1d75ff5 8 0x130020a04012b02]⟩,⟨2,0xeb4611b023c5881c1fa0,0x100101111002,[.raw 2 0x37dd57f 19 0x1380137012f012b042402230206020f013102]⟩,⟨2,0x15c094ec67a74bc2fec8,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x2910266f78fad3226c1f0,0x110101021001,[.raw 2 0x35ddf7d 10 0x1350201360130012e06]⟩,⟨2,0x397a91ff5ba6c33e21ba8,0x110110001210,[.raw 2 0x35d7f77 14 0x1330201370131012c022302060a]⟩,⟨2,0x5a0960e1345dfee9b688,0x110210000111,[.raw 2 0x35f7fd5 14 0x13701330131022402230a013202]⟩,⟨2,0x190fdaadc45787df9ddd0,0x1010210101110,[.raw 2 0x1df7757 25 0x538053305311430142e012732240a23061606102815013702]⟩,⟨2,0x10dfd8aa2eeaf963e2c68,0x1010010101112,[.raw 2 0x1df7757 29 0x1e380f3514332d311430052e0f2c0127502478230a1f02163719013702]⟩,⟨2,0x96d73c80510b8e4c020,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1190.length) := [(0x6d49e1a2e32c4aca7fe30,13,16),(0x245c67a6a9296cba4b978,13,43),(0x203f2e782a6042f90b8728,13,56),(0xae0f8c7130ccb752566e0,14,14),(0x46d2edf448551db334610,14,16),(0x1a95c6f922502f9358e08,14,45),(0x3198256624707c0b05ea8,14,53),(0x261c25f69725b4b79a1a0,14,56),(0x676da44c72463e47af010,15,56),(0x999689c85d21708b74a48,17,55),(0xaf66767b3a6bc08d065d0,17,56),(0x19f8dac6961d40b0f5200,20,25),(0x107b216b5e148c3544dd0,22,48),(0x7bf06d02a37734e965990,22,49),(0xaac437bdaf0a13c9c1de0,23,47),(0x502373b4afab6942330c0,23,56),(0x24939706e9683bf7d8dd0,24,25),(0xd2d10ad5e773494cc420,25,25),(0x4137544c42ad17c969c0,25,39),(0xa36dd4c4dd91d9ff1920,26,36),(0x4d3c2886d279f64af03a,26,39),(0x1d79321b3177c0381b54d8,26,44),(0xaf0a92ea867aa7edc3870,26,56),(0x7bbad8549d3631f4e7f6,27,39),(0x3228e57beadb3243c5a38,27,55),(0x4f78f4360763ab7b0a1c,28,39),(0x600a93db88359c4b6fe8,28,48),(0x4ca67699c59887fc0d6c0,29,32),(0x6d4a611d3cd33fdd48e0,29,41),(0x4b265fe8eada751a4fad8,29,55),(0x13a00460f101a27043fbc,30,39),(0x77e5963f6486ba4a6a518,30,48),(0x14975c85e4d5c1a9f0a470,30,49),(0x2b624a26a3e2944333048,31,51),(0x28efc0c66841cc08390a80,32,36),(0x38d20f4570866d2371a2,32,39),(0xc40f229688ecd6f693100,32,44),(0x51765d70fd6401b31f4f8,33,51),(0x11dc390f0fb62b2b0f48b0,33,56),(0x2001892e1488386a4bbf0,35,38),(0x22db7f3c4d88552e7e9d8,35,39),(0x37b7f94ea8bc7328c7140,35,41),(0x3655d39cf8430abba86a8,36,38),(0x108d63b58801f14c5d27,38,39),(0x75271602764af6369c98,38,55),(0x2f0793771048a58eb5040,38,56),(0xa970ed6d1993fddf81d,39,42),(0x20a91ac8db894364cec2f,39,43),(0x4befe7438490a76a8f1f,39,47),(0x14dfe02d79e7c5682a85,39,52),(0x597807f103779fded309,39,54),(0x286b0d7fcde40e8af2830,40,46),(0xc1c8a17a223dd8df8f0c,40,48),(0x1853cc7145b4c35d2e1c,40,49),(0x1be124bdcf2cbc3bbc82c,40,51),(0xa48afa5dab812e8df008,40,55),(0x9989b81e9d5b5c03e658,41,46),(0x53594e8554a3ec210c2e8,41,48),(0x134f7d2544ca845ad6194,41,51),(0x324593be5fb1b92104b4,41,55),(0x2188ef59ba65c12e053e0,41,56),(0x239db2940dba882313968,42,46),(0xf13802148dde24fa76a4,42,48),(0x17b69b051149ae11afc0c,42,51),(0x1bc3809d1973f7629bc24,42,55),(0x6beed43a951526ac634ac,43,44),(0x3203dc605b47dc27c084c4,44,54),(0x1453aa6d35bd9dd188679c,46,46),(0x469afc37b94398c946b1c,47,48),(0x5259a83b8e6908a1fc9c8,48,54),(0xf5a9b6b76d4326e709e8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1190

namespace W113Vega13.C00.N1193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,74786,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2f6eb,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,57364,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1320201390131012f022408]⟩,⟨2,85932,0x102101111000,[.raw 2 0x37dd57f 10 0x1390132012f06013102]⟩,⟨2,38420,0x1101201010011,[.raw 2 0x177ddf5 10 0x137020c020106013a02]⟩,⟨2,2262,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a3905300f2f0a2e021b0219060d140f]⟩,⟨2,16286,0x1001010120110,[.raw 2 0x1f777d7 10 0x1360130012e06013502]⟩,⟨2,0x1a318,0x110101021001,[.raw 2 0x35ddf7d 10 0x1350201360130012e06]⟩,⟨2,0x1dc29,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x134020138012f012c06]⟩,⟨2,23537,0x10210101100,[.raw 2 0x3df775f 10 0x13a020137020c020106]⟩,⟨2,0x18b9a,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020130020b04]⟩,⟨2,1349,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,26378,0x1010210101100,[.raw 2 0x1df775f 10 0x13a020c040137020104]⟩,⟨2,40408,0x1010210101110,[.raw 2 0x1df7757 10 0x13a020c020106013702]⟩,⟨2,42062,0x110210000111,[.raw 2 0x35f7fd5 12 0x1390131012f022408013202]⟩,⟨2,22387,0x1010010200111,[.raw 2 0x1df7fd5 14 0x131022402230601390132012f06]⟩,⟨2,44086,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1310201390132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1193.length) := [(5178,0,0),(12884,0,1),(11829,0,2),(13603,0,3),(11942,0,4),(13096,0,5),(13534,0,6),(13237,0,7),(12971,0,8),(13706,0,9),(11318,0,10),(13061,0,11),(12097,0,12),(5277,1,1),(12801,1,2),(12535,1,3),(11904,1,4),(12702,1,5),(12722,1,6),(12405,1,7),(11835,1,8),(11842,1,9),(12402,1,10),(13697,1,11),(12473,1,12),(77947,1,39),(0x45f33,1,51),(5904,2,2),(12792,2,3),(12913,2,4),(12649,2,5),(12563,2,6),(12592,2,7),(12636,2,8),(13061,2,9),(11913,2,10),(12268,2,11),(11984,2,12),(5783,3,3),(12619,3,4),(12159,3,5),(11461,3,6),(11772,3,7),(12316,3,8),(11811,3,9),(13425,3,10),(11666,3,11),(12486,3,12),(0x126ad2,3,51),(5611,4,4),(12938,4,5),(12596,4,6),(12523,4,7),(12439,4,8),(12564,4,9),(12770,4,10),(13063,4,11),(12411,4,12),(5661,5,5),(12636,5,6),(12615,5,7),(12217,5,8),(11490,5,9),(12376,5,10),(12301,5,11),(13455,5,12),(5416,6,6),(11467,6,7),(12469,6,8),(12372,6,9),(13846,6,10),(11315,6,11),(11899,6,12),(5841,7,7),(12414,7,8),(12323,7,9),(13339,7,10),(11766,7,11),(12000,7,12),(6049,8,8),(11889,8,9),(12419,8,10),(12800,8,11),(12662,8,12),(5527,9,9),(12868,9,10),(12549,9,11),(13471,9,12),(5364,10,10),(13231,10,11),(12523,10,12),(5429,11,11),(12060,11,12),(0x843b8,11,51),(5593,12,12),(0x10ce41,13,44),(0xe785d,13,47),(0x7642d,13,55),(0x23f85,15,44),(0x5458a,18,51),(0x18b8c,24,44),(0x7c594,25,35),(55271,25,44),(0x469e6,25,46),(34448,29,47),(0x2452b,29,53),(0x2966e,31,49),(0x498c4,31,51),(6603,31,54),(23007,33,51),(47484,33,52),(0x3e7f2,34,35),(0x26cca1,34,44),(0xfbac2,34,46),(0x25f864,34,48),(0xc8b1b,34,51),(0x2cb833,35,44),(0x10a214,35,47),(0x43316,35,50),(0x2a19db,35,51),(0x17a6f4,35,52),(0x111700,35,54),(0x28ea20,35,55),(0x14c2f0,36,46),(0x2b7a49,36,48),(1199,38,55),(2011,39,39),(29221,39,48),(26966,39,49),(12151,39,55),(22737,39,57),(52732,39,58),(21126,40,44),(0x11341c,43,44),(0x174df4,43,51),(0x2edd98,44,50),(0x2387a,44,52),(0xc43e8,44,54),(0xbeaa9,44,57),(0x1d86f,45,51),(0x77d08,46,52),(0x27e90,46,55),(0x1fd351,47,50),(0x1a749,47,51),(0x13f9ad,47,52),(0x27e95,47,53),(0xf8bb2,47,57),(0x9a0f0,48,52),(0x1a7448,48,54),(53234,48,57),(18017,49,54),(13780,49,57),(0x1e0418,50,55),(0x91c4f,51,53),(0x26109,54,57),(0x1915ff,55,57),(0x410fb,55,58),(0x40cef,57,58),(0x8ee6c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2261,![1,2,4,-1,-3,1,3,-1,1,0,-2,-2,-1]),(584,![10,16,40,-8,-30,8,30,-12,7,-1,-22,-17,-13]),(244,![21,-35,21,-2,-9,-24,19,10,-19,-40,-3,31,35]),(31303,![2,3,2,3,0,-1,-2,-4,-2,3,-1,3,2]),(44,![35,5,14,-29,0,-6,-35,-23,-2,-17,40,-26,2]),(13,![1,-40,5,2,-24,33,-11,-11,-7,10,11,21,-27])]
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
theorem conclusion : AffineWireTree.Solves t1193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1193

namespace W113Vega13.C00.N1194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x647a67bd1981fff38e,0x102101111000,[.raw 2 0x37dd57f 10 0x1390132012f06013102]⟩,⟨2,0x7919c8d5e5e72a96f4,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x622beb1e8a8f9ca5ec,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x970f0149a17cd85af6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x697a008201899546d4,0x100101111002,[.raw 2 0x37dd57f 14 0x137012f012c022402230a013102]⟩,⟨2,0x468487e32fe9da4f30,0x110101021001,[.raw 2 0x35ddf7d 10 0x1350201360130012e06]⟩,⟨2,0xb7bf09998f16269b02,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a3905300f2f0a2e021b0219060d140f]⟩,⟨2,0x19ef7e2798dd5bb914e,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x134020138012f012c06]⟩,⟨2,0x502fd55f820463501a,0x1001010120110,[.raw 2 0x1f777d7 10 0x1360130012e06013502]⟩,⟨2,0x33593098f3aae82b00,0x110101021110,[.raw 2 0x35ddf57 14 0x13a0138012f012e012c0a013402]⟩,⟨2,0x1c9fdbbc171bdbdd50,0x110100121100,[.raw 2 0x35df75f 30 0x193a64396435193319317d2e642b0128042732231e161e0d01e119013002]⟩,⟨2,0xe3796682c0ec0c52d0,0x1101001020011,[.raw 2 0x177dff5 8 0x13a02012e020704]⟩,⟨2,0x4627e96f941549c436,0x102101010001,[.raw 2 0x37dddfd 12 0x13702013301320131022308]⟩,⟨2,0x17b95395dd73b8bfdc,0x101201010001,[.raw 2 0x377ddfd 14 0x13702013301320131022402230a]⟩,⟨2,0xa8c1b66e71b8ead0c4,0x110210000111,[.raw 2 0x35f7fd5 12 0x1390131012f022408013202]⟩,⟨2,0x184b047e43f5a385ae,0x1010210101110,[.raw 2 0x1df7757 14 0x13301320131022402230a013702]⟩,⟨2,0xb0ed277189d9689e2,0x1012010101110,[.raw 2 0x1df7757 12 0x13301320131022308013702]⟩,⟨2,0x41dfd0013d56255bc6,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390131012f06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1194.length) := [(0xe6814722878a17bc20a,3,52),(0xf70ee35be096a075f6e,3,58),(0x4777b53fc8a9e5c69b0,18,51),(0x387c8a5785531ac7bb2,22,51),(0x11d29cb0aeff076c6b0,24,55),(0x272583731bd85e8d66,25,39),(0x152449ee62e1c3aaf36,25,48),(0x589b0c440a9740bb32,25,57),(0x22adb1222802e9125f4,29,35),(0x79f5a402f9306a6144,29,47),(0x3c9539d4cab516fd36,29,48),(0x31d7a41d6f594c77cb0,29,53),(0x8e1b3846e401a5ae70,29,58),(0x1919c981f0486c7a1a,31,39),(0xf326a27173f58e57a0,31,51),(0x175dcd91044ec9365c,34,38),(0x18adfd1f0f90a31bff6e,34,46),(0x1b876cc37fe97571c2d8,34,48),(0x3d891c33677244f6282,34,51),(0x10a30cd19ed3e3829ba4,34,58),(0xf94a7b96f3d13794e32,35,44),(0xca71488be8c734304ea,35,46),(0x5d30f233a72ad2e6f66,35,50),(0x767eec29588630e71fc,35,51),(0x952a2fbb84421cbb502,35,52),(0x6a0a6df0b66d3baa05a,35,55),(0x34ba053d5525d9adea,36,38),(0x231baf45a622230d9c0,36,46),(0xac27c5aa634659d09ca,36,48),(0x66168c4fc76b5b9d332,36,51),(0xb81354c838cf0c27c66,36,57),(0xf5e4a2e56ba4a6298,36,58),(0x360326587e0407ba09,38,44),(0x1974dc79f645da5bf,39,39),(0xa46e62c206f3b6a6a4,39,46),(0xbb93b214c0e31431,39,48),(0x6eebcfb5241138959,39,49),(0x189bf4d0eca988963f,39,51),(0x212c6e1d286be52ed7,40,46),(0x33b5a20eee6c2b5ecc,40,47),(0x8ec707f23cfde10ab65,43,44),(0x5245722cad1f0b17ee0,43,51),(0xd58e1a779f780d1020,43,57),(0x1275032f432abf77213,44,44),(0x40964785c17ef1ea4d6,44,46),(0x570e9a201f234839b52,44,49),(0x807f70ac56c2c3c185f,44,53),(0x23075a73b46fcc08b77,44,58),(0x12a81507f17bd8240a0,45,46),(0xfefb5584398b0b36c,45,51),(0x19393554a21bdaab26,46,46),(0x317b55c6695ca834e04,46,50),(0x5106ea1ec688d7e56d2,46,52),(0x49eb3fc623de85b3228,46,55),(0x1548f056883a523bdc1,47,51),(0x5fc40b788cf7bf60a9,47,52),(0x2c77a7df7683cad102a,47,53),(0x4a0c30ffdc93ba0330c,47,57),(0x4cfb933ce959d50a24,48,50),(0x1757a9afce8586995eb,48,52),(0x2785661025d85c66f9e,48,55),(0x1a477f633034f918edc,49,49),(0x6fe8db8db3d208643f2,50,50),(0x2c8e87b9b57d928f0b8,50,52),(0x799b09c5300e91ce799,50,55),(0xb6ab0513fc6ad74736,50,57),(0x17cd853d7cde25c8406,51,53),(0xb072e08d564f33ac39,51,58),(0x63c1a9d26f8e5369846,52,52),(0x8073403cd40d11fdbcf,52,53),(0x61063bee4fe65ec1397,53,53),(0x5216eb9d7abf815b376,55,56),(0x4ecb13ce0082439c457,55,57),(0x5fde9b7021e759b584a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t1194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1194

namespace W113Vega13.C00.N1195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,57490,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02013801370131012f02230202020d]⟩,⟨2,0x37077,0x100100121100,[.raw 2 0x37df75f 23 0x12b020f39053123301e2e05250a24021d04150e0d3c13]⟩,⟨2,24515,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02143805370f34053114301e2f142e142b1e23061d021b0c0d3719]⟩,⟨2,71408,0x1012010000111,[.raw 2 0x1df7fd5 12 0x13102013701330132022308]⟩,⟨2,30829,0x110101021001,[.raw 2 0x35ddf7d 10 0x1350201360130012e06]⟩,⟨2,73544,0x102101111000,[.raw 2 0x37dd57f 12 0x13701330132022308013102]⟩,⟨2,24514,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13202013701330131022402230a]⟩,⟨2,17218,0x1002101111000,[.raw 2 0x1fdd57f 12 0x13202013701330131022308]⟩,⟨2,36350,0x110100121100,[.raw 2 0x35df75f 8 0x12e020b04013002]⟩,⟨2,0x2cc3b,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,56595,0x101201010001,[.raw 2 0x377ddfd 23 0x1370205390538052e052c0a2402190216021404101413]⟩,⟨2,13196,0x110210001110,[.raw 2 0x35f7f57 14 0x13302013701320131022402230a]⟩,⟨2,11175,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13002012e020b04]⟩,⟨2,6891,0x112010000111,[.raw 2 0x35f7fd5 12 0x13701330131022308013202]⟩,⟨2,59726,0x1010210101110,[.raw 2 0x1df7757 23 0x5390538052e052c0a2402190216021404101413013702]⟩,⟨2,26137,0x1012010101110,[.raw 2 0x1df7757 10 0x1390136012e06013702]⟩,⟨2,81510,0x110210000111,[.raw 2 0x35f7fd5 14 0x13701330131022402230a013202]⟩,⟨2,150,0x1001201110001,[.raw 2 0x1f7d5fd 14 0x13701320131022402230a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1195.length) := [(1491,0,0),(2919,0,1),(3082,0,2),(2753,0,3),(2679,0,4),(1716,0,5),(2663,0,6),(1943,0,7),(2242,0,8),(2647,0,9),(2016,0,10),(3459,0,11),(3176,0,12),(1779,1,1),(2125,1,2),(2744,1,3),(3568,1,4),(2757,1,5),(1620,1,6),(2744,1,7),(1311,1,8),(1686,1,9),(2737,1,10),(2836,1,11),(2775,1,12),(2504,1,38),(5554,1,39),(0xe1af0,1,52),(2672,2,2),(1853,2,3),(541,2,4),(3016,2,5),(3007,2,6),(1959,2,7),(1484,2,8),(2211,2,9),(2342,2,10),(2741,2,11),(3036,2,12),(1615,3,3),(3576,3,4),(1371,3,5),(2462,3,6),(2178,3,7),(3003,3,8),(2956,3,9),(2013,3,10),(3272,3,11),(2743,3,12),(5956,3,39),(2555,4,4),(1409,4,5),(1688,4,6),(2474,4,7),(2577,4,8),(2432,4,9),(2289,4,10),(3464,4,11),(2793,4,12),(2290,5,5),(2347,5,6),(3487,5,7),(1566,5,8),(1793,5,9),(3368,5,10),(1321,5,11),(2514,5,12),(1579,6,6),(2296,6,7),(3353,6,8),(3128,6,9),(2363,6,10),(2240,6,11),(2105,6,12),(1625,7,7),(2419,7,8),(2190,7,9),(3161,7,10),(1752,7,11),(2273,7,12),(2438,8,8),(3893,8,9),(2286,8,10),(2115,8,11),(1590,8,12),(1708,9,9),(2241,9,10),(2502,9,11),(2049,9,12),(1472,10,10),(1961,10,11),(2504,10,12),(1886,11,11),(2999,11,12),(1446,12,12),(0x14ee78,12,35),(0x38991,13,55),(0x7b641,13,57),(31363,14,51),(0x2e7d2,16,51),(40153,17,44),(0x2c8d7,18,51),(22864,22,44),(84019,22,51),(39600,24,36),(0x35741,26,44),(19995,29,53),(96520,29,55),(0x321d4,31,51),(0x581f0,32,34),(0x66a8a,32,44),(599,33,39),(33397,34,38),(0x269a28,34,46),(0x3ec61c,34,48),(0x246f8,35,36),(81570,35,39),(0x619ee,35,44),(0x28d83,35,45),(0x158b47,35,49),(0x2f7f65,35,51),(0x2d900f,35,52),(0x35e9c4,35,55),(0x1f7f50,35,57),(0x886c9,36,46),(0x249d80,36,48),(0x107440,36,57),(10360,38,44),(19752,38,57),(43255,39,43),(22477,39,46),(12245,39,47),(53686,39,48),(57337,40,44),(31844,40,55),(1006,40,57),(72748,42,51),(0xb577c,43,44),(97920,43,52),(0x2d6a4,43,55),(0x1ba4d,44,47),(0xeef92,44,54),(0xcb73f,45,51),(53750,46,52),(0x20ad6,46,57),(0x5987a,48,52),(0x644a0,50,57),(0x347c9,51,53),(0x9963e,51,57),(0x910a1,52,55),(0xe7e74,52,57),(64664,53,54),(0x38044,53,55),(0x6808f,55,55),(85639,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(302,![20,-11,40,1,-21,-12,7,-17,-14,-1,-8,18,14]),(238,![40,-25,-6,18,16,2,-22,9,-16,-21,14,-2,-22]),(428,![22,37,7,17,38,-24,-20,-20,-36,-14,-21,40,22]),(978,![6,12,-34,16,40,-8,-21,7,-11,-13,9,10,5]),(27576,![3,-1,2,1,-1,-1,0,-2,-2,-2,-1,4,3]),(5309,![2,-4,3,0,-4,1,-3,1,0,4,0,-2,-2]),(88067,![2,1,0,-2,3,-2,-4,2,-1,0,-2,-1,1]),(461,![40,-19,-21,24,29,3,-17,-12,-9,-30,40,-14,-37]),(1361,![5,-14,-18,22,16,-40,12,-15,40,27,-16,14,-8])]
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
theorem conclusion : AffineWireTree.Solves t1195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1195

namespace W113Vega13.C00.N1198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x15cda16827bad90c9aa12b48,0x2101110000,[.raw 2 0x3fdd5ff 12 0x138020131012f012c020b08]⟩,⟨2,0xd1baef986c2d0277df707ee,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13802012d020c020106]⟩,⟨2,0x6c5b127058924a3e816732e,0x1001201110001,[.raw 2 0x1f7d5fd 28 0x2838323619341931412c032a0a1d14191a120411060e018c17013302]⟩,⟨2,0xb544185df31987c783d6f34,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x134020604013302]⟩,⟨2,0xeb3e81c5ddc53b8f568cf24,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x1026e5d6d6b46993248c6104,0x120101111000,[.raw 2 0x37dd57f 14 0x138013501330223020c0a013102]⟩,⟨2,0x116c8a0504db005abc2cc9ce,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x43ffe5cb72cb9d566eaf376,0x101101210000,[.raw 2 0x375ddff 16 0x138020b040131012f012c022402230a]⟩,⟨2,0xcdcffd74f0b920e8f4a7342,0x110120101100,[.raw 2 0x35df75f 21 0xf3805370533142d142302200610020e1911013002]⟩,⟨2,0x15fe387a64d9180bd13d258,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c024b38323764334b3001962f4b2d092a012964243c1d0a1702c517]⟩,⟨2,0xf584daf5d4535bc16a8ad04,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c02193832341933642f192d042a012901fa23141e1e1d0a1901c817]⟩,⟨2,0x63f64141c293b2139db8f10,0x1001010121000,[.raw 2 0x1f7777f 21 0x137020531052b0a2402210220021d0219020e0a11]⟩,⟨2,0x132f1ccf1af55241a47f78a,0x1001020111000,[.raw 2 0x1f7f57f 31 0x13702053805330531052d052b1e240a230220041f021d021b0419060e191b]⟩,⟨2,0x959d8c05923931c381bb8bc,0x1021010100110,[.raw 2 0x1f777d7 14 0x138013301310223020c0a013502]⟩,⟨2,0x8d15547270b657aa6013702,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x12c72ea710a1e6b41e41fa12,0x110210001110,[.raw 2 0x35f7f57 28 0x133022838323619341931412c032a0a1d14191a120411060e018c17]⟩,⟨2,0x31278871e68fca978236ab2,0x110210001111,[.raw 2 0x35f7f55 10 0x12d0201040138020c04]⟩,⟨2,0x87274bc0dd8ba16bf16b198,0x1001010120110,[.raw 2 0x1f777d7 27 0xa3805370a330a310a2c0a2b0a230419040e020d0a010f17013502]⟩,⟨2,0x5fd7ad2e2e9fe8e2834de56,0x1101120000,[.raw 2 0x3f5d7ff 18 0x138020135013301310130012c0223020b0e]⟩,⟨2,0xce809f281a0d1a45a4eed80,0x110100121100,[.raw 2 0x35df75f 21 0x53705350a310a2b0a220620021d02101411013002]⟩,⟨2,0x81906d688d3341d70c3873e,0x1021010000111,[.raw 2 0x1f77fd5 14 0x131020138013501330223020c0a]⟩,⟨2,0x55562c05be362c5f8d4820c,0x1012010000111,[.raw 2 0x1df7fd5 27 0x1310219380a370a350a30142f232b01270a23041d061202113717]⟩,⟨2,0x1d92cd7cad0961f928e78cc,0x1101010120100,[.raw 2 0x17777df 27 0xf380a370f340a330a2c192b0a2302100e0e040d19150136020104]⟩,⟨2,0xcf81ffed870c6bde8183ce,0x110010201110,[.raw 2 0x35f7f57 30 0x1330223042838323619341931412c032a0a1d14191a120411060e018c17]⟩,⟨2,0x5f48ea0dc8930b66534725a,0x21101010001,[.raw 2 0x3f5ddfd 14 0x138013501310601330223020c06]⟩,⟨2,0x32e0886bc220d920f8641d6,0x1101210010,[.raw 2 0x3f5ddf7 12 0x138020104012d0223020c06]⟩,⟨2,0xa87909a9015a0fa222579a,0x111011200011,[.raw 2 0x3575ff5 29 0x193832341933642f192d042a012901fa23141e1e1d0a1901c817012c02]⟩,⟨2,0x10f7c91e52137ec71de52be,0x111211000011,[.raw 2 0x3575ff5 29 0x4b38323764334b3001962f4b2d092a012964243c1d0a1702c517012c02]⟩,⟨2,0x5e21f122fd7d5b2ece42574,0x110121000111,[.raw 2 0x35ddfd5 31 0x53805330531052d052b1e240a230220041f021d021b0419060e191b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1198.length) := [(0x54877c782b480025ce57188,3,38),(0x26580ae98b28af099a6619c,13,19),(0x11940ee9c4e26f82b0f6db18,13,29),(0x367720fc2a047f6c783e5348,13,47),(0x1c53e253441258f7866a7c14,14,14),(0x276163e121d453bf8cef4a1c,14,18),(0x1ac1b37cdd769329cab934e,14,39),(0x374bf9adc68cde48ad020ac4,15,44),(0x1e297f24bf621bc522d6ab4,16,26),(0x20917100af3dc3383a18c216,16,43),(0x1e6b3896b2e61fc94343c024,17,44),(0x8a8cf55d2ef48a51f57ee64,18,29),(0x13966aafc259f77d0adb644c,18,43),(0xe733ce537c64af70a848094,19,29),(0xb9efadfe044d1215fb0f60c,19,32),(0x58fb4e58c084dd0e392e6a98,20,35),(0x1301881e76fdec9d704c553e,20,43),(0x2f56030013f48429442e3c7c,22,49),(0x1bc0a6169cf869cfe047e364,22,52),(0xab92449cbb4ef607247deb0,23,54),(0x807e70c11a914f7379c7ec0,23,55),(0x24f69ead9fcc241209421cca,23,56),(0x80a1fe691673b49198e88094,24,35),(0x2cfe2b2da1f2ef44d7b4ff5e,25,48),(0x78f2bdb5aed76f3ceea8c8c,25,56),(0xc14bdec162d695397f6c9c8,26,44),(0x50394d492cd00de223f1867a,26,55),(0x2600d83dc41e3def789d1402,27,54),(0x2b3763418b7c2fea8d5280d0,28,43),(0x12a0c9fc5bd47f03fc49290a,28,55),(0x1157251ca2f2787a49be825c,29,32),(0x200ce18f542dd2054a99a87c,29,35),(0x39752b16c592ec7b22942a0,30,44),(0x2cfb9484bb1d0f11205f3fca,30,49),(0x8075b44479812627d20b73a4,30,51),(0x6549772366923d4c4c89496,31,54),(0x2d9a37fccc4f3dfe349b177e,33,44),(0x4e8e2b56d0036d7cc31b9ba,34,41),(0x17bcf700c41c34191468516,35,41),(0x1493d78003e80d596a13dc8,35,42),(0x2aa27048d8329cbe5d59df,38,44),(0x2279e46f846f9439584420,38,54),(0x1bbd3ba3df2d7e3db7479a,39,42),(0x13952c9aaf40fb5e242c285,39,43),(0x346c245ed7c3efdd9a97f0f,39,45),(0x2f0a23c831e12a9d553ae44,39,48),(0x4d26a3bb5c2d98024bba3e1,39,49),(0xc8bda73a397e35f1ee1f9b,39,52),(0x46bb8897c2af881626d8113,39,55),(0x5e73eba2a3d2d20890cad86,39,56),(0x1e0b9cb7405ae4efc91e2c4,40,43),(0x2bac6378251d5244c59748f,40,44),(0x11ed4768065b5f4a0ef96dd,40,49),(0x166dd8249bb81ddb22d1471,40,51),(0xa89b750048f130703de36b7,40,54),(0x138e665350b742c8c2dc4d4,40,55),(0x2df32171a090eeb399c43a3,41,44),(0x617d62260c72f362af9ff10,41,49),(0x55d57e18f3d20a90dbac7a7,41,55),(0x95c8fed67e52fc7ff7e73c3,42,44),(0xb1d11dc6b60070a82ea1e54,42,51),(0x5573d03e92667eed1978414,42,56),(0x827d4316b7beb4f4b1ed2d2d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1198

namespace W113Vega13.C00.N1200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f32c05a165d8b1bf984,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,0x17f4826e7d5380944a3c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x2b12a6b7909564e900e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0xc83f6d6b57252f01b62,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x408a6bc5626fa2f66088,0x1020010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xe77bcf2ca50b9b2606a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137020539052b0a24021f021d021b0219020e0a11]⟩,⟨2,0x30ad3dc24c7898e47326,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x134020604013302]⟩,⟨2,0x22d25fd912906d0ff760,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0xf17e768132f2bf2b1ea,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x2285efe1ab0c4d2ecfe2,0x110121000111,[.raw 2 0x35ddfd5 21 0x539052b0a24021f021d021b0219020e0a11013702]⟩,⟨2,0x10af9efddcbd922028d8,0x110101020111,[.raw 2 0x35ddfd5 19 0x52e052b0a240221021d0219040e0a0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1200.length) := [(0x1a361415cc05bc01ef3f4,1,35),(0x1432b202137d3f6a938a2,3,56),(0x20722387df4cd452fb8c,9,29),(0x25fef32c7f004d035a8c,12,47),(0x244b6b8ae27834ae700,13,47),(0x1cb997f1223930441994,14,18),(0x2e1d300cee8d0155a7a8,14,19),(0x2d31b198fe00e4f5348,14,34),(0x26e23c27e5c2c98a4894,14,36),(0x33bf6a4a0b64fd2c0,15,39),(0x157e5402b26c09f15e34,15,43),(0x13dd5abf19f6c2c7fb4,16,35),(0x6dac0d9e38034f12543a,16,43),(0x41ec74b965b58c46128,16,47),(0x3d967ea094876ad2ca16,17,44),(0xbba20dba1609d4cb7b30,18,43),(0x755a7607ca2e81f6b798,18,48),(0x370e2bd45456d186559e,18,49),(0x35fd1acae1875b6bb7fa,18,51),(0xcf7a603ead3b0836518,18,54),(0x4917e05572b7fc904f8,19,35),(0x309fe906b966ead424e6,19,43),(0x67ff1205b93801d6a24c,19,48),(0x89afd2c5a60514df6ff6,19,57),(0x68e1a64f50d0105a4e04,20,43),(0x433d95794bf5403f03c,21,39),(0xbb4393dae19fb764626,21,55),(0x2ff036b12f8b67ce7a,22,39),(0x2fc974d9673dfda65a92,22,44),(0x2b7208e7c4ef53401196,22,51),(0x5ad350675cba26b561b6,22,55),(0x2b7208e7c4ef53401196,22,57),(0x15c2ab755cfbad2eeace,23,55),(0x2bf71a5baeb7424870b0,24,43),(0x11e848de8ef6b52677c4,25,29),(0x12b9dc218a2b179c20c3c,25,35),(0x946040f185a92a4f08a0,25,54),(0x97b7f95427cd1d56cfd4,25,55),(0x22e5b17359451fe88646,25,57),(0x13e860e825d915f27b88,26,29),(0xa4c8312733b14abb2c,26,39),(0xf3c03eff6a9dffc257e,26,55),(0x7d2ecc955d495da3b44,27,29),(0x38b3eb76b5cc1bb25f2,27,39),(0xdb2d665eb5c977a3d1c,27,54),(0xd6482ca591e48c265e,28,39),(0x2b28889bc44038b4da2,28,43),(0x15237c3716800366e038,28,54),(0x13fbf36dc40bf7523a04,29,29),(0x8b8fdb1f3dbeeb60a542,29,43),(0x9fcd5fb2c3e736522266,29,47),(0x44ba599b9ca38ef99710,29,48),(0x11f9f560fc5de82a522a,29,50),(0x3570489f532a5ceb1d4e,29,54),(0x576e52dd0e5aabd99e0a,32,43),(0x4a3ff47809118ea725a2,32,54),(0x2cedb6067b31b60d1f63e,34,49),(0x1b6372c65c601fc340e00,35,44),(0x2c63accf31954d528d,38,55),(0x17adc8bdbabd02f82a,39,40),(0x228ea7c8b60b8ee233,39,41),(0x4568ec5c9910c09935,39,42),(0x41ab2ccf3cfd0fd6bfa,39,45),(0x3c2886acb335d02c2b2,39,46),(0x1a8f4597b6c68520ecf,39,52),(0x1aa82f596e4149a5516,40,43),(0x252e6b1198eb83804d5,40,47),(0xb6683e947d7d321e97d,40,54),(0x837f75d0462e448a8f2,40,55),(0xa10d9bc17df83788f4,42,49),(0x9a3a66a53ca5c06b4df,42,51),(0x7dbdc79a11a3dd1ea8e,42,54),(0x752c69c9e30ed25a1c8b,44,57),(0x9adb26357f5e0217bdb5,45,49),(0x48931d1956a0adf152a,47,53),(0xa3c4de737b5ddd992494,47,56),(0x3a4af7cd69ba154b65f8,49,49),(0x12ed445e2a54ddae0b92,54,54),(0xa3b0904a4b0e7c63d170,55,57),(0x4f5875c5691ef6847013,56,56),(0xbd7198d9926a8aa40154,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1200

namespace W113Vega13.C00.N1202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2d8d8d43be794ad148,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x11eae9ff712861b2990,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0xae9f28de369ecf0268,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053a05370220021d021b0219020d0a0f]⟩,⟨2,0x1dee2ebeda86b040a0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x7cde71c2ebe400cd40,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0xb668dcbe4975d01cf8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013202]⟩,⟨2,0xfc67d6e4fa8f99fdb8,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0xc6c16dcc4b3d1203b8,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x134020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1202.length) := [(0x862fadc34b07f794270,11,29),(0x19c50686193e07e5f50,13,35),(0xaa1f3a852652960e40,14,18),(0x3065b9b694bf42c250,14,39),(0x3d656ebe8e579143d90,14,44),(0x1be18b8e8d57060d848,14,57),(0x238a3933f97303ede60,14,58),(0x61cb4e90eb67061d82,15,44),(0x1c1e1ca3ffe414d078,15,57),(0x4f1e88bfc154704dd0,16,29),(0xb63be26ab503315888,16,43),(0x38247772225f69dc60,16,58),(0x1bbfe54d5e5d26986f8,17,55),(0x93e54485adb75a2aa0,18,29),(0x313a05e9eb56fe9222,18,44),(0xe7b0908e0d725e7ec8,18,49),(0x82c1dd5e1f4f576b58,18,51),(0x75bcb6a940d6844848,18,55),(0x638c5b962d79720aa0,19,29),(0x750cf393d439a26ea0,20,55),(0x1630f294cd6dcf91f90,21,55),(0x62e9cb5b8b91df5120,22,49),(0x65d544e53b0ef60ac8,22,52),(0x449ca0165e0b8c0720,24,34),(0x1fce7cdf70cf173b0,25,25),(0x3214c1d865ee62ef730,25,35),(0x2c3a9e0c8ea31d10508,25,46),(0xbe459ce0d74814e3c0,25,52),(0xe82a211ab362fe920,27,39),(0x312a214888d8eec6bf0,27,54),(0x13fc532a313b1c6610,28,44),(0x1c0cebba1c6b83ff030,29,36),(0x23480ac9659307d3600,29,43),(0x2263e09ad4318fc1340,29,53),(0x9ba8e3cae029b00458,29,55),(0x250c86d438c45f2600,29,56),(0x1bb26a7576a4df15ee8,29,58),(0x19dd9660459a774bb0,30,54),(0x28380946e777e3daa00,32,35),(0x75a6a851823ef6f00,32,39),(0x22a70c180f37723f858,32,44),(0x7e02aba59fa55f6448,32,54),(0x169048ed489d1654fa0,32,57),(0x51e16d9a621057c4e0,33,34),(0x8478156e1fee46bc00,33,35),(0xc5d8d743f75d4c2908,33,55),(0x243515f7a3183c5128,34,38),(0x75d0760194f3af11aa8,34,46),(0xb9996b3b834048b648,34,48),(0xdfc50c56887a8344190,34,49),(0x1489649b496303bc4290,34,51),(0x6928509e1d8cde58f8,35,41),(0x2d26109a2863e253298,37,57),(0x2321ae0b630475414,38,39),(0x357e7b16aca4e758b0,38,54),(0x34be4bbf901246314,39,42),(0x59c0a1dcaaccefe768,39,43),(0x2e173058f8da6bc6e0,39,45),(0x2fa269d59097c830dc,39,46),(0x100af3aa8962c3b938,39,51),(0x95742bfda2f590c38,39,52),(0xc8c17f309bf08b224,39,55),(0x7032ec5b816ab41cdf,40,44),(0x2610b748ace5503674,40,54),(0x5d06b4398b5bf7df04,40,55),(0x4c6d1a320278597c90,40,58),(0x3a1dc6702ddf71c14,41,55),(0x5a3c6e334580af89dc,42,49),(0xf379c8696d22d9b00,42,51),(0x352a20548fec1878b0,42,54),(0x21a82d3d2b6bcc2d4,42,55),(0x13f844436fca058df18,43,43),(0xea7523b5f9d68e096b7,43,44),(0x2b3f57866283c297dfb,44,56),(0x30b128c45d959ef24fd,44,58),(0x3d6e626e85b46cd4404,45,58),(0x31d0d91c70e45730864,46,54),(0x343847e49ca41bb7418,49,57),(0x486890d50eee2dc1610,51,57),(0x175c097be47259d8060,52,54),(0x4f764312797686ddc98,52,57),(0x32e3954a040d2d7ec0,54,54),(0x14bf0ecfe44b13df224,56,56),(0x32a01cbc9f56fb1a084,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1202

namespace W113Vega13.C00.N1203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10fa5be1e5e935feafd9e,0x102101111000,[.raw 2 0x37dd57f 10 0x13a012f012b06013102]⟩,⟨2,0x2f80c8a97637c11bae910,0x120101111000,[.raw 2 0x37dd57f 12 0x13a01350133022308013102]⟩,⟨2,0x2c23c9650d1d16678e8e4,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x327dc210e7a5f09c07314,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x13a020004013302]⟩,⟨2,0x1f7b9327d1de6300889e6,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x24201856a33fc22b3e472,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0xd1b8145723fa7a2cad48,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1370205360533052b14240a23041b0219040e0f11]⟩,⟨2,0x142aa190b9bf538e60cf8,0x1001010121000,[.raw 2 0x1f7777f 19 0x13702052e052b0a240221021d0219040e0a0f]⟩,⟨2,0x9f75bd55055804b0c6c0,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13a02013802]⟩,⟨2,0x1ef6a84834c0dcc499076,0x110210001111,[.raw 2 0x35f7f55 25 0x53905380a330a2d0a240a22041f021d021a02161e15013a02]⟩,⟨2,0x273ea63745dcbb8116fe2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013a012f012b06]⟩,⟨2,0x161df5fed33fc2a12507a,0x110210001110,[.raw 2 0x35f7f57 8 0x13302013a020004]⟩,⟨2,0x1261c0e46d7d8f1e7c14,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x209560f645285dbcc69ea,0x120101011001,[.raw 2 0x37ddd7d 12 0x13502013a01330131022308]⟩,⟨2,0x27b46f8b6453f52cef5d8,0x110120101100,[.raw 2 0x35df75f 12 0x13a0133012d022308013002]⟩,⟨2,0xccc96abb246653c47642,0x1021010100110,[.raw 2 0x1f777d7 12 0x13a01330131022308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1203.length) := [(0x9251ff132c7dd141e5a0,13,29),(0xd005047fa9933ef6ef12,13,56),(0x102f626bc05932b8ed17c,13,57),(0x15e3cd7443bed6353b524,14,14),(0x46a75bab622e65365535c,14,18),(0x43a9a2bf1f403dc34968,14,39),(0x58968131ccc87e580b99c,14,56),(0x5d196a2b596a32f19f580,15,44),(0x5da4089368133658c678,15,54),(0x63fc684f3425a35156b56,16,43),(0x24505a21fdf47267a8bb2,16,49),(0x22c7a86c0380ffcbcc67a,16,51),(0x54100ff6fad10e3a51e62,16,55),(0x405d6fee3ce58e4336878,18,29),(0x7dcf7cb46eac6378fe842,18,43),(0x5b33a06f33abfe6b4b00e,18,44),(0x1839a0dee70edf489e658,19,29),(0x62a25f08fc024862bf6e2,19,43),(0x40d286db020fb93af21aa,19,44),(0x96ea08cbed6740d8dc82,19,49),(0x645c0f1e877a853a5a5f0,19,55),(0x143c28825df696d5c78114,20,35),(0x42184de0bf0ea6b57792c,20,51),(0xeaeacd73b40d3daad1c4,22,25),(0xf3da1a3861db84b97d8c,22,29),(0xc790ecfcdfa3af7c39c64,22,36),(0x4abca89b5418ffc280168,22,49),(0x29a4fe33001c5c9413378,22,52),(0x369376d4d33d0908c7d9e,22,58),(0xc46a75390fbebabef058,23,43),(0x6f9765561ec32ba01adb8,24,35),(0xdf64f85cc2bccc5d9550,25,25),(0xb415cea1ddce30d4d5f2,25,49),(0xf70bc14d44b62e8f35b8,26,29),(0x410438e67fd4cbb7141cc,26,36),(0xf05f9800bfcf19be0a64,26,44),(0xb70622926676dbd5e3214,26,55),(0xe53ded84e0ced482710,27,39),(0x3cf34e8ba7a2b13ee63ea,27,54),(0x412f7e2d43f53684293fa,28,44),(0x40858d0567b7a5152f170,28,51),(0xdc08c7b206e0624c0c08,29,33),(0xa0e443c75c4d4b51ba0,29,39),(0x7cbb21f2a7bb8807e6d4,29,47),(0x92e70ce95ff3b916ed3f8,29,56),(0x169d5ba6d788518629d25c,30,51),(0x9c2057872ee51acb55ba,30,54),(0x3df96000424962abb33a4,32,44),(0x3d2b456571a4da77b556a,32,57),(0x13d4aebf161e1fa02ec8,33,43),(0x46d10c8a8c47ba028fedc,33,55),(0x1a89c215d21deb694c1ec,35,41),(0x95f530fe48572a1799b2e,35,48),(0x7b9bd80b15751855624e,38,54),(0x84227a1f97c7b4714b97,38,57),(0x639b2c2781fec5ba705,39,42),(0xcd0a1f5d53c07a4d6bb9,39,43),(0x74b6a09af0238a339a96,39,49),(0x8cf837d5e5b375629183,39,51),(0x12f37fd6783b80fd58492,39,52),(0x1d6928db267c929c84413,39,58),(0x3654f277b75ccda6a702,40,54),(0x1ac968432a1b913489451,40,55),(0xd25ed1a0719f2eb7b28,40,57),(0x188313458265353562d89,41,54),(0x172d5e6b916474db8511,41,55),(0x1637556941529b13227e9,41,57),(0xfd89fc6877893e18d658,42,49),(0x135d49286cbd7a66f29d,42,54),(0x872ec93c20c4bc482092,42,58),(0x14e7f64f8966882599a63,43,44),(0x15971f435cb0c02c83159,43,54),(0x277955f20869b26596709,47,55),(0x69261b0627887c26e7e98,52,54),(0x6009de909a1cdb9891826,55,56),(0x115fb94fe50078a666dd0b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1203

namespace W113Vega13.C00.N1205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,66932,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x236fb,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x39956,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,27596,0x1000120101100,[.raw 2 0x1fdf75f 21 0x138020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,0x29762,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x2351c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,4113,0x111021010011,[.raw 2 0x357ddf5 21 0xa340a330a30052f0a230420041d020e0f11013802]⟩,⟨2,0x28bb7,0x110210000111,[.raw 2 0x35f7fd5 10 0x1370134013306013202]⟩,⟨2,39017,0x110101001112,[.raw 2 0x35ddf57 10 0x137012f012c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1205.length) := [(1177,0,0),(3289,0,1),(2075,0,2),(3630,0,3),(4726,0,4),(3612,0,5),(3201,0,6),(4251,0,7),(3696,0,8),(4059,0,9),(4143,0,10),(3675,0,11),(3602,0,12),(0x2f64e5,0,51),(1616,1,1),(3513,1,2),(4024,1,3),(4065,1,4),(3209,1,5),(3162,1,6),(3749,1,7),(3224,1,8),(3918,1,9),(4062,1,10),(3774,1,11),(4168,1,12),(0x368cd,1,29),(0x21204c,1,34),(22996,1,39),(0x41ac93,1,43),(0x105b08,1,51),(0x315e9,1,54),(0x74b75,1,55),(980,2,2),(3529,2,3),(4491,2,4),(3764,2,5),(3636,2,6),(4788,2,7),(3708,2,8),(3446,2,9),(3688,2,10),(3858,2,11),(3791,2,12),(1619,3,3),(3150,3,4),(4093,3,5),(4073,3,6),(3709,3,7),(4031,3,8),(3361,3,9),(3223,3,10),(0xd9d5f,3,11),(0x26138c,3,12),(0x426faf,3,49),(0x14c481,3,51),(0x14a973,3,52),(1283,4,4),(4284,4,5),(3917,4,6),(2477,4,7),(4370,4,8),(4057,4,9),(3423,4,10),(2953,4,11),(2402,4,12),(1406,5,5),(3358,5,6),(4006,5,7),(2770,5,8),(3035,5,9),(3605,5,10),(4182,5,11),(4693,5,12),(1533,6,6),(3518,6,7),(3378,6,8),(4320,6,9),(4250,6,10),(3580,6,11),(4029,6,12),(1354,7,7),(3990,7,8),(4434,7,9),(3880,7,10),(3068,7,11),(3173,7,12),(0x2e1c12,7,35),(1364,8,8),(3043,8,9),(3599,8,10),(4206,8,11),(4671,8,12),(820,9,9),(2500,9,10),(4470,9,11),(4231,9,12),(0x133f80,9,29),(7800,9,39),(1400,10,10),(3898,10,11),(3527,10,12),(1515,11,11),(2913,11,12),(0x20f831,11,44),(0x5f61b,11,48),(1228,12,12),(0xb2596,12,44),(0x71edd,13,44),(0x66885,13,47),(93610,14,44),(81138,15,35),(0x520db,16,49),(92221,19,43),(0x27cf8,19,54),(0x1ddb2f,20,35),(14374,24,35),(0x67fe6,24,56),(57809,25,54),(73371,26,35),(0x48b15,28,43),(24946,29,29),(0x51f32,29,35),(16164,29,39),(0x80b57,29,43),(67936,29,46),(0x2f7f42,29,49),(0x13ea8a,29,54),(69531,30,43),(86395,32,56),(0x1875d,33,43),(0x233c1d,34,48),(0x6192a,34,49),(13189,34,51),(0x1c5193,35,36),(0x632de,35,46),(0x2075e,35,48),(0x554609,35,49),(0x91a4c,35,51),(0x1582a7,35,52),(0x4a994c,35,54),(0x1a5c0c,36,54),(27370,38,56),(2924,39,39),(94962,39,43),(53917,39,44),(35506,39,48),(62832,39,50),(32486,39,55),(1926,39,56),(0x16182e,43,43),(0xd65e3,43,46),(0x154df6,43,50),(0xb87e4,43,54),(0x162cd9,44,52),(0x49b77,45,47),(0x6ea22,45,51),(0xa9ed0,47,49),(0x4d891,47,51),(0x48c20,47,53),(0xe1c4c,49,51),(0x719937,49,56),(0x235ddb,50,54),(0x10646d,51,54),(0x772ab,51,55),(0x1813ba,51,56),(0x24fd89,54,56),(0x67638,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(141,![19,13,25,-10,-40,26,6,-30,26,26,2,-24,-34]),(607,![35,12,23,-8,-10,-9,19,-2,-9,-40,-28,12,4]),(1069,![22,-19,40,24,0,-23,-24,-24,-23,20,20,1,25])]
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
theorem conclusion : AffineWireTree.Solves t1205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1205

namespace W113Vega13.C00.N1208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3eee11fab32f42c7e07b0,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020539053805340533052f0220021d021b0219020d0f15]⟩,⟨2,0x2fe8203912a2ea559b2ec,0x1001010111002,[.raw 2 0x1f7757f 22 0x3c3a1e393c341e331e2f01280a1a0c17019111013702]⟩,⟨2,0x3532a82b8402d36cead60,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x1e6e8e508a68702e19814,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b027d3a04a63602f7317d2f102a0c29162706a02301dc19141632100a0e07cf19]⟩,⟨2,0x5e7c17908a8b4d10e3b34,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x8a723e394a68e0c205490,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020904013702]⟩,⟨2,0xa42344697b9a63d3e7398,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0xf529c976b103c12f20184,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x132c56c0feb41c424c168,0x1001010210001,[.raw 2 0x1f77dfd 27 0x134020f3a19370a360f2c0a2b0227322306210c1e061d14014117]⟩,⟨2,0x3246de57f1fe5bab1e568,0x1000010121100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x129c933fd1972bbdcf750,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x134020604013302]⟩,⟨2,0x456e318e52ee0d8f838,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x13a020604013302]⟩,⟨2,0x72b31ced750c646da2994,0x110110002110,[.raw 2 0x35d7fd7 8 0x13302013a020604]⟩,⟨2,0x3275bf56cac6a12145c60,0x1001011020011,[.raw 2 0x1f75ff5 25 0x13002053a0f38142e052d142b052502200410020f020e2815]⟩,⟨2,0x222d8cd482caa67c51b64,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x74a95e4181e81d95f890,0x110210001110,[.raw 2 0x35f7f57 10 0x1330201370134013206]⟩,⟨2,0x17af13d6c38eacb6cdcec,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1370134013206013302]⟩,⟨2,0x84487de5fa8359abc0f4,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13a0205390a37052d0a24021e041b0219020d1411]⟩,⟨2,0x1177674a6b79818f69ac0,0x1011211000011,[.raw 2 0x1d75ff5 25 0x193a32361934193319313230022a032732240a1d4b15012b02]⟩,⟨2,0x281f0750e66df6febc050,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x1fb35fe9d4dae66ec1360,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩,⟨2,0x207feec08df1c03f641bc,0x111001020011,[.raw 2 0x357dff5 17 0x138021e39192c01290a240a1f0c183c0d]⟩,⟨2,0x1160b79d8c71193a14f38,0x110101020011,[.raw 2 0x35ddff5 10 0x1380224040139020904]⟩,⟨2,0x24f98719c5db8c5d2e730,0x110101001112,[.raw 2 0x35ddf57 27 0x193a05392337053605330530052f052b01270621061f2d17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1208.length) := [(0x1007744bef7bdea48bd60,13,16),(0x20f8cf722d15b73a0bb62c,13,58),(0x2f294f51e943a9b7ac3f0,14,14),(0x7ee866783ea900419f528,14,16),(0x8957ae6f4d340699137e8,14,18),(0x42e4488acd0d0bd3e9940,14,31),(0x19cf6175c1a77f8e00c864,14,55),(0x65436b27dcbba5ac7af78,16,16),(0x4d7c5aac59034feda5a40,16,33),(0x11ae44c716cdc3a741bfd4,17,43),(0x1bbe3c97c4c57c0f4a588,17,55),(0x232fab650b61a5904b0a4,18,44),(0x76359c9f2e66795ff7a58,18,51),(0xebce8c998e5250965d3b0,20,35),(0x516246021405ba6c4ac54,20,52),(0x4a1b663b5ac6ee6683f90,22,48),(0x45df9fb5c753c96c0fa20,22,49),(0x2402ea5dace72144d8938,22,57),(0x35c293cb32c377f548f70,23,52),(0x310f65f770ae86eafb6e8,24,28),(0x15ed678f9913f72c19c88,24,42),(0x1bbc375fe6c64c8d6246ac,24,52),(0x41b8ce04fd7ebb3f19688,25,25),(0x9c2e18f75abf96f4c8e8,25,39),(0xa9f8edb6cdf5b26ad3040,25,52),(0x1af01e0b8a6c718e6abbe,26,39),(0x2c110cb75a48471d59a56c,26,58),(0x240c815eceab055151410,27,39),(0x98e78ef159482511fa7c,27,42),(0xa1a7cf3b6bb659158e820,27,54),(0x11fed2a148cf8162bb04c4,28,44),(0x170433e92a9ea147bbbc98,28,54),(0xde83f46c20dfccb65270,29,29),(0x142c33787ef913e1e4a8,29,38),(0x153ccc19f55069ec78cac,29,41),(0x16e982512ae62309fc8378,29,43),(0x152c8dc98e279b0ad46a4,30,39),(0x1e9241d8adc9a07e1e418,30,49),(0x92b036af4f9826ce38d3c,30,54),(0x3ba0b5276f74435753ef8,31,31),(0x58d47cfdd6c414463d7b4,31,45),(0x1084ac5505b0b9f23f130,32,39),(0xe6d3c290d5744b5a97718,32,44),(0x3690aa9c6b0a789646b24c,33,58),(0x21faff531f5c46d55d140,35,38),(0xdda664bf28b2e2b0dd4c,35,41),(0x29584679eba1db4a9d04,38,39),(0x83570d3156180139886,38,42),(0x12daaa51811c0bb832ec0,38,43),(0x1a96023a1eaf9f4effd4a,38,54),(0x9ab8af29fe637887d952e,38,58),(0x685e300a39e1a3b74a2,39,39),(0x36d1319a2ff5d3dea87f,39,41),(0x70b86c3fa77350cb467,39,42),(0x46739979b74743ed2e1b,39,46),(0xbcedd63463f31071677d,39,49),(0x137046753b3bce66179f9,39,56),(0x16225b3191ffdac67fe1b,39,57),(0x1ccaf1fd54d9bc860cc22,40,48),(0x178c6c56020abe60cbb24,40,51),(0xa174948dc079208aee62,40,54),(0x42a179d68c1c8598c4c2,41,52),(0x718c19b39fc6ea5e6d978,41,56),(0x3b774aec5cca243889dec,41,57),(0x3c16fc78f7e2113c724a8,41,58),(0x483bfcfd54b5d4dcdca2,42,49),(0x31d23f7a1135b99165c62,42,54),(0x200f5245b5e4cf6de4eed8,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1208

namespace W113Vega13.C00.N1212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xde408ed76feaf518ed858a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02193c053a053905380534052f01260c1d0a192313]⟩,⟨2,0xb2cb68475fe69ddfccd278,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02013c013b013a013002230209020d]⟩,⟨2,0x5da8bc7d356188074cf16a,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020304013702]⟩,⟨2,0x113d6d285aa7c227de27d40,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x134020a3a053905360f330f30052f052b012702210420061f2d17]⟩,⟨2,0x7ab23371b2e3ed1135106c,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020137020304]⟩,⟨2,0x1d74406d875562d3e9fe664,0x1101001020011,[.raw 2 0x177dff5 29 0x13d027d3c4b3a4b366434193301e12e022903261e1e1e19321802ac17]⟩,⟨2,0xa72645ac6ee8caabf7b63c,0x100100111200,[.raw 2 0x37df57f 31 0x12b02053d053c193b1e3905380a3719362d312d30022704211015040e691b]⟩,⟨2,0x6808bd1dea9ab2bbc819de,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b02323d323c01e13632346431052a04290b2701fa2332224619141602c519]⟩,⟨2,0x2d5fc98190500ac4b35470,0x110100121100,[.raw 2 0x35df75f 17 0x13c0138012e012c012b0125020d013002]⟩,⟨2,0x1369d2ad54acebab2753752,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013202]⟩,⟨2,0x4dba78dbc2c822c87d5532,0x10110121100,[.raw 2 0x3dd775f 29 0x7d3c4b3a4b366434193301e12e022903261e1e1e19321802ac17013d02]⟩,⟨2,0xb16445af35ca056f4d0be6,0x110210001110,[.raw 2 0x35f7f57 10 0x1330201370134013206]⟩,⟨2,0xad4c6b61cf2dd4f15c909c,0x111001020011,[.raw 2 0x357dff5 17 0x138021e39192c01290a240a1f0c183c0d]⟩,⟨2,0xcab9bff2d736d90f9eac54,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0xb4e2abeb660ffa4bad9e96,0x110020001111,[.raw 2 0x35fff55 10 0x13c02013a0134013206]⟩,⟨2,0xf268da633cf710e915b4be,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1212.length) := [(0xd893463b1d6dc1399ef228,13,22),(0x2e2cba4ab9c448bb93a3870,13,34),(0x3a40ecb20f6359ddde7934,13,47),(0x5ff21d76048ca569d84a20,13,60),(0x106095b4ba06a1d5cb577d8,14,34),(0x3eb25937fe47b020c85ab2,14,43),(0x8252af05b3555f0adeceb0,15,34),(0x311be22421a23ba7deeff0a,15,43),(0xe5b3160baad29aecf919a0,16,22),(0x29fa3a9203ea43b639b254,16,35),(0x23db193699f86f721ee33e2,16,60),(0x426e88f906a244687fd205c,16,61),(0x14f8a973e74a7dc9d18884,17,39),(0xbf903f1933ee6bf15f0488,17,43),(0x189374b048c5a308bd562be,17,44),(0x13c382c6434727037a0719e,18,46),(0x1fe60bc3fc360b3f5bdc750,18,49),(0xc95bfa9a22e28818e685c4,18,51),(0xe6b3e035afcdce73fcad58,19,29),(0xb33e5610114209e49b61c8,19,56),(0x24fc482cca26f100fb0d240,20,49),(0x1515998f2607331ed9589fc,20,59),(0x191234a155cb941a1fbd070,21,52),(0x15264c097410497dcf7ced8,22,49),(0x32929ad3a6c03738f18bc8,22,54),(0x17386b95f2e1bd658105018,23,52),(0x3e732141f4f192663ba332,24,39),(0x41f7364258bd647d2f37ac2,24,52),(0xbb1d783d4dc0df86ed22c4,24,54),(0x12fe2ff6e7b97bc21205522,24,59),(0x419352a88ca9e0b07284bc,25,29),(0xf1f3c22ff100d94264bdc,25,32),(0x15d7a8cc4d1cf4903ba33e0,25,35),(0x20325557237173e20a03bee,25,37),(0x4e28f212407f1f5196b86e,25,39),(0x39305a1930294b11b60caa0,25,52),(0x1bab8afe63a367a0d48f96a,25,59),(0xc96dcfefbee242168f593a,26,54),(0x494f97ea6e0fc96dec4eb8,27,39),(0x4a7902f69295f7e043a737c,27,54),(0x8198db4c206af333bdf210,29,31),(0x8c739d96ca52dc7c69e06,29,42),(0x130f66b479e7c9dd562706e,29,55),(0x230692ed7e6aa6a27a77bb8,29,61),(0x751e197208bb0a3938358,31,39),(0x593560537013cce1e97f18,31,51),(0x6dfcca04876c183afb627c,31,59),(0x1af6c2ec564b04f165b5690,31,60),(0x3b0a7c2244dc28a9506730,32,39),(0x249fa9cb6b26533f2154988,32,44),(0x278547eb55410ed0a01fb94,33,34),(0x2cfbc442f3b8fc838f7b908,33,60),(0xe5da842926cbcd7601c1a2,34,38),(0x110720cbe541cf4b18bc51c,35,41),(0x188ab0b427ca63e61edb1,38,39),(0x2d9c3fc5a56dbe550e367f,38,43),(0x3d3100b836c55bbc6e5420,38,44),(0xfdd083e63c7cb9c3c45ea9,38,54),(0x3f9a69d24ca4f917a6025,39,39),(0x52648937c02684abf72cf2,39,47),(0xf432666c4b5f83c588f61,39,54),(0xacc47b7d3802fbf4843b00,39,57),(0x4f2b0804f9fd24fd7d0f50,39,59),(0x1bf9615b5bab9b3114c3c3,40,51),(0x6ac4bc25dca68f96731f17,40,54),(0x3361797c9d23d3abfb66dc,40,60),(0x418ed5e67c31c028894856,41,54),(0x76deb0bb9f4eda161be3b,42,46),(0x2552020ccf94a41c595f79,42,49),(0x9f77655a76b6de654a988e,42,51),(0x2b8f16e038c72395e037f0,42,55),(0x1af53a1f85f3044b8a9ce7,42,58),(0x26b0036adcea0a207f7fc,42,59),(0x21dc16d97aa7db7b7314d9f,52,54),(0x57fc81f01078d8bad607f17,61,61)]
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
theorem conclusion : AffineWireTree.Solves t1212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1212

namespace W113Vega13.C00.N1213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x217fd072526961d12544,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020a3d193c1e3b0a3a0f380534053128300f2b01272823021b3219]⟩,⟨2,0x105b77dc1165ddc4be54,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02193c053a053905380534052f01260c1d0a192313]⟩,⟨2,0x360ce33a9b95f151dce4,0x20110101100,[.raw 2 0x3fd775f 8 0x13d020138020c04]⟩,⟨2,0xa8474af7f6c556a2234,0x1001121110000,[.raw 2 0x1f5d5ff 10 0x13a0134013206013c02]⟩,⟨2,0x33d0b45ef2f3a79f4340,0x100100111200,[.raw 2 0x37df57f 27 0x12b020a3b0f3905380a370f36143114300127021a0615040e3217]⟩,⟨2,0x5468b7e4edf7066bbecc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13c02013202]⟩,⟨2,0x2639f6c65b6fc6c4aca8,0x110020001111,[.raw 2 0x35fff55 10 0x13c02013a0134013206]⟩,⟨2,0x124e8487b6a5c187adcc,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02323c7d3632343231032a07270196233222141d3219640c01af17]⟩,⟨2,0x156805d69f367d0eaaa4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x52974dc03941cb289f7c,0x1020110101100,[.raw 2 0x1fd775f 8 0x13d020c04013802]⟩,⟨2,0x3268c1bc96630c59c58,0x110210001110,[.raw 2 0x35f7f57 10 0x1330201370134013206]⟩,⟨2,0x760af6888d50dc548fc,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x1381636eb7e3dffab7ac,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x134020a3a053905360f330f30052f052b012702210420061f2d17]⟩,⟨2,0x20affdee615fb7814e3c,0x1001010120001,[.raw 2 0x1f777fd 27 0x13402053a0f390f380536053305300a2c052b01270821041d1e17]⟩,⟨2,0x4f346e35953d0e1f060,0x121001010011,[.raw 2 0x377ddf5 8 0x13802013d020c04]⟩,⟨2,0x7fdefb48f907b27ab38,0x111001020011,[.raw 2 0x357dff5 17 0x138021e39192c01290a240a1f0c183c0d]⟩,⟨2,0x113c6bcdbe45c9d62ed8,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1370134013206013302]⟩,⟨2,0x2418f5d4e47638622bb4,0x110101020011,[.raw 2 0x35ddff5 10 0x1380224040139020904]⟩,⟨2,0x4637bd0389aa5c60864,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020134020304]⟩,⟨2,0xaa531f629ed07d2b4f0,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1213.length) := [(0x5fcd8da737001529ff0,1,42),(0x11b15a96397ca86acce8,13,48),(0x23660bbe862ce125674,13,56),(0x76c0614d199d2cab35c4,13,60),(0x1f79ab74fdf0492c928c,14,49),(0x6ca57f55ace7b8af411c,14,60),(0x7075bf9051a9a38d5ffc,15,44),(0x8731ec83043ebe1a6010,15,60),(0xc3e5a1f4e0a2f34b9850,16,35),(0x3aa42ec7ff921a310dcc,16,55),(0x42ea29ba43d196a64b60,16,60),(0x1d38b2c3a95989436c98,17,44),(0x2e43ef5a01ba847a81d0,17,60),(0x8ee68ed08d53b70f36fc,18,49),(0x28d64ad307da3a05b1b0,18,57),(0x160bee722305221c268c,18,60),(0x230b9f7837c096ad4510,19,35),(0x2c1dbbe0bbd3d3faebe8,19,44),(0x219cbeded3ec99f94d94,19,57),(0xdafd127f3ef2741d654,20,43),(0x1ea3ddd2ee6932495398,20,55),(0x12ebf4e773b144dd9480,20,59),(0x19c789b8ef3af76d0c,22,42),(0xc7e7385914a86c702064,22,51),(0x4e164b00083990a639d0,22,52),(0x15d29a5e41d6629c8def8,24,35),(0x2588bf6997535aee5e00,24,43),(0x2c3d7e011fb1053b5df8,25,25),(0x74a46d13d5435aa14de,25,39),(0x6102e4c54a8ea62ad608,25,49),(0x1547e1baa584b8dc382d0,25,61),(0x45ea9abdab0c29c634a,26,39),(0x50fd8c6fb833f00a060,27,34),(0x241ef7af2885131692c,27,39),(0x8219430d6ae75d0fc620,29,29),(0x1cad1f36394e06d55f00,29,30),(0x5da447c71b8ca8553780,29,31),(0xa9209c60ab710578cba0,29,43),(0x54ef5c3bced8040f7468,29,61),(0x5bc864294029bffe64a8,30,44),(0x21e6e433dbab3c524d360,31,35),(0x28f242738b19d8161234,31,54),(0x7eef2a6cc92ce0ce92f4,32,44),(0x5a8476298a3dc7bf1a2c,32,51),(0x60440c80fca97618e52c,33,60),(0x2769aed0fd9791d900d0,35,41),(0x872fbe9a3ffa64cb867c,35,48),(0x344d359775b44cc58e50,38,50),(0x105595c00a425f7f8f1,39,39),(0xf4de678a5b58dea4e,39,42),(0xfdcc7782334534ab51a,39,43),(0x58285a1e837df48ff3b,39,49),(0x21617d8783429d7d4598,39,55),(0x145c53addba53e631975,39,57),(0xf8ea4d9d577b4dfdbad,39,59),(0x844efe0b4410a07a2a7,39,60),(0x7505b80140723d89601,39,61),(0x7373054aaec11fe4f96,40,44),(0xd9d2243ce0c9da9258a,40,47),(0x41ec560b04c1b6e2458,40,54),(0xf31c311049fe362598e,41,44),(0x9660aa2a5143d664d02,42,49),(0xdcbb73c4595b2371bda,42,54),(0x9493bd5c0f034af66e9c,43,43),(0xa1300c8dac97faeb3ca0,43,44),(0x81e81b40f6b82c4a5122,48,56),(0x2e9891e929df9317e7f4,49,52),(0x77d8e044d1bbdb05004e,51,55),(0x59adf03eabec6ce758ca,51,56),(0x31ff579f2e5dcd867dfc,51,59),(0x1cc32f28f8f614759000,55,61),(0x1d7b9ab319f3bd3f42f22,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1213

namespace W113Vega13.C00.N1214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,80398,0x102101111000,[.raw 2 0x37dd57f 10 0x13c012f012b06013102]⟩,⟨2,7014,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020539053805340533052f0220021d021b0219020d0f15]⟩,⟨2,0x3a419,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02013b013a01310130012f012b0223020f]⟩,⟨2,16097,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13c02012d020104]⟩,⟨2,55278,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c0201390137012f06]⟩,⟨2,74302,0x110120101100,[.raw 2 0x35df75f 12 0x13c0133012d022308013002]⟩,⟨2,0x1c664,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013c02]⟩,⟨2,34763,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e39192c01290a240a1f0c183c0d013802]⟩,⟨2,0x246c4,0x120101011001,[.raw 2 0x37ddd7d 12 0x13502013c01330131022308]⟩,⟨2,31700,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x134020a3a053905360f330f30052f052b012702210420061f2d17]⟩,⟨2,78731,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,17636,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013c012f012b06]⟩,⟨2,38555,0x111001020011,[.raw 2 0x357dff5 17 0x138021e39192c01290a240a1f0c183c0d]⟩,⟨2,61396,0x1001201110001,[.raw 2 0x1f7d5fd 27 0xf3c053b0a3705360a34052c021902170216021302121e17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1214.length) := [(13563,0,0),(26567,0,1),(26341,0,2),(26463,0,3),(25801,0,4),(26149,0,5),(26239,0,6),(26402,0,7),(25482,0,8),(26343,0,9),(26981,0,10),(26186,0,11),(26223,0,12),(13425,1,1),(25563,1,2),(26095,1,3),(26864,1,4),(26427,1,5),(25500,1,6),(26486,1,7),(25845,1,8),(26446,1,9),(26674,1,10),(26559,1,11),(25917,1,12),(0x34999,1,29),(0x37c4ff,1,35),(50841,1,51),(14042,2,2),(26376,2,3),(24708,2,4),(26023,2,5),(27868,2,6),(26115,2,7),(26452,2,8),(25886,2,9),(25914,2,10),(25517,2,11),(26888,2,12),(13629,3,3),(26198,3,4),(25514,3,5),(26530,3,6),(25719,3,7),(25843,3,8),(26208,3,9),(26420,3,10),(26999,3,11),(27720,3,12),(0x4d2f85,3,51),(0x1d1d01,3,52),(0x180383,3,56),(0x5105cc,3,57),(0xd5888,3,59),(0x32c411,3,60),(13978,4,4),(26352,4,5),(24956,4,6),(26317,4,7),(26487,4,8),(26452,4,9),(26278,4,10),(27269,4,11),(25990,4,12),(13497,5,5),(25989,5,6),(26780,5,7),(26622,5,8),(26508,5,9),(26275,5,10),(25587,5,11),(24970,5,12),(13861,6,6),(26037,6,7),(26516,6,8),(25918,6,9),(25818,6,10),(25699,6,11),(27002,6,12),(13337,7,7),(26349,7,8),(26427,7,9),(26447,7,10),(25730,7,11),(25271,7,12),(13650,8,8),(26175,8,9),(25526,8,10),(25962,8,11),(25919,8,12),(13294,9,9),(26524,9,10),(26225,9,11),(25934,9,12),(13495,10,10),(26311,10,11),(26086,10,12),(13807,11,11),(27525,11,12),(14430,12,12),(0x289d4,12,43),(66946,13,54),(0xe5c5d,18,35),(0xa5e6a,18,43),(27336,18,51),(67865,18,54),(0x78ec2,18,56),(0x25000,19,56),(61898,22,34),(93498,22,52),(16610,24,54),(0x59fa2,25,51),(0x52940,25,52),(56289,25,54),(0x2a742,29,35),(6083,29,39),(0x552a9,29,54),(10604,29,55),(0x3f548,31,51),(0x3575f,34,35),(12266,34,39),(0xa89a0,34,43),(0x16ede1,34,51),(0x5ef02,35,44),(0x2c8b4,35,47),(0x27a554,35,49),(0x1a402,35,50),(0xd50e9,35,51),(0x19a65,35,52),(0x1c915f,36,43),(0x12a7d0,36,46),(0x6d244,36,49),(0x92f62,36,51),(0xf815c,36,56),(0x10f2cf,36,57),(0x5c351,37,47),(47372,38,44),(5683,39,45),(17609,39,49),(32561,39,51),(1918,39,52),(10178,39,59),(69417,39,60),(19259,40,54),(10169,41,54),(0x3057c,43,44),(0x2526d,43,50),(0x2ea4f3,43,51),(0x94e86,43,54),(0x191675,43,60),(0x124f5f,44,52),(0x123b26,44,56),(74426,44,57),(0x69a32,44,60),(0x12b05f,47,51),(0x54c59,47,59),(0x802b0,48,54),(0x54da3,49,55),(0x2dd33,50,54),(0x8aeba,51,54),(0x1141b2,51,55),(0x4a066,52,54),(0x374bf,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51530,![0,1,-2,3,3,-2,-2,-2,-2,0,1,4,4]),(300,![1,9,-23,26,25,-22,-17,-16,-15,0,6,40,39]),(632,![16,21,10,-33,14,-12,9,-1,-8,-40,-12,10,-1]),(261,![1,-19,40,19,-33,-19,37,-14,-1,-11,-9,-1,39]),(49,![39,14,2,6,-23,-3,-4,6,-40,7,34,-9,-5])]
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
theorem conclusion : AffineWireTree.Solves t1214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1214

namespace W113Vega13.C00.N1215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1fd9e59f4f39f5d66e4,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x73a5d4447beaddcb25c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020539053805340533052f0220021d021b0219020d0f15]⟩,⟨2,0x673f52d75fea5e7c410,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x263e5b7544a7e0882fa,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x33de534d8f4e90e030,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b024b3b4b3801963632341931082a01280627642328191e160a0e01fa19]⟩,⟨2,0x14c7a94c67f6aa4c632,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x3c9e4f5bff402ea96c,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020904013702]⟩,⟨2,0x1fd4ec18eef8a4c8002,0x1001020111001,[.raw 2 0x1f7f57d 8 0x134020304013a02]⟩,⟨2,0x19aab31db81200ee886,0x110210001110,[.raw 2 0x35f7f57 10 0x1330201370134013206]⟩,⟨2,0x48329af257c0c03747a,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x2d0717b0adade1425ca,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1370134013206013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1215.length) := [(0x651afcac1e5d7707e6,2,39),(0x2080eb506cc168da912,6,39),(0x2824360a074a2cbf0e50,9,52),(0x1d6d8a7d0ce6fafebc5a,12,47),(0x8b153cd577dcb017fe,13,43),(0xc6a78162a10c136bff4,13,59),(0x64aa48f7d3b467aa3a4,14,18),(0x1ad8cddc17b6a0b3c750,16,43),(0x159e7fcfb8c6b70b66a4,18,44),(0x9a0c5ed16baaa3b182e,18,49),(0xba55c54349ae39be8f8,18,56),(0x55ecfd2250a3e9679a4,20,52),(0x77e04dff054bb197458,22,44),(0xb73f96c9f7db5bb1e96,22,49),(0xa1a58f0cf44e97acbda,22,52),(0x417afbfa89d6f27700a,22,59),(0x996aa4e6cc486cedbc8,24,43),(0x209a1ef85b489961db4,24,52),(0x54c210d60c461cee9a0,24,54),(0x3c0437989fb10fe11c0,25,34),(0x2000799a1635f4ecbfc,25,46),(0x462dafcc7825d6b2a5c,25,52),(0x3bdefc39243da6502c8,27,34),(0x19dc9bfd60e7ac36572,27,39),(0x126da352d2df815d49c8,27,54),(0x88aea00c696ce447f6,28,54),(0x3958c4fb7e3f04e6424,29,29),(0xc4be17a6311f79a863c,29,34),(0x19c81dc2ceac6269858,29,35),(0xa40af72c17e15ed1356,29,43),(0x298f3e8d37cecbd0362,29,45),(0xe9ca219d8fd6f680e14,29,47),(0xf56cedf1bb4653107b0,29,52),(0x3061e3e016b283722c,29,54),(0x511d5a05834f467e8ba,30,54),(0xb6a55950d7705c36d4e,30,59),(0x5819599a299abc1316,31,51),(0x128f8c170f8e44330c,32,39),(0x16432f262b8ce01d2a9e,32,54),(0x309c6f4b6bd0e4addcfe,34,46),(0x1c2cdbd276518dabf044,34,48),(0x2b13332ae73fe28ed0,34,56),(0x1916a4f6c51234800b3e,34,58),(0x1e58757db05f82c1006,35,39),(0x38d709456b2b9c5ccba,35,46),(0xa15c29475541336fcd8,35,49),(0x2c5555e7b4d47f113a6,35,59),(0x1e65d771a1830391ce0,38,43),(0x1821d0e00b7fe533fb7,38,59),(0x6a30adb50a47daa36,39,39),(0x5b7fd6103c2c3a0334,39,43),(0xbcb65b54122f3d058b,39,46),(0xbdfd7d1b71a253943c,39,56),(0x49a5788bce43e8e464,39,57),(0x9ea2ecac239dcfad5,39,58),(0x2267034173f5176d3a0,40,47),(0x4d098ad625f97ef4f1,40,54),(0xbf6d04459a8179c0d8,42,46),(0x1b5742e74be3ae73c47,42,49),(0x597eba455c357102253,43,49),(0x816e8d4195813602f74,43,51),(0xf07e04e0feca805665a,44,47),(0xfdcafd9c36c876edba6,44,57),(0x11491d5bb42060210504,45,49),(0x39045f6c95b106304a7,46,54),(0xb14f0a53afce2849458,46,55),(0x1a32d746f714e515305e,46,59),(0x1586ad3937f76b147833,47,49),(0x1b8f523115755e98383b,47,51),(0x1295916a2d17bb2a206c,47,52),(0x1759b0b8841783885f65,47,59),(0x2e944ae0c604f97505,50,52),(0x281bae5710fe3300ee3,51,51),(0x28e7fc74e9de46fd0e40,51,55),(0x1bff32dc3a15483dd67f,52,54),(0x491b088f755f7d4d276,52,59),(0x267a44b2ae74ce425093,55,56),(0x15219f87e40d77507109,55,57),(0x17ab5b2b8872f0886e6,55,58),(0x16867d77624c0dfea55e,56,59),(0xd3e1afdd8cfb2ed891,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1215

namespace W113Vega13.C00.N1217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5622ded22f6f22e6ba71fc,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x1ca130eaa6929c1b7ff4ee,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x752324aa9bf13cab4c7516,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380a340a330530052f0420021b0219020d1413]⟩,⟨2,0x48e1007bf6104ace66cc70,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b027d3a04a63602f7317d2f102a0c29162706a02301dc19141632100a0e07cf19]⟩,⟨2,0xb52cc89d9371fc41af9c82,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c021439053605340f330530052f052d052b0a25041b06192317]⟩,⟨2,0x7a114a6e4423e13e84e4de,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c020f390f34052f1e23061e021b020d190f]⟩,⟨2,0x9d3a69705be2dc386da970,0x1001010111002,[.raw 2 0x1f7757f 29 0x1c83a1936323464333230642d192b0227032632233c1901e117013702]⟩,⟨2,0x1572f0f9f0168d00f5f63e,0x1001210111000,[.raw 2 0x1f7757f 10 0x1340133013206013702]⟩,⟨2,0x6896567cd58374ad2c24da,0x1001010210001,[.raw 2 0x1f77dfd 27 0x134020f3a19370a360f2c0a2b0227322306210c1e061d14014117]⟩,⟨2,0x12b6defe87f72fb17705cd4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0xeac87884c1ceb1a12cdb72,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1300201390133012c022308]⟩,⟨2,0xcbc2f184bcd73c1d9ac642,0x110110002110,[.raw 2 0x35d7fd7 8 0x13302013a020604]⟩,⟨2,0x478707a82e0e119e51731c,0x111011200011,[.raw 2 0x3575ff5 19 0xf390f34052f1e23061e021b020d190f012c02]⟩,⟨2,0x366e0b1a1082e5f17ac441,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13a0205370533052d0a240220021b0419020e0f11]⟩,⟨2,0x685a2e124a6c129428533d,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13a020133020604]⟩,⟨2,0x1782b8257d60a265b6e2e0,0x1000010111102,[.raw 2 0x1ff755f 12 0x130012d012c022308013902]⟩,⟨2,0x12363c39d165083cbdfba8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x2a5322bad6ba9f657dff78,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x4855c7b83e66cf10943d72,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x1889d1e3a78b293c89a7d4,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩,⟨2,0x1175811d71521871dd00be,0x110101001112,[.raw 2 0x35ddf57 27 0x193a1e370a360a330a300a2b01270a230421061f020e2817013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1217.length) := [(0x8bf8b087295d9ad9874a8,13,13),(0x1015afb821febc1d4474880,13,16),(0xc83b09aa211a2d70bdd2ac,13,44),(0x1d6ef48c371ea067e79d371,13,58),(0x10e9c86dad8093ee639862c,14,14),(0x64c055a3a93bada87b0a6c,14,16),(0xdafbd282560b62fede819c,14,18),(0x2324b9ed3a273490dd6bec,14,33),(0x91506fd448715eba1999fe,14,55),(0x1a14a9376f81b976161e2da,15,44),(0x2e20693c352f717b94b2f19,15,58),(0x7521853637f89a9647014,16,39),(0x140b5e31fa94e2a9229e39e,16,51),(0x7a3046f4c642c0088e341c,17,29),(0x242f908399c9ef0904e64c0,17,44),(0x1957e40ad12eefea05ad2b6,18,43),(0x2d6a05651fc0b1d4d9612,18,51),(0x59526a45f26b5761444fe,19,43),(0x191ac5046e88ffc86e308f6,19,56),(0xaa96982426f04bf09702c4,22,48),(0xaab51ca7e29cec58c7cde0,22,49),(0x9049650bb1a0e0ebb04bd6,22,54),(0x7194b4fbb075894e81ee44,23,47),(0x13b9074fe3412156dd2fce0,23,52),(0xa99c5693ca7918195fefdd,23,58),(0x316cee24620ab860f5c022,24,42),(0x1eccda63245a46b9699a73e,24,52),(0x831aff49b8126d0a391e70,24,57),(0x11793fb80ece1e2f233dd4,25,25),(0x489e6449e87388f9cb2fdc,25,29),(0x12923b23c8d8de55514608,25,39),(0x172187faf263363f7f7034a,25,52),(0x2e534eec1e2b45d057b0fe,26,39),(0x34babc5c13d5275e180db4,26,51),(0x76347f4ee5ccc4ea8db726,26,54),(0x529e58e7d98d44ac8473f0b,26,58),(0x25fcebcf32d1d2e9caea24,27,27),(0x14ac832e45b476b5c5cfd6,27,54),(0x1a49051e06cc9753946d4ec,27,57),(0x191e24d758b76677df012c4,28,48),(0x19a2e510a3e81bb815e3e46,28,54),(0x175a5a81defb160940f78,29,32),(0x373b7947e29a5d221bf456,30,39),(0x12883df42af1755f39ce04e,30,49),(0x2869bfe9b6377979d02b74,30,54),(0xeac535aa978a788cf1f682,31,51),(0x2612d7666467b470bf7504,32,39),(0x2eabf8545f541d94e50a2a4,33,58),(0x7757259d5ac095895bf970,35,38),(0x306abf6392bcef6f03f0ae,35,39),(0x41fb8a4b78c1b25b8b6e0a,35,41),(0x1357c2c4279f2f2aef4cf,38,39),(0xe003fd7b330b2a13ce52b,38,43),(0x2424c39a262ed38a2d52f4,38,44),(0x477ac32dd84f0fcf495acf,38,54),(0x4c01b42a2d9c9ea67b79cf,38,57),(0x7ce4897507de914d9a510d,38,58),(0x21448c617c71abe96564f,39,39),(0x24da43fb274c8f4c5d12a,39,42),(0x27e2fb3341e19c9694fe5f,39,43),(0x50cbb766fd8d112df582c4,39,52),(0x106ba054e3f6431d667677,40,48),(0x267fa4de5f2c45d5f8681f,40,51),(0x76a8a3b79b1d0cad28352e,41,56),(0x23ee462f58dcd922563b06,41,58),(0x4f6e017f31c60040063517,42,43),(0x4cb4aa7eadbb99d180a9d1,42,49),(0xe08ed776fa38c05529962,42,51),(0x4b14f9302ac12b5564b8e7,42,54),(0x2c369e309a97643b77765,42,57),(0x43603377c6cb3482c6de77,44,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1217

namespace W113Vega13.C00.N1219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc74f16be71bcb0c0b0,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360a30052e02150214060d140d]⟩,⟨2,0x777dfc6f63da351d86,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x14a3877dbfcb59536a,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020a3a28390a341e33052f01280a1b0a1902174613]⟩,⟨2,0x20cbe76cd26bd9f90f8,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c02053a0a3923341e2f012a46230c1e0a1d4111]⟩,⟨2,0x14d3dfb3cdbdabf3b80,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020137020304]⟩,⟨2,0x4733645b83401c96d6,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020304013702]⟩,⟨2,0x705df7f07fcaccaa0a,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1320201370134013306]⟩,⟨2,0x248c977683edf1f84e,0x1101201010011,[.raw 2 0x177ddf5 12 0x1390130012b020c08013b02]⟩,⟨2,0xd2a31049edff50c27a,0x20110101100,[.raw 2 0x3fd775f 8 0x13b020138020c04]⟩,⟨2,0x53bed2b120f555c592,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020130020b04]⟩,⟨2,0x1917ff1bbb3e1435be8,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13b0201390130012b0223020c0a]⟩,⟨2,0x250ed13e353a7349b8,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x19b9bec5b95d3b678,0x111211000011,[.raw 2 0x3575ff5 23 0xa3a28390a341e33052f01280a1b0a1902174613012c02]⟩,⟨2,0x111bbabc07cda2844c,0x1011211000011,[.raw 2 0x1d75ff5 25 0x32393236193432314b30012a0128032764240a147d15012b02]⟩,⟨2,0xd035ce088b9a227b28,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x42563250c719cb385a,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x13202013701340133022308]⟩,⟨2,0xc72017810cc2c2cde8,0x110210000111,[.raw 2 0x35f7fd5 10 0x1370134013306013202]⟩,⟨2,0xf45a6cb63635aeadc,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020134020304]⟩,⟨2,0x7cabba4247b6bbb322,0x1020110101100,[.raw 2 0x1fd775f 8 0x13b020c04013802]⟩,⟨2,0x8874ce88fa097482ec,0x110101020110,[.raw 2 0x35ddfd7 12 0x13a0138012c060134020304]⟩,⟨2,0x10d0e5701b3a302396c,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1219.length) := [(0xa2c6f69aebe642a8bc8,2,57),(0x5d95a54734896ac2c60,3,14),(0x9e49d629be5cccd32f0,3,45),(0x2a1e9164754bf1d55c,9,39),(0xe32bff74845ee844bc,12,14),(0x403f2c7966142edd392,13,47),(0x57e1814442264e8588,14,14),(0x384d9b76ffead7a348,14,18),(0x1ddc3ac13bb9062e22,14,45),(0x853f7e99a0cad43328,14,47),(0x192ea02ebf16c910f94,14,51),(0x48d285e99677a34a5b0,16,43),(0x24f960ea017b32a81c0,16,47),(0x2438c37ebc8f34ad772,16,48),(0x44664ac0371375a28b2,16,49),(0x9245e9770e238c7494,16,54),(0x181c181cdd7cbc3866,17,39),(0x159ea225aa9a814c562,17,44),(0x13706b169cb89d51d5e,18,43),(0x4843df2d9bcc9ac885c,18,44),(0x2e33a31cd10890af632,18,47),(0x1331b66bcd3174b0764,18,49),(0x15fd2fc55f5bbe1ff3c,19,43),(0x14a119aed24e0d2c528,19,47),(0x21deeeeebcaba9fa790,20,35),(0x17363f8aa3d3fbf0de0,21,51),(0xcecf79f513857d48ac,22,43),(0x8b63d03c02dd6f2922,22,44),(0x1b19d0b074ac68e98e2,22,49),(0x2189d724e795a7c6a68,22,51),(0x2e79c6aa8379d35c474,23,35),(0xa2a060140ba7919134c,24,35),(0xb291e0be09407abb2,24,39),(0x4823796a85d29c4a6fc,24,57),(0x420b63165d07e684eec,25,35),(0xc992515583c976e8c8,26,47),(0x70a5520b9cdd79fe940,27,57),(0x1aa85a16f3f27813fc8,28,44),(0x202805143b8664029f4,29,43),(0x471057b2bca7298eb7c,29,54),(0x58aeb083e157e40e2,29,56),(0x9fe86e48006215166dc,31,35),(0x1bb657e860a264ba83c,31,49),(0xc00c5cd44f338e054,32,39),(0x4174cda5011a82c9614,32,51),(0x40b85174663e9c2c24,32,54),(0xc499c603324f6af078,32,57),(0x22b055ab433f5077726,33,44),(0x788352cf38f753b4194,33,51),(0x1437f51343438c802fc,35,41),(0x361280015a68b1700ba,35,48),(0x4cea2b600f83db0b91,38,44),(0x1261858bb84702d0d5,39,43),(0x245e6be1d62186e535,39,50),(0x35d55f38d6a876f099,39,54),(0x20301b1a1181ebc2f2,39,58),(0x1b8634cfbb165f3d46,39,59),(0xe849f01e744be4812,40,48),(0x291587393e8742af3a,40,51),(0x549345006f8d67638d,40,54),(0x5d25c25acd1be4939,41,54),(0x28369c3ef27b31c0c55,45,47),(0x1f56c033dec2f6b0372,46,57),(0x3e20403fac380d506a2,47,52),(0x8a27238d03bb8fc3e0f,48,57),(0x45459cda8057b060de4,50,56),(0x361e73254670fb0de40,52,52),(0x29357c992e8e96082ec,54,54),(0x3ac09e89d5fe06fda4f,55,55),(0x145462535ab57604ead,56,57),(0xb5709e7e281ffaffc5a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1219

namespace W113Vega13.C00.N1220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9ef42873979229b80902,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380a340a330530052f0420021b0219020d1413]⟩,⟨2,0x3839b7c08f53cfce107a,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020137020304]⟩,⟨2,0x9a787be0e6d6bab77cc,0x1001010111002,[.raw 2 0x1f7757f 8 0x134020304013702]⟩,⟨2,0x9402242fcc45c08a9da2,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x13402053a0a36143314300a2b01270a230420061f020e2815]⟩,⟨2,0x4a591f353cfcff056a0a,0x1001010210001,[.raw 2 0x1f77dfd 25 0x134020f39053705360f2c052b012728230621061e0a012815]⟩,⟨2,0x46424d27809ccc9ad8be,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0xc7dc0cf0f77a407bd32a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x34aeda67481468fcd5c0,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b027d3902ac3601fa31072a012905280c2704a62301aa19141632100a0d04d819]⟩,⟨2,0x8a41b71baae97c7fe5c2,0x100200111100,[.raw 2 0x37ff55f 25 0x12b0232393236193432314b30012a0128032764240a147d15]⟩,⟨2,0x1499378f879b0924550fe,0x1101001020011,[.raw 2 0x177dff5 25 0x13b02053a053605341e33372e192d01260a23141902183c15]⟩,⟨2,0x21e8fcfa93c0c163c1b8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0xa4ff2f449eb3da555b78,0x110210001110,[.raw 2 0x35f7f57 10 0x1330201370134013206]⟩,⟨2,0x207664880aaa5bd2f5c6,0x1001010121001,[.raw 2 0x1f7777d 12 0x134020304013a0138012c06]⟩,⟨2,0x59fdaa98efd78ab23332,0x110010200111,[.raw 2 0x35f7fd5 12 0x13701340133022308013202]⟩,⟨2,0x3b64ea2251c8df5f2566,0x110101020110,[.raw 2 0x35ddfd7 12 0x13a0138012c060134020304]⟩,⟨2,0x7cd44d260af0cc0dfa7a,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1220.length) := [(0x3ea4af4cf2e1b60f2930,2,39),(0x1940e8bcd1c171aa0ace,3,38),(0xd7a3ebeb13f74430d8ae,6,39),(0xe8889d031e6b2625f9c4,13,47),(0xa47e049ea3608148ac6a,14,43),(0x3805e02f30fcbef1a979c,14,51),(0x1d355251bc301f488490a,16,43),(0x277bc6775effe95116f2e,16,49),(0x2b90d49a8d78aacba6e30,16,51),(0xe99428d7c678b47b7b46,16,56),(0x2a4d1ea287f3fef054af8,16,59),(0xbf8c9a75f8d06fb69140,17,44),(0x3abf7df15735e3f12c08,18,43),(0x297eb1069da37d9210ef4,18,49),(0x63e985db974de877a0c,18,51),(0xb2165938d8273f2b702,18,59),(0x5bbb6f1f76338dc5b430,20,35),(0xabfaa1c43a6a62d0fcc,21,39),(0x442f1ced9fc8a0aae7be,21,45),(0x149e9bd871a15a12ca138,22,44),(0x2b4f66c4aba850ce4ac40,22,49),(0x986fe3112743f6b82f14,23,35),(0x14db09aec7569556fc560,23,43),(0x451b3cd5d02a4d975d2e,24,39),(0x18e06a01f29084b3200a6,24,45),(0x1cd9c7f1c3dd9aa191d60,24,52),(0x85540012b97dcc618c7c,24,57),(0x8539b5cb523b11dd984,25,39),(0x4e3872167e045432258,25,40),(0x31241de96dbee8bcdd62,25,45),(0x2475858748e02fd649fae,25,52),(0x1b538019c9bde2dca0f9c,25,57),(0x13345742fa9f032292dec,26,35),(0x582fd7019aff5af0a532,26,45),(0x279ba78bc928af104c552,26,54),(0xf9c048c5a07182f2dc82,26,59),(0x149968af299442a47a32,27,39),(0x3ac89257a97927fbd600,27,45),(0x7ef531f3a7375ec9bb4e,27,54),(0x1864d796b44d5ac5d22d2,27,57),(0xeb1944e38860f182d446,28,44),(0x64dd98e23618f48e3ef0,28,54),(0x12f015c0d53348c02e2ee,29,44),(0xce5df3ea2112b558c43a,29,57),(0x1b0535eae2b8aa96b4682,29,59),(0x5f77c052df900b68f474,31,35),(0x1a772efb7735229c11a,31,39),(0xe6429141c3a5c4f92d4a,31,45),(0x172fb0366ef8a955af8aa,32,51),(0x2543853d1bdaacecae352,33,43),(0x1a62f7c354fc857334e36,33,57),(0x9d9f4953ff50873c44c8,35,38),(0x9374235f444401be703a,35,39),(0xca6f8d1c1b295629292a,35,41),(0x45ab0e2c78ee349e83ad,38,43),(0x6d25b3212a11eda9df31,38,44),(0x8f2f085f888230cb2828,38,52),(0x7b9c5be5112334e65d9f,38,54),(0x8659b8ff111c860b17a0,38,57),(0x18f6b432b41bdd46f4d,39,39),(0x809e4844ef6e5bd11b8,39,43),(0x1640f2d39735c3722529,39,54),(0x347f35b1a9f3a0067100,39,58),(0x3dc7a2d1e4310e5cf15,40,43),(0x1731aa1e975c6900e853,40,48),(0x6bf32765971800307ff0,40,51),(0x6b715c8758e65911676,40,52),(0x66301d46307ec9fc4910,40,54),(0x50d86da55c54ac4148f,41,52),(0x7852664705ded0d1fba,41,54),(0xd8363a36f4abfce8923,41,57),(0x4a6a4c3f8f07a2432591,42,49),(0x5a94427b27800805333e,42,54),(0x1b5886720165e88bc3c93,47,47),(0x1150a280ed7a7f590dce4,48,57),(0x19b3b0b8c98714335af09,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1220

namespace W113Vega13.C00.N1223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,56788,0x100100121100,[.raw 2 0x37df75f 34 0x12b021937643632324b3101c830322f01c82e032802271e1d1e190a145a0d03a91b]⟩,⟨2,0x4b50d,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1350205370534052f14240a230420021d021c02120f13]⟩,⟨2,0x2c9b3,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053605350a34053305300a2f052b0420041d020d0f15]⟩,⟨2,82987,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020904012b02]⟩,⟨2,72524,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,57763,0x1011011020011,[.raw 2 0x1d75ff5 34 0x1937643632324b3101c830322f01c82e032802271e1d1e190a145a0d03a91b012b02]⟩,⟨2,10175,0x111011020011,[.raw 2 0x3575ff5 25 0x53605350a34053305300a2f052b0420041d020d0f15012c02]⟩,⟨2,0x365c1,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,5906,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1223.length) := [(7578,0,0),(15158,0,1),(15041,0,2),(14970,0,3),(15189,0,4),(14856,0,5),(14860,0,6),(14923,0,7),(15097,0,8),(15015,0,9),(14970,0,10),(15327,0,11),(14985,0,12),(7431,1,1),(15123,1,2),(15016,1,3),(14889,1,4),(15128,1,5),(15168,1,6),(15153,1,7),(15145,1,8),(15033,1,9),(15124,1,10),(14669,1,11),(14793,1,12),(7615,2,2),(14934,2,3),(15041,2,4),(14883,2,5),(14673,2,6),(15200,2,7),(15170,2,8),(14810,2,9),(15073,2,10),(15318,2,11),(14698,2,12),(7549,3,3),(14946,3,4),(15147,3,5),(15262,3,6),(15054,3,7),(14952,3,8),(15134,3,9),(15070,3,10),(14843,3,11),(15196,3,12),(7495,4,4),(15083,4,5),(15097,4,6),(15043,4,7),(15172,4,8),(14927,4,9),(15215,4,10),(14794,4,11),(14657,4,12),(0x8b04c,4,55),(7523,5,5),(15193,5,6),(14980,5,7),(14833,5,8),(15262,5,9),(14953,5,10),(15214,5,11),(15598,5,12),(7851,6,6),(14843,6,7),(14488,6,8),(15607,6,9),(14848,6,10),(14775,6,11),(16227,6,12),(7511,7,7),(15057,7,8),(15008,7,9),(14985,7,10),(15312,7,11),(15114,7,12),(7604,8,8),(14753,8,9),(14964,8,10),(15565,8,11),(14711,8,12),(7678,9,9),(15027,9,10),(14464,9,11),(15498,9,12),(7452,10,10),(15353,10,11),(15245,10,12),(7286,11,11),(13604,11,12),(7754,12,12),(0x249645,12,43),(0xcab57,12,47),(0xf8f68,12,53),(61954,13,29),(49464,13,47),(15010,13,51),(0x36c96,13,53),(18429,14,29),(0x37bde,14,34),(0x96d79,14,36),(13368,14,50),(0xc0368,14,55),(0x21552,16,53),(2654,18,38),(88972,18,45),(3265,24,55),(83268,27,55),(14982,29,39),(0x40cc5,29,47),(0x1d4ce,29,48),(0x37773,29,51),(0x74e21,29,52),(0x9c9c7,29,53),(0x4af4d,29,54),(0x7bd5d,32,35),(0x10151a,32,36),(0x27039,32,55),(15729,34,38),(0x6ff29,34,48),(0x3eed7,34,54),(47209,35,38),(0x37dc4,35,43),(0x1c35fb,35,45),(0xb9891,35,46),(0x106ebd,35,48),(0x77a21,35,52),(0x1cf629,35,53),(0x2d7647,35,54),(0x97123,35,55),(0x18f18,36,38),(0x1e1f19,36,45),(0x63acf0,36,49),(98489,36,54),(97648,39,43),(35399,39,45),(50339,39,47),(41074,39,48),(470,39,49),(8367,39,51),(22754,39,53),(23719,40,43),(359,40,45),(58921,40,46),(0x1bc9d,40,47),(4318,40,48),(22426,40,49),(0x7394d,43,44),(0x12beff,43,55),(0x2e3ba,44,44),(0xf531a,44,45),(0x6f87b,45,50),(0xfadd4,45,55),(0x5d60c,46,55),(0x2086fe,47,49),(0x8c654,47,52),(0x2690b,47,54),(0x1caa5,48,50),(0x180a0f,48,55),(0x136db0,50,52),(0xc6dd0,50,53),(0x12f3b0,50,54),(0xe8aba,52,52),(0xe3990,52,55),(0x1a38f4,53,53),(0x2322a4,53,55),(0x5410f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4673,![1,-2,0,0,-1,1,2,1,1,-1,1,-4,-3]),(1100,![8,-17,1,-3,-14,14,16,9,10,-7,15,-40,-33]),(45163,![2,-4,3,1,-4,1,0,-4,1,1,2,2,1]),(28648,![2,-2,-1,-1,3,2,-2,0,-4,-1,1,0,0]),(2470,![6,1,15,-8,3,-11,-35,5,19,-23,2,26,-40])]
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
theorem conclusion : AffineWireTree.Solves t1223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1223

namespace W113Vega13.C00.N1225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x219516715d9e70e,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a36053405320a30052f0a2e021d0214060d1913]⟩,⟨2,0xa93cd63293db32,0x1000200111100,[.raw 2 0x1fff55f 28 0x12c02019638193719361934193301962f012a0429461d281b029315]⟩,⟨2,0x15dbc12683ca88c,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c023238193719361935643401962f192d042a012902de23281e461d029319]⟩,⟨2,0x9487e6b3a334d8,0x1000120110100,[.raw 2 0x1fdf5df 14 0x137013601340133012c0a012f02]⟩,⟨2,0xdcb5356c4f3832,0x1000102110100,[.raw 2 0x1fdf5df 10 0x1370136012c06012f02]⟩,⟨2,0x17331ecc67a8d92,0x102101111000,[.raw 2 0x37dd57f 13 0x1370132012f012b0209013102]⟩,⟨2,0x1bc3338d6ee75d0,0x102101110000,[.raw 2 0x37dd5ff 10 0x137020131012f012c06]⟩,⟨2,0x10aecd618a3300c,0x100101110200,[.raw 2 0x37dd5ff 14 0x1370136012b060131012f012c06]⟩,⟨2,0x33dabb96c6cd8ea,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x16f4a044d66915e,0x1001020111001,[.raw 2 0x1f7f57d 14 0x134012f012c0601370136013306]⟩,⟨2,0x2a9bdfbcfeabae,0x1010010201111,[.raw 2 0x1df7f55 12 0x136012f012c022208013702]⟩,⟨2,0xa460726883d5fc,0x1010010200111,[.raw 2 0x1df7fd5 15 0x13602220401370132012f012b0209]⟩,⟨2,0x6cd4c71de2bb164,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1201346af179d6a,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,0x17507673a0c681c,0x1012010000111,[.raw 2 0x1df7fd5 13 0x1310201370132012f012b0209]⟩,⟨2,0x139f74f93e2712e,0x1012010001111,[.raw 2 0x1df7f55 10 0x131012f012c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1225.length) := [(0x14d70a8bc7c32a82,0,51),(0xb6f4db94f52e20,3,40),(0xee50087aa328d6,12,43),(0x1d133954dc790f8c,13,35),(0xdd5785acfd93228,13,44),(0xb4fb1f2b52f955e,13,47),(0x1da3ab16e2feb90,13,52),(0x123fa9c87aed4d4,14,14),(0x41f5a114eb878b0,14,44),(0x33f0f3f89dccc5a,15,44),(0x21ff9360c5d7dfe,16,43),(0x12091d63a591ece,16,48),(0x1af8a3ba5ab088,16,53),(0x2c8050c7c5d4b04,17,44),(0x581c961977fa3b6,18,43),(0x34f1544b43d0940,18,44),(0x1ea4998231a2ed0,18,48),(0x3f8f8d27652633e,18,51),(0x11b0755930a0a58,19,53),(0x3470004cb503efc,20,35),(0x2e3dcefb3230cba,20,47),(0x3c9dbb61464abfe,20,53),(0xe827f22e13ade,20,56),(0x916d136bfbcdd8,21,29),(0x596ccd4d8e6288,22,29),(0xf826d8756087f3c,22,46),(0x479541ca60f5584,22,47),(0x5d5a511cb47818e,22,53),(0x7634306a7286b84,22,54),(0xf9494ba3a061fbc,24,35),(0x23a7bfc1f0beb6c,24,56),(0x107ff8081aa2210,25,25),(0xa2083ce9050e26,25,52),(0x3c2b5d5b6148b58,25,56),(0xacf3cd9b96d7118,26,44),(0x5851004cae4de20,29,29),(0x5d386b9b1ba44dc,29,31),(0x1041f34cef3f66ec,29,35),(0x18b7d2d90cfe4664,29,46),(0x4b881953976956e,29,47),(0x9439d9711d0cb9e,29,53),(0x11abf1358dbad184,29,55),(0xb1ae5dd30de0bde,30,56),(0x290eac3646b454a,32,44),(0x1904d7fbc024598,33,44),(0x17ee6669ef0e221e,34,46),(0x1c2d6038ef58b480,34,48),(0x78de9db4542154,35,41),(0x37ef032b143af3d6,35,46),(0x113c698250086432,35,48),(0x1a735b8c8cc9ae62,35,51),(0x107e5811e3378b98,36,46),(0x185f871be638956,38,56),(0x25540019a28f905,39,43),(0x190aa364c5dc5a,39,46),(0x1428dcc340501e1,39,47),(0x9ecdb0790305e4,39,53),(0x176e48a4366baf5,39,54),(0x4cfc48ef1a2599,39,55),(0x48ab0133671191,40,46),(0x84109f373ab727,40,47),(0xbc5f8186e1281d,40,48),(0x1019a082203bc49,41,44),(0x371ae34fd049bb,41,47),(0x44fbbf11189442,41,53),(0x3aec60b5c2071a,41,56),(0x30b2ce29895b76,42,53),(0xab5b0f83b151095,45,51),(0x217114f0cebc4ec,46,46),(0x14122b6a214c6314,46,56),(0x4e54c373585c2e2,49,54),(0x3094cdc354d873e,50,50),(0x5b6d41bfa46730e,50,55),(0x10da32f8f1ae3c8,51,52),(0x6df1e5f7fb58726,52,52),(0x57823e8dc7eaf3e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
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
theorem conclusion : AffineWireTree.Solves t1225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1225

namespace W113Vega13.C00.N1226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1eeb3,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1350201380132012d06]⟩,⟨2,7993,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1350201380132012d022402230a]⟩,⟨2,21888,0x1001010100120,[.raw 2 0x1f777df 12 0x135020138012f012c022408]⟩,⟨2,17451,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380a340a330530052f0420021b0219020d1413]⟩,⟨2,0x20a81,0x100100111200,[.raw 2 0x37df57f 17 0x12b020137023601320231012f0202030d]⟩,⟨2,35377,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020138013701360135012f012d0202020f]⟩,⟨2,3108,0x1001010101120,[.raw 2 0x1f7775f 12 0x135012f012c060138022404]⟩,⟨2,28527,0x102101111000,[.raw 2 0x37dd57f 13 0x1370132012f012b0209013102]⟩,⟨2,63796,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1320201380135012d06]⟩,⟨2,99381,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1320201380135012d022408]⟩,⟨2,32954,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,82373,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,64896,0x1000110101120,[.raw 2 0x1fd775f 12 0x135012f012c022408013802]⟩,⟨2,52034,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,39971,0x1001010120001,[.raw 2 0x1f777fd 14 0x134020138013601330132012b0a]⟩,⟨2,6610,0x1012010000111,[.raw 2 0x1df7fd5 13 0x1310201370132012f012b0209]⟩,⟨2,2680,0x111211000011,[.raw 2 0x3575ff5 27 0xa370a360f3514341e2f0f2d01273224101d041b02173717012c02]⟩,⟨2,3999,0x1011011000211,[.raw 2 0x1d75ff5 17 0x137023601320231012f0202030d012b02]⟩,⟨2,74897,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa36053405320a30052f0a2e021d0214060d1913012b02]⟩,⟨2,28371,0x110101021110,[.raw 2 0x35ddf57 14 0x138013601330132012b0a013402]⟩,⟨2,28389,0x110101010021,[.raw 2 0x35dddfd 12 0x1380224040135012f012c06]⟩,⟨2,12086,0x110101011021,[.raw 2 0x35ddd7d 12 0x138012f012c022408013502]⟩,⟨2,8591,0x110101011201,[.raw 2 0x35ddd7d 14 0x13801360132012d012b0a013502]⟩,⟨2,24224,0x112010000111,[.raw 2 0x35f7fd5 10 0x1380135012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1226.length) := [(8236,0,0),(16000,0,1),(16133,0,2),(16390,0,3),(16372,0,4),(16166,0,5),(16033,0,6),(16106,0,7),(15842,0,8),(15690,0,9),(16292,0,10),(16000,0,11),(16063,0,12),(0x14df80,0,51),(8321,1,1),(16261,1,2),(15956,1,3),(16030,1,4),(15874,1,5),(15795,1,6),(16510,1,7),(16262,1,8),(15926,1,9),(16020,1,10),(15648,1,11),(16145,1,12),(8197,2,2),(16061,2,3),(16005,2,4),(16131,2,5),(16052,2,6),(16307,2,7),(15985,2,8),(15853,2,9),(15949,2,10),(15959,2,11),(16110,2,12),(8246,3,3),(16388,3,4),(16062,3,5),(16071,3,6),(15944,3,7),(16070,3,8),(15772,3,9),(16348,3,10),(16062,3,11),(0x87d33,3,12),(44453,3,39),(0x1f78b,3,40),(0x38b1ef,3,44),(0xe3c01,3,49),(0x62981,3,51),(0x28325b,3,52),(8137,4,4),(16092,4,5),(16103,4,6),(16066,4,7),(16036,4,8),(16016,4,9),(16316,4,10),(16074,4,11),(16117,4,12),(8340,5,5),(16155,5,6),(16012,5,7),(15468,5,8),(16388,5,9),(16052,5,10),(16246,5,11),(16245,5,12),(8179,6,6),(15927,6,7),(16297,6,8),(16231,6,9),(16013,6,10),(16481,6,11),(16042,6,12),(8173,7,7),(16042,7,8),(15932,7,9),(16040,7,10),(15836,7,11),(16095,7,12),(8546,8,8),(16146,8,9),(16096,8,10),(16298,8,11),(15953,8,12),(8432,9,9),(16010,9,10),(16412,9,11),(16277,9,12),(97597,9,44),(8206,10,10),(15992,10,11),(16093,10,12),(8287,11,11),(16107,11,12),(0x16cc97,11,44),(8080,12,12),(0xbb5d2,12,47),(0x30563,12,48),(94404,12,56),(14112,18,44),(0x1d5ed,18,46),(64376,18,51),(16246,22,51),(23467,26,44),(2697,29,40),(65669,34,38),(0xc3e8d,34,44),(0xc82d8,34,48),(0x93675,35,45),(0xa49c9,35,46),(0x2f003f,35,49),(0x176d92,35,51),(0x10f149,35,52),(0x26167,35,56),(21316,36,38),(0x221385,36,45),(0x3c0b9e,36,46),(0x8efdc,36,47),(0xf3b05,36,48),(0x85e99,36,49),(0x1c8b4,36,54),(56494,37,47),(18321,39,45),(14069,39,46),(50836,39,53),(8236,40,46),(8834,40,47),(0xe8e02,43,44),(73909,44,52),(0xe5bf6,44,53),(0x337cb,45,45),(0x4aedd,45,51),(0xfcd44,45,53),(0x54c07,46,53),(0x86760,47,51),(33816,47,54),(57661,48,52),(1560,49,51),(0x7236e,49,54),(0x2ad6f,50,50),(0x5c1be,50,52),(0x35525,50,53),(0x5e355,51,56),(0xd9d07,52,52),(99801,53,53),(0xc9dce,53,54),(8674,54,54),(0x26cb8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d5c0,![0,2,0,1,2,-2,-2,-1,-1,-1,-1,4,3]),(285,![6,-9,40,-6,-23,8,26,9,-4,-38,-38,23,-9]),(612,![19,-19,-1,15,12,28,-2,-6,-40,-7,8,-3,4]),(602,![16,-34,-9,40,18,-24,12,-25,38,-32,25,19,-13])]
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
theorem conclusion : AffineWireTree.Solves t1226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1226

namespace W113Vega13.C00.N1228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xe7661e8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x117696e7,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a340a330a30052f0a230420041d020e0f11]⟩,⟨2,0x3050803,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0xd332efd,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x7fdc02d,0x102101111000,[.raw 2 0x37dd57f 8 0x136020604013102]⟩,⟨2,0x377da03,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1228.length) := [(37070,0,0),(75333,0,1),(74583,0,2),(73717,0,3),(74922,0,4),(74957,0,5),(74766,0,6),(74586,0,7),(74455,0,8),(74227,0,9),(74165,0,10),(74689,0,11),(74980,0,12),(37104,1,1),(74860,1,2),(74480,1,3),(74255,1,4),(75376,1,5),(73981,1,6),(74967,1,7),(75290,1,8),(74624,1,9),(75778,1,10),(73536,1,11),(73459,1,12),(37481,2,2),(74260,2,3),(74089,2,4),(75246,2,5),(74569,2,6),(74398,2,7),(75574,2,8),(75059,2,9),(75534,2,10),(73588,2,11),(73766,2,12),(36207,3,3),(75101,3,4),(76656,3,5),(75381,3,6),(74406,3,7),(74660,3,8),(74869,3,9),(76194,3,10),(72546,3,11),(73648,3,12),(52647,3,40),(0x25c2f2b3,3,45),(0x3d30538f,3,54),(37645,4,4),(74383,4,5),(74380,4,6),(75450,4,7),(73703,4,8),(73967,4,9),(73499,4,10),(75983,4,11),(75284,4,12),(35850,5,5),(75415,5,6),(74244,5,7),(75079,5,8),(74744,5,9),(72408,5,10),(77374,5,11),(76676,5,12),(36716,6,6),(75316,6,7),(74323,6,8),(75115,6,9),(74919,6,10),(74955,6,11),(73544,6,12),(0xf440a61,6,50),(37083,7,7),(74365,7,8),(74414,7,9),(74529,7,10),(75011,7,11),(75536,7,12),(37437,8,8),(75423,8,9),(75716,8,10),(73466,8,11),(74192,8,12),(37779,9,9),(75050,9,10),(74218,9,11),(74365,9,12),(36173,10,10),(77006,10,11),(75787,10,12),(36038,11,11),(73675,11,12),(36489,12,12),(0x27a7f5f8,12,46),(0x1101fc3,13,29),(0xf73e182,13,44),(0x97745dc,17,44),(0x1091512,18,44),(0x8438ddb,18,50),(0x153e55bf,18,51),(0x2171bc2d,24,36),(0xd67e807,25,44),(0x14ceb1ba,26,44),(0x17ab13ad,28,44),(0x4439fd4a,29,35),(0x541c5f62,29,36),(0x485d5c,29,40),(0x3e00199b,29,47),(0x39a87df8,29,48),(0x134b15f9,29,51),(0x3461b7ff,29,54),(0x2d29f3e7,31,36),(0x1087ca,31,39),(0x9cac0b7,32,44),(0x11f95efa,32,49),(0x1ac3b8c,32,50),(0x1f5c3f9b,32,51),(0x2224d073,32,55),(0xb8c6a0,33,40),(0x1d5948cc,33,44),(0x305ee3c,35,40),(0x17e7630ca,35,50),(0x123be52fb,35,51),(0xb9848036,35,55),(0x68b60166,36,45),(0xe11efae5,36,46),(0x4b5ad787,36,47),(0x9c081428,36,48),(0x5a3531f7,36,50),(0x18394928,36,51),(0x3e58e24d,36,53),(0x31dcf46a,36,54),(0xeb3429,38,55),(0x3c4512a,39,45),(0x398732d,39,48),(0x2c635b6,39,50),(0x2cb2974,39,51),(0x323f3d2,40,47),(0x5c14b21,40,48),(0x36b4e22,40,54),(0x14609f5,42,46),(0x2809d94,42,50),(0x3293d7f0,43,50),(0xcd2f04,43,55),(0x27c81c81,44,47),(0x388e3ef3,44,48),(0x6af9696a,44,54),(0x37e940c,45,45),(0xca26b91,45,47),(0x17186dd0,45,50),(0x1e573c70,45,55),(0xafe1104,46,49),(0x31593fa4,46,52),(0x66833c86,46,54),(0x1b1e6eaf,46,55),(0x227a423c,47,55),(0x7765f53e,48,54),(0xba8b66eb,48,55),(0x4369c9dd,49,55),(0x24fcff92,51,54),(0x4e03b7f0,51,55),(0x2addb13e,53,55),(0xac393d0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7efc0,![14,-2,12,32,-3,-40,-5,-4,3,4,-22,33,15]),(0x124de0,![2,-13,-28,-19,40,12,-9,11,-31,-19,5,10,13]),(0x142727,![4,-10,-14,15,0,-14,-10,12,16,-4,-37,40,-8]),(0x771af,![30,-40,1,-8,26,0,-16,-6,-30,14,19,-1,12]),(0x4560b,![33,40,24,-11,-11,-7,-40,3,-11,-30,7,-22,7]),(0xbfaeb,![19,-15,-29,1,40,-4,0,7,-29,-29,-18,28,14]),(0x395c8,![23,-38,-16,-8,13,33,-13,12,-3,-3,40,-34,-32]),(0x8f0a4,![16,19,10,-27,12,-9,24,-13,-14,-14,14,-40,34]),(63130,![18,9,-16,-2,40,1,-21,-19,-31,-12,14,9,7]),(0x3a509,![20,1,1,40,-1,-40,20,-4,6,-7,-18,28,35]),(0xabe67,![14,9,18,24,-23,3,-40,19,-15,-2,1,0,-7])]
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
theorem conclusion : AffineWireTree.Solves t1228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1228

namespace W113Vega13.C00.N1229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,41674,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x24522,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,10966,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201370135012f020008]⟩,⟨2,18994,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c021e3719341933232f142304200a1d021b061a0a19080d4117]⟩,⟨2,0x40efb,0x1001010100210,[.raw 2 0x1f777f7 12 0x135020137012f012c020008]⟩,⟨2,98303,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x134020133020604]⟩,⟨2,0x1fe70,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x20f9a,0x102101111000,[.raw 2 0x37dd57f 8 0x136020604013102]⟩,⟨2,4793,0x110101021110,[.raw 2 0x35ddf57 12 0x137012f012c020108013402]⟩,⟨2,0x1bb1d,0x110120001110,[.raw 2 0x35dff57 8 0x133020134020604]⟩,⟨2,25884,0x110101011201,[.raw 2 0x35ddd7d 12 0x137012f012c020008013502]⟩,⟨2,5461,0x110100121100,[.raw 2 0x35df75f 27 0x5360531052e052d052c052b0a230420021d0210020d1417013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1229.length) := [(881,0,0),(2816,0,1),(2957,0,2),(2845,0,3),(1904,0,4),(2307,0,5),(1940,0,6),(2576,0,7),(2753,0,8),(3085,0,9),(2106,0,10),(2903,0,11),(1914,0,12),(32696,0,40),(1778,1,1),(981,1,2),(2145,1,3),(3816,1,4),(2541,1,5),(2820,1,6),(2210,1,7),(2347,1,8),(2441,1,9),(2272,1,10),(1647,1,11),(3768,1,12),(1697,2,2),(2528,2,3),(2217,2,4),(2498,2,5),(2987,2,6),(2315,2,7),(2258,2,8),(1760,2,9),(3023,2,10),(3254,2,11),(2113,2,12),(1126,3,3),(2967,3,4),(2350,3,5),(3131,3,6),(2219,3,7),(1923,3,8),(1763,3,9),(2965,3,10),(2680,3,11),(3101,3,12),(0x99c6a5,3,36),(0x19766,3,40),(1633,4,4),(1767,4,5),(2412,4,6),(1802,4,7),(2119,4,8),(2825,4,9),(1738,4,10),(3173,4,11),(2508,4,12),(1405,5,5),(1875,5,6),(2953,5,7),(2960,5,8),(3118,5,9),(2237,5,10),(2042,5,11),(2115,5,12),(1290,6,6),(1984,6,7),(2667,6,8),(2555,6,9),(1960,6,10),(3537,6,11),(1766,6,12),(1584,7,7),(3103,7,8),(2909,7,9),(2552,7,10),(1775,7,11),(2276,7,12),(1322,8,8),(2144,8,9),(3217,8,10),(1398,8,11),(3105,8,12),(1205,9,9),(2907,9,10),(1162,9,11),(3317,9,12),(1036,10,10),(3209,10,11),(1408,10,12),(1777,11,11),(2663,11,12),(818,12,12),(0x14c93a,12,47),(0x17bf22,12,48),(0x12afdd,12,50),(0x3301a5,12,51),(0x2e24e,12,54),(0xbe3ba,12,55),(43816,14,47),(0x1a6b6,15,44),(4728,18,40),(0x6dded,18,44),(0x2cf73,18,47),(0x65693,18,51),(0x25702,19,44),(4577,22,40),(0x342ea,22,51),(1718,25,40),(0x20333,27,44),(92434,28,44),(23749,29,40),(0x196c8,29,47),(78077,32,44),(68341,35,40),(0x2fc0c6,35,45),(13258,35,46),(0x133c4e,35,49),(0x59a2db,35,50),(0x271801,35,51),(19643,35,55),(0x376c7f,36,45),(0x868ae,36,46),(0x126fa7,36,47),(0x225248,36,48),(0xc6d38,36,49),(0x156075,36,50),(0x8aafb,36,51),(0x102124,36,54),(0x730ed6,36,55),(41692,39,45),(18889,39,47),(1174,39,48),(31697,39,49),(14525,39,50),(45466,39,55),(4164,40,44),(42085,40,48),(25644,40,50),(20914,40,52),(0x214fc,43,44),(0x166c87,44,45),(0x3072b,44,55),(0x155a49,45,47),(88332,45,51),(0x513db,45,53),(0x7f362,45,54),(0x6e56f,46,52),(0x12a8b0,47,48),(0xd573e,47,51),(0xcc19b,47,54),(0x175eb7,47,55),(0x855e6,48,54),(76757,49,53),(0x1eaa7,49,54),(0x33d21,50,50),(0xdf79f,50,53),(0x12b97d,50,54),(0x174809,51,54),(0x10768b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2274,![0,2,-1,1,3,-3,-1,-3,0,0,0,4,2]),(603,![21,-22,-5,-23,18,8,26,0,-26,-27,28,-13,40]),(0x1c276,![1,-1,1,1,2,-2,2,-3,-2,-2,0,4,0]),(481,![5,-9,15,11,22,-22,23,-27,-18,-25,0,40,-1]),(123,![10,40,-31,5,28,-13,-8,-7,10,-14,-3,-9,11]),(2027,![5,-5,-5,-3,21,13,-19,-2,-40,14,2,-3,7]),(741,![5,6,-4,-1,2,23,-5,16,-22,-8,28,-40,4]),(958,![40,-8,-13,0,26,-9,11,-12,4,-33,3,0,-7]),(1013,![9,-40,32,0,-30,5,-5,12,7,-16,21,11,-21])]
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
theorem conclusion : AffineWireTree.Solves t1229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1229

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1229 : AffineWireTree.Solves t1229 goal := N1229.conclusion
theorem solve1228 : AffineWireTree.Solves t1228 goal := N1228.conclusion
theorem solve1227 : AffineWireTree.Solves t1227 goal := AffineWireTree.combine t1227 l1227 goal solve1228 solve1229
theorem solve1226 : AffineWireTree.Solves t1226 goal := N1226.conclusion
theorem solve1225 : AffineWireTree.Solves t1225 goal := N1225.conclusion
theorem solve1224 : AffineWireTree.Solves t1224 goal := AffineWireTree.combine t1224 l1224 goal solve1225 solve1226
theorem solve1223 : AffineWireTree.Solves t1223 goal := N1223.conclusion
theorem solve1222 : AffineWireTree.Solves t1222 goal := AffineWireTree.combine t1222 l1222 goal solve1223 solve1224
theorem solve1221 : AffineWireTree.Solves t1221 goal := AffineWireTree.combine t1221 l1221 goal solve1222 solve1227
theorem solve1220 : AffineWireTree.Solves t1220 goal := N1220.conclusion
theorem solve1219 : AffineWireTree.Solves t1219 goal := N1219.conclusion
theorem solve1218 : AffineWireTree.Solves t1218 goal := AffineWireTree.combine t1218 l1218 goal solve1219 solve1220
theorem solve1217 : AffineWireTree.Solves t1217 goal := N1217.conclusion
theorem solve1216 : AffineWireTree.Solves t1216 goal := AffineWireTree.combine t1216 l1216 goal solve1217 solve1218
theorem solve1215 : AffineWireTree.Solves t1215 goal := N1215.conclusion
theorem solve1214 : AffineWireTree.Solves t1214 goal := N1214.conclusion
theorem solve1213 : AffineWireTree.Solves t1213 goal := N1213.conclusion
theorem solve1212 : AffineWireTree.Solves t1212 goal := N1212.conclusion
theorem solve1211 : AffineWireTree.Solves t1211 goal := AffineWireTree.combine t1211 l1211 goal solve1212 solve1213
theorem solve1210 : AffineWireTree.Solves t1210 goal := AffineWireTree.combine t1210 l1210 goal solve1211 solve1214
theorem solve1209 : AffineWireTree.Solves t1209 goal := AffineWireTree.combine t1209 l1209 goal solve1210 solve1215
theorem solve1208 : AffineWireTree.Solves t1208 goal := N1208.conclusion
theorem solve1207 : AffineWireTree.Solves t1207 goal := AffineWireTree.combine t1207 l1207 goal solve1208 solve1209
theorem solve1206 : AffineWireTree.Solves t1206 goal := AffineWireTree.combine t1206 l1206 goal solve1207 solve1216
theorem solve1205 : AffineWireTree.Solves t1205 goal := N1205.conclusion
theorem solve1204 : AffineWireTree.Solves t1204 goal := AffineWireTree.combine t1204 l1204 goal solve1205 solve1206
theorem solve1203 : AffineWireTree.Solves t1203 goal := N1203.conclusion
theorem solve1202 : AffineWireTree.Solves t1202 goal := N1202.conclusion
theorem solve1201 : AffineWireTree.Solves t1201 goal := AffineWireTree.combine t1201 l1201 goal solve1202 solve1203
theorem solve1200 : AffineWireTree.Solves t1200 goal := N1200.conclusion
theorem solve1199 : AffineWireTree.Solves t1199 goal := AffineWireTree.combine t1199 l1199 goal solve1200 solve1201
theorem solve1198 : AffineWireTree.Solves t1198 goal := N1198.conclusion
theorem solve1197 : AffineWireTree.Solves t1197 goal := AffineWireTree.combine t1197 l1197 goal solve1198 solve1199
theorem solve1196 : AffineWireTree.Solves t1196 goal := AffineWireTree.combine t1196 l1196 goal solve1197 solve1204
theorem solve1195 : AffineWireTree.Solves t1195 goal := N1195.conclusion
theorem solve1194 : AffineWireTree.Solves t1194 goal := N1194.conclusion
theorem solve1193 : AffineWireTree.Solves t1193 goal := N1193.conclusion
theorem solve1192 : AffineWireTree.Solves t1192 goal := AffineWireTree.combine t1192 l1192 goal solve1193 solve1194
theorem solve1191 : AffineWireTree.Solves t1191 goal := AffineWireTree.combine t1191 l1191 goal solve1192 solve1195
theorem solve1190 : AffineWireTree.Solves t1190 goal := N1190.conclusion
theorem solve1189 : AffineWireTree.Solves t1189 goal := AffineWireTree.combine t1189 l1189 goal solve1190 solve1191
theorem solve1188 : AffineWireTree.Solves t1188 goal := N1188.conclusion
theorem solve1187 : AffineWireTree.Solves t1187 goal := N1187.conclusion
theorem solve1186 : AffineWireTree.Solves t1186 goal := AffineWireTree.combine t1186 l1186 goal solve1187 solve1188
theorem solve1185 : AffineWireTree.Solves t1185 goal := N1185.conclusion
theorem solve1184 : AffineWireTree.Solves t1184 goal := AffineWireTree.combine t1184 l1184 goal solve1185 solve1186
theorem solve1183 : AffineWireTree.Solves t1183 goal := N1183.conclusion
theorem solve1182 : AffineWireTree.Solves t1182 goal := N1182.conclusion
theorem solve1181 : AffineWireTree.Solves t1181 goal := AffineWireTree.combine t1181 l1181 goal solve1182 solve1183
theorem solve1180 : AffineWireTree.Solves t1180 goal := N1180.conclusion
theorem solve1179 : AffineWireTree.Solves t1179 goal := AffineWireTree.combine t1179 l1179 goal solve1180 solve1181
theorem solve1178 : AffineWireTree.Solves t1178 goal := N1178.conclusion
theorem solve1177 : AffineWireTree.Solves t1177 goal := AffineWireTree.combine t1177 l1177 goal solve1178 solve1179
theorem solve1176 : AffineWireTree.Solves t1176 goal := AffineWireTree.combine t1176 l1176 goal solve1177 solve1184
theorem solve1175 : AffineWireTree.Solves t1175 goal := AffineWireTree.combine t1175 l1175 goal solve1176 solve1189
theorem solve1174 : AffineWireTree.Solves t1174 goal := AffineWireTree.combine t1174 l1174 goal solve1175 solve1196
theorem solve1173 : AffineWireTree.Solves t1173 goal := AffineWireTree.combine t1173 l1173 goal solve1174 solve1221
theorem solve1172 : AffineWireTree.Solves t1172 goal := N1172.conclusion
theorem solve1171 : AffineWireTree.Solves t1171 goal := N1171.conclusion
theorem solve1170 : AffineWireTree.Solves t1170 goal := AffineWireTree.combine t1170 l1170 goal solve1171 solve1172
theorem solve1169 : AffineWireTree.Solves t1169 goal := N1169.conclusion
theorem solve1168 : AffineWireTree.Solves t1168 goal := N1168.conclusion
theorem solve1167 : AffineWireTree.Solves t1167 goal := AffineWireTree.combine t1167 l1167 goal solve1168 solve1169
theorem solve1166 : AffineWireTree.Solves t1166 goal := N1166.conclusion
theorem solve1165 : AffineWireTree.Solves t1165 goal := N1165.conclusion
theorem solve1164 : AffineWireTree.Solves t1164 goal := AffineWireTree.combine t1164 l1164 goal solve1165 solve1166
theorem solve1163 : AffineWireTree.Solves t1163 goal := N1163.conclusion
theorem solve1162 : AffineWireTree.Solves t1162 goal := AffineWireTree.combine t1162 l1162 goal solve1163 solve1164
theorem solve1161 : AffineWireTree.Solves t1161 goal := AffineWireTree.combine t1161 l1161 goal solve1162 solve1167
theorem solve1160 : AffineWireTree.Solves t1160 goal := AffineWireTree.combine t1160 l1160 goal solve1161 solve1170
theorem solve1159 : AffineWireTree.Solves t1159 goal := N1159.conclusion
theorem solve1158 : AffineWireTree.Solves t1158 goal := N1158.conclusion
theorem solve1157 : AffineWireTree.Solves t1157 goal := N1157.conclusion
theorem solve1156 : AffineWireTree.Solves t1156 goal := AffineWireTree.combine t1156 l1156 goal solve1157 solve1158
theorem solve1155 : AffineWireTree.Solves t1155 goal := AffineWireTree.combine t1155 l1155 goal solve1156 solve1159
theorem solve1154 : AffineWireTree.Solves t1154 goal := AffineWireTree.combine t1154 l1154 goal solve1155 solve1160
theorem solve1153 : AffineWireTree.Solves t1153 goal := N1153.conclusion
theorem solve1152 : AffineWireTree.Solves t1152 goal := AffineWireTree.combine t1152 l1152 goal solve1153 solve1154
theorem solve1151 : AffineWireTree.Solves t1151 goal := AffineWireTree.combine t1151 l1151 goal solve1152 solve1173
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v1082 : Valid t1082 x := by
      refine push_valid 38 t4 ⟨negLinear l4, true⟩ x v4 ?_
      change 0 < evalLinear (negLinear l4) x
      rw [evalLinear_neg, e4]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1082 : evalLinear l1082 x = signedMass w 4819 := eval_mask w 4819 l1082 (by decide +kernel)
    have v1083 : Valid t1083 x := by
      refine push_valid 38 t1082 ⟨l1082, false⟩ x v1082 ?_
      change 0 ≤ evalLinear l1082 x
      rw [e1082]
      exact hpos 4819 (by decide)
    have e1083 : evalLinear l1083 x = signedMass w 5767 := eval_mask w 5767 l1083 (by decide +kernel)
    have v1084 : Valid t1084 x := by
      refine push_valid 38 t1083 ⟨l1083, false⟩ x v1083 ?_
      change 0 ≤ evalLinear l1083 x
      rw [e1083]
      exact hpos 5767 (by decide)
    have e1084 : evalLinear l1084 x = signedMass w 3207 := eval_mask w 3207 l1084 (by decide +kernel)
    have v1150 : Valid t1150 x := by
      refine push_valid 38 t1084 ⟨negLinear l1084, true⟩ x v1084 ?_
      change 0 < evalLinear (negLinear l1084) x
      rw [evalLinear_neg, e1084]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e1150 : evalLinear l1150 x = signedMass w 3470 := eval_mask w 3470 l1150 (by decide +kernel)
    have v1151 : Valid t1151 x := by
      refine push_valid 38 t1150 ⟨l1150, false⟩ x v1150 ?_
      change 0 ≤ evalLinear l1150 x
      rw [e1150]
      exact hpos 3470 (by decide)
    exact solve1151 x (fun j => hw.nonneg _) (weights_mass w hw) v1151
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
