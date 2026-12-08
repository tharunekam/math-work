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
def t1230 := AffineClosure.negative t1150 l1150
def l1230 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,-1]
def t1231 := AffineClosure.positive t1230 l1230
def l1231 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1232 := AffineClosure.positive t1231 l1231
def t1233 := AffineClosure.negative t1231 l1231
def l1233 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1234 := AffineClosure.positive t1233 l1233
def l1234 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t1235 := AffineClosure.positive t1234 l1234
def t1236 := AffineClosure.negative t1234 l1234
def l1236 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1237 := AffineClosure.positive t1236 l1236
def l1237 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1238 := AffineClosure.positive t1237 l1237
def t1239 := AffineClosure.negative t1237 l1237
def t1240 := AffineClosure.negative t1236 l1236
def t1241 := AffineClosure.negative t1233 l1233
def l1241 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1242 := AffineClosure.positive t1241 l1241
def t1243 := AffineClosure.negative t1241 l1241
def l1243 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1244 := AffineClosure.positive t1243 l1243
def t1245 := AffineClosure.negative t1243 l1243
def t1246 := AffineClosure.negative t1230 l1230
def l1246 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t1247 := AffineClosure.positive t1246 l1246
def l1247 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1248 := AffineClosure.positive t1247 l1247
def t1249 := AffineClosure.negative t1247 l1247
def l1249 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1250 := AffineClosure.positive t1249 l1249
def l1250 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1251 := AffineClosure.positive t1250 l1250
def l1251 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1252 := AffineClosure.positive t1251 l1251
def t1253 := AffineClosure.negative t1251 l1251
def t1254 := AffineClosure.negative t1250 l1250
def l1254 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1255 := AffineClosure.positive t1254 l1254
def l1255 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1256 := AffineClosure.positive t1255 l1255
def t1257 := AffineClosure.negative t1255 l1255
def l1257 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1258 := AffineClosure.positive t1257 l1257
def t1259 := AffineClosure.negative t1257 l1257
def t1260 := AffineClosure.negative t1254 l1254
def l1260 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1261 := AffineClosure.positive t1260 l1260
def t1262 := AffineClosure.negative t1260 l1260
def t1263 := AffineClosure.negative t1249 l1249
def l1263 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1264 := AffineClosure.positive t1263 l1263
def l1264 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1265 := AffineClosure.positive t1264 l1264
def l1265 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1266 := AffineClosure.positive t1265 l1265
def t1267 := AffineClosure.negative t1265 l1265
def l1267 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1268 := AffineClosure.positive t1267 l1267
def t1269 := AffineClosure.negative t1267 l1267
def t1270 := AffineClosure.negative t1264 l1264
def t1271 := AffineClosure.negative t1263 l1263
def t1272 := AffineClosure.negative t1246 l1246
def l1272 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1273 := AffineClosure.positive t1272 l1272
def l1273 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1274 := AffineClosure.positive t1273 l1273
def t1275 := AffineClosure.negative t1273 l1273
def l1275 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1276 := AffineClosure.positive t1275 l1275
def t1277 := AffineClosure.negative t1275 l1275
def t1278 := AffineClosure.negative t1272 l1272
def l1278 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1279 := AffineClosure.positive t1278 l1278
def l1279 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1280 := AffineClosure.positive t1279 l1279
def t1281 := AffineClosure.negative t1279 l1279
def l1281 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1282 := AffineClosure.positive t1281 l1281
def l1282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1283 := AffineClosure.positive t1282 l1282
def t1284 := AffineClosure.negative t1282 l1282
def t1285 := AffineClosure.negative t1281 l1281
def l1285 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1286 := AffineClosure.positive t1285 l1285
def t1287 := AffineClosure.negative t1285 l1285
def t1288 := AffineClosure.negative t1278 l1278
def l1288 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1289 := AffineClosure.positive t1288 l1288
def t1290 := AffineClosure.negative t1288 l1288
def l1290 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1291 := AffineClosure.positive t1290 l1290
def t1292 := AffineClosure.negative t1290 l1290
def l1292 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t1293 := AffineClosure.positive t1292 l1292
def l1293 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1294 := AffineClosure.positive t1293 l1293
def t1295 := AffineClosure.negative t1293 l1293
def l1295 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1296 := AffineClosure.positive t1295 l1295
def t1297 := AffineClosure.negative t1295 l1295
def l1297 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1298 := AffineClosure.positive t1297 l1297
def t1299 := AffineClosure.negative t1297 l1297
def l1299 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1300 := AffineClosure.positive t1299 l1299
def t1301 := AffineClosure.negative t1299 l1299
def t1302 := AffineClosure.negative t1292 l1292
end W113Vega13.C00

namespace W113Vega13.C00.N1232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x744be2e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x6226104,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x79038fb,0x1001011020011,[.raw 2 0x1f75ff5 27 0x1300205350534142e052d0f2b0a220620021d0410040e040d2817]⟩,⟨2,0x15a347a9,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x10c11dcc,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x3f0c5e,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1232.length) := [(0x56998,0,0),(0xad4ba,0,1),(0xad36f,0,2),(0xad30b,0,3),(0xad406,0,4),(0xad4b5,0,5),(0xad51d,0,6),(0xad4ff,0,7),(0xad4b8,0,8),(0xad5b6,0,9),(0xad1af,0,10),(0xad254,0,11),(0xad3e9,0,12),(0x56ab3,1,1),(0xad5f3,1,2),(0xad51f,1,3),(0xad36e,1,4),(0xad5b1,1,5),(0xad4d9,1,6),(0xad331,1,7),(0xad51e,1,8),(0xad4ba,1,9),(0xad2a9,1,10),(0xad024,1,11),(0xacfdb,1,12),(0xc945a0b,1,29),(0x584ac5c,1,39),(0x623ee488,1,45),(0x569b3,2,2),(0xad310,2,3),(0xad363,2,4),(0xad4a4,2,5),(0xad68b,2,6),(0xad5d6,2,7),(0xad568,2,8),(0xad65c,2,9),(0xacf98,2,10),(0xad17f,2,11),(0xad347,2,12),(0x569d8,3,3),(0xad475,3,4),(0xad2e8,3,5),(0xad3d5,3,6),(0xad544,3,7),(0xad3bc,3,8),(0xad38e,3,9),(0xad30c,3,10),(0xad519,3,11),(0xad5b5,3,12),(0x6b0b6a0e,3,36),(0x600de5ba,3,47),(0x56b03,4,4),(0xad239,4,5),(0xad09d,4,6),(0xad335,4,7),(0xad1f6,4,8),(0xad0fc,4,9),(0xad74b,4,10),(0xad708,4,11),(0xad5f5,4,12),(0x56b56,5,5),(0xad6cf,5,6),(0xad4de,5,7),(0xad590,5,8),(0xad6be,5,9),(0xad0c6,5,10),(0xacf71,5,11),(0xad06f,5,12),(0x56c10,6,6),(0xad38b,6,7),(0xad693,6,8),(0xad803,6,9),(0xad040,6,10),(0xace39,6,11),(0xacf13,6,12),(0x56936,7,7),(0xad3e1,7,8),(0xad379,7,9),(0xad5ce,7,10),(0xad2c9,7,11),(0xad1a1,7,12),(0xa4402a4,7,53),(0x56ad7,8,8),(0xad66d,8,9),(0xad153,8,10),(0xad058,8,11),(0xad0e7,8,12),(0x56bf1,9,9),(0xad01b,9,10),(0xace16,9,11),(0xacf03,9,12),(0x56b6e,10,10),(0xadbab,10,11),(0xadae6,10,12),(0x602a0a08,10,52),(0x56ee3,11,11),(0xadb47,11,12),(0x56c5b,12,12),(0x811427,13,29),(0xf9515f7,13,36),(0x23a72c2a,13,53),(0x12c9da5,15,52),(0x11d6c0,15,53),(0x29755167,16,49),(0x12879771,16,53),(0x10731697,18,49),(0x8368684,18,52),(0x4e9856c,20,49),(0xa3fb73b,23,49),(0x14a91ba8,23,52),(0x67acd55,25,29),(0x5e61c6,25,39),(0xfcec82e,25,48),(0x1bc6c507,25,53),(0x668ec92,26,29),(0xc17fc7a,26,53),(0xcb3772,27,29),(0x96c501,27,39),(0x809d705,28,49),(0x374e2db,29,29),(0x18813cf,29,30),(0x39f8be4,29,32),(0x7de50c9,29,35),(0x308a11c,29,43),(0x26f2c482,29,47),(0x790d2c,29,48),(0xdba7eb2,29,52),(0x8dec3c2,30,53),(0xaf285b,31,39),(0x1d6bc38e,31,45),(0x680d5a2,31,47),(0x57d38a36,32,36),(0x873a63d,32,52),(0x8b84fd6,33,47),(0x95f00ae,33,52),(0x9b83646c,34,48),(0x8439c39,35,39),(0x1a0fb47f,35,45),(0x1ab1d75b,35,48),(0x5af4f04a,35,50),(0x69570a19,35,53),(0xc5c4274,36,43),(0x118df9f8,36,44),(0xd8969864,36,46),(0x180f6c768,36,48),(0xc1f2ff51,36,52),(0x40a94d8,38,47),(0x366d85a,38,52),(0x42d2454,39,43),(0x38c10f2,39,46),(0x256faf3,39,48),(0x118d019,39,49),(0x10d36d1,40,49),(0x41810a,42,48),(0x53eddd,42,52),(0x691a498,43,45),(0x61cdfcab,43,53),(0x4a089bd7,44,47),(0x372635cd,44,52),(0x1c7f01ee,45,49),(0x8575f5c,45,52),(0x6b06572c,46,51),(0x23fd967c,46,53),(0x899c81b5,47,48),(0x1d09af05,47,50),(0x2173c790,49,50),(0xb68d8d7,49,53),(0x1040a20,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x15ae28e,![2,-1,3,-1,-4,2,4,-1,2,4,-3,-4,-3]),(0x38fbf,![17,-9,26,-6,-39,23,38,-11,22,38,-28,-40,-35]),(0x450f42e,![0,1,-1,-2,0,-1,1,2,0,1,-4,1,2]),(0x2683f,![4,-14,15,16,-1,6,-8,-20,-4,-8,40,-9,-17]),(0x8c192,![15,0,38,27,-15,-40,9,-28,14,9,-37,4,3]),(0x7755c,![3,-33,1,3,-4,-16,-15,-16,-11,-15,31,40,27]),(0x1c7c170,![0,1,0,2,0,-4,-1,-1,0,-1,-1,3,4]),(0x72c3f,![27,-38,37,13,-31,-2,-1,-40,2,-1,21,10,-15])]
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
theorem conclusion : AffineWireTree.Solves t1232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1232

namespace W113Vega13.C00.N1235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,83925,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2f3e4,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0202de3701e1357d2f01290e280527641f01be1d641b321806d215]⟩,⟨2,0x5c69e,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020a350a3405311430052f052e0a2d1e230220041d040d1917]⟩,⟨2,34479,0x102101111000,[.raw 2 0x37dd57f 17 0x135013401330132012f012b020d013102]⟩,⟨2,45693,0x1001002111001,[.raw 2 0x1f7f57d 10 0x133012f012c06013502]⟩,⟨2,0x406be,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1330205370f3505340a2f0a2e052d052b1422061e021d041a08102d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1235.length) := [(4194,0,0),(8352,0,1),(8498,0,2),(8472,0,3),(8245,0,4),(8421,0,5),(8411,0,6),(8314,0,7),(8509,0,8),(8488,0,9),(8248,0,10),(8292,0,11),(8363,0,12),(4195,1,1),(8358,1,2),(8432,1,3),(8409,1,4),(8423,1,5),(8305,1,6),(8370,1,7),(8397,1,8),(8340,1,9),(8390,1,10),(8418,1,11),(8405,1,12),(0x7f1ce,1,52),(4286,2,2),(8404,2,3),(8211,2,4),(8316,2,5),(8429,2,6),(8260,2,7),(8603,2,8),(8489,2,9),(8220,2,10),(8262,2,11),(8191,2,12),(3908,3,3),(8425,3,4),(8325,3,5),(8469,3,6),(8400,3,7),(8328,3,8),(8317,3,9),(8672,3,10),(8258,3,11),(8169,3,12),(0x84a7b,3,35),(0x3f3ee9,3,49),(0x32a9d9,3,51),(4346,4,4),(8486,4,5),(8228,4,6),(8455,4,7),(8116,4,8),(8197,4,9),(8583,4,10),(8563,4,11),(8608,4,12),(4180,5,5),(8372,5,6),(8408,5,7),(8272,5,8),(8352,5,9),(8417,5,10),(8397,5,11),(8423,5,12),(4250,6,6),(8379,6,7),(8522,6,8),(8521,6,9),(8273,6,10),(8323,6,11),(8326,6,12),(4226,7,7),(8331,7,8),(8337,7,9),(8470,7,10),(8480,7,11),(8467,7,12),(4287,8,8),(8565,8,9),(8213,8,10),(8199,8,11),(8186,8,12),(4271,9,9),(8276,9,10),(8250,9,11),(8234,9,12),(4196,10,10),(8598,10,11),(8669,10,12),(0x23ae83,10,47),(0x14d107,10,49),(4248,11,11),(8485,11,12),(4235,12,12),(0x238c5c,12,49),(0x496a0,13,46),(0x4c27c,13,47),(0x75269,13,52),(0x1a4b6,13,55),(0x8ddc3,14,55),(25352,16,46),(193,16,52),(0x5e8e1,20,46),(0x62cf8,20,52),(0x3c21c,22,52),(0xe00df,25,47),(0x1b29d,26,52),(0xa8b57,29,35),(34215,29,36),(0xbd48f,29,43),(10216,29,45),(0x570d7,29,46),(0xa4af2,29,47),(0xa1253,29,48),(0x43c55,29,51),(0x2f31f,29,52),(0x2e726,32,45),(0xfb92c,32,50),(23979,33,45),(52311,35,39),(29969,35,40),(0x9540d0,35,44),(0x400c0,35,50),(0x2adbf2,35,55),(0x3d1f4a,36,46),(0x395cad,36,48),(0x2dbcdc,36,49),(0x21904b,36,50),(0x3cc1fe,36,52),(68886,38,47),(3652,38,55),(0x1b63a,39,43),(3116,39,45),(61087,39,46),(23518,39,48),(87715,39,49),(31569,40,43),(60876,40,48),(2445,40,51),(26801,40,54),(0x275c0a,43,44),(0x136870,43,45),(0x128f4a,43,50),(27835,44,45),(0x1b56f2,44,48),(0x334e85,44,49),(0xd5e96,44,51),(0x4f471,45,45),(0xbf118,45,46),(0xe30fa,45,51),(46959,45,54),(0xbb76a,46,47),(0xe5972,46,48),(0xe2879,46,52),(0x48ebc,46,53),(0x1b48c5,46,55),(0x50998,47,47),(0x20c0d,47,53),(0x11dacb,47,55),(0x115290,48,50),(0x252d6c,48,55),(0x1d6d5f,49,51),(55600,49,52),(0xdc4a0,49,55),(0x4c9cf,50,53),(0x1baa18,51,51),(24537,52,54),(0x1c4d52,52,55),(0x1b2a0a,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1255,![18,-5,30,0,-40,-9,19,-14,36,28,-30,-28,-30]),(31816,![2,0,-3,0,0,1,0,2,2,-4,-3,1,-3]),(0x19aa7,![3,3,3,1,0,-2,-1,-1,-1,-4,1,-1,1]),(5508,![6,0,-1,-40,3,-2,5,0,0,-5,22,-7,-18])]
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
theorem conclusion : AffineWireTree.Solves t1235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1235

namespace W113Vega13.C00.N1238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb60972cd91768a7c840e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x922c7cc3a1b74803a07c,0x100100111200,[.raw 2 0x37df57f 25 0x12b020f3705351e332d311430052e01270a230a1f02153715]⟩,⟨2,0x589cfd1903209b6b4d98,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013501330131012f012b0a]⟩,⟨2,0x8f6418477b53735fdc6a,0x1001200111000,[.raw 2 0x1f7f57f 30 0x13902373841350a330a310a2b022a14240a2312211e1f041d020e018219]⟩,⟨2,0x6f4f166cd42d52b8f1f4,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x12c0201350133012f022208]⟩,⟨2,0x1692f0ac373179e95a05c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x138020135012f012c06]⟩,⟨2,0xc5ce176eb1a4fc08e3d8,0x1002100111000,[.raw 2 0x1fdf57f 14 0x13902013501330131012f012b0a]⟩,⟨2,0x4cdb0f53a89055fb56dc,0x1001010120001,[.raw 2 0x1f777fd 8 0x138020137020104]⟩,⟨2,0x3e6ed516d873607f55c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0xe62dc7300755162a1910,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020135012f012c06]⟩,⟨2,0x24b6498ac30bc3e879ee,0x102101111000,[.raw 2 0x37dd57f 8 0x134020604013102]⟩,⟨2,0x3fe17ae3078d4504c64e,0x102101110000,[.raw 2 0x37dd5ff 14 0x13501340133060131012f012c06]⟩,⟨2,0x80f43a846b579fd3a7e8,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1300201390135012d022308]⟩,⟨2,0x5cdcb18da17a73b62f86,0x110110201110,[.raw 2 0x35d7f57 23 0xa350534052f052e1422021f021e021a04101913013302]⟩,⟨2,0x2941d142e867b1d35bc,0x110120101100,[.raw 2 0x35df75f 12 0x1390135012d022308013002]⟩,⟨2,0x41e192ef24e84b25c76a,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020130022204]⟩,⟨2,0x269890284d5089a9d59c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020134020604]⟩,⟨2,0x17517f7d458cf9bda486,0x1012010001111,[.raw 2 0x1df7f55 14 0x131012f012c0601350134013306]⟩,⟨2,0x1ebd1d1138d1697d5870,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104013802]⟩,⟨2,0x1be3c2bdcdbf34692eba,0x1010010201111,[.raw 2 0x1df7f55 18 0x131012f012c022402230a01350134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1238.length) := [(0x11ec3b487e5bc2efa52d4,13,13),(0x2063e798e8c88763fd480,13,35),(0x2c95537cc02460250ed34,13,45),(0xcfe0ce8f1409f577a926,13,51),(0x542d072147f6f12c50586,13,54),(0x5e05ba4e8bf40abe4a00,13,56),(0xe085b54fd23804587c68,14,14),(0x30adcd4f89098ad951f08,14,43),(0x14a79be6959ab7c50eb0,14,54),(0x1f6027161fded9cb65a6c,15,44),(0x20a01dc87eb40d3be11a,15,45),(0x797ee1b061d7c42dcdea,16,47),(0x42458030585db869d196,17,43),(0x482cb5ade9a425e0ade0,17,54),(0x4451172e8052223eed0e,18,44),(0x16215684ba644652ff324,18,49),(0x22e7a0f3814c01057feb4,18,55),(0x13e56797c687f31afe0ac,19,52),(0x513a9a23b0f3c0b6b382,19,55),(0x31f37a171b34684cd2b30,20,35),(0x7b04e7ce279088de0000,20,47),(0xb21bee46a6f3dff6c7b4,21,46),(0x28a62bd2d86608ebca544,22,49),(0x20bba857de67808e48734,24,36),(0x41a5c6fb8c083f1489d0,24,45),(0x1a8f3e38b15a9b9a6333c,24,52),(0xbf520249cef83a27f580,25,25),(0x47a2c495835670e55adf6,26,57),(0x4d471ec9d6c08b1684fc,28,48),(0x14cfd49514e71901ac198,28,57),(0x86ca44743aa80450d298,29,32),(0x83723b6b839638f07a2,29,39),(0x1bea8f7fc533b46ab7e12,29,53),(0x246a75524e0253e880ec,29,55),(0xff52af9a2c34bdeafb0e,30,46),(0x3042cdaa78caad178518,31,31),(0xecf8238f71833f3cf132,31,46),(0x1eaddced1ab82cdba0444,31,47),(0x68c1201ca22f1496eec4,31,53),(0x55d5916f7113c34469c4,32,44),(0x1d0613c82d06664aaa824,32,49),(0x22c568c48c731bc7322ba,32,57),(0xcd9bcd19ca178f23ee7c,33,43),(0x544f05ec31254784e8,33,44),(0x1019e405d8fc2a3b9222c,33,54),(0x9898b138098732bf11ce,33,57),(0x82beb3448a2e80f3cf30,35,38),(0x4b8dde0a58080bf865fe,35,39),(0x76e91ce780c6d3aaabe8a,36,47),(0x4264f9478996a7a2af8,38,51),(0x1d25d21a4757658ed22,39,39),(0x2895ac44968df7566f10,39,49),(0xf56d810a123b1ddaa09,39,52),(0x3fd7933ba6f11dd26ee4,40,48),(0x14dd4d2b068dac4e879d,40,55),(0x5666fc1f9388dc072f17,40,57),(0x33f21d15b15482ff508d,41,46),(0x2290d874066a132a3cab,41,52),(0x16e96c03ef490a9a4d34,41,57),(0x1764cbc5d4f3a7c8c1b1,42,46),(0x57afb2059606e0b8da37,42,48),(0x24fc25f57aa2fac41d42,42,53),(0x26c950f4d6c7d83131bc,42,57),(0x13d81323f6187506f610b,43,44),(0x818824058a41b12036b39,44,54),(0x1c733ce18ff08814cae7f,45,45),(0x1a635dd2f0ccc9678885f,45,55),(0xe868c521684f883cf375,46,46),(0x4d65823040f131355ee36,48,51),(0x75274107d98006a66e4b,48,52),(0xe62ccf3b7db316c97d26,51,55),(0x5cea768d3425add6bb9d,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1238

namespace W113Vega13.C00.N1239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3a6b7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,42170,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a390534052f052e021d02190218040d0f11]⟩,⟨2,79855,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,49561,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0x2881c,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x138020135012f012c06]⟩,⟨2,0x3baa2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013902]⟩,⟨2,48134,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1320201390134013106]⟩,⟨2,86908,0x110100121100,[.raw 2 0x35df75f 27 0x5340a2e052d052c052b0a230220021d0210020e020d1417013002]⟩,⟨2,43783,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1239.length) := [(2195,0,0),(6226,0,1),(6293,0,2),(6355,0,3),(4343,0,4),(5997,0,5),(6288,0,6),(5841,0,7),(6304,0,8),(6296,0,9),(6328,0,10),(6307,0,11),(6348,0,12),(2813,1,1),(5619,1,2),(5679,1,3),(6263,1,4),(5735,1,5),(5638,1,6),(5691,1,7),(5662,1,8),(5664,1,9),(5626,1,10),(5657,1,11),(5682,1,12),(2924,2,2),(5834,2,3),(6202,2,4),(5444,2,5),(5753,2,6),(5188,2,7),(5730,2,8),(5748,2,9),(5801,2,10),(5854,2,11),(5843,2,12),(2883,3,3),(6196,3,4),(5358,3,5),(5799,3,6),(5240,3,7),(5694,3,8),(5768,3,9),(5817,3,10),(5840,3,11),(0x71827,3,12),(0x1e901,3,40),(0x1aa5b5,3,44),(0x68b7a,3,49),(0x14227f,3,54),(2197,4,4),(6214,4,5),(6161,4,6),(6232,4,7),(6243,4,8),(6167,4,9),(6155,4,10),(6110,4,11),(6163,4,12),(3121,5,5),(5443,5,6),(6636,5,7),(5525,5,8),(5435,5,9),(5371,5,10),(5310,5,11),(5321,5,12),(2896,6,6),(5337,6,7),(5720,6,8),(5784,6,9),(5824,6,10),(5849,6,11),(5808,6,12),(3606,7,7),(5496,7,8),(5332,7,9),(5209,7,10),(5164,7,11),(5151,7,12),(2830,8,8),(5701,8,9),(5728,8,10),(5739,8,11),(5734,8,12),(2896,9,9),(5810,9,10),(5837,9,11),(5800,9,12),(2923,10,10),(5893,10,11),(5840,10,12),(2953,11,11),(5891,11,12),(2901,12,12),(1056,13,39),(22471,13,47),(0x1bf06,13,50),(0x9e777,13,54),(17834,15,44),(0x402bf,15,52),(0x6120c,16,44),(0x5a305,16,52),(31844,18,46),(27238,18,52),(13319,19,46),(1366,20,39),(47225,20,46),(0x50b1a,21,52),(4802,22,39),(61016,22,44),(0x20ac5,23,52),(0x85617,24,36),(0x2e84e,24,49),(0x40b16,25,36),(0x80621,25,52),(696,26,39),(0x1a57a,26,52),(72052,28,52),(0x1c9a4,29,45),(0x4a624,29,46),(11917,30,39),(0x55be6,30,46),(0x38f91,31,36),(61283,31,46),(70954,32,44),(0x5907d,32,52),(16041,33,39),(0x3ba0c,33,52),(1111,35,39),(0x23900f,35,44),(0x60be89,35,49),(0x3c90de,35,50),(0x4c02bd,36,46),(0x270a87,36,47),(0x4fd2df,36,48),(81051,36,53),(0x1f5115,36,57),(1373,39,39),(1692,39,47),(47274,39,48),(2556,39,53),(2608,39,54),(29356,40,44),(15807,40,48),(12556,40,50),(7090,40,54),(23974,42,46),(0x28738,43,52),(0x13e7a0,44,44),(0x5007f,44,45),(0x315cb,44,52),(0x1ab95d,44,54),(0xde0eb,44,55),(0x6f475,45,49),(0x1fba5,45,53),(0x7437f,45,55),(0xde8ae,46,50),(0x7eeb1,46,54),(0x1074a0,48,51),(0xc1713,48,54),(0x83f4b,49,49),(0xf1e82,49,55),(74792,49,57),(0x5796f,50,54),(0xea2ca,50,56),(0xd5518,51,53),(0xfe295,51,55),(0x374b1,54,54),(0x617de,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(825,![24,18,26,-5,-31,-1,11,-14,36,11,-40,-25,-40]),(474,![9,-1,12,12,-2,-25,10,-40,5,10,13,15,14])]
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
theorem conclusion : AffineWireTree.Solves t1239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1239

namespace W113Vega13.C00.N1240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2cf654782d8dbeb389e8c,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013501330131012f012b0a]⟩,⟨2,0x3bf2a33d4f44a0663cc04,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2425e139b5ca9cf8b818,0x110100121100,[.raw 2 0x35df75f 27 0x5340531052e052d052c052b0a230420021d0210020d1417013002]⟩,⟨2,0x536e4d2b6d30ef83db88,0x102101111000,[.raw 2 0x37dd57f 17 0x135013401330132012f012b020d013102]⟩,⟨2,0x2092c3cffaf61264e1678,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020135012f012c06]⟩,⟨2,0xaac49bb253cf51756444,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0x3f43b6f08ffa7a839134,0x1001210110001,[.raw 2 0x1f775fd 14 0x13401330131022402070a013802]⟩,⟨2,0xbacdf11fe6622046f318,0x1001010110201,[.raw 2 0x1f775fd 23 0x5350f330f310a2d0f2b0a2304190418020d1413013802]⟩,⟨2,0x10e69293748959adbdd18,0x110110001112,[.raw 2 0x35d7f57 10 0x1360135012d06013302]⟩,⟨2,0x13ceca2e84c0580d2d728,0x110201001110,[.raw 2 0x35fdf57 14 0x13802013401330131022402070a]⟩,⟨2,0x62f1cf09b5723b9bbff0,0x110102001110,[.raw 2 0x35dff57 8 0x138020133020704]⟩,⟨2,0xc8835a64af45f8c742c0,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1240.length) := [(0x15d4f72e16e7d442bf84,3,40),(0x7d99d9d66db6790c0bbf0,12,13),(0x6dc1ccfee43077f77178,13,13),(0x5889dfab11065b93d390,13,40),(0x4756366b1af68d0902580,13,44),(0x67241e8256dde07b9bbc4,13,54),(0x8a8bdac4265e89191c138,14,44),(0x49e80fbb50cd9f272fbe8,14,45),(0x4536f96031f2b782d869c,14,49),(0x4cc682b9efdde06c6f224,14,56),(0xce4512cf5c17e2ead3e0,15,52),(0xb9aebf32c03b8d2f150,16,48),(0x2a0f3a6b75f86386a078a,16,49),(0x1b831c47c897a5ebdc8f4,16,55),(0x62cfbb6d7b320ebd26410,17,52),(0x1e8cc0238d8d760395de4,18,45),(0x48860f08d3accd52ab802,18,49),(0x811150676bd7b0dc866d0,20,46),(0x257b72f591232f394ebf8,22,52),(0x1739e83ec362969e325a0,24,34),(0x88b6e95c629431f0b17d0,24,36),(0x2a9eacc8925ba8076ed4,24,39),(0x918f898c90da2391ac308,24,45),(0x5274f74cdf5bbe7988670,24,51),(0x2aa880ac647d73b41bc38,24,52),(0x30ec8d41868fe5d361cc,25,39),(0x2e91afe9381e9d8b9ede4,25,46),(0x4087deca99e7494735024,26,49),(0x2bb00e2bc0961d9306de8,26,52),(0x2cebed4c83ff4a737aa10,27,36),(0x3f3083ecf160b33c3e18,30,49),(0x4b45716b9c4798fc1133c,31,52),(0x1cb1f12c98b6f96b76610,32,52),(0x4a8b0b313118a5a45f794,33,52),(0x597172b85ee7e4f624190,34,48),(0x3accede5ba08375b62a4,35,39),(0x2d63ce85aa7faa9721ac40,35,44),(0x1411aa8f00f040aff8b552,35,49),(0x5b00b85f74ab1618c1d60,35,50),(0x17918d13c9194d640bdc1c,36,46),(0x704dd13f49fe3a20b2928,36,47),(0x1148edf0c0b290d62db0a0,36,48),(0xfeb9124eab80e1e0721ac,36,51),(0x1b1420a516fd3bfa4ad410,36,55),(0x76c138001fdefda9b48a,38,52),(0x1ad765cd66aaca025822,38,54),(0xadb1892e1d3e287d62,39,39),(0x518d6c7d1ac4f7b3378e,39,47),(0x44d02589ecd0324ff0de,39,49),(0x78a505c6a0cb6d78aa78,39,53),(0x92f5334e3303ac8a7482,40,46),(0x50cef4764d96be83f284,40,47),(0x4bb942e67c9f2a7883a8,40,48),(0xaee6e0a5962230a184b6,40,51),(0x14bd74aaa23629010a98,40,54),(0x1bcd4eb1d481c7fc5d62,41,46),(0x5f2803e4e2bb634430ce,42,49),(0x91ea8b1831d0f5813220,42,51),(0x42c54ab3e3afd426f886,42,52),(0x3515df13ee66106e9bda,42,56),(0x9ec5ba2bc0873a665a798,43,44),(0xf012643b8f4b61333bfa3,43,49),(0xced8528b6d77565bf60ba,43,56),(0xfded229dbcdbace9dd1a0,44,44),(0x84b38694deae926b7eb60,44,45),(0x6d64866e0c79b754796c8,44,52),(0xb933588bd3fcc56c6da28,44,54),(0x193309cc1151bbec1225a,44,55),(0xdb3538cdb1a7634cbbd12,45,45),(0x1d65be7ed750e9801f37c,45,48),(0x2a17bd61c0ebb6418f9e4,45,50),(0x13099bbe9f9a4f71634bd0,45,56),(0xa91b7ed370934b001688,46,46),(0x3cf7260efc92f5c31214,46,51),(0xac31204f1ea60fa5ec42,46,54),(0x92a0244c8577e58b05d13,47,49),(0x43d612788ad43f2864ee,53,56),(0x51e962c17c400889a0516,54,55),(0x5aa8f7f104299c980ec96,55,56),(0x5cdc06c9d79bb2ee163d2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1240

namespace W113Vega13.C00.N1242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24ff05c9777c95fba54,0x100100111200,[.raw 2 0x37df57f 29 0x12b020f36193323311430052f052e052c01270a230621041f02162d19]⟩,⟨2,0xdd1f7090b25829b19e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x25ef63617523f6b5f72,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053605310a2f052e0a2b021d0419040d0f11]⟩,⟨2,0x1a5b41c3a9962be329c,0x1002100111000,[.raw 2 0x1fdf57f 14 0x13702013501330131012f012b0a]⟩,⟨2,0x2e08355de19e6954248,0x1001200111000,[.raw 2 0x1f7f57f 31 0x137020a362d350a312d2d0a2b022a14240a231221081f041d1619020e781b]⟩,⟨2,0x6400126c62fe14714c,0x1001021110000,[.raw 2 0x1f7d5ff 14 0x13701360130022308012d020104]⟩,⟨2,0xe92ab50d38162ca898,0x102101110000,[.raw 2 0x37dd5ff 14 0x13501340133060131012f012c06]⟩,⟨2,0xad13cf73c9f7cb12a,0x102101111000,[.raw 2 0x37dd57f 17 0x135013401330132012f012b020d013102]⟩,⟨2,0x17773ac0175857f9d5e,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1370130012d022308013502]⟩,⟨2,0x2998ed7abf99190e6a6,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x1300222040136012f012c06]⟩,⟨2,0x1651be6b552a6944a78,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020135012f012c06]⟩,⟨2,0x3e6eeb294a8fd1e87c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0xb6516c01f75338af4a,0x1001020110100,[.raw 2 0x1f7f5df 18 0x136013401310130012c02230c012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1242.length) := [(0x2c1c636884b4e4b7c0,1,39),(0x5feda7cadb32d1173dc,3,13),(0x3afe1eefc2eda8a82fc,13,13),(0x1be2fd16fce86af0af8,13,33),(0xa8c7d7b8cec71a13f2c,13,35),(0x3926fcd37129dfbada6,13,44),(0x8a30e1fb8ecf89a7168,13,45),(0x4b6eaacde405709d382,13,51),(0xa3f6d33f8d94fcbfa0a,13,55),(0x86591463f469e7965f8,14,35),(0x2a56f1502381d72f816,14,44),(0x35fafd132e7d1505a76,14,49),(0x1094fbf433c7aa72c96,15,52),(0xcb5649c46c7fe47f3e,15,55),(0x24452d473341dd0ec6,16,47),(0x20b47487a64b3c73d76,16,49),(0x340bf66de80b43d9dc,18,43),(0xa488ef4cf43479620c8,18,44),(0x30883e677ad7297d436,18,48),(0x4a48179ddb351d05242,19,48),(0x1729509ff3c9f8c29c,19,49),(0x488a5a8e6683ba1d8c,20,35),(0x9ac4056ffd0b90e8d6,21,55),(0x1f8e102fb79d7456a5c,22,46),(0x42b2b8348a97e95cf06,22,55),(0x4f3f6381ec2e59e158,24,29),(0xda194fedf7b376af0c,24,51),(0x7ae84220d19dd5aa0e,24,52),(0x191cfb576221f888f48,25,25),(0x69d8b7cd0e417b4d9da,25,46),(0x32ee3b9b21c795afdf4,25,54),(0x4019122fee420b7b97c,26,35),(0x9a1eee561a46e7ba342,26,55),(0x23f125bc696e588d8a2,27,54),(0x11afa3619b12c6b9de,29,47),(0x5d9cb230cb73d322930,29,51),(0x8c06c9ed72abe1a60b4,29,52),(0xea4398875eb3f1bbc4,29,54),(0x36eb3acd2149386d2aa,30,55),(0x2aa0b9d27604439e6dc,31,47),(0xad6f52796fae48b396c,31,54),(0x766b78a4af34526e5de,32,55),(0x569f2ebade5f70dc78,33,33),(0x69c477733b253a72ea8,33,35),(0x65523c23f4208c7338,33,36),(0x261286710516776a3a2,33,44),(0x154c55aaf8c539f2c98,33,47),(0xc8102aba1dc818241c4,34,46),(0x1fb42072bb80a5982bee,34,48),(0x3c2cdfc655250bbe64c,34,49),(0x3182d4ea0696626b568,35,38),(0x608aeefd199e7f7f832,35,49),(0x32e7f662c8c507d6a20a,36,46),(0x2dc991e286d951027246,36,47),(0x134dc79266c400956380,36,48),(0x4b38b390cc3711cf21,38,51),(0x1401544f477a95b6e17,38,55),(0x5dcf83daff422f0e,39,39),(0x7667d0637befc4386,40,46),(0x3640cebae4495fcf7a,40,48),(0xfe9dce230880f2dfac,41,52),(0x958646ccfd857dce1c,42,46),(0x21cf84daa301b02da5,42,49),(0xa035c99ac345186ab2,42,54),(0x51b36fd91dca7a68893,43,43),(0x1330498b6c51715c30cc,43,44),(0xd4db40bb9b8c80ab329,43,45),(0x6004646422ae39b12f1,44,45),(0x606d503968f31337831,45,46),(0x70708fa694826dd327a,45,48),(0x68c73d3c3fb435eff97,46,46),(0xa99321d5e53f89464a,46,51),(0x27d4352afec549f8953,46,55),(0x3c9769b0f9575990b1c,47,47),(0xb8299cdf6928e4716e5,49,51),(0x4f446a615b849a9ea37,49,52),(0x2ff502c0e72a26c7e41,51,54),(0xb4ebf6d882e34e74fc0,52,54),(0x21b92472e830f0cb3e2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1242

namespace W113Vega13.C00.N1244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29853be236c46a762,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0205380f37053405330531052f0220021d021b0218020e1417]⟩,⟨2,0xa75d203dd931f8ea,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a370534052f052e021d02190218040d0f11]⟩,⟨2,0x1422038be92cc5bcc,0x1000210101110,[.raw 2 0x1ff7757 35 0x1380224044b36323401c8333231322f01962d4b2c012804260a20018c1d0a0d02f719]⟩,⟨2,0x878dd638c2aa6dae,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x12c02193702de36193405bc2f132a012907b623078422321e018c1d321c01be190a1609b01b]⟩,⟨2,0x19150e3b9f6f54e80,0x100100111200,[.raw 2 0x37df57f 29 0x12b0205370f3619331e311430052f052e052c01270621021f04162d19]⟩,⟨2,0x281b9cfc0fb036194,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013702]⟩,⟨2,0x3d8acfb13a35ae54e,0x1002010101110,[.raw 2 0x1ff7757 33 0x138024b36323401c8333231322f01962d4b2c012804260a20018c1d0a0d02f719]⟩,⟨2,0x155155306f81a0452,0x1001010101210,[.raw 2 0x1f77777 25 0x1380205370a360f330531052d052c052b0421041d020f1415]⟩,⟨2,0x747826b689b87f3a,0x1001010201110,[.raw 2 0x1f77f57 33 0x13802323602c53302932d0829022805ee2405ee233222642001a01d0a0f058a17]⟩,⟨2,0x312704586626cbe96,0x110120101100,[.raw 2 0x35df75f 40 0x2933804a636029334322f02932e03f42d0928012701962404d82303f422461e641009fb1b013002]⟩,⟨2,0xd60a8d860e67de94,0x110100121100,[.raw 2 0x35df75f 27 0x5340531052e052d052c052b0a230420021d0210020d1417013002]⟩,⟨2,0x83842d870fdf014e,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13202013701340131022408]⟩,⟨2,0x12cb9cf51ea0b5592,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0x9a088de94b9fe82a,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x2e20cfa3f79a80fe4,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020135012f012c06]⟩,⟨2,0x115415d1bfb1c4dca,0x110101010201,[.raw 2 0x35dddfd 25 0x5370a360f330531052d052c052b0421041d020f1415013802]⟩,⟨2,0x187df11cd529c2efa,0x112101010001,[.raw 2 0x35dddfd 33 0x4b36323401c8333231322f01962d4b2c012804260a20018c1d0a0d02f719013802]⟩,⟨2,0x14e237ec91d47310,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1244.length) := [(0x4f8364e59ba325f60,3,14),(0x2811e2e595f37664,3,39),(0x231d1fa8d2a2b22ec,3,40),(0x1adefefddbe3c01a24,12,13),(0x1cb327f7bd4c9cf50,13,13),(0x38e8f7b5b5f99c396,13,44),(0x308c5748b37aaf6a6,13,45),(0x6ac87597f85744f1c,14,35),(0x9a3d62cc15aa0fe8a,15,44),(0x2e1a68b07ea9fb1c4,15,45),(0x2702033fee2bf200,15,52),(0x379102f29ead6f9d2,16,44),(0xf38008ffc44355e4,16,45),(0x58490de9c4c080da4,16,47),(0x1753276b8c0cb69a,16,49),(0xa6295e977833311d4,18,35),(0x876967d3fea0f1970,18,44),(0x2de4216787f8f3898,20,51),(0x59bcf4d297f0b97d8,21,51),(0x2072b189f62674794,21,52),(0x2438f46a9e9ff6eba,22,49),(0x68ef0c11e1dadd34c,22,54),(0x76af025f95d000e54,24,35),(0x3ab8f8e370d15d1e4,24,36),(0x3c180d404f2905a4a,24,47),(0x92a3541fc88405586,25,46),(0xdab059c67c4a51adc,25,48),(0x12fa76b9ab86006c6,25,54),(0x13e8c5e1e51c678388,26,44),(0x2cc673da168d1f628,26,45),(0x1c6c19a4932bf6228,29,29),(0xf888c47b8bfd7dc8,29,34),(0xb2f2cc01a58494640,29,36),(0x7422bccf24e4b1a54,29,54),(0x1dcc9003108a9846e,30,44),(0x3f2a72728536af064,30,45),(0xbafc6654f4543b806,30,48),(0x6182c7b44cfced4be,30,52),(0xeffe00d870acdd970,30,54),(0x14341d210daf148c8,31,47),(0x52e5aac4189ac21be,31,48),(0x68b5180a4fffa2604,32,44),(0x1bd5b124b100ee8f4,32,52),(0x3fc10609f77f9b924,33,45),(0xb5a611f356f5d5b26,34,49),(0x3198234bde855b26,35,40),(0x2cb6bfe255c22074a,35,48),(0x2672d00407dc5f7804,35,49),(0x2f1dadafba5dc60a86,35,50),(0x1b32a968106ed944e,36,38),(0x35f1271eb70ee4d1d0,36,46),(0x782d876fc1ac64ff,38,47),(0x186e9d2f98016175,38,51),(0xfc42764e66585103,38,52),(0xfcf5f61055e0e127,39,44),(0xba84c0eb8d3fea3c,39,46),(0x12ec08756bdb84668,39,49),(0x12c8af71dd01a3f2,39,52),(0xf0e49eca2ed7e2e,40,44),(0x645e90151613de08,40,45),(0x63cb86774dba0e70,40,46),(0x172b53e555f155934,40,51),(0xbdc474c86c8924a1,41,49),(0x29816a27508e7f19,41,51),(0x1fa38a15fb8118269,41,52),(0x5c9ce533cd8c127,42,46),(0x57b8fe8c65c8cd91,42,51),(0xb173634a23d1ebf1,42,54),(0x3cc852cd046949fab,45,47),(0x2f7ab9fc7efc6d7f5,45,55),(0x19143636ca7a7209,46,48),(0x96fa731a52fc61df,46,52),(0x120376eaa0f5032e3,52,54),(0x170d4c5cc19dff841d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1244

namespace W113Vega13.C00.N1245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33d690bc744f18,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a370534052f052e021d02190218040d0f11]⟩,⟨2,0xa86a1c9accf108,0x100100111200,[.raw 2 0x37df57f 29 0x12b0205370f3619331e311430052f052e052c01270621021f04162d19]⟩,⟨2,0x1c5649b79f0f8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013702]⟩,⟨2,0x423614294e496e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012b06013702]⟩,⟨2,0x2c7380346d57f8,0x1001100111002,[.raw 2 0x1f5f57f 16 0x13401330131012f012c02240c013702]⟩,⟨2,0x67fad56563077e,0x110101020001,[.raw 2 0x35ddffd 18 0x138020135013401310130012f022c02230e]⟩,⟨2,0x84bd9f4685784,0x1001010121110,[.raw 2 0x1f77757 18 0x135013401310130012f022c02230e013802]⟩,⟨2,0x1a520b8bfd9eca,0x110101021001,[.raw 2 0x35ddf7d 20 0x138012f012c060135013401310130012c02230c]⟩,⟨2,0x1b063d7127b36,0x1001100110200,[.raw 2 0x1f5f5ff 18 0x135013401330131012c0a0137012f012c06]⟩,⟨2,0x1f972a7bc9b44c,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020135012f012c06]⟩,⟨2,0x28c25506868ec8,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a350534052f052e1422021f021e021a04101913]⟩,⟨2,0x12b4fc3a52b26c,0x110120101100,[.raw 2 0x35df75f 25 0x14360f34052f052e142d142432230218041404102d15013002]⟩,⟨2,0x49beadd1d85f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1245.length) := [(0x1cc3144d05f1aa4,3,26),(0x188a487cecfa9c,3,33),(0x2c4fe67398b5b58,12,13),(0x52511e8a318728,13,36),(0x2318da467e25758,13,44),(0xd6b400b388cafe,13,47),(0x219843a148eba3c,13,52),(0x31f3fd6e2263ac,13,56),(0x406038aef7dfe6,15,47),(0x1e5f23f88a24ee,16,47),(0x136988882128420,18,44),(0x19f65ea121c702,18,47),(0x126fab747617d0,19,48),(0x6155db6122aa0,20,39),(0x170b9651939dc4,20,54),(0x8b9ab90de13a60,22,46),(0xa3762559162b58,22,47),(0x101e2a3bac4ca0,22,51),(0xc24b0e5b7169d0,24,52),(0xa079cb1e5179a,25,39),(0x5180180d44dec2,25,44),(0x84567a98178a16,25,46),(0x1f5943184a9d044,25,48),(0x5b53ec45bea95c,25,49),(0x185ee01047ab37a,25,52),(0x126fab747617d0,25,54),(0xb2af18bdb3005a,26,44),(0x66eb30d757251a,26,52),(0x19a123f82b220,29,39),(0x3b9cddf741c348,29,52),(0x3744bb98603a22,30,44),(0xfa2b5f2a964e7a,30,52),(0x1174bb12771ddb0,31,35),(0x1789522af12124,31,39),(0x23c74b2b78b2c8,31,44),(0x216be04bb83310,31,46),(0x2406965025d0bc0,31,48),(0x170b9651939dc4,31,54),(0x101b40f82d5690,31,55),(0x44ba60647d5938,32,36),(0x45876815335bae,32,52),(0x21ab68fc0b4ac8,33,47),(0x86ae30642fa688,33,52),(0x8e97f32b45b44f8,35,36),(0x7339ef97e214d4,35,45),(0x3b310d9df22b2d2,35,47),(0x660c96d0e2e3ed8,35,48),(0x37b8444dba4df94,35,49),(0x14b506bf7970914,35,50),(0x40de006139b5dec,35,51),(0x64a1927f7757a,36,39),(0x11c0c60ca72fb682,36,46),(0x871ea3d042c3328,36,48),(0x1e0ba85f60d18d,39,46),(0x9285b933d4116,39,49),(0x77523630546c0,39,50),(0x290e9b9716ad4a,39,51),(0x1513f54fb846a2,39,52),(0x1b3383037fa56,39,54),(0x31214c517a883,40,44),(0x5580f9cf5e728,42,48),(0x4ea4f53d6baadde,43,44),(0x53512e44e0a77e,43,48),(0x1e2a5faa74704bf,44,47),(0x109ecb407302dd1,44,55),(0x10858801324e71d,46,46),(0x4e01483b8ca34bc,46,51),(0x49fd78615bfa1aa,46,52),(0x4908941c9c1182,47,51),(0x5980fea7b66a3ba,47,56),(0x1158ac8596e75a4,48,51),(0x3f6e698430384ac,48,52),(0x2244d6f6ca7ba30,49,51),(0x2ca64c538b3f4fa,51,51),(0x23a7c375fe7a89d,52,52),(0x2210256d5bdcde6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1245

namespace W113Vega13.C00.N1248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ecb8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020904]⟩,⟨2,0x2f84f,0x100100121100,[.raw 2 0x37df75f 36 0x12b02323601fa344b3319310390307d2f02c52e04280126321d1419461401aa0d06871b]⟩,⟨2,65981,0x1001011020011,[.raw 2 0x1f75ff5 25 0x1300205360531052e052d0a2b0a230420021d0210020d1415]⟩,⟨2,44144,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x1c2cd,0x1001200111000,[.raw 2 0x1f7f57f 23 0x136020534052d052b0a24021e021d021b0219020e0f13]⟩,⟨2,0x29023,0x2001100111000,[.raw 2 0x3f5f57f 8 0x136020134020b04]⟩,⟨2,73986,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,65804,0x1001000110012,[.raw 2 0x1f7f5f7 8 0x13502012d020604]⟩,⟨2,2893,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x136020534052d052b0a241e23021e021d021b0219020e0f15]⟩,⟨2,11968,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1248.length) := [(40520,0,0),(81614,0,1),(81940,0,2),(82073,0,3),(81368,0,4),(82359,0,5),(82321,0,6),(82021,0,7),(80648,0,8),(81401,0,9),(81207,0,10),(81556,0,11),(82199,0,12),(40787,1,1),(81674,1,2),(81651,1,3),(81722,1,4),(81717,1,5),(81575,1,6),(81551,1,7),(81616,1,8),(81585,1,9),(81597,1,10),(81600,1,11),(81643,1,12),(40686,2,2),(81469,2,3),(81916,2,4),(81156,2,5),(81281,2,6),(81379,2,7),(81875,2,8),(81575,2,9),(81979,2,10),(81786,2,11),(81679,2,12),(40585,3,3),(81709,3,4),(81267,3,5),(81240,3,6),(81482,3,7),(82394,3,8),(81960,3,9),(81806,3,10),(81501,3,11),(81086,3,12),(2902,3,39),(40600,4,4),(82134,4,5),(82117,4,6),(82047,4,7),(81377,4,8),(81819,4,9),(81283,4,10),(81416,4,11),(81521,4,12),(40303,5,5),(80774,5,6),(81053,5,7),(82431,5,8),(81549,5,9),(82266,5,10),(81955,5,11),(81469,5,12),(40409,6,6),(81124,6,7),(82495,6,8),(81682,6,9),(82142,6,10),(81777,6,11),(81292,6,12),(40629,7,7),(82060,7,8),(81524,7,9),(82022,7,10),(81833,7,11),(81564,7,12),(56658,7,53),(40183,8,8),(81166,8,9),(81295,8,10),(81836,8,11),(82554,8,12),(40607,9,9),(81780,9,10),(81949,9,11),(82210,9,12),(40611,10,10),(81415,10,11),(81510,10,12),(40703,11,11),(81219,11,12),(0x22ed8c,11,48),(40293,12,12),(0x5845c,13,43),(0x3c68d,13,45),(0x7f466,13,47),(89618,13,51),(0x23b66,15,43),(0x2cd72,15,47),(0xa244e,15,54),(26940,16,45),(0x194b7,19,54),(0x3528e,20,54),(0x34b3a,21,54),(0x5bb9c,22,54),(54439,24,35),(0x41c26,25,35),(0x21e35,25,46),(0x20303,25,52),(0xe6d85,25,54),(35340,27,35),(0x1c3b8,28,54),(0x1b343,29,45),(0x492b6,29,46),(0x2600c,29,48),(0x2e7e0,29,54),(0x3674d,30,53),(0x54213,31,31),(0x1ccdbc,31,35),(0x232ec,31,45),(0x30634,32,47),(0x43542,33,43),(73309,33,45),(0x76d56,33,54),(0x41cc5b,35,46),(0x2b6eb1,35,48),(0x3c6bd1,35,49),(0x239118,35,51),(0x2ede3,35,53),(0x5fa086,36,46),(0xaaaa1,36,47),(0x5e227a,36,48),(0x63bd3,36,49),(0x9a1c8,36,51),(0x35bdb,36,53),(0x3d63d,37,46),(23864,38,43),(4001,38,47),(14607,38,53),(97,39,43),(3463,39,45),(49728,39,46),(60825,39,52),(6156,39,53),(4344,40,48),(4376,41,43),(20699,41,47),(0x5f929,43,43),(0x12a1cc,43,44),(0x7f3b0,43,46),(0x135610,44,45),(0xb4ee6,44,47),(0x78567,45,46),(0x400b1,45,48),(0x656e6,45,49),(0x84f40,45,52),(0x91d18,46,47),(0x11b067,46,51),(0x102bcb,47,48),(29929,47,51),(60814,47,52),(0xc41e7,48,53),(2313,49,52),(51870,50,53),(0xc7cb8,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59986,![0,0,1,-1,-2,2,1,1,2,3,-2,-3,-4]),(519,![2,0,14,-15,-21,22,10,15,20,29,-21,-25,-40]),(68893,![1,1,3,1,-3,0,-1,-4,-1,2,-1,1,1]),(163,![20,40,-16,23,-21,13,-1,-5,24,-39,-15,-17,6]),(571,![32,1,-14,-22,15,-34,-33,-19,40,8,18,1,-21]),(38558,![1,1,-2,-2,3,2,4,-4,-2,0,0,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1248

namespace W113Vega13.C00.N1252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xbe8018671a797ce2aa56c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x5ebafd6c02bcf4e55d5c08,0x100100121100,[.raw 2 0x37df75f 35 0x12b0219370196344b3264310293304b2f01fa2e04280127281d1e191414780d04bf1b]⟩,⟨2,0x2734ea24d0f361ae119c44,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b022d392837053628330531232f012905250a23141d02190a154619]⟩,⟨2,0xa6bfe6d3ce8bba54823d54,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x58eb09aaddeaa51bf2cbfc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x38365ed8a2deec6ed8b860,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x707bb70c9c83fe4feb692,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013902]⟩,⟨2,0x2e45f9e0562c8ffa8a1cbe,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x4372dbef9a809dd5b80d46,0x1011010000211,[.raw 2 0x1d77ff5 29 0x131020a391e3805361e330530052f3c2b01260220081f021d0a193c19]⟩,⟨2,0x174a2ca821a6d2238685f8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0xf1a2b37566ec3b5cd1030,0x110011000211,[.raw 2 0x35f5ff5 10 0x1360201320131012b06]⟩,⟨2,0x16bec47fd14a0bd30ab60,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩,⟨2,0x7450613535627df70552e4,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013802]⟩,⟨2,0x1427a6b00c8544898e2ae2,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013802]⟩,⟨2,0x165395bee59d7858e4ed3c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0x32a1cc0bc6927b2d81064e,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020133012f012b022408]⟩,⟨2,0x3bd9dd72941a3c352366b8,0x1011211000011,[.raw 2 0x1d75ff5 31 0x1af3919356434193232311930322f032802275a1d0a190a1401af19012b02]⟩,⟨2,0x23a8e9117a1dfd72389600,0x101101210001,[.raw 2 0x375ddfd 27 0x1439053605351e330f2f052d232b0a250c1d041b04192317013702]⟩,⟨2,0x1d4d08fa44bddc26012064,0x110101001210,[.raw 2 0x35ddf77 23 0x138020a360f330a31052d0a2b0a2202190618020d1413]⟩,⟨2,0x4deee8a0068e57b49ed7d6,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1252.length) := [(0x39aafebcda977f03370034,13,13),(0x311758f44e6af8ae5fb228,13,18),(0x2b2dafed9d7d657bbd6ff4,13,35),(0x11fbd772dca18f910426444,13,43),(0x191fd263466b82ab5af650,14,14),(0x438ada3992a256d579bca0,14,26),(0x6cae1b5435adf982e920de,14,43),(0x2270c2a17232815e950116,14,45),(0x4a2fd7512fd708c35f404a,15,44),(0x878a5da0cacaa009eca406,15,45),(0x256531eadc6986da6f0290,15,57),(0x2aca9df89bb754891245f0,16,48),(0xa6e6cf58b4f39f2e9da20c,17,43),(0x50bbb4b1d97a635c9e10e8,18,43),(0xd0c6006ca69f5b01445f60,18,44),(0x134c9d3d02e84eb76106dd8,18,56),(0x79958120c6ce0340428770,20,47),(0xa25bd43cc6470526359c4,20,54),(0xacd3b734d4f5dea9bc8666,22,47),(0x3d762adb7c23ba621ed248,22,48),(0xcc3045fff4a46ff88b6246,23,47),(0x13af56ba637f508b038608e,23,53),(0x16c9369c941b2ee9e7c3188,24,35),(0x42b0b6e1f50ef210aa0f4,24,39),(0x56eb4bbf382a17defdb4c,24,51),(0x2950546cc24571f565794c,25,25),(0xd06b56e42637fedde71628,26,49),(0x1e024e90175785b1faf3fe4,26,53),(0x1162c417d7ee5ae776160c,27,27),(0x792a6c2599999170667b04,27,29),(0x1a0ffe2de675ab260c0180,28,29),(0xb79c5fe0e02c5554883178,29,29),(0x7a3c0f6636f730e0f86d44,29,32),(0xf951e9d4fdd487b1a189e,29,39),(0x1a9a17037c7401c1c8cfb3e,29,51),(0xe8e442f5ef6fdb30c44e9e,30,46),(0x2f658fc68741f06b934508,30,49),(0x2141684e1cfff84142ebd0,31,49),(0x18281ea51e1dc9d5d2567a,31,53),(0x934fb85c28cdcf791d6802,33,45),(0xeb67b0ab61ff4a619511ec,33,47),(0xe591b42008a02b0eb3fb4,33,53),(0x3de43667dc7da298763aa6,35,38),(0x8786b5b7f5737038ec3c32,35,41),(0x16ff4983af9aae175cab3c,38,43),(0x351f75d907a1e5b3ecdf2,38,45),(0x41856b5a5136a42695dc,38,46),(0x24eb373afa30f4d1a62a5c,38,47),(0x1609dda769350568e11950,38,51),(0x2991b18b69525b9de7cd43,38,53),(0x7863362f7014ea183a01b1,38,57),(0x2a7c9f8ea9f10386e8dab,39,43),(0x221021b6a8160d6d6aae3,39,46),(0x18904d42b37f3f392eb64,39,47),(0x206ff6fc5cd73aa67f0275,39,48),(0xd43f582e8a35f2054a42b,39,54),(0x1d25bcf46760ac686949f0,39,56),(0xb1b49979d080fc3b5488a,40,44),(0x138fb329272203761b0c0c,40,45),(0xbc4ea973e6ae199102b28,40,46),(0x1c254e71f00880d1c29c3f,40,47),(0x44e5792b33ac7dcc433245,40,48),(0x1ceefbd2f8a545c5341cd5,41,51),(0x14e9086fec887a582803c7,41,57),(0x15c20acae067188bf5872d,42,46),(0x1e0f684a7bcbee92cf8660,42,47),(0x10fb88e527733df7da8d8e,42,48),(0x12fe013ff907e7987426c4,42,49),(0x42f5cc041ed19a0669873,42,56),(0x28a404d7a7854c19dfc928,42,57),(0x32bf8ff46ecd07872c94012,46,46),(0xcf6d28594d5831ae55f58e,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1252

namespace W113Vega13.C00.N1253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x31b2f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,22673,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,32559,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012b06013602]⟩,⟨2,6843,0x100100111200,[.raw 2 0x37df57f 32 0x12b022838323428330a324b311930192f012604210a1b0a180e15040e01a01b]⟩,⟨2,0x1e73a,0x110110201110,[.raw 2 0x35d7f57 10 0x1380222020706013302]⟩,⟨2,98234,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,48163,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013802]⟩,⟨2,82663,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013802]⟩,⟨2,0x2fb08,0x111001020011,[.raw 2 0x357dff5 8 0x13902012c020704]⟩,⟨2,0x203a3,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,49329,0x1011011020011,[.raw 2 0x1d75ff5 35 0x19370196344b3264310293304b2f01fa2e04280127281d1e191414780d04bf1b012b02]⟩,⟨2,3900,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1253.length) := [(2906,0,0),(5285,0,1),(5081,0,2),(6091,0,3),(6155,0,4),(6024,0,5),(5865,0,6),(6157,0,7),(5831,0,8),(5747,0,9),(5993,0,10),(5945,0,11),(5824,0,12),(3245,1,1),(6436,1,2),(5788,1,3),(6022,1,4),(5713,1,5),(5312,1,6),(6032,1,7),(5458,1,8),(5366,1,9),(5382,1,10),(5470,1,11),(5241,1,12),(3883,2,2),(6696,2,3),(5150,2,4),(5767,2,5),(4990,2,6),(6220,2,7),(5460,2,8),(6918,2,9),(3592,2,10),(5096,2,11),(5043,2,12),(3751,3,3),(5054,3,4),(5217,3,5),(5992,3,6),(4342,3,7),(5854,3,8),(6626,3,9),(4600,3,10),(6084,3,11),(6903,3,12),(0x41c8c,3,53),(2978,4,4),(5322,4,5),(6242,4,6),(4756,4,7),(5705,4,8),(4656,4,9),(7526,4,10),(6296,4,11),(6673,4,12),(2942,5,5),(6033,5,6),(5756,5,7),(6082,5,8),(6063,5,9),(5857,5,10),(5597,5,11),(5589,5,12),(2915,6,6),(6096,6,7),(5865,6,8),(5709,6,9),(5936,6,10),(5950,6,11),(5777,6,12),(2855,7,7),(6175,7,8),(6148,7,9),(5958,7,10),(5412,7,11),(5367,7,12),(0x17fbef,7,45),(3010,8,8),(6113,8,9),(5536,8,10),(5614,8,11),(5466,8,12),(3933,9,9),(3846,9,10),(5282,9,11),(5427,9,12),(4111,10,10),(6366,10,11),(6031,10,12),(0x15ece0,10,47),(3159,11,11),(6541,11,12),(0x17179a,11,55),(3413,12,12),(0x9c7ad,13,35),(0x30699,13,45),(0xc8b1d,13,53),(43002,16,45),(65997,16,47),(47509,20,47),(0x60a73,24,35),(0x21992,24,45),(0x7523f,24,51),(0x61878,24,53),(0x30ef8,25,53),(78536,26,53),(0x2a29c,29,45),(0x5b514,29,47),(0x233423,34,36),(0xa4e5b,34,51),(53814,35,39),(0xf5d18,35,48),(0xaf5bf,35,49),(0x1b3f86,35,53),(0x6d4d5,35,55),(0xff07d,35,56),(5769,36,39),(28948,36,40),(0x15984b,36,46),(0x11693b,36,47),(0x126572,36,49),(0x14ba04,36,51),(0x1b33df,36,57),(0x1e88a,37,47),(17823,38,53),(67429,39,43),(1410,39,44),(26448,39,46),(40207,39,48),(2881,39,52),(56779,39,55),(494,40,40),(46503,40,43),(10334,40,46),(35959,40,47),(58785,40,51),(29090,40,53),(49673,40,56),(23545,41,47),(0x1bd180,43,44),(0x1d3ec4,43,45),(99150,43,46),(0x180d03,43,51),(0x63d3b,43,53),(0x59be6,43,55),(0x22fde,43,56),(0x20c19,45,45),(70735,45,47),(0x9e061,45,48),(0x1c3dd,45,49),(0x5ed25,45,54),(0x145678,45,55),(0x346cd,46,47),(0x11df93,46,53),(67117,47,49),(0x108390,47,53),(0x2c729,47,55),(0x52cd6,48,53),(0x76080,49,55),(0xc7b0a,51,53),(0x49eb5,51,55),(0x6bd91,55,57),(0x14f955,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(709,![2,3,3,-14,-17,19,3,11,22,19,-5,-32,-40]),(448,![2,-2,-40,-29,22,11,5,17,4,-36,32,2,-13]),(0x2ddd3,![1,-4,-1,2,0,0,2,4,-2,1,0,-4,3]),(479,![2,2,-21,-1,25,-10,2,-20,-8,-33,40,15,21]),(1652,![3,-1,0,40,1,-3,3,-18,2,1,-20,6,15]),(690,![11,24,35,-21,-36,-21,11,-40,4,3,9,-2,14])]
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
theorem conclusion : AffineWireTree.Solves t1253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1253

namespace W113Vega13.C00.N1256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x98187f4baaade0ce99667c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x626258199855cf16777e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3805360a350a340a330f2f0a2e01271424021d1415]⟩,⟨2,0x1332abc60b5cc051bcfd14,0x100100121100,[.raw 2 0x37df75f 35 0x12b0219370196344b3264310293304b2f01fa2e04280127281d1e191414780d04bf1b]⟩,⟨2,0x1ff001ba958dc00170f5e8,0x100100111200,[.raw 2 0x37df57f 37 0x12b0202ac39058a34643301fa3204f1311930192f322e04270b2601821b0a185a1509e21b]⟩,⟨2,0x13c740c19e5169d9663f4a,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x8c8e918e41a0d6f8e1b08,0x1001100111200,[.raw 2 0x1f5f57f 32 0x3c3a19390a350f333231232e6e2c0f2b0327141d0e1b2218121101cd1b013602]⟩,⟨2,0x5bbd9e5726d7ed5643214a,0x1001010210001,[.raw 2 0x1f77dfd 29 0x138020a3a0a391436143505330f2e052b02271e240620061f021d2319]⟩,⟨2,0xe796233b8a181aba0bffa,0x1001011020011,[.raw 2 0x1f75ff5 25 0x13002053a0a370a2e052d142b05250220041d020e020d1915]⟩,⟨2,0xc5a66799a54f0c4fa0a10,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0xa748f7d6b945e1abce658,0x1011011000211,[.raw 2 0x1d75ff5 37 0x2ac39058a34643301fa3204f1311930192f322e04270b2601821b0a185a1509e21b012b02]⟩,⟨2,0x1317982742ce35f45dbcc0,0x1011011020011,[.raw 2 0x1d75ff5 35 0x19370196344b3264310293304b2f01fa2e04280127281d1e191414780d04bf1b012b02]⟩,⟨2,0x200835bdc781253a5f38a4,0x1001000111002,[.raw 2 0x1f7f57f 17 0x13a021e36192c01290a240a1f0c1b3c0d]⟩,⟨2,0x1e57efc95984b98e4376f0,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x20567bded256862bfed67e,0x1001000211001,[.raw 2 0x1f7fd7d 28 0x13a02193801c8367d2e7d2b04290b270196240a1d141b321901fa15]⟩,⟨2,0x1ccc921db56425c71998ae,0x1101011020011,[.raw 2 0x1775ff5 8 0x130020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1256.length) := [(0x219136771ca61858ed225c,13,13),(0x230f0e40b99395f7f37040,13,16),(0x10c000e60e809fff7b35492,13,44),(0x129378a9506e0b811b9b36,13,55),(0x1abf5a777c78ea530e60b2,13,57),(0xd902c1a0191dfa98b844fa,13,58),(0x3b7b00ed35333081150af4,16,29),(0xe6397ceee5337ee32f5574,16,55),(0xe3b4b91784b2b7d9cf718c,16,57),(0x11c09925e8feaa2fa2fc54,18,29),(0x7192dc49d0f8cea2622810,18,57),(0x377edfb4417eb82154e0,19,29),(0x166c2e4c5413a14a2cf68c,20,24),(0x2ac90aee752081e8a92148,20,25),(0x1b1699529605429b2c94a8,20,46),(0x1d30693b3966da560559de,20,57),(0x7dd68bdf300c4d7ba2d3c4,23,56),(0x13901875873fe5b84187a0,24,27),(0x109c1430a955bcd61035dc,24,29),(0x5de39d1ec3538f9a7ce460,24,31),(0x103eaa3e5dc375f3f63e48c,24,36),(0x1c5cbe8b1818820d17db8a,24,39),(0xbca40215b631de81112e,24,43),(0x13b69d107c9bdd77c22e2a,24,45),(0x7f7d6f8e1561c02b2c93e2,24,53),(0x6e8b2a0751ae2cd09d81b8,25,36),(0x164ff11c81143ea73ab62,25,39),(0x25c9227a4f8d8a55de6e6a,25,58),(0x2c9dc3dd1f525c87927c30,26,29),(0xa25cea5ecdee4fee146048,26,36),(0x181b0c4400e5431f5bfa1dc,26,58),(0x606c1c8ab895dd505e258c,27,45),(0x1255952090fe4ce1161d38,28,29),(0x37c746dfa2bb17950cd138,29,30),(0x4c0a0aa72e21142d470778,29,32),(0x9079136406cc925bcc9c4,29,39),(0x4510838053d3cba21309e,29,41),(0x17b8b5460751c9ee8e5c6a,29,43),(0x9b5000b8baac70a6d2ec5e,29,50),(0xcd45d270652e90fbd9258,29,57),(0x1af83924995497452b5148,30,36),(0x319452e5f400252fcad914,30,48),(0x58dad5564eccad089cc86a,30,50),(0x4eb5d9c2638db1a68eec9a,31,49),(0xe398cf12d1d9d8fa875a4,31,56),(0x941db9dee30d636e136d72,32,44),(0x3e8f5623a0cffc65c1bb68,35,39),(0xb88f020388fa11f4547a5a,35,50),(0xd1fd6a5667984d1187dcac,35,52),(0x34279f634b4815f5053dc0,36,38),(0x2822b1f027e29d438b9269a,36,47),(0xe1d87c5cb84c6823d737,38,39),(0x5c6c77f277d6f5ec53a7a,38,43),(0x38ed0bea928184b892936c,38,58),(0x1c2eccac3a9f8420ac6d7,39,39),(0xe30ed89d2954a15144b23,39,46),(0x2b9da1f717a07da750106,39,48),(0x4f1ce15f370c1eb8497e71,39,54),(0x144435563a4389a1e90386,39,57),(0x2f60896dbe0ec96c478ea,40,43),(0x6245145a3cbae1b2eae29,40,46),(0x1705bfb17d51f316b7eef2,40,55),(0x46922a42ead6c696cf6b6,40,57),(0x3df2da7ea13a3fae8358d,41,46),(0x175f02df677e497fa8f659,42,49),(0xb2ca6aba1e22c2d627eb7,42,56),(0x42c9c0322cb91efa6699e12,43,44),(0x1f78e908b72024e42377fa,44,46),(0x323da1b0396577d3dff3cfb,44,55),(0x877eceed00aec8ead214f3,45,45),(0x1325f001a2be6b5474f649,46,46),(0x1284b7e60fb44150208b795,46,50),(0xd199a882c4529b2c532314,47,52),(0xdae9660f7b3efca84bd347,48,53),(0x7c14bb3750a611d69b8b76,48,57),(0x9fb0b39e97b578a8cac55e,52,55),(0xd610875b296c1a34eaa5c1,52,57)]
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
theorem conclusion : AffineWireTree.Solves t1256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1256

namespace W113Vega13.C00.N1258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x22b080306103b85137e78,0x100100111200,[.raw 2 0x37df57f 37 0x12b0202ac39058a34643301fa3204f1311930192f322e04270b2601821b0a185a1509e21b]⟩,⟨2,0x7d88584411e575c7347a7a,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02323b1938643719344b334b2f192e032a01280127281d1419019619]⟩,⟨2,0xe6700159aaab2c9c7dd400,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0xd29b9138d402b7f549d7b8,0x1000120101100,[.raw 2 0x1fdf75f 30 0x13b02553a37395f381936372f372e01261e23041e1a1d0a1a200d01af19]⟩,⟨2,0xfddf775196d490613d8368,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13b023239022a032902ac232820461d141a14160a0d01e113]⟩,⟨2,0x22636883ce50f5ff9f26e0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13002012e020b04]⟩,⟨2,0x1a82233d50cb09d794dc44a,0x10100111200,[.raw 2 0x3ddf57f 27 0x12e022d3b0a3a283905380535053319301e2b012a021d1e0e4617]⟩,⟨2,0x32279159082ae5e82430de,0x111021010011,[.raw 2 0x357ddf5 30 0x553a37395f381936372f372e01261e23041e1a1d0a1a200d01af19013b02]⟩,⟨2,0x530f594d5ca98c337c272e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x1d3f10c0ee587c93bd7d36,0x111001010211,[.raw 2 0x357ddf5 21 0x53905360535052e0220021d0218040e0a11013b02]⟩,⟨2,0x6803d4e050ad03ea28926,0x111001210011,[.raw 2 0x357ddf5 25 0x3239022a032902ac232820461d141a14160a0d01e113013b02]⟩,⟨2,0x93fc53748974130e1e7a4,0x1101011020011,[.raw 2 0x1775ff5 23 0xa3b053a0a3905380530052b0213020e060d1413012e02]⟩,⟨2,0x1ed47037abddbff6380056,0x1010010101120,[.raw 2 0x1df775f 27 0x137022d3b0a3a283905380535053319301e2b012a1e1d020e4617]⟩,⟨2,0x12e2dc900daed0759db3e,0x101111200,[.raw 2 0x3fdd57f 16 0x13b013a01390133012e0a0131020b04]⟩,⟨2,0xbcb66397ce1fa91b8b5fc6,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13802143b0a390a370a3614350533052d01270a20041f081d1917]⟩,⟨2,0xd0d4202c5e9318235ffb30,0x1010010201110,[.raw 2 0x1df7f57 32 0x13702643b193a32394b3801af33322f01af2b032a0228141e461d141b01e119]⟩,⟨2,0x125a93fe6a31e4c9dc994aa,0x1001020110001,[.raw 2 0x1f7f5fd 32 0x138027d3b01963a01963919371934642e192d01280427141f0a1d1e0d01e119]⟩,⟨2,0xab7ef3b3b859f597ffb4ac,0x1011010000112,[.raw 2 0x1d77fd7 29 0x13102283b233905361933052d142b01283c243c230220061f0e1d3719]⟩,⟨2,0x433d37c5c0c3ba3cd3bbd6,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13302053a05390537052d1422041e021d021802101413]⟩,⟨2,0x546e2dfb8b48289f786d88,0x1011211000011,[.raw 2 0x1d75ff5 29 0x1af3b19356434193319313230322f032802275a1d141401af17012b02]⟩,⟨2,0x55af37e603805717e2b9ee,0x1101010001211,[.raw 2 0x1777f75 16 0x13b01390131020b08013a0133012e06]⟩,⟨2,0x5211a4e4d6fdb9481cfe12,0x101101210001,[.raw 2 0x375ddfd 32 0x643b193a32394b3801af33322f01af2b032a0228141e461d141b01e119013702]⟩,⟨2,0x2c1450d4a2f85e9480185a,0x1001002110001,[.raw 2 0x1f7f5fd 32 0x133027d3b01963a01963919371934642e192d01280427141f0a1d1e0d01e119]⟩,⟨2,0x43a4cc414ec86908a946be,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x57bea28b3799bcee3fecd6,0x110011000211,[.raw 2 0x35f5ff5 38 0x1360201e1397d3502933301e1317d2e01af2d03c22c642b122702265a1d018c180a1105bc1b]⟩,⟨2,0xb730a6907006bbc70b0d10,0x100101111002,[.raw 2 0x37dd57f 29 0x283b233905361933052d142b01283c243c230220061f0e1d3719013102]⟩,⟨2,0x97bdb85505b69f3ce88d2,0x110101021110,[.raw 2 0x35ddf57 29 0x1e3a233905370534192e052d232c012706210220041d0a0d3719013802]⟩,⟨2,0x3fe2af0267fb3cfc93a7ea,0x110121001110,[.raw 2 0x35ddf57 32 0x7d3b01963a01963919371934642e192d01280427141f0a1d1e0d01e119013802]⟩,⟨2,0x34997c1a7ed61d6bd3b71e,0x1101001021011,[.raw 2 0x177df75 12 0x139020c04013a0138012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1258.length) := [(0x6a7fadb16b9e6d5f49e64,13,40),(0x29839d41fd0f0af2f947bc8,14,14),(0x24d2e3f80144aaf61eb404,14,54),(0x60bdd4e9080acec163f70c,16,16),(0x201e44a7c848add8c6f5072,16,43),(0x35f4c40ef4f4fc9b193b3d8,16,55),(0x651992ed6350152a1813d8,17,43),(0x46772c3da92285fed917e2,17,53),(0x471885b2af9de93f78efb74,17,57),(0x84b66d76537e27a1eaa560,18,43),(0x1e82665300fa16012f5c396,18,44),(0x178da36e766c741d958a956,19,43),(0x1371a581d99c529921d758,20,25),(0x1691296e825843a60bf10cc,20,47),(0x2156b50dbc1622db030380,21,29),(0x21cedd0eb35e4e927df5e0,22,24),(0x6523c6b571ebccee27e390,22,31),(0x3b175140bc01f38c9012f40,22,48),(0x14df400344ddb51608ce4aa,22,49),(0x1bcf5f170344e8a8959018,24,28),(0x34c26c2cbdd9eebb7860e42,24,53),(0x559b228ad05f791d33a57c,25,25),(0x1012db1aa3297890502c60,25,39),(0xcf964b849335b5f4dd2a76,26,53),(0x12776d6f96f85c531d644d4,26,57),(0xa63c73ba4c10627845c408,27,29),(0x10c4065a098ef21ac7ee984,28,48),(0x1d52d3be5a431d546c6d6a,28,49),(0x1c63068d05aee169e6b478c,28,58),(0x4d30da99aab8e8e056edc4,29,29),(0x2286ee736267f69bbb74338,29,32),(0x1218452bbab9653deea7fa,29,38),(0x275a0ee6e2bb5d934aed70,29,39),(0x2747e07dc5510a6ca50b2c,29,42),(0x4fc132bb50011409958a8,30,39),(0x18e33234ae9d00f576798e,30,49),(0xcdc2414647105fd2be6670,33,43),(0xe5f15255e8496e8bff9352,33,57),(0xea689bafcd3ef9974701b2,35,38),(0x1f03704322f0513424a68,35,39),(0x75cf2ba15295d5ee00b22,36,38),(0x184767019ac7c8639601f8,38,45),(0x77c365b7687cf2c8e81c02,38,46),(0x28c9faff9394a32b6b415b,38,51),(0xfd21c2e44e5857c4e3051,38,53),(0x1b82acaee14ee206bb8650,38,57),(0x1671509fa470c1295f69943,38,59),(0x2df91587d7c888aa55c14,39,39),(0x2e475384e06a7306f6d6d9,39,46),(0x31c4d87cfc9a6a44da403a,39,51),(0xd88786e3255efb1a7bc0e,39,57),(0x50eaf93be98388ac9d3227,39,58),(0x61a077390a2f1de2f65f22,40,45),(0xc319ce7c8e3fc811c5c0d0,40,57),(0x23d85ba8507d27f01ea0ce,40,59),(0xc0bc746dfa90bf903a1147,41,51),(0xc4a9f2e86d36a6ae742,41,56),(0x32c1dbd681b96444d5d361,41,57),(0x111bfef6832be3670f6d17,42,49),(0x74782f9e7e775bda5bcd9,42,53),(0xaba98ea4bc4f11b1b4e788,42,57),(0x313abb7b8439d553b3ebd1,42,58),(0x12db3ab1a61fbfb100b2000,42,59)]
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
theorem conclusion : AffineWireTree.Solves t1258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1258

namespace W113Vega13.C00.N1259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37d22,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,2892,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02053b053a05390a380536052f052e021e021d0218040d1417]⟩,⟨2,45145,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013b02]⟩,⟨2,0x1e88b,0x111001020011,[.raw 2 0x357dff5 8 0x13b02012c020704]⟩,⟨2,0x1ba4f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0x3f636,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13802013a020304]⟩,⟨2,15569,0x110110201110,[.raw 2 0x35d7f57 23 0x53a05390537052d1422041e021d021802101413013302]⟩,⟨2,7349,0x1011011000211,[.raw 2 0x1d75ff5 37 0x2ac39058a34643301fa3204f1311930192f322e04270b2601821b0a185a1509e21b012b02]⟩,⟨2,49728,0x1011011020011,[.raw 2 0x1d75ff5 33 0x19370196344b33193102de304b2f01fa2e04280127281d3214780d04bf19012b02]⟩,⟨2,0x1ae13,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,42639,0x101001021011,[.raw 2 0x377df75 27 0x13902193a1e380a340531192e192c0a25021d0210020f040d2817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1259.length) := [(8621,0,0),(17156,0,1),(17585,0,2),(17530,0,3),(17129,0,4),(17166,0,5),(17102,0,6),(17392,0,7),(17096,0,8),(17391,0,9),(16830,0,10),(17321,0,11),(17649,0,12),(8856,1,1),(16813,1,2),(17898,1,3),(17513,1,4),(17254,1,5),(17174,1,6),(16538,1,7),(17340,1,8),(17533,1,9),(17690,1,10),(17401,1,11),(16783,1,12),(8819,2,2),(17527,2,3),(17238,2,4),(16803,2,5),(17088,2,6),(17589,2,7),(17015,2,8),(17349,2,9),(16393,2,10),(17318,2,11),(17878,2,12),(9450,3,3),(17487,3,4),(16422,3,5),(16885,3,6),(16590,3,7),(17032,3,8),(18154,3,9),(16370,3,10),(17447,3,11),(17227,3,12),(8608,4,4),(17399,4,5),(17197,4,6),(17133,4,7),(17341,4,8),(17406,4,9),(17331,4,10),(17170,4,11),(17060,4,12),(8834,5,5),(17445,5,6),(17150,5,7),(17402,5,8),(16776,5,9),(18074,5,10),(17129,5,11),(16785,5,12),(34504,5,39),(8684,6,6),(17273,6,7),(17308,6,8),(17021,6,9),(17630,6,10),(17291,6,11),(17192,6,12),(8915,7,7),(17018,7,8),(16818,7,9),(16820,7,10),(17339,7,11),(17969,7,12),(8619,8,8),(17061,8,9),(17742,8,10),(17399,8,11),(17101,8,12),(8828,9,9),(16867,9,10),(17530,9,11),(17361,9,12),(9346,10,10),(16903,10,11),(16091,10,12),(8458,11,11),(16966,11,12),(21460,11,39),(8883,12,12),(0xa50ac,12,35),(0x1a124a,12,55),(0x13cdb7,12,57),(0x1ae20,13,45),(0x97f47,13,51),(0x83633,13,53),(0x24f30,14,45),(16211,14,53),(0x28029,15,53),(43794,16,45),(2158,17,39),(0x2c08b,20,53),(11151,21,39),(0x3f0cf,24,45),(0x5bc2c,24,51),(0x533e6,24,53),(21199,25,39),(5765,26,39),(21888,26,53),(40448,27,45),(880,28,39),(0x8b7cb,29,34),(23133,29,35),(0xa0c19,29,36),(8161,29,39),(40695,29,45),(0x1ae0e,29,46),(0x57d48,29,47),(0xcc4b9,29,51),(9915,30,39),(8128,32,39),(26672,33,45),(0x368b8,33,53),(0x1dd058,35,44),(0x8d996,35,49),(4819,36,38),(61305,36,40),(0x134cb1,36,46),(0x6e401,36,49),(0xf888f,36,56),(0x13eedf,36,57),(0x1064b9,36,59),(14425,39,43),(14305,39,57),(1524,40,40),(21273,40,43),(49590,40,44),(31099,40,46),(78200,40,55),(75006,40,57),(0xf0b5c,43,44),(12866,43,51),(0x136be1,44,44),(0x53e50,44,51),(0x143abe,44,56),(0xb9586,44,57),(0x705fe,45,45),(0xcfad4,45,48),(37828,45,49),(0x6c76e,45,57),(0x144fa4,45,58),(0xc3604,46,53),(0x44a4d,47,49),(35243,48,51),(0x32d09,49,51),(0x94197,49,55),(0x89709,51,56),(0x5f4e7,51,57),(0x3989f,53,55),(0x21f2eb,53,57),(0x151634,53,58),(0x3bc80,55,56),(0x52d6f,55,57),(0x12d2f3,56,56),(0x1ef83,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(914,![6,9,5,-2,-10,3,8,20,22,15,-21,-40,-33]),(284,![9,-4,22,29,-4,-23,-9,7,-10,16,-40,5,23]),(153,![3,-32,12,-40,-11,6,6,35,-3,-21,-10,-5,24])]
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
theorem conclusion : AffineWireTree.Solves t1259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1259

namespace W113Vega13.C00.N1261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x992f0546b881680b0e238,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0xdd46396a613f1aae85e4,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x2be178d0cadaa6a1a4422,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x2df326259595c3a432bea,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012b06013602]⟩,⟨2,0xa223d79e2788e7440b14,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0x1ab40cc09d3c6ca4323ee,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x140ae3bea8d049bc27822,0x1001011020011,[.raw 2 0x1f75ff5 35 0x130027d3a193902de2e7d2d02f72b0327022601c8233220501d4610280e460d05a31b]⟩,⟨2,0x7139b037586b3ed26aace,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x130020139012f012b06]⟩,⟨2,0x7f2a00095ca958b20d6d8,0x1001000211001,[.raw 2 0x1f7fd7d 28 0x13a024b397d364b2b022a03271420321e321d32191418141001fa17]⟩,⟨2,0x2c64d7e876194de3ff2a,0x1001000210011,[.raw 2 0x1f7fdf5 12 0x135020139012f012b020608]⟩,⟨2,0x163825877ccdf8c4968fe,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1261.length) := [(0x7e681dc94f5b82ada51b0,13,13),(0x1b065644c792583494be,13,39),(0x2613e108c21290f4504f56,13,44),(0x218dba52453837eb7dacba,13,58),(0x5efb22d9f45c1688c580,14,14),(0xebdf07038aff440a2ea,14,54),(0x211bdfb07ae5b06d5182e,16,43),(0x7b9415a968842957ed508,16,47),(0x1737bb82d11a9c497f928,16,49),(0x87d45a29cfd54f94814b6,16,55),(0x22e6ee8eae41d1fd45380,17,29),(0x6b7078c1663a58ba3425a,17,58),(0x53e87384e5d0fd25ec3ca,18,43),(0x2097d9e474efe1ff11e9c,18,55),(0x37aee01290004b418e062,20,43),(0x1795edfdbbca6640d9f10,21,58),(0xb0869039dd411bff4a9a8,22,58),(0x1d04294a26043bd32f4b8,23,46),(0x273e7c169aff91c5834fc,23,53),(0x22680513e718f89a5f04c,24,29),(0x7f4db3f19d18651b1c900,24,36),(0x4557af205493f40f2e10,24,39),(0x5781f3c8f0b34ecac105e,24,53),(0xa3dca150077e1f68a6818,24,56),(0x4bc3dfc5048dfa13fdd14,24,57),(0x1ebea049bd558159b036,25,39),(0x402f35550a5057e10a28e,25,48),(0x824fe1506ef62508b80ce,25,50),(0x22153cad3d8ae1610f0b0,26,29),(0x7669849eefe9fb504a96,26,39),(0x5c7c9af6ab8b7c208bbc6,26,58),(0x165fc56aa9506a5fcac88,27,29),(0x1ac670c8d2bf4faafdda8,28,29),(0x46c0042f19e6770339170,29,30),(0x566e1a6a0260ee4606758,29,32),(0x1ff48dfad95b38e3f8c8,29,38),(0xb4ddbd2555392db2d500,29,39),(0x6759bb8821d7e87895c4,29,41),(0x1d20de0ebd1f41b83b0a,29,42),(0x4188c204b0ba937d8afb8,29,43),(0xf9c54f8d45963e91865ae,30,48),(0xaf6be7555a6866a1dfc1e,31,43),(0xabbeacb809a0ad9ee5824,32,44),(0x608820ff6f216b87c46c6,32,58),(0x8514062badb4cac52158,33,44),(0xd29b723dd8efc4afb374e,33,48),(0xe4f9adc57a4d87c69f5d4,33,58),(0x25fd680ffdcb5d5a45c06,35,39),(0xeab5feb58704e2bb6fca,36,38),(0x3894d066fb63baa1a6b1ba,36,46),(0x3d9d3bb270dff0a8454cfc,36,47),(0x10cff6117c8d771f339f,38,39),(0xa142dc8d32e92a4a2d30,38,58),(0x20af8367c9c758db7bc1,39,39),(0x1a3ad890622c79e449458,39,43),(0x13a8e4633cf95a62a4dc0,39,46),(0x8d185edb7d31459af9ba,39,47),(0x3d5a65dacfbb93b6ecb82,39,54),(0x2043431ea436ea2aa0b3b,40,43),(0xdacd78c200ebaae567d8,40,47),(0x4cf07bac5597bc893d43,40,49),(0x38e2c9820beb5dc91628,40,53),(0x454a8665cfde471da41d,40,55),(0x7ea26521b8c0c48cd472,41,58),(0x5d8b6c7d8c56f66ac9ce,42,43),(0x1cb4eed950777ae603a44,42,49),(0xd3a5cc527a0f806446bc,42,53),(0x59cba3e0ec166261b04215,43,44),(0x5bd3aa68c70bedc49f958,43,45),(0xcab78ce625784d1ee52b9,43,49),(0x35cb9f48ce67890cbb5e2c,44,55),(0xf2a28b238f53db7644245,45,49),(0x20d449cc017457d1f5e58e,46,50),(0xd5a33d0373464561a66bb,46,57),(0x1178e8605d24b5cec3ce49,47,52),(0x1aa110ef656dad8f826844,47,57),(0x24f87d3b3a9ea9f4b14def,48,50),(0xa2f234c07dd792dccfaef,51,51),(0x1ceb3d373eecd2034aac9,51,53),(0xf650a1f85748dc5a3ccf4,52,54),(0xb53e62db536ce114b7a97,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1261

namespace W113Vega13.C00.N1262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x140252c5,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02053a0538053605300a2f052e052b0a23041d0218040d1417]⟩,⟨2,0x1853d38,0x111011020011,[.raw 2 0x3575ff5 27 0x53a0538053605300a2f052e052b0a23041d0218040d1417012c02]⟩,⟨2,0x86bc945,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x4d026c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0xbf2bab7,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13802013a012f012c06]⟩,⟨2,0x3c14a8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x2578fbb,0x1011011000211,[.raw 2 0x1d75ff5 8 0x131020604012b02]⟩,⟨2,0x199dba3,0x1011011020011,[.raw 2 0x1d75ff5 35 0x19370196344b3264310293304b2f01fa2e04280127281d1e191414780d04bf1b012b02]⟩,⟨2,0x247abf7,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x130020139012f012b06]⟩,⟨2,0x6155e1a,0x101021011011,[.raw 2 0x377dd75 10 0x130012f012b06013902]⟩,⟨2,0x5a0530,0x1010120100100,[.raw 2 0x1ddf7df 10 0x139020130012f012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1262.length) := [(0x109aa5,0,0),(0x212969,0,1),(0x212b09,0,2),(0x212898,0,3),(0x2133f7,0,4),(0x212491,0,5),(0x212804,0,6),(0x212979,0,7),(0x212daa,0,8),(0x21292d,0,9),(0x212d88,0,10),(0x212697,0,11),(0x21265d,0,12),(0x1098ce,1,1),(0x21324e,1,2),(0x2129c3,1,3),(0x2123da,1,4),(0x212a9a,1,5),(0x2129df,1,6),(0x2129f8,1,7),(0x212e41,1,8),(0x212eb8,1,9),(0x212abb,1,10),(0x212c02,1,11),(0x212cf2,1,12),(0x56ac2890,1,53),(0x109799,2,2),(0x21254a,2,3),(0x212270,2,4),(0x212b30,2,5),(0x2128ff,2,6),(0x21354c,2,7),(0x212f92,2,8),(0x212bf3,2,9),(0x212da3,2,10),(0x212086,2,11),(0x212ae0,2,12),(0x10936d,3,3),(0x21299b,3,4),(0x212fee,3,5),(0x212dd0,3,6),(0x213775,3,7),(0x212d06,3,8),(0x212a74,3,9),(0x212e84,3,10),(0x21231f,3,11),(0x212ab3,3,12),(0x38c3c7,3,13),(0xdad9fa,3,40),(0x1c868c0b,3,51),(0x109e31,4,4),(0x2126f8,4,5),(0x212ca5,4,6),(0x212558,4,7),(0x212d8d,4,8),(0x21287a,4,9),(0x212d3d,4,10),(0x212d4c,4,11),(0x21232e,4,12),(0x10990f,5,5),(0x212ed7,5,6),(0x212c74,5,7),(0x2126f6,5,8),(0x212daf,5,9),(0x21294d,5,10),(0x21301c,5,11),(0x213242,5,12),(0x109750,6,6),(0x212865,6,7),(0x212aaa,6,8),(0x212cb5,6,9),(0x2129b6,6,10),(0x213297,6,11),(0x212c17,6,12),(0x109618,7,7),(0x212010,7,8),(0x212c57,7,9),(0x2129d3,7,10),(0x212f0a,7,11),(0x21394a,7,12),(0x10975c,8,8),(0x212cdf,8,9),(0x212acc,8,10),(0x21337f,8,11),(0x212870,8,12),(0x1095ae,9,9),(0x212a8d,9,10),(0x212c64,9,11),(0x212ac1,9,12),(0x1095bc,10,10),(0x212e13,10,11),(0x212b07,10,12),(0x109440,11,11),(0x212428,11,12),(0x109833,12,12),(0x445a622,13,46),(0x123416ce,13,47),(0x8033587,13,51),(0x1b6b7634,13,53),(0x6d012da,16,53),(0x75331da,23,47),(0x853e434,24,36),(0xa3b3c49,24,45),(0x433a7bf,24,51),(0xc456c4c,24,53),(0x3e998b,24,55),(0x5154eae,24,57),(0x205ae843,25,53),(0x56b0fb55,29,36),(0x23f04a80,29,43),(0x7d800a8,29,46),(0x2ce97b88,29,47),(0x7a8fca,29,50),(0x41179157,29,51),(0x16bae305,29,53),(0x61e2972,29,56),(0x293ae2d,30,53),(0xa338e1,31,39),(0x727f26b6,35,44),(0x1126f02a,35,45),(0x95a7bf47,36,43),(0x59b2020f,36,47),(0x16c01632,36,48),(0x488ecccf,36,49),(0x9f81f,38,47),(0x6542c38,38,53),(0x102149,39,39),(0xaee97b,39,43),(0x4fc7927,39,46),(0x13174af,39,48),(0x74a61d,39,49),(0x67caa1,39,51),(0x6205a,39,53),(0x501db4e,39,54),(0x3a7dc1,40,43),(0x74d4d8,40,46),(0x1890f58,40,47),(0x3e61fa2,41,47),(0x3d59b7ae,43,45),(0x5903f872,43,50),(0x2874167b,43,53),(0x14da2aeb,43,57),(0x714f166a,44,51),(0x2767d0d,44,56),(0x36573473,45,46),(0x48ee9e2a,45,48),(0xbd5d86b,45,49),(0x6358b2a0,45,55),(0x46ac39b,45,56),(0xd7d6c9,46,47),(0x1280b473,46,48),(0x281c0fd7,47,48),(0x183e634,47,50),(0xa9b8e25,47,57),(0x4005bc64,48,51),(0x12266241,49,51),(0xade5e9,49,55),(0xb2f57c6,50,53),(0x3f0f14d3,50,55),(0x3086f9e,51,55),(0x65f7c51d,53,55),(0xc364765,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x176cf0,![40,2,11,-30,10,-21,-25,14,-8,-39,13,0,-18]),(0x98a50,![7,27,11,-23,-40,12,-8,-1,35,12,-9,-19,-32]),(0x66f05,![31,-13,-18,-10,40,-31,1,-27,32,-4,6,4,-35]),(32526,![4,-20,26,38,8,-17,-5,-37,-31,11,7,27,40]),(0x99ac2,![4,-11,-10,-40,-11,-7,-10,31,26,22,16,-29,-14]),(31739,![7,-13,22,23,-18,-1,-18,40,-35,-7,6,-30,39]),(0xdee5b,![13,39,40,-20,-34,-22,-24,3,18,6,-1,-20,-6]),(0x16b20d,![9,0,27,27,0,-6,-18,-25,-17,0,-22,40,8]),(0x244cf,![37,-16,-1,-4,40,-36,-15,-16,10,-12,19,-7,-26])]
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
theorem conclusion : AffineWireTree.Solves t1262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1262

namespace W113Vega13.C00.N1266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,10051,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e3a19381e3737360531052f052e01260a230c1b0816020e5a19]⟩,⟨2,0x2e687,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,52381,0x100100111200,[.raw 2 0x37df57f 31 0x12b020f3a14392d340f331e3232310530192f0421081b04180815060e731b]⟩,⟨2,46460,0x1001011020011,[.raw 2 0x1f75ff5 32 0x1300219397d384b357d2e642d192c7d2b01280127032632231420281002c51b]⟩,⟨2,50389,0x112101010001,[.raw 2 0x35dddfd 28 0x4b391938643719334b31192e192d04280127281d141c029317013a02]⟩,⟨2,43353,0x1011011020011,[.raw 2 0x1d75ff5 34 0x193564341932323101c830322f01af2e03280227141d0a190a14460d02de1b012b02]⟩,⟨2,13692,0x111011000211,[.raw 2 0x3575ff5 29 0x1e3a19381e3737360531052f052e01260a230c1b0816020e5a19012c02]⟩,⟨2,22808,0x1011011000211,[.raw 2 0x1d75ff5 31 0xf3a14392d340f331e3232310530192f0421081b04180815060e731b012b02]⟩,⟨2,43008,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,5150,0x1010210101110,[.raw 2 0x1df7757 21 0x534052f052e052c0a240219041404101411013702]⟩,⟨2,21444,0x1012010101110,[.raw 2 0x1df7757 34 0x1e13a323519347d31642f01e12e322c0228082764230a160a10320d03901b013702]⟩,⟨2,31185,0x1000110101120,[.raw 2 0x1fd775f 8 0x13a022404013802]⟩,⟨2,13793,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x13302013a0139012f022402220a]⟩,⟨2,88114,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13302013a0139012f022408]⟩,⟨2,42756,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013a02]⟩,⟨2,0x1a439,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,26468,0x110110201110,[.raw 2 0x35d7f57 14 0x13a0139012f022402220a013302]⟩,⟨2,50732,0x110112001110,[.raw 2 0x35d7f57 12 0x13a0139012f022408013302]⟩,⟨2,31943,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,66743,0x1002010101110,[.raw 2 0x1ff7757 28 0x13a024b391938643719334b31192e192d04280127281d141c029317]⟩,⟨2,41866,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a020138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1266.length) := [(18459,0,0),(36704,0,1),(36816,0,2),(36770,0,3),(36553,0,4),(36891,0,5),(36918,0,6),(36629,0,7),(36871,0,8),(36925,0,9),(36941,0,10),(36720,0,11),(36739,0,12),(18497,1,1),(37066,1,2),(36790,1,3),(36823,1,4),(36745,1,5),(36684,1,6),(36723,1,7),(36787,1,8),(36689,1,9),(36673,1,10),(36702,1,11),(36735,1,12),(18678,2,2),(36636,2,3),(36389,2,4),(36867,2,5),(36778,2,6),(36341,2,7),(36806,2,8),(36780,2,9),(36813,2,10),(36432,2,11),(36493,2,12),(18388,3,3),(36907,3,4),(36812,3,5),(36800,3,6),(36989,3,7),(36844,3,8),(36787,3,9),(36777,3,10),(36790,3,11),(36723,3,12),(0x106eef,3,35),(0x329ac1,3,36),(75363,3,40),(0x2bcfda,3,44),(0x633ac,3,48),(0x3fa3b,3,52),(18673,4,4),(36678,4,5),(36591,4,6),(37412,4,7),(36825,4,8),(36591,4,9),(36636,4,10),(37039,4,11),(36986,4,12),(18415,5,5),(36855,5,6),(36530,5,7),(36731,5,8),(36905,5,9),(36908,5,10),(36837,5,11),(36897,5,12),(18474,6,6),(36631,6,7),(36793,6,8),(36943,6,9),(36927,6,10),(36804,6,11),(36801,6,12),(18675,7,7),(36753,7,8),(36645,7,9),(36628,7,10),(37265,7,11),(37160,7,12),(0x21f1bc,7,47),(18349,8,8),(36826,8,9),(36800,8,10),(36885,8,11),(36894,8,12),(18471,9,9),(36924,9,10),(36781,9,11),(36781,9,12),(18425,10,10),(36705,10,11),(36770,10,12),(18385,11,11),(36727,11,12),(18335,12,12),(0x8bb23,12,35),(91959,12,43),(0xe565c,12,44),(21958,13,36),(90383,13,45),(0x68929,13,53),(0x44b13,24,36),(0x434c8,29,35),(88251,35,39),(74517,35,40),(0x480091,35,44),(0xa1088,35,45),(0x14e947,35,49),(0x117ead,35,53),(0xcd9e7,35,55),(0x76592,36,44),(0x1fd7f5,36,46),(0x67c40,36,48),(0x1c78b1,36,49),(0x1fc20a,36,55),(0x8bd1f,36,56),(0x17e1a2,36,57),(2159,38,45),(35717,39,46),(11340,39,47),(835,39,51),(11055,39,53),(28267,39,55),(1208,40,40),(20810,40,44),(5226,40,46),(42211,40,53),(0x10681a,43,44),(0x5f016,43,55),(73243,44,44),(0xc3eb8,44,45),(0x18832,44,51),(0x18b1b0,44,58),(0x6b0ba,45,45),(0x2696a,45,46),(0x4ab19,45,48),(0x1bc3c,45,52),(0x19880,45,57),(0xba81f,45,58),(0x5c2f0,46,51),(0x23fa8,46,55),(0x6c6da,47,47),(87964,47,52),(49820,47,54),(0x67edb,47,57),(0x72613,48,53),(821,50,51),(0x7395b,50,55),(0x52cd1,51,51),(0xe239a,51,58),(0x94218,52,58),(88703,53,54),(0x68e36,53,55),(26259,53,57),(0x1296ed,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(866,![5,-1,15,17,4,-21,-5,-30,-20,0,-1,34,40]),(477,![15,-3,24,-6,-36,12,12,-40,1,13,14,-17,-12]),(0xb7efa,![0,1,0,1,-1,0,0,1,-1,0,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t1266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1266

namespace W113Vega13.C00.N1268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27ce9,0x100100111200,[.raw 2 0x37df57f 32 0x12b027d3b193902933419337d32029331192f01270426321b0a18321504a619]⟩,⟨2,0x1c10c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,70315,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,9984,0x100100121100,[.raw 2 0x37df75f 32 0x12b02193564341933193101e130322f01af2e03280227141d1414460d02de19]⟩,⟨2,0x26ee4,0x1001011020011,[.raw 2 0x1f75ff5 34 0x13002193a7d38193501af2e322d192c01af2b0228032732231410140f140e02c51b]⟩,⟨2,0x40184,0x101201010001,[.raw 2 0x377ddfd 19 0x137020534052e0a240219041404100a03140f]⟩,⟨2,21051,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,33784,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,95888,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,2585,0x1011011020011,[.raw 2 0x1d75ff5 32 0x193564341933193101e130322f01af2e03280227141d1414460d02de19012b02]⟩,⟨2,66398,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1268.length) := [(16496,0,0),(36047,0,1),(35356,0,2),(36128,0,3),(34965,0,4),(36477,0,5),(35529,0,6),(35386,0,7),(35998,0,8),(35782,0,9),(34814,0,10),(35542,0,11),(35857,0,12),(17433,1,1),(35383,1,2),(35361,1,3),(35414,1,4),(35264,1,5),(35170,1,6),(35187,1,7),(35175,1,8),(35519,1,9),(35291,1,10),(35319,1,11),(35424,1,12),(17422,2,2),(35464,2,3),(36197,2,4),(35341,2,5),(35035,2,6),(36016,2,7),(35366,2,8),(35122,2,9),(35166,2,10),(35148,2,11),(35105,2,12),(17475,3,3),(35381,3,4),(34841,3,5),(35465,3,6),(35332,3,7),(35180,3,8),(35066,3,9),(35746,3,10),(35338,3,11),(35149,3,12),(0x4abfa0,3,35),(0xabf99,3,53),(0x973e3,3,59),(16705,4,4),(35384,4,5),(35992,4,6),(34999,4,7),(35467,4,8),(35891,4,9),(36045,4,10),(35945,4,11),(35856,4,12),(17276,5,5),(35390,5,6),(35785,5,7),(35065,5,8),(34985,5,9),(36037,5,10),(35363,5,11),(35058,5,12),(17559,6,6),(35489,6,7),(35309,6,8),(35325,6,9),(35135,6,10),(35267,6,11),(35256,6,12),(16688,7,7),(35268,7,8),(35610,7,9),(34934,7,10),(35502,7,11),(36039,7,12),(17584,8,8),(35232,8,9),(35528,8,10),(35394,8,11),(35305,8,12),(17494,9,9),(35540,9,10),(35292,9,11),(35109,9,12),(17245,10,10),(35062,10,11),(35441,10,12),(17533,11,11),(35031,11,12),(0xe3f6f,11,44),(17408,12,12),(0x1006d7,12,59),(0xcf15c,13,36),(0x1e699,13,44),(0x1afe9,13,45),(0x1bc43,14,59),(0x29cab,15,59),(0x54fc7,16,58),(65512,16,59),(31249,17,59),(95500,24,51),(0x2ec78,27,59),(0x337dc,28,59),(0x4c159,29,59),(0x2dce1,31,59),(86290,33,59),(0x3282b,35,35),(0x3e224,35,47),(0xd26b8,35,49),(0x7f6eb,35,51),(0xb219e,35,53),(0x213f57,35,58),(33988,36,40),(0xbcdd5,36,48),(0x49765,36,55),(1612,38,51),(24893,38,53),(13918,38,59),(230,39,39),(4850,39,44),(61631,39,46),(54498,39,52),(17965,39,57),(23486,39,58),(0x1fef67,43,44),(0x759d5,43,52),(0x3227f,43,58),(0xeae35,44,45),(0x38598,45,45),(0x5bff7,45,48),(0x7decc,45,49),(0x4ff97,45,52),(0x107441,45,57),(0xc0ff8,45,58),(0x74c71,45,59),(87507,46,46),(0xcdc65,46,50),(0x97360,46,51),(0x77310,46,55),(0x19f15,46,57),(0x16bb6d,46,58),(0xad548,47,48),(0x5c847,47,50),(0x1a072,47,53),(0xe8aed,47,55),(0x28302,47,57),(0x10d334,48,53),(33505,48,55),(0x27093,49,51),(30837,49,58),(0x2439e,50,50),(0xdfd8f,51,53),(0xd1943,51,55),(0xab43a,51,56),(0x98eef,51,57),(0x75a50,52,55),(0x477de,53,57),(0x5fe1d,53,58),(74200,54,58),(0x11aee1,55,55),(0x63610,56,58),(6724,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1081,![6,3,19,-7,-15,10,20,3,14,15,-18,-33,-40]),(680,![12,-9,22,-5,-27,0,8,-40,-5,8,4,9,15]),(0x1ca8a,![2,-4,-1,2,0,1,-1,2,-1,3,-1,0,0]),(325,![20,-40,-7,19,-5,9,-15,16,-5,27,-11,0,4]),(283,![40,-3,2,-19,-14,-33,5,25,-10,-10,32,4,-13])]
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
theorem conclusion : AffineWireTree.Solves t1268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1268

namespace W113Vega13.C00.N1269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ece1,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x19e55,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f38193728360a31052f052e01270a23021a061804162d17]⟩,⟨2,12299,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b0130012b06012f02]⟩,⟨2,24846,0x100100111200,[.raw 2 0x37df57f 32 0x12b0214390a374b34413350311430282f0f2e03270a210a1b061a0a1801a01b]⟩,⟨2,0x22432,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13002013b012f012b06]⟩,⟨2,41029,0x100100121100,[.raw 2 0x37df75f 32 0x12b020a3b05353c3419330a3205317d30282f5f2e01280c1d1414320d01dc1b]⟩,⟨2,57814,0x101201010001,[.raw 2 0x377ddfd 19 0x137020534052e0a240219041404100a03140f]⟩,⟨2,83587,0x121001010011,[.raw 2 0x377ddf5 8 0x13802013b020304]⟩,⟨2,60179,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0x24a4b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩,⟨2,0x1fca3,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13302013b012f012b020108]⟩,⟨2,1822,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1269.length) := [(14654,0,0),(29255,0,1),(29172,0,2),(29321,0,3),(29437,0,4),(29381,0,5),(29307,0,6),(29421,0,7),(29337,0,8),(29296,0,9),(29335,0,10),(29364,0,11),(29446,0,12),(14549,1,1),(29253,1,2),(29420,1,3),(29458,1,4),(29202,1,5),(29266,1,6),(29334,1,7),(29154,1,8),(29219,1,9),(29550,1,10),(29759,1,11),(29681,1,12),(13990,2,2),(29345,2,3),(29899,2,4),(29567,2,5),(28801,2,6),(30465,2,7),(29745,2,8),(28728,2,9),(29653,2,10),(29262,2,11),(29302,2,12),(14633,3,3),(29354,3,4),(29369,3,5),(29306,3,6),(29331,3,7),(29336,3,8),(29362,3,9),(29300,3,10),(29305,3,11),(29378,3,12),(10321,3,33),(0xdb5ae,3,43),(0x2f53f3,3,44),(0x16a2bc,3,51),(0xf1aba,3,56),(14538,4,4),(29318,4,5),(29584,4,6),(28952,4,7),(29256,4,8),(29629,4,9),(29152,4,10),(29155,4,11),(29197,4,12),(14566,5,5),(29306,5,6),(29076,5,7),(29032,5,8),(29399,5,9),(29424,5,10),(29755,5,11),(29675,5,12),(14391,6,6),(29834,6,7),(29376,6,8),(28947,6,9),(29650,6,10),(29661,6,11),(29607,6,12),(0x1ff27,6,55),(14151,7,7),(28852,7,8),(29897,7,9),(29170,7,10),(29637,7,11),(29617,7,12),(14416,8,8),(29493,8,9),(29470,8,10),(29981,8,11),(29925,8,12),(14475,9,9),(29549,9,10),(29462,9,11),(29452,9,12),(14563,10,10),(28989,10,11),(29027,10,12),(59716,10,53),(14175,11,11),(28400,11,12),(14219,12,12),(0xce6a4,13,44),(0x7fe14,13,47),(0x3c444,13,53),(0x2fd7a,13,58),(0x4ab31,15,53),(0x1cee7,17,44),(0x2d934,17,53),(0x55bb5,18,47),(0x37171,18,53),(81375,23,53),(10744,24,52),(85872,24,58),(0x36977,25,47),(0x58d6d,25,53),(0x4540f,25,55),(52427,28,47),(24622,28,53),(31132,29,47),(0x2c6f4,29,55),(6062,31,39),(39370,31,55),(0x54b54,32,53),(0x3ac9d,32,55),(0x33a9c,33,47),(35457,33,55),(31177,35,39),(0x8fc59,35,44),(0x4de09,35,45),(0x1f079f,35,49),(0x14c53f,35,58),(0x9be7c,36,43),(0x1c3258,36,46),(0x215f4,36,49),(45782,39,43),(31140,39,46),(28274,40,46),(10561,40,47),(3392,40,53),(27825,41,47),(6686,41,53),(0x1712ea,43,44),(0x55634,43,45),(0x28f24,43,46),(0x6e99a,43,58),(24097,44,44),(0x14611a,44,51),(0x68e85,45,45),(0x7459f,45,48),(0x2cd18,46,48),(0xc04f7,46,50),(0x6ec1f,46,55),(0x2dcc0,46,58),(0x11d3eb,47,50),(0x3ec14,48,48),(0x5d533,48,51),(0x96f87,48,58),(0x297fd,50,52),(0xdf5db,50,53),(0x3a933,50,54),(0x2c646,50,56),(67516,50,58),(56459,51,51),(0x78f93,51,55),(0x2b5eb,51,56),(0x21732,51,58),(0x52d61,52,55),(0xa7133,55,55),(0x37d34,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1030,![3,17,11,0,-12,13,19,0,21,11,-17,-40,-38]),(746,![4,-1,40,0,-14,-10,17,-37,-18,19,-6,10,9]),(2724,![9,19,19,0,-14,-3,-40,1,5,-4,11,3,-8]),(21713,![4,-2,2,0,1,-1,0,2,-3,-3,0,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t1269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1269

namespace W113Vega13.C00.N1270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x575ef75e0cb15c0,0x100100121100,[.raw 2 0x37df75f 34 0x12b0219397d3432324b3101e130322f01e12e032802271e1d14190a14640d03c21b]⟩,⟨2,0x30ae977abcbf7e0,0x100100111200,[.raw 2 0x37df57f 27 0x12b0205372834143328311430142f142e0127061b06110a025017]⟩,⟨2,0x5ffd06fe5371ab0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x9ce7ffc1fa96730,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f38193728360a31052f052e01270a23021a061804162d17]⟩,⟨2,0x9b492e442706630,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13002012e020b04]⟩,⟨2,0x1c10c1fde09da80,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013802]⟩,⟨2,0x2778eefc801a690,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x1bddd457aa374c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013602]⟩,⟨2,0x39197e3cd66c070,0x1010010101112,[.raw 2 0x1df7757 27 0xf3905350f34052e052d0a230221022002160210020f1917013702]⟩,⟨2,0x2d58eaf93fe5e90,0x1010210101110,[.raw 2 0x1df7757 25 0x5390a34053205300f2e0a24021f021906140a102815013702]⟩,⟨2,0x4dc1477583ae180,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1270.length) := [(0x6afee175f9a0fe0,3,13),(0xe5df0f34d4ca80,3,39),(0x24e1e50694ca7cf0,3,56),(0x264739c3b01fdbd0,12,47),(0x250b36dac892ac0,13,13),(0x4a15094f4647bab4,14,44),(0x7c06b42117fce08,16,43),(0xfb1424b0b359e00,16,47),(0xdb23f2f1116cdc8,17,44),(0x684c2f27d606c8e,17,57),(0x119760848f4259ce,21,57),(0x13706ce711db310,22,44),(0x83581a080a5389c,23,57),(0x1f71a90c6274040,24,24),(0x114e39b567dda30,24,48),(0x28eec8760c27e996,24,57),(0x81152f56580a810,25,57),(0x778845fe3c868f0,27,55),(0xff6ce7441e8dbf6,27,57),(0x10e48348892fcc0,29,46),(0x59ab309ddaa2000,29,54),(0xed8f4b7bc48fdf0,29,55),(0x134f3fdce3e8d44e,30,46),(0x5ca552af1a2df0,30,55),(0xe81ec266de1cd36,31,46),(0x571a4421870db20,31,49),(0x1cf76fd30d4fb0,31,53),(0x2bc67834e1b54804,32,44),(0x14d5af3aaa486a10,32,47),(0x46f245d60d801d0,33,53),(0x28b993e7d8b5fb18,33,57),(0x757c973e1b5360,35,40),(0x18f0a0225b7b9e28,35,44),(0x4bdfc2b4d5984720,35,45),(0x27d1ab143315f040,35,51),(0x5b02f55a9068b864,36,43),(0xa296684539df25b2,36,46),(0x5a2be955782cb40,36,47),(0xfdce116537749cb0,36,48),(0x1bd8b4b68be41a6,38,44),(0x9d42d5b59d3d17,38,57),(0x3939a3d85fbd80,39,39),(0x1e47324d52f6ba6,39,43),(0x6ce5ceaf742b106,39,46),(0x1bb3115f83569b8,39,48),(0x163bfedd50838a0,39,49),(0x361caf8d0fc481c,39,52),(0xbc1d4bbeba0ffd4,39,54),(0x99cdb71b03100a8,39,55),(0x34b67b955746ede,39,57),(0x14df2018d1d82d8,40,43),(0x2423257ae3042a,40,44),(0x1a5862160c83168,40,47),(0x120171b8e8dd710,40,48),(0xf02b0e3bd542d3,42,46),(0x24bc09247c0e0f1,42,57),(0x77bd727ece501a5a,43,44),(0x3ae7153257f12816,43,52),(0x203835eca5cc64f4,44,47),(0x30005c5d99021470,45,45),(0xb77d4ce1beb71b6,45,52),(0x129b0b0c46039d40,45,53),(0x1310b4f06829271a,45,54),(0x5230ba6aca208aa1,46,46),(0x31830aba0fc74894,46,51),(0x59385344ec63cdfe,46,52),(0xafcc281d9641cd9d,46,55),(0x2a79c68afb203230,47,56),(0x2fd817daf1b0248,48,50),(0x210d99934bd14f2e,48,57),(0x3302cf6ca150d80,49,49),(0x4eade7daebeac18,51,56),(0x1328a4cd428630d6,52,53),(0x93f3937e36126220,52,54),(0x1cd66af15c1cd7c4,52,55),(0x1d89a887f955e170,52,56),(0x31c50c2d2b941efb,52,57),(0x94a18ecdb67d34a,53,54),(0x485f0b0a276c2a8,53,55),(0xb800e74f0a743264,54,55),(0x58f06d9ac9b66758,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1270

namespace W113Vega13.C00.N1271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38ca495a6e9253824a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x13a05f49c902d63aa9c,0x100100111200,[.raw 2 0x37df57f 27 0x12b0214372834053328311430142f142e0127061506110a025017]⟩,⟨2,0x1683b2581bfc2013160,0x100100121100,[.raw 2 0x37df75f 32 0x12b02193564341933193101e130322f01af2e03280227141d1414460d02de19]⟩,⟨2,0xcd72bf9a6af85df5bc,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13002012b020a04]⟩,⟨2,0x1b66c7915e4082f9dc,0x1011011000211,[.raw 2 0x1d75ff5 27 0x14372834053328311430142f142e0127061506110a025017012b02]⟩,⟨2,0x38d4ddc4e21f3bb6240,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x19b0e562de1dd45530,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x138023235012a0284231420141e3e1d141c141a0a0e140d01cd15]⟩,⟨2,0x10bf495997b32aacd8a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0xa5e8a47c24d7d73f4,0x1010210101110,[.raw 2 0x1df7757 29 0xa3805350f34053205300a2f142e1424022104190a140e103c19013702]⟩,⟨2,0x16fd46e7ba7a9fc526,0x111001210011,[.raw 2 0x357ddf5 27 0x3235012a0284231420141e3e1d141c141a0a0e140d01cd15013802]⟩,⟨2,0x1c665b86deea04b2810,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x457a65888f56a1fbc0,0x110101010102,[.raw 2 0x35ddddf 27 0xa370f3405330531052d0a2b0420041d020f141301380135012f06]⟩,⟨2,0x34a165374e62b4dea60,0x1001010101012,[.raw 2 0x1f77777 27 0x1380135012f060a370f3405330531052d0a2b0420041d020f1413]⟩,⟨2,0x59d51fddb3c2161284,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1271.length) := [(0x1020f0bfb660bc969790,3,13),(0x161db0484c59d27cdc8,13,13),(0x876d21b6c6ad97ea564,13,43),(0x91df41630085aaf51b8,13,44),(0x26f272bbcf220c5a6c8,14,54),(0x17231fd37ea0f9efd8a,15,56),(0x293765ea71a28bfb48c,16,44),(0x1bc66e9d99fb09eba28,17,43),(0x2a9f4a3585bea0043d4,17,44),(0x1614dd7324e17f5e7bc,18,44),(0x19eff01617c5a50d060,18,47),(0xcd005d61863da701ac,18,48),(0x2f4813a5da1a83089f0,20,35),(0x2d3402b8194a8258708,20,47),(0x19dc7ee4e1fd5500eb8,20,53),(0x54274c8c494f32f25c,20,55),(0x1d48171f871e723d9d8,21,47),(0x759b91c09dcf1f8b728,21,53),(0x16e7d048042ac49d85a,21,56),(0x83254e8b656da42cb88,22,47),(0x1ab9a87012ef0dfa784,23,47),(0x7207bb8a570f6aa2fb8,24,53),(0x1c737e12dc9d5be01f0,25,29),(0xcc665248d10bac0c38,25,48),(0x361aa43df4392498150,25,53),(0xbe1d195d790ba113d8,26,47),(0x28c8d722c69b8534a30,26,53),(0xd17cb775091f9add638,26,56),(0x12726c367a6b428ba34,27,53),(0x694aa305927e870937c,27,55),(0x1f715f4a152e2bd62ec,28,46),(0x12d115c7e2ac747458,29,43),(0x117b95674ef3f8b72248,29,46),(0x4d78eab4d97369811c,29,48),(0x3105ae3485dc0078d2c,29,53),(0x4dd89e51b7597c083ec,29,54),(0xc97d260b4b122a2ed24,29,55),(0x5f15191a061858d0674,30,46),(0x5204eb95b55f140a16c,30,48),(0x2a0294a3343837dc23c,30,55),(0xa2db328e321269c3932,30,56),(0x95d108420c030a5148,31,49),(0x7c0ce992fbd6f1bb98,31,54),(0x254ed53ddf009481e66,31,56),(0x4961f12198f87016de0,33,35),(0x7d4d93a2628d3f970,33,39),(0x3f7003a79706fc0f858,33,43),(0x51a35ebbe81ba170440,33,47),(0x166ed5a740b2c6cca90,33,53),(0x93601d0fc3f48234d8,35,38),(0x1d714747ec0cf0c9774,35,40),(0x5def5ca7d089a7ed140,35,50),(0x1cecee46552f6694c0e,38,56),(0x130a0e3593fde3d10e,39,39),(0x1253f3522e6482fb52,39,44),(0x11b674b1cd94e695346,39,46),(0xe04d3ae0aecbcd593a,39,47),(0x804352a19d06572048,39,48),(0x1ae26d34b7094d94fa,39,52),(0x161941f15236590681c,39,53),(0x1f5eb7051920fc4cccc,39,54),(0x18b2a756ad15c3bd188,39,55),(0x22b41112e412967262,40,47),(0xb0dacd046278e02db2,40,48),(0xa86ab7c7423ff5910f,40,56),(0x107e9189e3c8a53fcf0,41,47),(0x3e5406998e9ef4556,41,56),(0x4c58fb2b147fcfc482,42,46),(0xc0b5ca1364a8fbde8c,42,49),(0x1e27d2dfa4b4ed58d2,42,54),(0xa87b0f1cf076c8eb4e,43,50),(0x3dc803c314498c402de,45,49),(0x5913668114bdfeb6376,46,46),(0x384ffaabb0f9686d434,46,51),(0x157dce289baaf57a2b85,46,56),(0x8253c40abb711c72a2c,49,54),(0x915d57152a3d378d6f4,49,55),(0x5dbe4b211aff7fe3a04,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1271

namespace W113Vega13.C00.N1274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1acb054335a231a0a7e,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13702012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x159d5b943159ed191d2,0x110120101100,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,0x88f19f07f4d0f4ac834,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x34d0a0c9cfbe108718e,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020f3705340533052f061d0214020d0a0f]⟩,⟨2,0x4874a60834f36820f0,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x22d7277e857b32ea7d6,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013602]⟩,⟨2,0x30be30931cfaab2ac4,0x110201001110,[.raw 2 0x35fdf57 21 0x136020a370533052d0a22041d02190218020d0a11]⟩,⟨2,0x784a86a8e9820204b4,0x110102001110,[.raw 2 0x35dff57 19 0x136020a350f33052d0a2206190218020d140f]⟩,⟨2,0x3e16b0d7a1730893ac2,0x110101001210,[.raw 2 0x35ddf77 23 0x136020a350f331431052d142b0a2206190218020d1413]⟩,⟨2,0x856eaff9d866e1cbe2,0x110101001120,[.raw 2 0x35ddf5f 8 0x136020130022204]⟩,⟨2,0x11ef3fc5127ca5787ac,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0x14d17c7a03c506c4ee0,0x111001010211,[.raw 2 0x357ddf5 25 0x53605330f310a30052f0f2b0a230420041d020e0f15013702]⟩,⟨2,0x18e78f68267c53c7c6a,0x1011010000211,[.raw 2 0x1d77ff5 21 0x131020536053505330f2b0220021f041902111411]⟩,⟨2,0xcd07b6eaa0226341ca,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020133012f012b022408]⟩,⟨2,0x791f210eb9b461b5f6,0x1000100110102,[.raw 2 0x1fdf5df 12 0x1330131012b022408012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1274.length) := [(0x4d41a23efde4c01ceb8,3,33),(0x32d72c7bbc978c804f2,3,40),(0x1b9b30e72f9eaeedbd4,13,13),(0x24048bfc361d58556ac,13,14),(0x5817152acdb8b940288,13,35),(0xb0df128884c575efd36,13,43),(0x7d62ddad97b93cc33e,13,47),(0x45fabd851bcb7e7f6a0,14,44),(0x22fee6dc9954071424c,14,47),(0x2d486d69f5a81ee3fcc,14,49),(0x41fae913574e0035f82,15,44),(0x573aa6339bc171721e8,16,45),(0x2bdc8ec474ecdf0db28,16,48),(0xfcd0711678f7063d06,16,49),(0x137398b9a2d14c4f8b4,16,52),(0x68c71940641a9faf166,16,53),(0x3e6b7bceb48343b24c,17,43),(0xa497a1d26be52390cc,17,54),(0xf02fc0db87878d4ce4c,18,43),(0x21bd118bf3bd5d11fbe,18,44),(0x1685b3ff3f015eb63f8,18,48),(0x765386458788c99f140,18,49),(0x1190b406de7e731ee4c,18,54),(0x14cc7c0be2bd89118b8,19,43),(0x41eb30a0eefcdca163c,19,47),(0xd5c3295c318f21f6468,20,35),(0x7beafa7c3d787070360,20,43),(0x577b12a3d73686e8a04,20,51),(0x17ce9b967ca7fbffd3c,22,26),(0x36830c43a484633837a,22,45),(0x33fa2c1a777edbd9490,23,51),(0x1d3020f010c8b78ee9c0,24,34),(0x3e73d5fb12cd3749cd8,24,35),(0x202e1f14fb3f7f8f67e,24,45),(0x23294a7c2ff7b222816,24,51),(0x63bae6d5e343436fb90,26,35),(0x134ce4f6feb709ecc16,26,47),(0x9ded1cf2b2532c69f9c,26,49),(0x5896e295ad7e1f5e528,27,29),(0x38886a4db74ae4ab1a4,28,29),(0x17227411f4e0aab7e32,28,46),(0x34a8632def1074e8c88,28,54),(0x734a164fb583e910774,29,29),(0x69090c59f3a1048e98,29,30),(0x113f8c44feed8a906a,29,39),(0x21315e6a137d8181826,29,43),(0xca037640e4aab5f343e,29,46),(0x34598fbd1f0e4bf0f8e,29,47),(0x84073aabbb0d32986a4,29,51),(0x531ca242df323226898,30,46),(0xffb682c889011179b6,31,49),(0x1197f061346c1cf89910,33,35),(0x1ff851f8eb84d687632,33,43),(0x41dd0a451f7bbafe5ec,33,44),(0x11304fa7385043954e4,33,51),(0x58e54849928c2467a4e,35,41),(0xc45eacae51943e481c,38,47),(0x5189a906da2b14a388,38,51),(0x2038f9a11cbca0d1799,38,55),(0x541e7287b6e5877739,39,43),(0x13130a75a25cb358222,39,48),(0x3d75a7e0547756a25b,39,49),(0xf1629982355e128307,39,54),(0x6f9e94a483eb379ef5,40,45),(0x2d3a3536091e5fdc65,40,47),(0xa3e52d11e9a4fa66f5,40,48),(0x28f5141bb0d712234b,40,49),(0x4764747be18b1fc9d5,40,54),(0x1966c7b1cc1fbbd19db,41,51),(0x205f0036ccc20a5d09c,41,55),(0x2fbdec6c61acbd0f48,42,46),(0x3c73d8bb5de8c28c56,42,47),(0x80df8a4240705528d9,42,49),(0x15a1d5e4bc1386fea80,42,54),(0xa45f02cd80a744c94f,42,55),(0x50734db4741ebee683b,45,45),(0x1439371e9a98225e833,45,49)]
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
theorem conclusion : AffineWireTree.Solves t1274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1274

namespace W113Vega13.C00.N1276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,30490,0x110110201100,[.raw 2 0x35d7f5f 10 0x138020b040133020104]⟩,⟨2,88825,0x20110101100,[.raw 2 0x3fd775f 8 0x138020137020c04]⟩,⟨2,85872,0x10110201100,[.raw 2 0x3dd7f5f 10 0x138020133020b020106]⟩,⟨2,0x2d4eb,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a380a370530052f0a2b021b0219060d1411]⟩,⟨2,0x29b1a,0x110102001110,[.raw 2 0x35dff57 25 0x1360205380f352833142d052b05250a2312190618060d3c15]⟩,⟨2,93138,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04013802]⟩,⟨2,35586,0x110101001210,[.raw 2 0x35ddf77 23 0x1360205380a330a31052d0f2b04190218020e020d0f13]⟩,⟨2,0x27ce9,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020c04013702]⟩,⟨2,47936,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,63046,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,35700,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1276.length) := [(28861,0,0),(57917,0,1),(57694,0,2),(57495,0,3),(57504,0,4),(57888,0,5),(57628,0,6),(57798,0,7),(57280,0,8),(57344,0,9),(57387,0,10),(57972,0,11),(57915,0,12),(29084,1,1),(58101,1,2),(57616,1,3),(57245,1,4),(57997,1,5),(57507,1,6),(57825,1,7),(56911,1,8),(56937,1,9),(57238,1,10),(58341,1,11),(58302,1,12),(28979,2,2),(57667,2,3),(57142,2,4),(58003,2,5),(57609,2,6),(57918,2,7),(57108,2,8),(57098,2,9),(57401,2,10),(58268,2,11),(58167,2,12),(28850,3,3),(57565,3,4),(57700,3,5),(57638,3,6),(57691,3,7),(57759,3,8),(57645,3,9),(57714,3,10),(57599,3,11),(57596,3,12),(29033,4,4),(57445,4,5),(57783,4,6),(57552,4,7),(58178,4,8),(58230,4,9),(57919,4,10),(57086,4,11),(57073,4,12),(28892,5,5),(57559,5,6),(57637,5,7),(57171,5,8),(57205,5,9),(57323,5,10),(58182,5,11),(58180,5,12),(28812,6,6),(57585,6,7),(57803,6,8),(57743,6,9),(57759,6,10),(57442,6,11),(57500,6,12),(28807,7,7),(57448,7,8),(57452,7,9),(57485,7,10),(57854,7,11),(57893,7,12),(29341,8,8),(58540,8,9),(58295,8,10),(56702,8,11),(56749,8,12),(50915,8,54),(29247,9,9),(58273,9,10),(56654,9,11),(56705,9,12),(29035,10,10),(57057,10,11),(57104,10,12),(29297,11,11),(58587,11,12),(0x9019b,11,47),(29260,12,12),(0x55e78,13,44),(0x29019,14,47),(0x41c01,15,47),(0x3aeff,16,43),(0x22786,16,44),(0x43a14,16,45),(0x3aed9,16,47),(0x4f943,16,49),(0x98e48,18,43),(5372,18,49),(0x2eac7,18,56),(83713,19,43),(0x1c274,19,47),(0x4bf5b,20,43),(270,20,45),(0x1c82a,20,51),(0x555b2,20,54),(14039,22,39),(4902,22,45),(0x19f01,24,34),(0x92652,24,51),(67141,24,54),(0x283f9,24,55),(7018,25,39),(64372,25,45),(3929,26,39),(39072,26,45),(14618,27,51),(0x5571c,27,54),(50334,28,47),(2737,29,29),(0x444b9,29,43),(44674,29,47),(0x1dbf1,29,50),(0x7512e,29,51),(0x6ebcd,29,54),(0x55cbc,30,43),(0x1eab1,30,45),(0x2e867,30,54),(78598,31,54),(94375,32,47),(51694,33,45),(0x372bfe,34,43),(0x23c854,34,48),(0x1d3c5e,34,49),(0x332a21,34,51),(0x9713a,34,54),(0x2b8a97,34,56),(27162,35,39),(0x38612b,35,44),(78518,35,47),(0x28a812,35,48),(0x227f8a,36,43),(0xd6f23,36,49),(0x5b297a,36,51),(7510,39,43),(61438,39,44),(3130,39,46),(26414,39,51),(23169,39,52),(8151,39,56),(41425,40,47),(60429,43,43),(0x1026c3,43,54),(0x19a4ea,44,44),(0xc4605,44,49),(0x16ba50,44,53),(0x1b1444,45,46),(0x40a9e,45,47),(0x459de,45,48),(9375,45,56),(0x62492,47,51),(0x19444,47,52),(0xd799c,48,55),(0xa8df3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58821,![3,0,1,0,-4,3,1,-2,1,2,-2,-2,-2]),(619,![13,29,23,-2,-23,20,-6,9,-39,-38,-25,40,38]),(2079,![30,1,23,13,23,-40,-2,-32,-2,22,-16,8,21])]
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
theorem conclusion : AffineWireTree.Solves t1276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1276

namespace W113Vega13.C00.N1277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7ecede3,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,0x6175831,0x110110201100,[.raw 2 0x35d7f5f 23 0x13502220405380a360a33052c0a22021d061902161411]⟩,⟨2,0x9358db,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x5380a360a33052c0a22021d0619021614110135022204]⟩,⟨2,0x43d8795,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x6a4f3e9,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020135022204]⟩,⟨2,0x4ae08ab,0x111001020011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩,⟨2,0x5ee772,0x110120101100,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,0xef2188,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013602]⟩,⟨2,0x3c18fbd,0x1101001020011,[.raw 2 0x177dff5 8 0x13802012e020704]⟩,⟨2,0x5856027,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0xcc015d9,0x110102001110,[.raw 2 0x35dff57 19 0x136020a350f33052d0a2206190218020d140f]⟩,⟨2,0x457328,0x1011010000211,[.raw 2 0x1d77ff5 21 0x131020536053505330f2b0220021f041902111411]⟩,⟨2,0x3e9a46b,0x1001010110201,[.raw 2 0x1f775fd 23 0xa350f331431052d142b0a2206190218020d1413013602]⟩,⟨2,0x1ee809d,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020133012f012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1277.length) := [(0x99ad6,0,0),(0x133263,0,1),(0x1332df,0,2),(0x13310a,0,3),(0x1331fe,0,4),(0x132f62,0,5),(0x133124,0,6),(0x13348c,0,7),(0x13313a,0,8),(0x1335d2,0,9),(0x133199,0,10),(0x13318c,0,11),(0x1335f8,0,12),(0x99900,1,1),(0x132f9e,1,2),(0x13366d,1,3),(0x1333cf,1,4),(0x13375d,1,5),(0x1331d3,1,6),(0x132fc7,1,7),(0x133405,1,8),(0x1334eb,1,9),(0x133306,1,10),(0x1334a7,1,11),(0x132c67,1,12),(0x44ca8684,1,45),(0x9983f,2,2),(0x1336fb,2,3),(0x1334cb,2,4),(0x133313,2,5),(0x13329b,2,6),(0x133353,2,7),(0x13337f,2,8),(0x13367f,2,9),(0x1331fa,2,10),(0x133091,2,11),(0x133043,2,12),(0x9989a,3,3),(0x133012,3,4),(0x132f50,3,5),(0x1331e4,3,6),(0x132f12,3,7),(0x133366,3,8),(0x133022,3,9),(0x133269,3,10),(0x133412,3,11),(0x1336fa,3,12),(0x493bc14,3,39),(0x25cd9080,3,43),(0xa0090991,3,51),(0x2a0b12f4,3,56),(0x998f1,4,4),(0x133026,4,5),(0x133246,4,6),(0x133306,4,7),(0x1331ea,4,8),(0x1330e4,4,9),(0x13324d,4,10),(0x133230,4,11),(0x1335c6,4,12),(0x99bd1,5,5),(0x133384,5,6),(0x132db6,5,7),(0x1332ba,5,8),(0x132b38,5,9),(0x1334b3,5,10),(0x13381a,5,11),(0x132edc,5,12),(0x999cf,6,6),(0x1333a6,6,7),(0x13328c,6,8),(0x13303c,6,9),(0x133337,6,10),(0x133236,6,11),(0x133264,6,12),(0x99d12,7,7),(0x133022,7,8),(0x1332e8,7,9),(0x1331ef,7,10),(0x132dd2,7,11),(0x1337b6,7,12),(0x999cd,8,8),(0x1331b4,8,9),(0x1332bf,8,10),(0x1333d2,8,11),(0x133298,8,12),(0x99a8a,9,9),(0x1330df,9,10),(0x1331bc,9,11),(0x133a36,9,12),(0x999ad,10,10),(0x1333bb,10,11),(0x13305f,10,12),(0x99b5f,11,11),(0x132ca4,11,12),(0x99a36,12,12),(0x104c60ca,13,45),(0xb464149,16,45),(0xf4ad03,16,51),(0x1b5467c,20,51),(0x979252f,24,45),(0x22fe6640,24,51),(0x11db33f,25,39),(0x858c702,26,45),(0xb146e0c,29,44),(0x2ecf747,29,46),(0x1b5a0b73,29,47),(0x397548cb,29,51),(0x1165c2e0,29,54),(0x86ae946,30,45),(0xdbaa7d,31,39),(0x453eee9,31,45),(0x1f16aff,33,45),(0xc7752376,34,35),(0x4da42b18,34,43),(0x2b225a7,34,47),(0x77d312b5,34,48),(0x19ea8849,34,49),(0x521bfc09,34,51),(0x51016f96,34,54),(0x75a72cad,34,55),(0xe54a03,35,39),(0xb6ec42fe,36,43),(0x3d7ef260,36,46),(0x1102482a,36,47),(0x10e5b7ef6,36,51),(0x2695e430,36,53),(0x58f0bb5,37,47),(0xc10b2d,39,43),(0x1bf8c7d,39,44),(0x1dba10f,39,46),(0x93947b,40,43),(0x1d6f663,40,46),(0xae33b2,40,47),(0xc650c560,43,44),(0x3377d8b6,43,45),(0x46f83484,43,50),(0x324ccc75,43,54),(0x575f4ad8,44,47),(0xb49d92be,44,49),(0x263117f9,44,51),(0x13bad32a,44,53),(0x9b5c46f,44,55),(0x1eb26be0,45,45),(0x2ebe0260,45,46),(0x2c9ec623,45,47),(0xa5e1853,45,53),(0x15bc106d,46,51),(0xbaf2433,46,53),(0x155017f5,47,56),(0x59b817d6,48,51),(0xf9c38af,49,49),(0x393bb36b,49,54),(0x2877a18e,49,56),(0x3762c244,54,54),(0x11426e6a,54,55),(0xaf187b0,54,56),(0xec221a3,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb948a5,![1,0,2,-1,-4,2,2,1,3,3,-4,-3,-4]),(27662,![15,4,6,28,-16,-10,-8,-40,10,21,-6,7,28]),(0x402bb8b,![2,-1,-4,-1,2,-1,0,-1,3,1,1,1,-1]),(10332,![32,26,-3,-40,-17,3,-14,-2,-18,0,3,23,5]),(0x18f48,![22,-20,6,-10,5,-39,-2,40,-12,21,-10,-33,40]),(0x70766,![12,13,11,20,2,-25,-20,-21,10,40,-12,3,13]),(0x1e2b193,![2,-1,-3,4,4,-2,1,-2,-4,-3,2,3,4]),(0x5832b,![4,30,27,-40,-22,-22,-5,-5,-10,-26,2,13,36]),(0x23485ba,![2,0,-3,-4,2,0,-1,-3,3,0,1,3,-2]),(0x74dcf,![40,-26,-11,-21,2,7,-22,24,-12,14,0,-24,22])]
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
theorem conclusion : AffineWireTree.Solves t1277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1277

namespace W113Vega13.C00.N1280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26bbe,0x100100111200,[.raw 2 0x37df57f 29 0x12b020f350a34193328311430052f052e01270621021b04150a024119]⟩,⟨2,0x48990,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x1ce74,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,0x36eb4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x130020135022204]⟩,⟨2,4810,0x110110201110,[.raw 2 0x35d7f57 10 0x1350222020106013302]⟩,⟨2,50627,0x110110201100,[.raw 2 0x35d7f5f 10 0x1350222040133020104]⟩,⟨2,36333,0x1001000111002,[.raw 2 0x1f7f57f 23 0x138020534052d052b0a24021e021d021b0219020e0f13]⟩,⟨2,0x1a950,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x138020135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1280.length) := [(36635,0,0),(73156,0,1),(73127,0,2),(73143,0,3),(73370,0,4),(72779,0,5),(72117,0,6),(73450,0,7),(73219,0,8),(73268,0,9),(73951,0,10),(74231,0,11),(74098,0,12),(36726,1,1),(72897,1,2),(73325,1,3),(73668,1,4),(73614,1,5),(73657,1,6),(73507,1,7),(73394,1,8),(73236,1,9),(73172,1,10),(72956,1,11),(72977,1,12),(0x7fd25,1,51),(36480,2,2),(72987,2,3),(73468,2,4),(72442,2,5),(71482,2,6),(73427,2,7),(72944,2,8),(73033,2,9),(74457,2,10),(75087,2,11),(74816,2,12),(36648,3,3),(73512,3,4),(73413,3,5),(73374,3,6),(73450,3,7),(73292,3,8),(73173,3,9),(73405,3,10),(73401,3,11),(73307,3,12),(36611,4,4),(74008,4,5),(74547,4,6),(73345,4,7),(73509,4,8),(73396,4,9),(72685,4,10),(72171,4,11),(72373,4,12),(37114,5,5),(74326,5,6),(73917,5,7),(73461,5,8),(73090,5,9),(72966,5,10),(72385,5,11),(72504,5,12),(36872,6,6),(74179,6,7),(73006,6,8),(72339,6,9),(73790,6,10),(73206,6,11),(73233,6,12),(37113,7,7),(74454,7,8),(74275,7,9),(71983,7,10),(71476,7,11),(71687,7,12),(37145,8,8),(74074,8,9),(72690,8,10),(72509,8,11),(72528,8,12),(36991,9,9),(73118,9,10),(73228,9,11),(73157,9,12),(36649,10,10),(73569,10,11),(73671,10,12),(37128,11,11),(74276,11,12),(37144,12,12),(0x10eeb4,12,47),(0x1933c,13,55),(0x77c1f,13,56),(13754,14,39),(79735,14,47),(0x24303,15,56),(65164,16,47),(0x1d079,16,55),(0x1afd9,17,29),(5944,19,47),(55559,20,25),(90947,20,51),(244,21,39),(0x25fe2,21,56),(17335,22,39),(19276,23,29),(23270,24,29),(6783,24,42),(0x1d3c5,24,47),(0x1e727,24,54),(0x48911,24,55),(78997,24,56),(0x1f6d6,25,29),(82393,25,46),(0x8630a,25,48),(0x50aa8,25,53),(0x30c89,25,56),(0x1e689,26,29),(20172,26,39),(0xecf5e,26,56),(5268,27,29),(3834,27,56),(0x287ab,28,29),(16214,29,32),(8832,29,38),(0x448cf,29,47),(0x322c0,29,48),(911,29,50),(9772,29,51),(32187,30,39),(0x1aadf,31,47),(0xce007,32,56),(7592,34,39),(0xae6e0,34,49),(17310,35,39),(0x29f0a2,35,48),(0xee22a,35,53),(0x46f906,36,43),(0x258cc3,36,46),(0x19757e,36,47),(0x257bc1,36,48),(0x230fcb,36,49),(60116,39,43),(47502,39,46),(19438,39,49),(5284,39,52),(28414,39,54),(31305,42,48),(32484,42,49),(0x26b7e,43,45),(0x5325c,43,49),(0x199ca,43,53),(0x1454f0,43,54),(0x52f34,43,55),(0xbe041,44,47),(0xa45c0,45,47),(0xdccbd,45,49),(0xda24b,46,54),(63198,46,55),(0x694e6,47,49),(0x3c04b,47,55),(49692,48,51),(0x83fda,48,52),(0x1b470,48,54),(0xe4f99,48,55),(0x9955c,49,54),(0x2f805,53,54),(0x35e7c,53,55),(0xa30bd,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(909,![23,1,40,6,-23,0,33,-28,1,12,-24,-25,-19]),(67,![13,-8,13,-4,-11,-22,-40,23,31,35,-13,-2,-6]),(617,![17,-11,29,-3,-19,-28,-22,-37,-23,-8,20,40,37])]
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
theorem conclusion : AffineWireTree.Solves t1280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1280

namespace W113Vega13.C00.N1283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x141da7d42ab06e708,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020135022204]⟩,⟨2,0x68ba88914696e43a,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f380f36053505311430192f0f2e142b1e23081d021b0a0d3219]⟩,⟨2,0x2060b942300f4a7e,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013801330131012f012b0a]⟩,⟨2,0x12d7626df226e4b70,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x136020138012f012c06]⟩,⟨2,0x4d0b9ee2476c9b28,0x110110201110,[.raw 2 0x35d7f57 23 0xa380a2f052e0a2b1422021f0219021404101913013302]⟩,⟨2,0x73b10b1591dedd0,0x110112001110,[.raw 2 0x35d7f57 10 0x138012f012c06013302]⟩,⟨2,0x65132aea93c2910,0x110110201100,[.raw 2 0x35d7f5f 10 0x1350222040133020104]⟩,⟨2,0x5519c7d0c20eca48,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0x4ed9495df48d57a8,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020133012f012b022408]⟩,⟨2,0x27fedfc2f8e4b690,0x110001021011,[.raw 2 0x35fdf75 30 0x139026438643619334b314b2c4b2b022a012702261e1d14193c1801e119]⟩,⟨2,0x6665f25f7e011b8,0x110121000110,[.raw 2 0x35ddfd7 10 0x138020136012f012c06]⟩,⟨2,0x3562801ea59f3318,0x110101021110,[.raw 2 0x35ddf57 31 0xa3a14391438053705310a30142e052c0a2b01270621021d0418281b013602]⟩,⟨2,0x1495d1b8f57c0350,0x110121001110,[.raw 2 0x35ddf57 10 0x138012f012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1283.length) := [(0xc684e0aa219f12b0,1,39),(0x16cebce3f74d6fe6,3,39),(0xcc485509aa597fc,13,29),(0x1812e10809c3838c0,13,34),(0x1b701cf3732b5aec,14,29),(0x1022092d2a8db499a,14,44),(0x98a59273b799f470,16,43),(0xda9f52f3a1a05868,16,49),(0x20633f9b8eb43808,16,55),(0x400868ca66ca4208,17,29),(0x91629d45c27ffd34,18,29),(0x4c26be93ef6fe0c8,18,43),(0x3127fd3f78be42c0,20,24),(0x193496a6f46ac5f0,20,43),(0x8100d60e72246840,20,49),(0x1bc8466cd73092ec0,20,55),(0x5c73f5ce957136f4,21,29),(0x167bb052b9e7542fa,22,44),(0x2c98b16de0c46430,22,53),(0x72268c30571f0bb0,22,56),(0x68b9595c4c6802a4,23,29),(0x1ef1b5d2f7a549cb0,24,34),(0x48066db46626e838,24,44),(0x1e7757ede2ec76e58,24,45),(0x79f49d54a9028460,24,50),(0x4a36020f190f9be60,24,51),(0x1caa17a64a5e0f780,24,54),(0x1131f48f31a0d3fc,25,29),(0x11f861e9457e46a0,25,39),(0x56819d3c603e9880,26,55),(0x5a22f5eb9b7d4504,29,33),(0x5ade81f2ed2f6a34,29,50),(0x8716260f9580ab2,29,51),(0xad201f62275f962a,29,55),(0x4e896ba22de82ff2,29,58),(0x110bc2bf45062248,31,39),(0xc61129ac21a3d0f8,31,45),(0x6f910fedca942280,31,46),(0xa5156928e6fd9c50,31,49),(0x8af52647bc4a9368,32,46),(0x356ccbbfd0a6425c8,34,48),(0xca3f83be1e489056c,34,57),(0x33397b0b459ddc688,36,43),(0x19682136764a22a4,38,44),(0x332ce84ad1a8e4dc,39,43),(0x1e0c5c121c5c6ffd,39,47),(0xc39fb4b05ec27b4,39,51),(0x100967fad5e4c6b8,40,43),(0x12bdd53d46b3a1c,40,46),(0x1c44455b3e244ae8,40,57),(0x9de9e4084097a4c,41,46),(0xd360dca15aaf3fc,42,43),(0x66ba6352927d9086c,43,44),(0x224e27d39305f21d0,43,45),(0x36c4f968d6fb9ff3f,44,49),(0x129413bc48870983,44,54),(0x48e595956bca48be0,44,55),(0xaf08b9adfe9ab654,45,45),(0x4460a2a3d734cd4a0,45,48),(0x26d4aed33a2ef0254,45,53),(0x3e9b3aee123124590,45,57),(0x10705d523f415ea8c,46,57),(0x3aafb03e5f62f06c8,47,53),(0x268fa028600536b8,48,49),(0x5b1ef9ec73ec1c104,48,51),(0x276d73ef71fa3adcc,48,55),(0x3f054c1b07251af68,49,49),(0xf78d7a037f4e4cb5,49,57),(0x86ecb06991b7a8008,49,58),(0x1fcc935af049a7f08,50,54),(0x25db0fe86fff0fb14,51,53),(0x1e9764a512c9173e0,51,56),(0x33c9869d0e8c5cd62,51,57),(0x2a8e524725954ba34,54,54),(0x11858a1c7dbda8d68,54,55),(0x42ffe36c1bd7e4941,54,57),(0x245ec4931e610f4dd,55,57),(0x713e1caf5b7d7fdc4,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1283

namespace W113Vega13.C00.N1284
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1284.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb7b977909dcf8648b7e02,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f380f36053505311430192f0f2e142b1e23081d021b0a0d3219]⟩,⟨2,0x4f9a9cfd26494cc5e32e38,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013801330131012f012b0a]⟩,⟨2,0x3029cf00adcddcb65051f8,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c02643a4b387d3602de2f642b0b2a022902276424058a235a1d2819048d19]⟩,⟨2,0x6caffda699e090216f42b6,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013a02]⟩,⟨2,0x2290a03ff1958c4542b49a,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x136020138012f012c06]⟩,⟨2,0x3af00a289f7478651a84e4,0x1001010120001,[.raw 2 0x1f777fd 31 0x136021939143805370a310f300f2e0a2c0f2b01270421041d02180211281b]⟩,⟨2,0x3936ac30d178cfffa4bb8e,0x110110201100,[.raw 2 0x35d7f5f 10 0x13a020b040133020104]⟩,⟨2,0x2279090f2ebf9b0202d91c,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13a020a37052c052b2823021d02190a13040e020d14012815]⟩,⟨2,0x13acaf22445cb7cf841f7a,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020130020b04]⟩,⟨2,0x177d96086e78639c6669b6,0x110101021100,[.raw 2 0x35ddf5f 12 0x1380137012e060136020104]⟩,⟨2,0x1620fc7ac4243ebc7d186,0x1201001011001,[.raw 2 0x1f7dd7d 8 0x137020138022204]⟩,⟨2,0x30e20cc4bb4961f962856,0x1101001012001,[.raw 2 0x177ddfd 8 0x13702013a020104]⟩,⟨2,0x12203aa917776800e95f9a,0x1101001012011,[.raw 2 0x177ddf5 8 0x137020104013a02]⟩,⟨2,0x31336bcd044d4164a10b8c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x30229748f1c4ef5534a48,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13302053a0538052f052b0a22021e021d021a04101413]⟩,⟨2,0x9913c970148f4bd324f50,0x1101000211001,[.raw 2 0x177fd7d 14 0x137022204013a01380133020108]⟩,⟨2,0x48183cd8d2d9921c6eade,0x1001002111001,[.raw 2 0x1f7f57d 10 0x133012f012c06013802]⟩,⟨2,0x6251ce028c38c692eaf04,0x100101111200,[.raw 2 0x37dd57f 27 0x53905380f351e330a30052e322b01270421041f04192d17013102]⟩,⟨2,0x461ed1e8a3c82dca09a3f2,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0x10b84561d80c0757158d96,0x110101021110,[.raw 2 0x35ddf57 31 0x1939143805370a310f300f2e0a2c0f2b01270421041d02180211281b013602]⟩,⟨2,0x3be2981df4fbb6bc5fc188,0x110001021011,[.raw 2 0x35fdf75 30 0x139026438643619334b314b2c4b2b022a012702261e1d14193c1801e119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1284.length) := [(0x629c2000567265f620d3a4,1,39),(0x21270f01a15c2afdec09a4,1,42),(0xc34ca205ea46ba043e8f80,13,55),(0x30a5ca7fdd05292a203658,14,31),(0xac4b6d0485dd70411ddf16,14,49),(0x1cc586a200dcfb01622692,15,55),(0x72b426044de708df31cd38,16,35),(0xa3065b517c8bc5102a5ce,16,43),(0x5cd9b9e52fb3ed8576b642,16,46),(0x7d2928400118b89d5bd8c0,16,49),(0x19516191828b7a78e676ee,16,51),(0x1e00c15a6e60dae7d08a150,16,57),(0x2e59ad33730d7ed5c6435e,17,44),(0x214f9d937ae460637588b0,18,29),(0xea315a3c0752d2ff66952,18,43),(0x193a9d3f5786c0f4bda5a2e,19,43),(0x38342e70d368c62a9bff7c,20,49),(0x11680682819ad4a22d3b502,20,58),(0x5e4845801fa75344b6da80,21,29),(0x22e9507f82d11790f9e64c,22,36),(0x7f38f46cdeed4722aefc32,22,44),(0x14b576e6ab8644523ac2ea,22,49),(0x2c1b8afe7d10a54a54f148,23,29),(0x514e2d8d2610460bdcf4ba,23,43),(0x263942d7390f3efd7477804,24,34),(0x7e7448608a778b0a25b13c,24,44),(0x1778c1e148fb37d7b1de0c,24,55),(0x1c0ab059e0bae911b7d56a,24,57),(0xb6766b0503abd91c95f7d0,24,58),(0x87bfbd4e439f0ff53e9af0,25,25),(0x975897eeacb1906e54dea8,26,36),(0x1d17d56cb8e10e317a61c36,26,55),(0x24e981823758e5f142fe18,27,31),(0xc48ef05697faf5e136b84,27,39),(0xbe6b8abdca9f69fcc47e10,29,33),(0x3cedecb808a9d862039ae,29,40),(0x7f9bdc1aeb7ba4d89119ea,29,50),(0x4135a968101596539a7dd2,29,51),(0x23f4d90e1cb15cad372f6c,29,57),(0x19de2d676007c621d8128,31,39),(0xd5a531d5eb0d41f2dcb46e,31,43),(0x852ed3ae64eeb8be36f1fe,31,49),(0x360ec6bdbdfb88110d61c0,32,36),(0x95cb5fed2a39fc3d69f392,33,43),(0xf9ab281784bd92505c59f4,33,55),(0x1c6f59f37561d44387f24dc,35,36),(0x1e4a7bbc85ccc5c0d0d3a,35,39),(0xdc4c933e66306ea20f012,38,44),(0x23e2c5df3a460825e61d7a,38,55),(0x3b3dbacdfa97d04f8761,39,39),(0xf959293fc4e793d217556,39,43),(0x14f83f3035e38229154659,39,51),(0x4d07b4fa0cde2a68b35c0,39,58),(0xe87ad4906cf327d10d76,40,49),(0x1b4dfd71cdba51d4949e28,40,58),(0x1c9031e2a0f3a45679b512,41,55),(0x6cd19d634aebbb5736172,41,57),(0x7dbc6b5fddc0699dfe0fb,42,43),(0xee8f692d74a2118c0be4a,42,48),(0x886cbb40233e3220fc8ba,42,56),(0x20441c90daf8096fcdbc9a,43,44),(0x150d2d98628c10abd70d9e8,43,52),(0x9d8909f3aa21513fc62bb,44,46),(0x16dea40736c4e0f21c16b3,45,46),(0x1a84e52ba025010e5619fc,45,57),(0x705e46fd985da851ad45be,45,58),(0x259d845d7b38667b51ca888,48,51),(0xcd3e5fcb4faaf3e9472a39,48,54),(0x137a1b907f8e92e70c401cd,49,52),(0x181552ca2c3f4b762876f5d,51,56)]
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
theorem conclusion : AffineWireTree.Solves t1284 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1284

namespace W113Vega13.C00.N1286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x142fd0eab332a115a9654,0x110101021110,[.raw 2 0x35ddf57 12 0x1380137012e020108013602]⟩,⟨2,0x28ae45d2fdea174b96d6a,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013801330131012f012b0a]⟩,⟨2,0x4abc79864181cf3160f6e,0x110201010001,[.raw 2 0x35fddfd 14 0x13a0224040139012f012c020108]⟩,⟨2,0x131c7f103df1193d59ba8,0x110101021100,[.raw 2 0x35ddf5f 12 0x1380137012e060136020104]⟩,⟨2,0x2a07f6621291873437a5e,0x1002110101100,[.raw 2 0x1fd775f 12 0x139012f012c06013a020104]⟩,⟨2,0x3ad2ef8354923ed477fe2,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x136020138012f012c06]⟩,⟨2,0x18ab52ab261431cc4d392,0x110110201100,[.raw 2 0x35d7f5f 10 0x1350222040133020104]⟩,⟨2,0x613641d544f49a1847d2,0x110110201110,[.raw 2 0x35d7f57 23 0xa380a2f052e0a2b1422021f0219021404101913013302]⟩,⟨2,0x39177e0b3f4ef958481a6,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020138012f012c06]⟩,⟨2,0x149a535ce85961491dcb4,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a380a2f052e0a2b1422021f0219021404101913]⟩,⟨2,0x6b6ed0c781d2b500289e,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1330201040135022204]⟩,⟨2,0x1c295d022509cec71aaa8,0x1201001011001,[.raw 2 0x1f7dd7d 8 0x137020138022204]⟩,⟨2,0xa1b92893174ea9165768,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0x7d5cbb9a51039c35bdcc,0x112001010011,[.raw 2 0x35fddf5 12 0x13a0201040139012f012c06]⟩,⟨2,0x12fd0c24635cf92997820,0x121001010001,[.raw 2 0x377ddfd 21 0x13a020534052f052e052c0a240219041404101411]⟩,⟨2,0x4a6c5fc5fcd9baa66cf8,0x1101001021001,[.raw 2 0x177df7d 12 0x1370201380136012e020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1286.length) := [(0x33462e668757a1649bc6a,1,39),(0x1c658c02ba9b3c64e7ffc,13,22),(0x14af77e2ba52295fc6e144,13,34),(0x37fb0fb8338325815316c,13,43),(0x35242bedce529e2dca44,13,47),(0xca483673bb457b307cd08,13,55),(0x334ebc8bacab6377e0284,15,44),(0x5d2585f3ec88333887a0,16,22),(0xadeb35b3afa3b29be2238,16,35),(0x4596b34450841d14884da,16,43),(0x219971980fef88bbb1686,16,44),(0x2eb74c216d16a036d604e,16,55),(0x965a1a3b8db7bc325a80,17,44),(0x15fed96bd8939baa20574a,18,44),(0x102af898c86a39e2ceefda,18,58),(0x3922440401cd0d0dd78fc,22,36),(0x654460e805f20b981602e,22,44),(0x4457e8d9e99efca85d17e,22,53),(0x289fd613552df977d0ee4,22,56),(0xa70c64186e684be34ab7e,24,43),(0x87295483166132845cbaa,24,47),(0x6cb700f092b8bb1ad50a8,24,57),(0x3d9db630fc03b3068095c,25,25),(0x30066bbe481aa6d8d1830,25,29),(0x858f6b948e440725312ae,25,43),(0x57567eba2691755fbd7ae,25,48),(0x1ee51e4393d5bd134094e,25,57),(0x923f58a4dc11de5db8c88,26,44),(0x92c04c52a598230e725c2,26,55),(0x4b6a418988d264887a70,27,29),(0x30fcd775d74112cae25b8,29,31),(0x279397764a8b34a9b7e68,29,33),(0x40a4ed284d396a794b6c,29,39),(0x305f6d09b20fd30aa97ae,29,43),(0x362e13cd88e03d1730dce,29,51),(0x25c7435ad46b3ad4da,29,56),(0xe9ddc731a30fae9899ce,30,43),(0x1a974641f5fe40cb05e3a,31,49),(0x47c52a4a2858c09b03d0a,31,53),(0x725de8e5e4e98d2697344,31,55),(0xa0ed1d9c102301235a8ee,31,56),(0x430b6c9cc4c8bc06d2a1c,31,58),(0x5e6c7e03638ceb80713ba,32,57),(0x4dd166dd25f510cb32a0a,33,43),(0x13b7c08ff1dab99a2c164,33,55),(0x543f397724975b9715a16,33,57),(0x11afa0c22f525d3925e94,35,39),(0x2a6100980bdf3897f4f0,35,41),(0x8bdba586dd6a67cabc8a,36,58),(0x77acb3ee7e10046106a8,38,51),(0x37c361afc92faeaac61,39,39),(0x6887cbe0dc3a395ce8d3,39,46),(0xc35d52b791918a2378e4,39,47),(0x11b81b27e9252272f75e9,39,57),(0x650749c1b366457f1e17,40,47),(0x22b14dd7a5cabba9d015,41,43),(0xb47bd609ccecb93e78d,41,47),(0x6e7ea09e949140e14150,41,55),(0x24db5da359649d194e67,42,44),(0x67e16e91d768304b6ff9,42,49),(0xc77b0e46cdd90b5e5a01,42,58),(0xe047ed923a156c68c563,43,43),(0x6d7e2e8f040d997adc531,43,56),(0x176d6f98106b817e8126f,45,45),(0x5aadeaec253e19cbc93d8,45,52),(0x450f1a6a7c0818a481eb,45,53),(0x4cb5f0a49813340293b56,45,55),(0x14f7f6baf33b3aaaf361c9,48,51),(0x882d163fb2bdb5ada1255,48,57),(0x752adde18a27fded4c7a0,49,49),(0x71b4674d2b942ab42c9e7,49,52),(0xc4a4901845bdf99299c36,49,55),(0xb3ce79767b0bcd2c7d599,50,57),(0x5480b8e6afe594f640a70,51,56),(0xc564919a6a9d6da252a53,51,58),(0x303f33ef939f85d56bab4,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1286

namespace W113Vega13.C00.N1287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26efa,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f380f36053505311430192f0f2e142b1e23081d021b0a0d3219]⟩,⟨2,28236,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013801330131012f012b0a]⟩,⟨2,48121,0x100100111200,[.raw 2 0x37df57f 29 0x12b020f350a34193328311430052f052e01270621021b04150a024119]⟩,⟨2,49060,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205360a3405320a30052f0a2e021d0214060d1913]⟩,⟨2,0x2129f,0x1000210101110,[.raw 2 0x1ff7757 27 0x13a0205390a370a360a350a330a2e0a2d05250220101d020e2817]⟩,⟨2,0x4d507,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x136020138012f012c06]⟩,⟨2,3139,0x110120101100,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,9174,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x130020135022204]⟩,⟨2,0x1c159,0x1201001011001,[.raw 2 0x1f7dd7d 8 0x137020138022204]⟩,⟨2,0x19c18,0x111201010001,[.raw 2 0x357ddfd 27 0x5390a370a360a350a330a2e0a2d05250220101d020e2817013a02]⟩,⟨2,29740,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1287.length) := [(6065,0,0),(12503,0,1),(12135,0,2),(12265,0,3),(12127,0,4),(12626,0,5),(12807,0,6),(12816,0,7),(12127,0,8),(13250,0,9),(12252,0,10),(11613,0,11),(12913,0,12),(6268,1,1),(12300,1,2),(12222,1,3),(12222,1,4),(12441,1,5),(12506,1,6),(12523,1,7),(12088,1,8),(12707,1,9),(12737,1,10),(12078,1,11),(12670,1,12),(6157,2,2),(12546,2,3),(12874,2,4),(12386,2,5),(12439,2,6),(12527,2,7),(13198,2,8),(12659,2,9),(11761,2,10),(12390,2,11),(11604,2,12),(6405,3,3),(12976,3,4),(12292,3,5),(12065,3,6),(12171,3,7),(13270,3,8),(11695,3,9),(11897,3,10),(13270,3,11),(11530,3,12),(6076,4,4),(12501,4,5),(12164,4,6),(12205,4,7),(12406,4,8),(11523,4,9),(12083,4,10),(13210,4,11),(12926,4,12),(6156,5,5),(12323,5,6),(12260,5,7),(12421,5,8),(12228,5,9),(12690,5,10),(12581,5,11),(12187,5,12),(6242,6,6),(12313,6,7),(11854,6,8),(12517,6,9),(13003,6,10),(12134,6,11),(12724,6,12),(6062,7,7),(11979,7,8),(12038,7,9),(13160,7,10),(12699,7,11),(12571,7,12),(6466,8,8),(10989,8,9),(11823,8,10),(13766,8,11),(12404,8,12),(6135,9,9),(14082,9,10),(12263,9,11),(13373,9,12),(6341,10,10),(10761,10,11),(12995,10,12),(6356,11,11),(11570,11,12),(5767,12,12),(1155,13,34),(0x40cbe,13,47),(0x4fdb1,13,51),(7351,13,55),(0xa04fb,13,58),(0x1c9d4,19,55),(2340,22,39),(0x55103,24,44),(33392,26,55),(5085,29,29),(0x40354,29,43),(0x2bb44,29,46),(0x9d14c,29,47),(0x19074,29,49),(0x99b3e,29,51),(0x9bd1c,29,55),(0x8a17d,29,57),(23206,31,57),(0x9de27,33,55),(0x69e8a1,34,35),(0x9dfe2,34,43),(0x3db2b3,34,46),(0x611ec1,34,48),(0x67bf2,34,49),(0x1352b8,34,53),(0x41d63,34,54),(59673,35,39),(0x1fa712,35,44),(0x2e260c,35,55),(0x40e785,36,43),(0x225f07,36,46),(0xf26e1,36,49),(31878,39,43),(2458,39,44),(40912,39,45),(23850,39,46),(41517,39,51),(12653,39,58),(0xa3be0,43,44),(0x130752,43,46),(0xa7ee5,43,55),(0x225265,43,57),(0xf514b,44,47),(32881,44,48),(0x1b2c4e,44,49),(0xcdc8f,44,55),(0xa6c9f,44,58),(0x29917,45,46),(0x8aad6,45,49),(0x8f538,45,53),(76726,45,56),(0x5a43a,46,47),(0x4975a,46,50),(0x305b41,46,51),(0xaedeb,46,55),(0x97186,46,57),(0x17ab1e,47,53),(0x176558,47,57),(0x23d2e0,48,51),(27793,48,57),(0xec888,48,58),(0x3c542,49,49),(94805,49,51),(0xcb56c,49,55),(0x59288,49,57),(2509,49,58),(0x1a445b,51,53),(0x7b994,51,55),(0x16c20e,51,56),(0x1c6026,51,57),(0x4f070,52,57),(0x920c7,53,58),(0x66628,54,54),(0x29f75e,54,55),(0xf2580,55,55),(0xefcb1,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(966,![7,-11,40,-11,-19,-12,20,-17,7,16,-12,-6,-12]),(358,![15,0,24,2,-23,-5,-10,-21,-26,-40,30,32,27]),(4018,![26,2,-12,-23,24,-16,-2,-16,6,-7,23,10,-40]),(254,![18,13,-15,-31,-17,-1,17,7,-38,36,40,-39,22])]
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
theorem conclusion : AffineWireTree.Solves t1287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1287

namespace W113Vega13.C00.N1289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x86b468c,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205360a3405320a30052f0a2e021d0214060d1913]⟩,⟨2,0x2b1c961,0x100100111200,[.raw 2 0x37df57f 27 0x12b0205380a350534053305320f3105300221021d0415020e1e17]⟩,⟨2,0x6e461ca,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f370f3619350a312830232f0f2e282b3c23101d041b140d5519]⟩,⟨2,0x7d5becd,0x1001010101210,[.raw 2 0x1f77777 25 0x13802053605350a340533052d052c0a2b0220061d020e0f15]⟩,⟨2,0xaf04ee2,0x1001010201110,[.raw 2 0x1f77f57 23 0x138020a361933192d0a255a2450230a20121d020d3c13]⟩,⟨2,0x16f8651,0x110101210001,[.raw 2 0x35dddfd 23 0xa361933192d0a255a2450230a20121d020d3c13013802]⟩,⟨2,0x7aded06,0x110120101100,[.raw 2 0x35df75f 8 0x135022204013002]⟩,⟨2,0x1e33a66,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x424fa61,0x110110201110,[.raw 2 0x35d7f57 25 0x1937192f192b041e021d021c021b041a0e10020f4115013302]⟩,⟨2,0xf37e1b,0x110112001110,[.raw 2 0x35d7f57 8 0x135020104013302]⟩,⟨2,0x373f159,0x1101001210001,[.raw 2 0x177ddfd 12 0x133020b040137012f012c06]⟩,⟨2,0x1b011b5,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020135020104]⟩,⟨2,0x1962156,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x133021937192f192b041e021d021c021b041a0e10020f4115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1289.length) := [(0xadbc4,0,0),(0x15b4fc,0,1),(0x15b4c1,0,2),(0x15b848,0,3),(0x15b71f,0,4),(0x15ba76,0,5),(0x15b9fd,0,6),(0x15b907,0,7),(0x15b76f,0,8),(0x15ba70,0,9),(0x15b7f1,0,10),(0x15b721,0,11),(0x15b940,0,12),(0xadf60,1,1),(0x15bc57,1,2),(0x15b7e4,1,3),(0x15b70d,1,4),(0x15b420,1,5),(0x15b44d,1,6),(0x15b857,1,7),(0x15b81d,1,8),(0x15b51a,1,9),(0x15b805,1,10),(0x15b7f3,1,11),(0x15b748,1,12),(0xaddbb,2,2),(0x15b8a5,2,3),(0x15b678,2,4),(0x15b6dd,2,5),(0x15b6e0,2,6),(0x15b958,2,7),(0x15b7ad,2,8),(0x15b45c,2,9),(0x15b85c,2,10),(0x15b4b6,2,11),(0x15b365,2,12),(0xadba9,3,3),(0x15b803,3,4),(0x15b70a,3,5),(0x15b761,3,6),(0x15b6c3,3,7),(0x15b851,3,8),(0x15b748,3,9),(0x15b7b5,3,10),(0x15b915,3,11),(0x15b85e,3,12),(0x1d958d77d,3,36),(0x11912a072,3,51),(0x162b0f5d3,3,53),(0xe79576ca,3,54),(0xadb4f,4,4),(0x15b8e1,4,5),(0x15b874,4,6),(0x15b7f2,4,7),(0x15b83b,4,8),(0x15ba92,4,9),(0x15b7c0,4,10),(0x15b9ba,4,11),(0x15bb81,4,12),(0xadc48,5,5),(0x15b863,5,6),(0x15b59d,5,7),(0x15b75c,5,8),(0x15b96d,5,9),(0x15b6fb,5,10),(0x15b903,5,11),(0x15b8ae,5,12),(0xadc76,6,6),(0x15b642,6,7),(0x15b7b4,6,8),(0x15b8f3,6,9),(0x15b794,6,10),(0x15b8f2,6,11),(0x15b79b,6,12),(0xadaa7,7,7),(0x15b865,7,8),(0x15b872,7,9),(0x15b76c,7,10),(0x15bbc6,7,11),(0x15baa1,7,12),(0xadc2d,8,8),(0x15b6db,8,9),(0x15b87c,8,10),(0x15b7a6,8,11),(0x15b70a,8,12),(0xadbe7,9,9),(0x15b707,9,10),(0x15b55b,9,11),(0x15b729,9,12),(0xadc2e,10,10),(0x15b8de,10,11),(0x15b789,10,12),(0xad987,11,11),(0x15b42b,11,12),(0x44a6b760,11,45),(0xadba7,12,12),(0x4e30f9,12,39),(0x72283d,12,40),(0x33a9fe85,12,45),(0x7d4f101e,12,46),(0x7453bc0,12,47),(0xb131c18,13,36),(0x13ec084,18,44),(0x966a223,22,44),(0xb7a716,22,49),(0x60a43cb,24,36),(0x2969952,28,44),(0x2b9792a,29,35),(0x466895c4,29,36),(0x4dc2c4,29,39),(0x13a027c,29,40),(0x92cc82,29,45),(0x5c1c4df,29,47),(0xdeca51d,30,44),(0x75d74d,31,44),(0x11b5060e,32,45),(0x68a2edff,34,44),(0x130c8461,34,48),(0x1225ba66,34,49),(0x31a601eb,34,53),(0x16c8a381,35,44),(0x73d6c24b,35,45),(0x44f8890b,35,48),(0x148c709b,35,49),(0x6115dab5,35,50),(0x5c951ae0,35,53),(0xfea79c50,36,43),(0x278543a5,36,44),(0x1fed22e6,36,45),(0x1a4ad6b44,36,49),(0x13d47e75,36,50),(0x14e50fdca,36,51),(0x1ae2bb79c,36,53),(0x3f3bc7ab,36,54),(0x6cd66,39,39),(0x21581a9,39,48),(0x1a3399d,39,49),(0xa6137f,39,53),(0x2b122,40,40),(0x213e21,40,45),(0xfe5a53,40,53),(0x1274bca,42,44),(0x3121054b,43,44),(0x1b645829,43,53),(0x1cdc905f,44,56),(0xc9eb040,45,45),(0x1127193,46,51),(0x195e7418,46,53),(0xe8bce01,46,54),(0x4178abe8,47,49),(0x1d6e7e20,47,53),(0x1f68a392,47,54),(0x30749c16,49,54),(0xd9a767,49,55),(0x224b064f,49,56),(0x48037,50,51),(0x8cd6a55,50,54),(0xcff3b02,50,55),(0x4e228c64,51,51),(0x570d790d,51,53),(0x7263d88c,51,54),(0x1577ae41,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x82b46e,![0,0,2,-3,-4,2,0,0,3,2,-2,-3,-3]),(0xa8f05,![7,-5,27,-11,-16,-11,-4,-33,5,12,-4,40,19]),(0x705eac5,![3,0,1,2,2,-4,2,-2,-2,-3,0,3,3]),(0x38788de,![0,4,-4,1,4,-2,-3,4,-1,-1,0,-2,3]),(19585,![1,-40,37,-6,-40,16,28,-38,5,7,4,24,-27]),(0x9968f,![13,25,13,-40,0,11,21,-9,-9,-36,-21,-31,-12]),(0x4e2e4,![34,-40,-32,-10,23,21,12,-8,-17,21,-16,-13,8])]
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
theorem conclusion : AffineWireTree.Solves t1289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1289

namespace W113Vega13.C00.N1291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x742ea74e29e669705fdc,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020135020104]⟩,⟨2,0x705bbf0d3cfbbc1df988,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x133021937192f192b041e021d021c021b041a0e10020f4115]⟩,⟨2,0x388d383e3960afa6f010,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x9131b5167144ab3ac998,0x120101010001,[.raw 2 0x37dddfd 26 0x13802463946312d2e052746230e21041a1216040d460101a015]⟩,⟨2,0x3d8be20db3348c58c00,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,0x503e14143e9ddc134dbc,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c02193819374b367d2f192b042a012701c823141e1e1d0a1901c817]⟩,⟨2,0x93a44d44d8b632bb9258,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c02033903380337023502310830072f032e082b0c23021d021b040d111b]⟩,⟨2,0x159aa389225c63ded280,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,0x53bb1aa9b5f255bb1360,0x1001020111000,[.raw 2 0x1f7f57f 26 0x1390219381937643419307d2b022a03293c1f281b0a0d029315]⟩,⟨2,0x7d805966d3403ecc3728,0x1001010121000,[.raw 2 0x1f7777f 38 0x1390201a53801a53701a52c01a52b032a01b6210a20561d0a1a56190a18140f018e0e04d31b]⟩,⟨2,0x7d02bb01122966d04494,0x1021010101110,[.raw 2 0x1f77757 26 0x463946312d2e052746230e21041a1216040d460101a015013802]⟩,⟨2,0x716c49c41638d36267c8,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0xa02f8afcc508808674,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390202040138020104]⟩,⟨2,0x11abfb4fcddd6fdac000,0x1001010121110,[.raw 2 0x1f77757 27 0x14390a3119300f2e192b01270a230221061a040e1e012817013802]⟩,⟨2,0x9f5385412c7c05e61c04,0x10110201110,[.raw 2 0x3dd7f57 12 0x137012f012c060133020b04]⟩,⟨2,0x3e5adde8489fbd84e900,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x127570285114a0c025d0,0x110110201100,[.raw 2 0x35d7f5f 30 0x4b3932387d3701e12d7d2b0228082701c8230a200a0d02de150133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1291.length) := [(0x92a20b799d0c735640d8,1,16),(0x807860682a827f7bf410,1,19),(0x23be30f96eb37d51697d8,3,13),(0x6ed742fcd392b079d280,3,41),(0x160e4c8603f219c6b9b0,13,43),(0x4d54dd639b84537bf0d8,13,44),(0x1da0b54fe5071bb9fa30,14,14),(0x7d434a529203bf03acc0,14,18),(0xe00481dd72d50dedc8a0,14,19),(0xc39eb37c77a55842a218,14,48),(0xe5765a5d7d108b882534,14,49),(0x2ee210452743dca68e54,15,47),(0x131097c2db7c1e9983558,16,43),(0x34eed7ae64ddb5a1c5650,16,49),(0x2260209c6fd5f326b1a,18,39),(0xc220a60d1ac32c04fd30,18,44),(0x4ec0c8ec5e1fe4e77a08,18,48),(0x5708273a9b0120c8b72,19,39),(0x274baeaaad6b64a9cd9cc,19,43),(0x13022295c3d3d3b6f278,19,44),(0x1a46dc1f784411400130,19,48),(0x2e7e6e839a4adb3e178c,19,57),(0xad83a439c5a806d810e8,20,35),(0x47474f3b630d464c5a84,22,49),(0x69a7626e2e1fafe4ff0,22,52),(0x7de47fd22cdafe19a40,22,57),(0xedfdf72b85ba0fe78e80,23,51),(0x91465bb8d4d5758818d0,24,43),(0x12968113041ee27bc54f0,24,51),(0xa30a53160a169c3bf7f8,25,29),(0x76b3ec641df121a2226c,25,51),(0x18c3d66a70b77a74eeaf0,26,44),(0x3c939a6cce3880279d14,26,49),(0x17f711d92a95aa7996d88,26,57),(0xf2193264c996aebb7f4,27,39),(0xd9da80bf7581f3e19864,28,44),(0x858e945171663751eec0,28,57),(0xea714517f50a07e20850,29,29),(0x5183689b1873523dfed0,29,31),(0x12c70ed1e6dae0d4e7528,29,36),(0x51e87e6784bf87abf9a,29,39),(0x283eb085bb91bd76c44,29,41),(0xe8f1ffb600df60057cc,29,42),(0x1dbfbdc9df486e2d95ac4,29,55),(0x1229aaf021218965ecc68,29,56),(0x8d92e4f3890a5ad10560,30,57),(0x820e7c9df06be7b0c02c,31,53),(0x3860884ef1800e36a6b50,32,36),(0x236f625e47ec4b855780c,32,44),(0x49fb3b98509da2b515cc,32,45),(0x9615caae2a547a46334,33,45),(0x73d6d0841e626c59aba,36,39),(0x1b43c2923f761e53eea4,38,47),(0x8972a812d8d0a8c6382,38,51),(0x1757510ce27f76a9a73,39,39),(0x5d15af61209206f9e9,39,42),(0x49613b8e8d382e15a34d,39,43),(0x78a837cad3286b5001b,39,45),(0x50fcbc3cc96eb4b53587,39,55),(0x237e473a5c8caf0bafa7,39,57),(0x4a81a8eb27530783cc5a,40,43),(0x1b4d5936fb1ccd52f6b0,40,44),(0x3e921da661489754b958,40,47),(0x2003a8de2427ba92b98,40,57),(0xfe98a3a22e7c77b504,41,43),(0x800bafe7da536f929684,41,57),(0x220a09a7ba17cbedcd92,42,49),(0x5c33972c4fe02582857c,42,51),(0x2e2df67fa40101ff9c68,42,57),(0x131da13bf4c43afc37de,45,52),(0x28660b8fd77a6e508e1e,45,53),(0x1abdf5ce42a76974e40b6,47,52),(0x148d9a9114a4e0922d4fc,47,53),(0xaa62536de3723978b218,47,56),(0xe10c498de4706bf99392,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1291

namespace W113Vega13.C00.N1294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19ffdf3d4cd0c366af9a,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c02193819374b367d2f192b042a012701c823141e1e1d0a1901c817]⟩,⟨2,0x31310253b5a6ad4ddbe,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f370f3619350a312830232f0f2e282b3c23101d041b140d5519]⟩,⟨2,0x9d7c28abc9b6cd37b94,0x1000120110100,[.raw 2 0x1fdf5df 18 0x13b01370135013301310130012b0e012f02]⟩,⟨2,0x133e6acb013900b8594e,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020304013902]⟩,⟨2,0xab3c15738e83ef31d78,0x1021010000111,[.raw 2 0x1f77fd5 29 0x13102193b0a380a370f3505340f3205300f2f0a2e28230420061d2819]⟩,⟨2,0xe915f1cf9e9a49ccd96,0x100100111200,[.raw 2 0x37df57f 29 0x12b020f350a34193328311430052f052e01270621021b04150a024119]⟩,⟨2,0x26a70dd86cbe16a7150,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02193b1938323732344b33322f0129012803270a1d14191e16019619]⟩,⟨2,0x5a4cddba8f5507678ec,0x2011010000111,[.raw 2 0x3d77fd5 8 0x13102013b020604]⟩,⟨2,0x1477c857a7305b90b134,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013602]⟩,⟨2,0x19cbb44338b3ce66220,0x120101111000,[.raw 2 0x37dd57f 29 0x193b0a380a370f3505340f3205300f2f0a2e28230420061d2819013102]⟩,⟨2,0x1064703b36f4ab7a8c38,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,0x8f4dcfbf8c4ff39cef6,0x1101021011001,[.raw 2 0x177dd7d 18 0x13b0135013301310130012f012b0e013702]⟩,⟨2,0x28f7feef798bb5e926,0x1101001210001,[.raw 2 0x177ddfd 39 0x2c53b3238323606b93302932f04a62b082a02273223141d141901a00e460d06eb1b0137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1294.length) := [(0x6339818a8e78f71428e4,1,14),(0xa913f22439d48e0a166,1,52),(0x4aa09a743fb65427f1c,3,39),(0x15e7bb1cea0a357c4fa8,13,47),(0x26f83d2c2d0244ba977a,13,51),(0x4d1842664a996cf616bc,13,59),(0x26b69955f0141882e77a,14,44),(0x4215420e56c2596b2b4a,14,49),(0x332ffb843fc3d909227e,15,47),(0xc4c41567a29118ea590,16,49),(0x16d3d0a357299b089ba,18,53),(0x2aeabb8cac0dcf65630,20,35),(0x315c9febf795abe2f7a,20,43),(0x4027d61892d9e226868,20,55),(0xbfb527ab8783796e920,21,47),(0x234f45249716d431447c,22,35),(0x5cdddb7f4ec78ec2aa08,22,46),(0x210239eb9103a9d401d0,22,47),(0x5af0b49e253612c858d2,22,48),(0xd8fd6c890e5ceb51310,22,49),(0x97fd030cfb256acf23c,24,29),(0x16e251994828e0395bae,24,45),(0x65c29c868b5a63a0cd2,24,50),(0xac0f5a2e280b35dc904,24,51),(0x1dc5d8fe1494f9ce29f0,24,55),(0x1e381aa355e3acac7584,25,29),(0x2ed24601f7476fe28b40,25,35),(0x2a0fb2a7ce93cb86754c,25,47),(0x7b2e777e1de7d7c5c52,25,51),(0x1c0693083e66fbc0a3a6,25,55),(0x87e0745496f4bdba773a,26,59),(0x110543c773d4c890e468,27,29),(0x37454070c1327d92964,29,29),(0x83e12cbc70f40dfb6b4,29,32),(0xddcfb178ae7602737e8,29,33),(0x188be9f9bd555cbbf85e,29,43),(0xd3fd46ed1dad1ae869e,29,46),(0x47d305656780c1e8358,29,51),(0x1650e364856873033e9a,29,56),(0xd200267f4a7efbd6ad2,30,47),(0x21a3b6454bc42d15f50,31,39),(0xf53edd9f790d80e7faa,31,43),(0x262c9e6e2c372fb2536c,31,53),(0x2c20968279b8319ecfbe,32,44),(0x5e6551e3b3842cc13772,32,59),(0x105bae6c0f05f99810e,33,47),(0x2620114a40cc285d32c6,35,52),(0x5a8490adc4a827ca56f,38,47),(0x9e2a522050dd6d23ab9,38,51),(0x437b46655f9e004bdc4,38,55),(0x4cbfd7b80922dfb78ca,38,59),(0x46be6b1fe534fe680e,39,39),(0xeb407e1421c565c5fb6,39,43),(0x29075650d5102ed118a,39,47),(0x6850d787b93117c7b30,39,48),(0xc27bec4f0b9b72af21f,39,49),(0x82a8d345f3f592537f9,39,51),(0x3843316a0a4a26fdd36,39,53),(0x27d0ebfd4fe22d66ab9,39,55),(0x114bb75e32bacbf054b,40,47),(0x4b1369fe553cda69a0,42,48),(0x28520349edd67047fff3,43,49),(0x55f33862a41b90353f1b,43,50),(0x20ac7e29ceb5d2b79bb8,43,52),(0x18b202fe79b764054aef,43,58),(0x344f1b5b18dc7e60f686,46,55),(0x6edb86f48209e2c1f7b7,46,59),(0xdada0009ce532fcfb574,48,51),(0x6c73db3afbbe463a9c,48,57),(0x59470957fb3984e73906,48,59),(0x65a35993e35acdfc6b31,49,57),(0x95a2787893a206450eb,50,53),(0x4c88aa4dbf9a619b90c8,50,55),(0x5bf609d7b445b5c379c1,51,55),(0x6a13254d51e964d8db57,53,57),(0x266a2854636a06bf85c,54,59),(0x352a622f308ae965582a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1294

namespace W113Vega13.C00.N1296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,28118,0x10110101120,[.raw 2 0x3dd775f 8 0x137020304013c02]⟩,⟨2,83603,0x210110101100,[.raw 2 0x3dd775f 8 0x135022204013c02]⟩,⟨2,70559,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020a3b052f0a2b0a23041b040e020d190f]⟩,⟨2,74331,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3b0537053605350f2f052e142b041d04190c0d2315]⟩,⟨2,42238,0x1000110120100,[.raw 2 0x1fd77df 18 0x13c013701360135012c0a013c012f012e06]⟩,⟨2,61943,0x110101021110,[.raw 2 0x35ddf57 12 0x13c0135012e020108013602]⟩,⟨2,517,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020139020304]⟩,⟨2,0x18906,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020304013902]⟩,⟨2,0x2de2e,0x1101001010021,[.raw 2 0x177ddfd 8 0x13c020137020304]⟩,⟨2,57159,0x1101201011001,[.raw 2 0x177dd7d 10 0x13c0132012d06013702]⟩,⟨2,0x25e38,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,20590,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013602]⟩,⟨2,28504,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,3198,0x110210000111,[.raw 2 0x35f7fd5 10 0x13c0137012d06013202]⟩,⟨2,66570,0x1011010000211,[.raw 2 0x1d77ff5 27 0x131020a3c053b0a350a330532052c192b0220021f041e02191e17]⟩,⟨2,18912,0x1011010000112,[.raw 2 0x1d77fd7 12 0x131020133012f012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1296.length) := [(1275,0,0),(2483,0,1),(2613,0,2),(2150,0,3),(2190,0,4),(1551,0,5),(1558,0,6),(2062,0,7),(1854,0,8),(1965,0,9),(1961,0,10),(2526,0,11),(2476,0,12),(1143,1,1),(2344,1,2),(2115,1,3),(2377,1,4),(1712,1,5),(1605,1,6),(1993,1,7),(1755,1,8),(1910,1,9),(1936,1,10),(2473,1,11),(2561,1,12),(1165,2,2),(2083,2,3),(2501,2,4),(1591,2,5),(1464,2,6),(1943,2,7),(1481,2,8),(1764,2,9),(2002,2,10),(2719,2,11),(2761,2,12),(1042,3,3),(2174,3,4),(2064,3,5),(2095,3,6),(2098,3,7),(2040,3,8),(2139,3,9),(2039,3,10),(2116,3,11),(2190,3,12),(0x621ec,3,43),(0xeb5c5,3,47),(0x270e2c,3,54),(906,4,4),(1842,4,5),(2019,4,6),(2178,4,7),(2330,4,8),(2283,4,9),(1969,4,10),(2144,4,11),(2058,4,12),(1386,5,5),(2886,5,6),(2208,5,7),(2556,5,8),(2377,5,9),(2328,5,10),(1499,5,11),(1492,5,12),(1413,6,6),(2211,6,7),(2333,6,8),(2074,6,9),(2433,6,10),(1552,6,11),(1563,6,12),(1015,7,7),(2208,7,8),(2169,7,9),(2089,7,10),(1986,7,11),(1992,7,12),(946,8,8),(1939,8,9),(2437,8,10),(1974,8,11),(2028,8,12),(1012,9,9),(2318,9,10),(2135,9,11),(2187,9,12),(991,10,10),(1699,10,11),(1755,10,12),(1224,11,11),(2514,11,12),(1281,12,12),(0x6934e,13,51),(0x598cb,16,47),(74001,24,34),(36757,24,45),(0xc6c67,24,51),(0x1cab7,29,29),(72846,29,46),(0x3160c,29,47),(0x55e0c,29,49),(0x67544,29,51),(0x275cd,29,53),(25892,29,56),(82428,29,57),(98314,29,59),(1562,31,39),(0xd4be6,34,43),(0x54615,34,44),(0x16a485,34,46),(0xf1b0d,34,47),(0x1582c3,34,48),(0x1c387f,34,53),(0x24a743,34,54),(0x9d4f5,35,43),(0x364ca4,36,43),(0x404e9,36,49),(68323,39,43),(0x20887,39,44),(5933,39,45),(82959,39,47),(32653,39,48),(0x18e59,39,55),(50774,39,59),(71455,40,44),(66749,40,47),(0x248cd,43,43),(0xfd46b,43,44),(0x4aefc,43,46),(0x739c8,43,50),(0x8cb58,43,56),(0x645a0,44,44),(0x2882e2,44,46),(0x16a496,44,47),(0x2d2b6b,44,49),(0x72f87,44,54),(0x1de052,44,60),(0x24174,45,46),(0xcd8f5,45,48),(0x3fe36,45,49),(0xb7b6d,45,53),(0x55b82,45,55),(0x89e84,45,59),(0xddebc,46,47),(0x32cc6,46,51),(0x88936,46,58),(0xf7141,46,60),(0xbdeac,47,49),(0xd4d65,47,60),(0x1081bf,48,51),(0x6d356,49,49),(0x1f4a1,49,57),(0x28652,49,58),(0x89728,51,53),(0xd2a87,51,55),(0x24e30,54,56),(0x59071,54,60),(65896,55,57),(1186,56,60),(0x10ad59,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(228,![5,15,34,-1,-28,-17,10,-3,40,32,-30,-20,-21]),(178,![11,-15,-26,2,24,0,-27,7,8,40,-10,-3,-1]),(579,![30,25,34,2,9,-40,-40,-7,-19,-6,-17,31,33]),(49406,![2,-1,-2,1,2,-4,3,-3,3,-1,1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1296

namespace W113Vega13.C00.N1298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b9bd,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020a3b052f0a2b0a23041b040e020d190f]⟩,⟨2,20035,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053c053b052f0a2b021d0219060d0f0f]⟩,⟨2,48985,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13c020a3d052c052b2823021d02190a13040e020d2813]⟩,⟨2,0x29efc,0x10210101100,[.raw 2 0x3df775f 8 0x13c02013a020904]⟩,⟨2,0x25a91,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,53016,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020304013902]⟩,⟨2,7212,0x110110201110,[.raw 2 0x35d7f57 25 0x1937192f192b041e021d021c021b041a0e10020f4115013302]⟩,⟨2,67157,0x1101201010011,[.raw 2 0x177ddf5 8 0x13a020904013c02]⟩,⟨2,0x1f057,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013c02]⟩,⟨2,69106,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013602]⟩,⟨2,27918,0x100101111002,[.raw 2 0x37dd57f 14 0x13c013a0133012f012b0a013102]⟩,⟨2,74858,0x1011010000112,[.raw 2 0x1d77fd7 14 0x13102013c013a0133012f012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1298.length) := [(2721,0,0),(5350,0,1),(5676,0,2),(5597,0,3),(5442,0,4),(5165,0,5),(5522,0,6),(5345,0,7),(5501,0,8),(5322,0,9),(5594,0,10),(5526,0,11),(5311,0,12),(2726,1,1),(5430,1,2),(5465,1,3),(5410,1,4),(5545,1,5),(5478,1,6),(5501,1,7),(5431,1,8),(5378,1,9),(5454,1,10),(5494,1,11),(5421,1,12),(0x14ee50,1,61),(3158,2,2),(5245,2,3),(5676,2,4),(4668,2,5),(5309,2,6),(5163,2,7),(5425,2,8),(5292,2,9),(5542,2,10),(5202,2,11),(5575,2,12),(3055,3,3),(5047,3,4),(5085,3,5),(5964,3,6),(5688,3,7),(5636,3,8),(5265,3,9),(5911,3,10),(5911,3,11),(4608,3,12),(2866,4,4),(5468,4,5),(5113,4,6),(5185,4,7),(5379,4,8),(5592,4,9),(5206,4,10),(5160,4,11),(5929,4,12),(0x1104b0,4,61),(3298,5,5),(5128,5,6),(5593,5,7),(5341,5,8),(5754,5,9),(4945,5,10),(5307,5,11),(5957,5,12),(2974,6,6),(5660,6,7),(5562,6,8),(5229,6,9),(5836,6,10),(5886,6,11),(4762,6,12),(2842,7,7),(5490,7,8),(5415,7,9),(5585,7,10),(5673,7,11),(5160,7,12),(2746,8,8),(5411,8,9),(5565,8,10),(5517,8,11),(5270,8,12),(2807,9,9),(5298,9,10),(5254,9,11),(5743,9,12),(0x1e4e40,9,44),(2910,10,10),(5730,10,11),(4883,10,12),(2934,11,11),(4829,11,12),(3209,12,12),(0x339da2,12,61),(0x1a4ec,14,61),(0x26a85,16,51),(0x1cc19,16,61),(0x6ba79,17,61),(0x27ef9,19,61),(22960,21,61),(908,22,39),(0x4879b,24,34),(7717,25,39),(0x2682d,29,29),(0x3c3e6,29,44),(75013,29,50),(0xa8185,29,51),(0x2b486,29,53),(0x3017d,29,57),(52614,29,59),(0x55162,29,60),(0x2e1a2,29,61),(7348,31,39),(0x222d5,31,49),(0x1d642,32,61),(12471,34,39),(0x1dd99b,34,43),(0x259371,34,48),(0x85949,34,53),(3614,35,43),(0xa7045,35,45),(0x1de932,35,54),(0x33e69,35,58),(76402,35,61),(0x122914,36,43),(17254,38,44),(80715,39,43),(5443,39,47),(63776,39,51),(76117,39,55),(64369,39,59),(20073,39,60),(0x56da6,43,43),(83176,43,45),(0x1642ff,43,47),(0x216bca,43,51),(86849,43,56),(0xa1dd9,43,57),(0x11fd06,43,58),(0x1e53d6,44,46),(0x25ed1,44,51),(0x528ab,44,53),(0xa9501,45,46),(0x6f776,45,47),(0x10dad4,45,48),(0x3d37a,45,49),(0x4a32c,45,53),(71158,45,59),(0x19cbfd,46,54),(0xbdc6a,47,47),(0xfa855,47,50),(0x76c02,47,58),(0x378747,48,51),(99325,48,57),(0x77d74,49,49),(0x54ea4,49,57),(0x4a8c3,49,58),(25128,49,59),(0x6d6db,49,61),(0x32703,51,53),(0x7d61d,53,60),(0x255b8,54,56),(0x9f82e,55,61),(0x5bade,57,57),(70255,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17894,![2,2,2,0,-3,1,1,-1,4,3,-4,-1,-2]),(76,![3,29,16,-33,-11,9,12,6,-25,-40,-20,30,-2]),(209,![10,-3,40,-8,11,-38,-5,-14,0,-6,6,-11,5]),(307,![7,1,-1,31,-19,-25,27,10,7,-13,24,23,-40])]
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
theorem conclusion : AffineWireTree.Solves t1298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1298

namespace W113Vega13.C00.N1300
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1300.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,89940,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053e0a3b0536052f0a2b021e021b060e1911]⟩,⟨2,83189,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3d0a3b0535142f052e192b061d021a0619100d2d15]⟩,⟨2,56330,0x1000120110100,[.raw 2 0x1fdf5df 29 0x503d193a1e3605354b303c2c372b01270210060f0a0e040d6919012f02]⟩,⟨2,0x1ca40,0x20110101100,[.raw 2 0x3fd775f 8 0x13c02013e020c04]⟩,⟨2,0x19c37,0x1020110101100,[.raw 2 0x1fd775f 8 0x13c020c04013e02]⟩,⟨2,21659,0x1020110100100,[.raw 2 0x1fd77df 10 0x13d020c04013e020304]⟩,⟨2,38337,0x110101021110,[.raw 2 0x35ddf57 12 0x13e0135012c020108013602]⟩,⟨2,13261,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020304013902]⟩,⟨2,9143,0x1121001010011,[.raw 2 0x177ddf5 8 0x13e020c04013c02]⟩,⟨2,0x1f277,0x1101201010011,[.raw 2 0x177ddf5 8 0x13a020904013c02]⟩,⟨2,35484,0x1001010120001,[.raw 2 0x1f777fd 12 0x13602013e0135012c020108]⟩,⟨2,0x1adb3,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020135020104]⟩,⟨2,23135,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,70550,0x110210000111,[.raw 2 0x35f7fd5 14 0x13d013a0131012f012b0a013202]⟩,⟨2,70874,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,15377,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,12272,0x1101001210001,[.raw 2 0x177ddfd 10 0x133020b040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1300.length) := [(4474,0,0),(8409,0,1),(7824,0,2),(7886,0,3),(9342,0,4),(6637,0,5),(7908,0,6),(6485,0,7),(8084,0,8),(8628,0,9),(7597,0,10),(7981,0,11),(8133,0,12),(5187,1,1),(9741,1,2),(7931,1,3),(6599,1,4),(7856,1,5),(7773,1,6),(7488,1,7),(8239,1,8),(7311,1,9),(6920,1,10),(8290,1,11),(8308,1,12),(74873,1,39),(0x2c1b1,1,45),(0x1aa9d,1,58),(5154,2,2),(7930,2,3),(6914,2,4),(7471,2,5),(6870,2,6),(7461,2,7),(7522,2,8),(9072,2,9),(6989,2,10),(8847,2,11),(8823,2,12),(3947,3,3),(7842,3,4),(7885,3,5),(7936,3,6),(7913,3,7),(7932,3,8),(7900,3,9),(7945,3,10),(7953,3,11),(7889,3,12),(17658,3,38),(36775,3,40),(0x1a0058,3,54),(0x24f322,3,62),(5189,4,4),(5925,4,5),(8080,4,6),(6789,4,7),(8196,4,8),(8180,4,9),(8467,4,10),(7381,4,11),(7525,4,12),(5146,5,5),(8031,5,6),(9852,5,7),(7507,5,8),(6323,5,9),(8332,5,10),(7590,5,11),(7532,5,12),(4576,6,6),(7441,6,7),(8900,6,8),(7416,6,9),(7813,6,10),(7535,6,11),(7453,6,12),(4878,7,7),(6849,7,8),(7313,7,9),(8224,7,10),(8020,7,11),(7996,7,12),(4412,8,8),(8350,8,9),(7329,8,10),(7967,8,11),(7845,8,12),(4297,9,9),(8335,9,10),(7707,9,11),(7701,9,12),(3966,10,10),(8016,10,11),(7926,10,12),(4006,11,11),(8062,11,12),(4050,12,12),(0x1a77d2,12,44),(98346,13,44),(0x3613b,15,44),(0x4d4e1,16,47),(0x1b5d3,16,51),(0x530a0,17,44),(15664,18,47),(20513,19,47),(0x3fed4,22,44),(0x18e05,24,47),(0x2fca0,24,51),(0x3bb1e,27,47),(68494,29,29),(0x7a8c8,29,43),(64739,29,49),(0xa148c,29,51),(0x23075,31,47),(37929,33,47),(0xcdae0,34,43),(0xd028b,34,44),(0x24e3fd,34,48),(0x7607f,34,59),(0x44cbe,34,62),(0x1bc33,35,39),(0x185120,35,44),(0x13e3f8,35,45),(88769,35,50),(0x1fcbe8,35,54),(0x4f806d,36,43),(90061,36,51),(0x2feee,37,44),(41917,39,43),(151,39,44),(18465,39,51),(2586,39,57),(47112,39,59),(0xe76f5,43,43),(0xd449a,43,47),(0x126e21,43,50),(0x18ea41,43,51),(0x72016,43,55),(0x25a72,43,57),(0x12132b,43,60),(0x3eba9,45,59),(0x506e6,45,62),(0x52899,47,58),(0x222c3e,48,51),(0x51055,48,56),(0xc7ff4,49,58),(0x9437a,51,53),(0x65e83,51,60),(91884,56,59),(0x29566,57,58),(0x74cda,58,62),(0x7d5ae,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24,![25,6,38,0,-6,-28,-23,-15,-15,20,-24,40,40]),(342,![13,21,-1,0,-8,2,10,12,4,-40,-18,6,6]),(200,![25,0,-25,0,40,-20,14,-29,7,-2,-6,-2,-2]),(331,![6,40,15,0,-13,9,-2,-23,9,10,-12,0,0]),(48844,![3,0,2,0,3,-3,-4,0,-4,2,-1,2,2]),(300,![26,2,21,0,35,-29,-40,-3,-36,18,-11,16,18]),(303,![2,-17,-10,0,25,-34,18,-40,35,39,12,-11,-13]),(0x18b10,![1,3,4,0,-1,-2,0,-2,1,1,-2,1,1]),(177,![7,35,40,0,-13,-23,2,-18,14,7,-15,7,7]),(815,![20,4,4,0,12,3,-21,18,-40,-12,-30,24,24]),(2117,![4,-1,0,0,3,-3,-2,-1,1,0,1,-2,-2]),(292,![7,-6,18,0,-25,-2,-1,26,5,-40,10,-8,-8])]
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
theorem conclusion : AffineWireTree.Solves t1300 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1300

namespace W113Vega13.C00.N1301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xc7180833f73e5943f599a0,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c027d3d193703db2f01962b0c2a082905bc23321d0a1c141b3c1905a317]⟩,⟨2,0x3dca27fe14974d2d1114d6,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020a3b052f0a2b0a23041b040e020d190f]⟩,⟨2,0x590888a7f8d7b7918f8a26,0x100100121100,[.raw 2 0x37df75f 21 0x12b02053c053405320a30052e021d0216060d1411]⟩,⟨2,0x31f66de7ce94b2a583d40,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053d05340f330a2f021d0219021404100f11]⟩,⟨2,0x4cc84e7e558748896280dc,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c027d3e193d193a193601962f042901273c1d321b029313]⟩,⟨2,0x8a2b42e8833de5526e918,0x1000120110100,[.raw 2 0x1fdf5df 25 0x53e0f3d053a05300a2c0a2b02190218020e040d1415012f02]⟩,⟨2,0xe29f8edcbeaf4317839ce2,0x1001010101112,[.raw 2 0x1f77757 16 0x13e01330131012f012b02010c013802]⟩,⟨2,0x1719e1f62070c4f014fb5e6,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13e020a3d0a3b0535142f052e192b061d021a0619100d2d15]⟩,⟨2,0x13044d2587ea51ae2d95a50,0x110101010002,[.raw 2 0x35dddff 16 0x13802013e01330131012f012b02010c]⟩,⟨2,0x7f4dba6a3dc36b1c61798c,0x110201010001,[.raw 2 0x35fddfd 10 0x13802013e0209020106]⟩,⟨2,0x100506af3dff9d034057614,0x10210100100,[.raw 2 0x3df77df 10 0x13d02013a0209020306]⟩,⟨2,0x202d0f2c51d76185304ce,0x110120100100,[.raw 2 0x35df7df 10 0x13d020b040130020304]⟩,⟨2,0xd953db9d44c8593fa16962,0x110201010011,[.raw 2 0x35fddf5 10 0x138020104013e020904]⟩,⟨2,0x58cd0dec460992ec270210,0x10110200100,[.raw 2 0x3dd7fdf 31 0x13d02193a1e330a310f2f192b01271e230a22041d041a040d46030a01281b]⟩,⟨2,0x34040060c427e59bd7a09a,0x1000100110102,[.raw 2 0x1fdf5df 10 0x1390136012c06012f02]⟩,⟨2,0x1174c02eefaaa64f994acec,0x1001010110002,[.raw 2 0x1f775ff 8 0x136020139020304]⟩,⟨2,0x1a4d5ae5a767b41438985a,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020304013902]⟩,⟨2,0xe2eb39f28bc4afdc6e56a4,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020f3e05340533052f061d0214020d0a0f]⟩,⟨2,0x532b6a6498af0aaf674e46,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020136020304]⟩,⟨2,0x5b1ff34994b53ee28eaee,0x1101021010011,[.raw 2 0x177ddf5 8 0x130020b04013c02]⟩,⟨2,0x44bdd4e82b052dd5da6e46,0x110210000111,[.raw 2 0x35f7fd5 14 0x13d013a0131012f012b0a013202]⟩,⟨2,0x18821410bec4daefc60ae0,0x1001021010011,[.raw 2 0x1f7ddf5 37 0x1300208b33d05ee2f05bc2d08e52b022a0f281c27058a23141e141601821001aa0f148f19]⟩,⟨2,0x46638e88f39cf03737ecb2,0x10110200110,[.raw 2 0x3dd7fd7 12 0x137020133012f012b020c08]⟩,⟨2,0xa8deb2575914290a4b9880,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,0x7070f11b6c49f178ff8db4,0x1101001210001,[.raw 2 0x177ddfd 10 0x133020b040137020304]⟩,⟨2,0x6e622b8495c8b3503045c,0x111011001012,[.raw 2 0x3575f77 10 0x12f0201390136012c06]⟩,⟨2,0xd69cc4d4ce37f3730326ac,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩,⟨2,0x375bd9811d7dda3cc8d7a6,0x1011211000011,[.raw 2 0x1d75ff5 19 0xf3e05340533052f061d0214020d0a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1301.length) := [(0xe70edf48d76bd20ef4448e,13,43),(0x10cb0617544453d5a35957a,13,47),(0x18d9f8628cd296e09326004,14,14),(0xb54c33019b8921b9dc26e4,14,22),(0x5c65dcde4ecf4c2fbc55e0,14,35),(0xbb94d8b2c26f394d33d3a,14,47),(0x27c5c4791c5c05f2bb7f77c,14,58),(0x26721ed65e95eed7795bf6a,15,47),(0x1c1fa8adbd68613ea01a994,16,48),(0xfe6fc9b50f1adfbcee9da6,16,49),(0x1280c48e7d2d19343b633c6,17,44),(0xbbcfcf807cd3faf70fed34,17,58),(0x6b0389a86f36e09cc288aa,18,48),(0x27ee6aad0ea6bba36f4db78,19,44),(0x2414250f4922809ccac91f2,21,47),(0x4034907d1a9200da77c6b2,22,48),(0xb71dc80dc0e98adb119642,22,52),(0x309509fa3715f0b13366724,23,35),(0xa85ee279718ae7d8d8fc0,23,46),(0x987e1be671a01a109cb404,24,35),(0x96cff4a094eb984bc78fc,24,39),(0x20e14355bfbf60febe6d866,24,43),(0x28ae51da45f78a911d03c72,24,51),(0xef4668e8bdccd9f5b010e4,25,25),(0xc07c3ca0b6e635eb96482,25,54),(0x8fae6057597e3c5c9fa6364,26,35),(0x3686dd6075d12d2647780,26,58),(0x21bf89bd488ed1bd07b410,26,62),(0x64383517c3cb47213c5eb6,28,48),(0x18f9e2f256ece23429a817c,29,29),(0xc4c1e03d0645dbb36ce42,29,38),(0x2be1fe8f926d2c738eee92a,29,50),(0x23521e62554b7c1deb7b69e,29,51),(0x368700713679bd2e3260eee,29,53),(0x28f0403271a853098345c6a,29,61),(0x94f11f1e1832cbe9942168,31,33),(0x36957375e954f76be26300e,32,58),(0x22cd9dbc9901c87a8e737ec,32,62),(0x58e69f3ff065dc2921e38,33,33),(0x1f8cfd9596296a2c8fe32d6,33,43),(0x83320027f0c86ef58fa0d4,35,38),(0x166bd95404022adb859bb4,35,39),(0x6b62fef76e4cf3a6124ac,35,42),(0x9c3d34cd4c81eaf97f52,38,39),(0x39d56bacec366481a8ba12,38,43),(0x5fe77e335049ae53bf9ec1,38,47),(0x6457961a90c024968ab15f,38,51),(0x70bc70eaeb677f780cd6d,38,58),(0xed6b42df37926e455970a6,38,62),(0x633e270eeac5db22c04e1,39,39),(0xe10b299cdcdbde1d6a443a,39,43),(0x74a2c52065966fb5aad8cc,39,46),(0x69fb30255626bbc06f0000,39,48),(0x1ca5ca50deaf45b43b1e82,39,49),(0x5ffdabd5c44c94aeda5475,39,59),(0x22e6dc01a77aaa41d62af0,39,61),(0x277a48053bd3ce1894c232,40,47),(0x373b3e975bcc9651008b62,41,43),(0xa55b5b6f4e4b2b7d6be1e,41,47),(0x2d85752151b2f67dbedefa,41,51),(0x2b2839bbbd63a7ee36022c,42,48),(0x16a37df4070126ab32d4755,43,58),(0x9a94510c9972844320b2d2e,46,62),(0x8a8130b5aa5633d146a7a06,61,61)]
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
theorem conclusion : AffineWireTree.Solves t1301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1301

namespace W113Vega13.C00.N1302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,72583,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053a052b021f021d0219040d0a0d]⟩,⟨2,0x1d942,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053a052b021f021d0219040e0a0d]⟩,⟨2,0x1d5eb,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c02323a4b384b37193602c52f7d2b0a2a042901270390231e1d321903c219]⟩,⟨2,0x18bbd,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13a0224040133020b020106]⟩,⟨2,2890,0x1001010121110,[.raw 2 0x1f77757 29 0x193a05360a3123300a2f232c232b01270a23041a080d3c013219013802]⟩,⟨2,0x1a8de,0x120101010001,[.raw 2 0x37dddfd 10 0x13802013a020c020106]⟩,⟨2,41395,0x10120101100,[.raw 2 0x3ddf75f 10 0x13a0224040130020b04]⟩,⟨2,23656,0x10110201110,[.raw 2 0x3dd7f57 12 0x137012f012c060133020b04]⟩,⟨2,5345,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013102]⟩,⟨2,62148,0x1001010110002,[.raw 2 0x1f775ff 10 0x136020139012f012c06]⟩,⟨2,17144,0x110112001110,[.raw 2 0x35d7f57 8 0x135020104013302]⟩,⟨2,10984,0x110110201110,[.raw 2 0x35d7f57 26 0x193a3737372f192d502b01291e1e141d141a341001eb15013302]⟩,⟨2,0x1acc9,0x1021010101110,[.raw 2 0x1f77757 10 0x13a020c020106013802]⟩,⟨2,0x19821,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,5174,0x1101001210011,[.raw 2 0x177ddf5 12 0x133020b020106013a022404]⟩,⟨2,28541,0x100101111002,[.raw 2 0x37dd57f 12 0x133012f012b022408013102]⟩,⟨2,54534,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x13302193a3737372f192d502b01291e1e141d141a341001eb15]⟩,⟨2,9828,0x1101001210001,[.raw 2 0x177ddfd 12 0x133020b040137012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1302.length) := [(3927,0,0),(5757,0,1),(6044,0,2),(5199,0,3),(6937,0,4),(5861,0,5),(5765,0,6),(5615,0,7),(5260,0,8),(5649,0,9),(5415,0,10),(6532,0,11),(6559,0,12),(2699,1,1),(5615,1,2),(6224,1,3),(5770,1,4),(6816,1,5),(7404,1,6),(6318,1,7),(5581,1,8),(5812,1,9),(5090,1,10),(6101,1,11),(6138,1,12),(0x25d4a,1,39),(0x10e220,1,45),(0xa7a63,1,54),(3043,2,2),(6235,2,3),(5811,2,4),(6421,2,5),(6721,2,6),(5907,2,7),(5230,2,8),(5783,2,9),(5467,2,10),(7404,2,11),(7313,2,12),(3204,3,3),(5341,3,4),(6205,3,5),(6200,3,6),(0x16878e,3,7),(6233,3,8),(6201,3,9),(6232,3,10),(6241,3,11),(6195,3,12),(0xb2254,3,15),(57753,3,31),(54034,3,40),(0xc06a5,3,53),(0x107026,3,54),(3218,4,4),(6030,4,5),(5898,4,6),(5968,4,7),(6057,4,8),(6244,4,9),(5866,4,10),(5347,4,11),(5434,4,12),(2738,5,5),(5358,5,6),(6144,5,7),(6379,5,8),(5650,5,9),(6490,5,10),(6017,5,11),(5952,5,12),(2548,6,6),(6498,6,7),(6627,6,8),(5504,6,9),(6442,6,10),(5451,6,11),(5486,6,12),(3248,7,7),(6045,7,8),(5334,7,9),(5784,7,10),(5941,7,11),(5980,7,12),(3254,8,8),(6383,8,9),(6321,8,10),(5238,8,11),(5277,8,12),(3252,9,9),(7116,9,10),(6599,9,11),(6430,9,12),(83991,9,39),(3117,10,10),(5323,10,11),(5310,10,12),(3456,11,11),(6869,11,12),(0x14345e,11,44),(0xef559,11,47),(3396,12,12),(752,13,36),(0x3b6b8,13,47),(0x133792,14,36),(10648,14,39),(0x6d555,14,47),(0x580d3,15,44),(0x30c59,16,44),(0x2a454,18,43),(96837,18,44),(0x2c89a,18,58),(60200,22,43),(0x24e78,23,47),(6438,25,39),(0x2e126,25,44),(13844,25,47),(0x25d55,26,44),(0x3a75a,27,47),(0x17bc22,29,36),(0x855d4,29,43),(820,29,45),(0x1d717,29,54),(0xac62c,31,44),(0x32054,32,44),(0x30c18,32,47),(0x45a69,33,47),(0x17ca5f,34,43),(0x231e98,34,48),(0xb9a0e,34,58),(89859,35,39),(0x7388e,35,44),(0xd298f,35,45),(0x5545f,35,48),(0xfc052,35,49),(0x2f143c,35,54),(0x274ff6,36,43),(0x17b6a3,36,53),(0x310449,36,58),(228,39,39),(591,39,42),(76931,39,43),(51381,39,49),(27929,39,51),(66850,39,58),(64866,43,50),(0x9e0e3,43,51),(0x46246,43,57),(30943,43,58),(0xfdfb3,45,58),(0xe797b,48,51),(0x1eb0f,48,56),(0x1c824,48,57),(0x596da,49,49),(0x4e7dc,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8649,![3,1,4,0,-2,1,1,-1,-2,-1,-4,2,2]),(524,![30,7,40,0,-22,5,14,-7,-21,-7,-35,17,17]),(237,![6,-15,15,0,-13,5,-11,-5,0,40,-7,-24,-24]),(10112,![1,-3,3,0,-2,-4,3,0,3,-4,2,-2,-2]),(563,![5,33,26,0,-1,-24,-40,3,10,-5,16,-1,-1]),(812,![16,16,22,0,-3,-4,-4,7,-24,-27,-20,40,40]),(895,![11,-17,17,0,-7,-3,-23,-20,-7,40,6,11,8]),(457,![13,-5,32,0,-19,-33,-23,7,16,-32,40,-13,-9])]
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
theorem conclusion : AffineWireTree.Solves t1302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1302

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1302 : AffineWireTree.Solves t1302 goal := N1302.conclusion
theorem solve1301 : AffineWireTree.Solves t1301 goal := N1301.conclusion
theorem solve1300 : AffineWireTree.Solves t1300 goal := N1300.conclusion
theorem solve1299 : AffineWireTree.Solves t1299 goal := AffineWireTree.combine t1299 l1299 goal solve1300 solve1301
theorem solve1298 : AffineWireTree.Solves t1298 goal := N1298.conclusion
theorem solve1297 : AffineWireTree.Solves t1297 goal := AffineWireTree.combine t1297 l1297 goal solve1298 solve1299
theorem solve1296 : AffineWireTree.Solves t1296 goal := N1296.conclusion
theorem solve1295 : AffineWireTree.Solves t1295 goal := AffineWireTree.combine t1295 l1295 goal solve1296 solve1297
theorem solve1294 : AffineWireTree.Solves t1294 goal := N1294.conclusion
theorem solve1293 : AffineWireTree.Solves t1293 goal := AffineWireTree.combine t1293 l1293 goal solve1294 solve1295
theorem solve1292 : AffineWireTree.Solves t1292 goal := AffineWireTree.combine t1292 l1292 goal solve1293 solve1302
theorem solve1291 : AffineWireTree.Solves t1291 goal := N1291.conclusion
theorem solve1290 : AffineWireTree.Solves t1290 goal := AffineWireTree.combine t1290 l1290 goal solve1291 solve1292
theorem solve1289 : AffineWireTree.Solves t1289 goal := N1289.conclusion
theorem solve1288 : AffineWireTree.Solves t1288 goal := AffineWireTree.combine t1288 l1288 goal solve1289 solve1290
theorem solve1287 : AffineWireTree.Solves t1287 goal := N1287.conclusion
theorem solve1286 : AffineWireTree.Solves t1286 goal := N1286.conclusion
theorem solve1285 : AffineWireTree.Solves t1285 goal := AffineWireTree.combine t1285 l1285 goal solve1286 solve1287
theorem solve1284 : AffineWireTree.Solves t1284 goal := N1284.conclusion
theorem solve1283 : AffineWireTree.Solves t1283 goal := N1283.conclusion
theorem solve1282 : AffineWireTree.Solves t1282 goal := AffineWireTree.combine t1282 l1282 goal solve1283 solve1284
theorem solve1281 : AffineWireTree.Solves t1281 goal := AffineWireTree.combine t1281 l1281 goal solve1282 solve1285
theorem solve1280 : AffineWireTree.Solves t1280 goal := N1280.conclusion
theorem solve1279 : AffineWireTree.Solves t1279 goal := AffineWireTree.combine t1279 l1279 goal solve1280 solve1281
theorem solve1278 : AffineWireTree.Solves t1278 goal := AffineWireTree.combine t1278 l1278 goal solve1279 solve1288
theorem solve1277 : AffineWireTree.Solves t1277 goal := N1277.conclusion
theorem solve1276 : AffineWireTree.Solves t1276 goal := N1276.conclusion
theorem solve1275 : AffineWireTree.Solves t1275 goal := AffineWireTree.combine t1275 l1275 goal solve1276 solve1277
theorem solve1274 : AffineWireTree.Solves t1274 goal := N1274.conclusion
theorem solve1273 : AffineWireTree.Solves t1273 goal := AffineWireTree.combine t1273 l1273 goal solve1274 solve1275
theorem solve1272 : AffineWireTree.Solves t1272 goal := AffineWireTree.combine t1272 l1272 goal solve1273 solve1278
theorem solve1271 : AffineWireTree.Solves t1271 goal := N1271.conclusion
theorem solve1270 : AffineWireTree.Solves t1270 goal := N1270.conclusion
theorem solve1269 : AffineWireTree.Solves t1269 goal := N1269.conclusion
theorem solve1268 : AffineWireTree.Solves t1268 goal := N1268.conclusion
theorem solve1267 : AffineWireTree.Solves t1267 goal := AffineWireTree.combine t1267 l1267 goal solve1268 solve1269
theorem solve1266 : AffineWireTree.Solves t1266 goal := N1266.conclusion
theorem solve1265 : AffineWireTree.Solves t1265 goal := AffineWireTree.combine t1265 l1265 goal solve1266 solve1267
theorem solve1264 : AffineWireTree.Solves t1264 goal := AffineWireTree.combine t1264 l1264 goal solve1265 solve1270
theorem solve1263 : AffineWireTree.Solves t1263 goal := AffineWireTree.combine t1263 l1263 goal solve1264 solve1271
theorem solve1262 : AffineWireTree.Solves t1262 goal := N1262.conclusion
theorem solve1261 : AffineWireTree.Solves t1261 goal := N1261.conclusion
theorem solve1260 : AffineWireTree.Solves t1260 goal := AffineWireTree.combine t1260 l1260 goal solve1261 solve1262
theorem solve1259 : AffineWireTree.Solves t1259 goal := N1259.conclusion
theorem solve1258 : AffineWireTree.Solves t1258 goal := N1258.conclusion
theorem solve1257 : AffineWireTree.Solves t1257 goal := AffineWireTree.combine t1257 l1257 goal solve1258 solve1259
theorem solve1256 : AffineWireTree.Solves t1256 goal := N1256.conclusion
theorem solve1255 : AffineWireTree.Solves t1255 goal := AffineWireTree.combine t1255 l1255 goal solve1256 solve1257
theorem solve1254 : AffineWireTree.Solves t1254 goal := AffineWireTree.combine t1254 l1254 goal solve1255 solve1260
theorem solve1253 : AffineWireTree.Solves t1253 goal := N1253.conclusion
theorem solve1252 : AffineWireTree.Solves t1252 goal := N1252.conclusion
theorem solve1251 : AffineWireTree.Solves t1251 goal := AffineWireTree.combine t1251 l1251 goal solve1252 solve1253
theorem solve1250 : AffineWireTree.Solves t1250 goal := AffineWireTree.combine t1250 l1250 goal solve1251 solve1254
theorem solve1249 : AffineWireTree.Solves t1249 goal := AffineWireTree.combine t1249 l1249 goal solve1250 solve1263
theorem solve1248 : AffineWireTree.Solves t1248 goal := N1248.conclusion
theorem solve1247 : AffineWireTree.Solves t1247 goal := AffineWireTree.combine t1247 l1247 goal solve1248 solve1249
theorem solve1246 : AffineWireTree.Solves t1246 goal := AffineWireTree.combine t1246 l1246 goal solve1247 solve1272
theorem solve1245 : AffineWireTree.Solves t1245 goal := N1245.conclusion
theorem solve1244 : AffineWireTree.Solves t1244 goal := N1244.conclusion
theorem solve1243 : AffineWireTree.Solves t1243 goal := AffineWireTree.combine t1243 l1243 goal solve1244 solve1245
theorem solve1242 : AffineWireTree.Solves t1242 goal := N1242.conclusion
theorem solve1241 : AffineWireTree.Solves t1241 goal := AffineWireTree.combine t1241 l1241 goal solve1242 solve1243
theorem solve1240 : AffineWireTree.Solves t1240 goal := N1240.conclusion
theorem solve1239 : AffineWireTree.Solves t1239 goal := N1239.conclusion
theorem solve1238 : AffineWireTree.Solves t1238 goal := N1238.conclusion
theorem solve1237 : AffineWireTree.Solves t1237 goal := AffineWireTree.combine t1237 l1237 goal solve1238 solve1239
theorem solve1236 : AffineWireTree.Solves t1236 goal := AffineWireTree.combine t1236 l1236 goal solve1237 solve1240
theorem solve1235 : AffineWireTree.Solves t1235 goal := N1235.conclusion
theorem solve1234 : AffineWireTree.Solves t1234 goal := AffineWireTree.combine t1234 l1234 goal solve1235 solve1236
theorem solve1233 : AffineWireTree.Solves t1233 goal := AffineWireTree.combine t1233 l1233 goal solve1234 solve1241
theorem solve1232 : AffineWireTree.Solves t1232 goal := N1232.conclusion
theorem solve1231 : AffineWireTree.Solves t1231 goal := AffineWireTree.combine t1231 l1231 goal solve1232 solve1233
theorem solve1230 : AffineWireTree.Solves t1230 goal := AffineWireTree.combine t1230 l1230 goal solve1231 solve1246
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
    have v1230 : Valid t1230 x := by
      refine push_valid 38 t1150 ⟨negLinear l1150, true⟩ x v1150 ?_
      change 0 < evalLinear (negLinear l1150) x
      rw [evalLinear_neg, e1150]
      exact neg_pos.mpr (hneg 3470 (by decide))
    exact solve1230 x (fun j => hw.nonneg _) (weights_mass w hw) v1230
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
