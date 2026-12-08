import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5987 := AffineClosure.positive t5986 l5986
def l5987 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5988 := AffineClosure.positive t5987 l5987
def l5988 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5989 := AffineClosure.positive t5988 l5988
def l5989 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6055 := AffineClosure.negative t5989 l5989
def l6055 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6161 := AffineClosure.negative t6055 l6055
def l6161 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t6162 := AffineClosure.positive t6161 l6161
def l6162 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,-1,1,-1]
def t6163 := AffineClosure.positive t6162 l6162
def l6163 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6164 := AffineClosure.positive t6163 l6163
def l6164 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6165 := AffineClosure.positive t6164 l6164
def t6166 := AffineClosure.negative t6164 l6164
def t6167 := AffineClosure.negative t6163 l6163
def l6167 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6168 := AffineClosure.positive t6167 l6167
def t6169 := AffineClosure.negative t6167 l6167
def l6169 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6170 := AffineClosure.positive t6169 l6169
def t6171 := AffineClosure.negative t6169 l6169
def l6171 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6172 := AffineClosure.positive t6171 l6171
def t6173 := AffineClosure.negative t6171 l6171
def t6174 := AffineClosure.negative t6162 l6162
def l6174 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6175 := AffineClosure.positive t6174 l6174
def l6175 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6176 := AffineClosure.positive t6175 l6175
def l6176 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6177 := AffineClosure.positive t6176 l6176
def l6177 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6178 := AffineClosure.positive t6177 l6177
def l6178 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6179 := AffineClosure.positive t6178 l6178
def t6180 := AffineClosure.negative t6178 l6178
def t6181 := AffineClosure.negative t6177 l6177
def t6182 := AffineClosure.negative t6176 l6176
def t6183 := AffineClosure.negative t6175 l6175
def l6183 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t6184 := AffineClosure.positive t6183 l6183
def l6184 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6185 := AffineClosure.positive t6184 l6184
def l6185 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6186 := AffineClosure.positive t6185 l6185
def t6187 := AffineClosure.negative t6185 l6185
def t6188 := AffineClosure.negative t6184 l6184
def t6189 := AffineClosure.negative t6183 l6183
def l6189 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6190 := AffineClosure.positive t6189 l6189
def t6191 := AffineClosure.negative t6189 l6189
def l6191 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6192 := AffineClosure.positive t6191 l6191
def l6192 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6193 := AffineClosure.positive t6192 l6192
def l6193 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6194 := AffineClosure.positive t6193 l6193
def t6195 := AffineClosure.negative t6193 l6193
def l6195 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6196 := AffineClosure.positive t6195 l6195
def t6197 := AffineClosure.negative t6195 l6195
def l6197 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6198 := AffineClosure.positive t6197 l6197
def t6199 := AffineClosure.negative t6197 l6197
def t6200 := AffineClosure.negative t6192 l6192
def t6201 := AffineClosure.negative t6191 l6191
def l6201 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t6202 := AffineClosure.positive t6201 l6201
def t6203 := AffineClosure.negative t6201 l6201
def t6204 := AffineClosure.negative t6174 l6174
def l6204 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6205 := AffineClosure.positive t6204 l6204
def t6206 := AffineClosure.negative t6204 l6204
def t6207 := AffineClosure.negative t6161 l6161
def l6207 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6208 := AffineClosure.positive t6207 l6207
def l6208 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6209 := AffineClosure.positive t6208 l6208
def l6209 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6210 := AffineClosure.positive t6209 l6209
def l6210 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6211 := AffineClosure.positive t6210 l6210
def t6212 := AffineClosure.negative t6210 l6210
def t6213 := AffineClosure.negative t6209 l6209
def t6214 := AffineClosure.negative t6208 l6208
def l6214 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t6215 := AffineClosure.positive t6214 l6214
def l6215 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t6216 := AffineClosure.positive t6215 l6215
def l6216 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,-1,1,-1,1,1,1]
def t6217 := AffineClosure.positive t6216 l6216
def l6217 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6218 := AffineClosure.positive t6217 l6217
def t6219 := AffineClosure.negative t6217 l6217
def t6220 := AffineClosure.negative t6216 l6216
def l6220 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t6221 := AffineClosure.positive t6220 l6220
def t6222 := AffineClosure.negative t6220 l6220
def t6223 := AffineClosure.negative t6215 l6215
def t6224 := AffineClosure.negative t6214 l6214
def l6224 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6225 := AffineClosure.positive t6224 l6224
def t6226 := AffineClosure.negative t6224 l6224
def t6227 := AffineClosure.negative t6207 l6207
def l6227 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6228 := AffineClosure.positive t6227 l6227
def l6228 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6229 := AffineClosure.positive t6228 l6228
def l6229 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6230 := AffineClosure.positive t6229 l6229
def t6231 := AffineClosure.negative t6229 l6229
def t6232 := AffineClosure.negative t6228 l6228
def l6232 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6233 := AffineClosure.positive t6232 l6232
def t6234 := AffineClosure.negative t6232 l6232
def l6234 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6235 := AffineClosure.positive t6234 l6234
def t6236 := AffineClosure.negative t6234 l6234
def t6237 := AffineClosure.negative t6227 l6227
def l6237 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6238 := AffineClosure.positive t6237 l6237
def t6239 := AffineClosure.negative t6237 l6237
end W113Vega13.C00

namespace W113Vega13.C00.N6165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe14c899c996b88a0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x12539d3db7a4aa554,0x100101011002,[.raw 2 0x37ddd7f 21 0x1370205320a30052f052d02200216021504140f11]⟩,⟨2,0x148d48edee8a500f4,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x74ec92befbccff0c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x3d2590b3386793a8,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x1d85272a0a1fa1c8,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x2d9a94e3889ab71c,0x110101001112,[.raw 2 0x35ddf57 8 0x135020a04012d02]⟩,⟨2,0xaeda0566009e7204,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x6dd7182f3267ba74,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020a04]⟩,⟨2,0x4b1ba0c25c5ceaec,0x1011010100112,[.raw 2 0x1d777d7 21 0x5320a30052f052d02200216021504140f11013702]⟩,⟨2,0xb858ed9664969c,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06012f02]⟩,⟨2,0x4dd4f6580e30c044,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6165.length) := [(0x5a2f84ea92c7eea4,1,39),(0xdb7df78129f2f70,1,40),(0x34c514f86558bea90,1,45),(0x26fbae33aa2eaf884,1,52),(0x2bb51673b06a1c1d0,3,3),(0x6664a9b068d483380,3,55),(0x1a178f2c80acc6b50,12,48),(0x9c15f90b22280928,13,48),(0x21a87c92e55b8cb80,14,36),(0x2c85ba1838906d068,14,46),(0xd505bed3975688e4,14,47),(0x132efa976359df08a,14,48),(0x2026b39a48bacba60,15,35),(0x3c0d900818fb990c,15,47),(0x4a7a21d06f2e647f4,15,55),(0x13c5d756295659408,16,47),(0x1ab719810f10f9804,16,48),(0x32b365998be7f5fc0,16,51),(0x42696aef9b78d9c0,17,43),(0x41f34204795eac0,17,53),(0x1591cfb2f1eb6f228,18,46),(0x32265792513859d0,20,24),(0x63e5da2c19f3318,20,39),(0xdc4003e6b8bc5830,20,52),(0x1bdd153680d819b98,20,55),(0x12bf2da9ed65f3010,21,21),(0x2b91cb14a643ba320,21,43),(0x735ec5feb59dfd18,22,43),(0x298c78fbcc06c518c,22,46),(0xc6041b68a35eef56,22,48),(0xc09912a01d0f2e0c,22,49),(0x3d12dec2aeeae8e10,24,35),(0x118e2aa6b25d016a0,24,53),(0xeec1d820fd0e8588,24,55),(0x4221eebcefdc4930,25,29),(0x1070b1aa7e7e96288,25,35),(0xdd0439eae49f27a8,25,43),(0x1040205118ea803e4,25,45),(0x6f9400d1d860dd4,25,47),(0x1b5b300a5d3f2ad8,25,50),(0xad4f074501860b88,25,54),(0xd174a75b95ab8ea0,26,47),(0xd4ad47041db36a38,26,49),(0x1c569766968d93898,29,32),(0x8bdd14a567b9f390,29,35),(0x7d7c8878fe0cb44,29,39),(0x3efcc277a6cbf7b38,29,46),(0x20bbb1aa4c2cf1724,29,52),(0xf832888ed11a4fc8,29,53),(0x215a24701edbe9b88,32,35),(0x2af2b72d5bd2ea0,32,39),(0x10bb765198d36368,32,42),(0x13917fcf0c0331ddc,32,43),(0xd474b8b5117ca268,32,45),(0x17a920b5b32ba8c8,33,39),(0xcbd366e8287402e0,33,45),(0x2b073859f96e27e8,33,47),(0xeb496107e7d86294,33,48),(0x286d06575f8203d34,33,55),(0x7edef6f7770c0c5b0,35,43),(0x349d49a895fd68f72,35,48),(0xa09be2dabf141d38,39,46),(0x544434aa4ef95db,39,48),(0x22aa76dda114d2a6,39,53),(0x2cc5b7e9fc974d896,43,50),(0x2ff174e5fdb1c88e0,43,53),(0x9aae64d0a9bcfc294,45,46),(0xef3888aad1eb834,46,47),(0x5b4585c2671996438,46,52),(0x404f0bac2dd9459f4,46,54),(0x24abd3a8b5bdaf68a,47,47),(0xaa4cd724824a35d8,47,53),(0x3ae625c4ad2a7af2,47,55),(0x1ac08a8bc94f474b4,48,51),(0x17f5097cb7a425ee2,48,54),(0x54f276f73376c869,48,55),(0x30505574898ca62b0,49,49),(0x3e265966e5ba9837c,49,55),(0x1d6c241a03d5e5aa6,53,53),(0x41d200351e47b0398,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6165

namespace W113Vega13.C00.N6166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x497bf1868be398ed68,0x111001020011,[.raw 2 0x357dff5 10 0x131020133012e012b06]⟩,⟨2,0xb307a0087848a8336e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x82d89c8f481323e96a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x5c46fd1d7e87ccc996,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x9e512925ce84da1f38,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x53ec302506b7310e18,0x120101010001,[.raw 2 0x37dddfd 8 0x136020137020304]⟩,⟨2,0x1bbef3a95225cdea3e6,0x110101010002,[.raw 2 0x35dddff 12 0x1360201370135012d020308]⟩,⟨2,0x39714043aaf23e57bc,0x111021000011,[.raw 2 0x357dff5 10 0x12c020133012e012b06]⟩,⟨2,0x2a9b68c321f57a03b0,0x1001010121110,[.raw 2 0x1f77757 12 0x137012e012b020308013602]⟩,⟨2,0x25d1589ca20a25f254,0x1021010101110,[.raw 2 0x1f77757 8 0x137020304013602]⟩,⟨2,0x13854958b195584964,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020136020304]⟩,⟨2,0x2793a56a4bd8985e6a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x3e7f0776261d0b31e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x5bc6c0f159e28fb4a,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d02030401370136013506]⟩,⟨2,0x709c11279d15dacbc,0x1001010120110,[.raw 2 0x1f777d7 12 0x137012e012b060136020304]⟩,⟨2,0x7c2e4d6ac0eac75304,0x110101001112,[.raw 2 0x35ddf57 8 0x135020a04012d02]⟩,⟨2,0x11d79cf0025645a3a2,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020133012f012b06]⟩,⟨2,0xd2c5b1196bbc093dec,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020a04]⟩,⟨2,0x53eafe0b04d6eca8a6,0x100101211001,[.raw 2 0x37ddd7d 10 0x1340224022306013702]⟩,⟨2,0x5073b5b08369e3f546,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06012f02]⟩,⟨2,0x7ed9d23904e839b2fe,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x992ec4db3671622324,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xe8fa19bbc2311bc04,0x110120101100,[.raw 2 0x35df75f 10 0x133012c012b06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6166.length) := [(0x801dfb8f169dce333f0,3,14),(0xcda80135221d3f7078,3,16),(0x87932e932c130f3540,3,22),(0xfa7d553622b61c7f8c,3,40),(0x5bb0587025e1b42b80,12,16),(0x528b350482995d926e,13,51),(0x3d75d8b437deaead822,13,53),(0x3d7a258fce1638738,14,22),(0xf395b5c3b069c8bd2,14,47),(0x2654b05cc0154f94dc0,14,48),(0x210586b4efae3d1feb8,15,47),(0x2f9ebc1caf5c314a18,15,54),(0x20bdd3ff70838d31d8e,16,51),(0x13bcedabc0f86f6f206,18,46),(0x760d3997bb5995d44,18,47),(0x1735bdb96d4d7ce82,20,39),(0x12f2e45ca070fc472b2,20,52),(0x9141e8d0bc9b4e0a2c,21,35),(0x14fa86d2e08441d246,21,39),(0x51324a2f3c23e14856,21,44),(0x1d7290829d795087be,21,55),(0x8da5781d8e9072870,22,39),(0x15b55e5d6fccede378c,22,46),(0x170bd2dd189c64ce8ce,22,48),(0x17fe235bc59be755d1a,23,49),(0x10c07492dccc04e98b0,24,25),(0x623f03e4a3a2902548,24,36),(0xb99b474ed52fdc538,24,39),(0xcb1f163bf187d67b2,24,47),(0xd631a0533ebf196e4c,24,53),(0x2879a44e953d6d57a60,25,35),(0x252814324ed864b7aba,25,45),(0x4e5b3ee395d7f5658a4,26,35),(0x8c6a8bb1f4572e9fb6,26,47),(0x5e2ca4a879c151bcc,28,32),(0x22d9eccb67328ad59c,29,32),(0x39eaf987a5eaa83ec0,29,39),(0x38e7fafd326d49c0fec,29,46),(0x23d7ad9bfd99d782074,29,54),(0x451bb96346684b78df8,32,34),(0x20fde37dd8f6e1e62e,32,39),(0x276e8d541c3d2e857c4,32,43),(0x21a5e9b22c7433467e4,32,44),(0x1abc5c1ab957be4c5d2,32,45),(0x16adef0add65f30987c,32,50),(0x152d76c9515a2c86380,32,52),(0x2ef73e27a97a916d33a,32,53),(0xb812f50bbd960db75c,32,54),(0x320e1da18bb9b905cc8,33,53),(0x86e3797f7071beae0c,36,38),(0x8204ab1f4a0d3ac43,38,54),(0x5544b5c19c1cbba7cd,39,46),(0x343c664b33d4a5b665,39,53),(0x4cfad542a39fe553e7,39,55),(0x1a2e4612f454a75f96,40,46),(0x4af5895b732935c0c,40,51),(0x4ca3f929b2460bf5a2,41,54),(0x25b36ac85d152d2e85,42,46),(0xa0f123be15ac63e715,43,43),(0x3ea74825e259f983f48,43,53),(0x453fb0bfbca81463a88,44,46),(0x2c13dc765fa48ab602d,46,52),(0x6c4b208ff3a6c302231,47,47),(0x1d90a4d565f14a19590,47,53),(0x1512405c9a09f9c71d,48,48),(0x1411f62cc77e7e092dd,48,53),(0x1beee8ae3bb0325f126,51,51),(0x7a3d69406b229caab5,52,55),(0x21692499306ea090687,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6166

namespace W113Vega13.C00.N6168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6749f16b2849a931af0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x3e97dcae7345d493faa,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x1916463f6d3955ae366,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x1f4e4d1bd3ddf1e972c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x471d8132acd0d554c0c,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x8cc65ef2aeab4a3b9e,0x1001010101102,[.raw 2 0x1f7775f 10 0x1370202040131022404]⟩,⟨2,0x275b802a9d6761c4bf6,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x4cafd4d592d8eb50a70,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020a04]⟩,⟨2,0x120fbfbc9725b58af56,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x514becc5dba70a1ab76,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013602]⟩,⟨2,0x309e2424b6570b1a9e8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0xe8452b58429df9a560,0x1001010101002,[.raw 2 0x1f7777f 21 0x137020530052f0a2402210220021d021802150a11]⟩,⟨2,0xa697637eb6e6648f80,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6168.length) := [(0x3390c9d75a1399be0c0,6,22),(0x69dc96da757bce53a80,12,33),(0xd6778636555e769274,13,33),(0x885020fc086b384ed30,13,46),(0xab08ac25a1f3a5c4228,13,47),(0x14989594584bef0a5e0a,13,55),(0x1532275d04f304ae0fc,14,31),(0x1ff3b2425a295cf5090,14,33),(0xe309547b7966a3dae9a,14,46),(0x1fdade844d0a21b428c,14,48),(0xacf3432330655d9f1ba,14,51),(0x4159ac18b3ae85d0d6c,14,53),(0x72eed0520791d6aef8,15,32),(0x421054e10bd10757280,15,36),(0x78ca32c5ebf53ca9840,15,47),(0x4bde4ea83a4dc254cde,15,48),(0x72fc3f0f98d7d213aaa,15,51),(0x4d2bd93996e4ecc39f8,16,48),(0xcf64ee6d90493a1a28,17,35),(0x111619a0fdc51e19790,19,32),(0x1af5777eac357ed798,20,39),(0x572c9ab6c9953af104,20,53),(0x8831c92e63d3f1ec948,20,55),(0x126b3983abd311bff98,21,21),(0x240a075eaf34c60eab8,21,24),(0x3b9bf69e3f03f9f8f2c,21,25),(0x1211e66a8156f7bf7a,21,39),(0x181fa3412640a9bb2,21,42),(0x6c723c10066db038866,21,54),(0xe26dcabdacf2b5f44,22,39),(0x4b67bf76a37bcb439e4,22,46),(0x578a58f929438009a8,22,53),(0x110d8e16474be48b896,22,55),(0x3ed48846b4a548681f8,24,25),(0xd7494896f3d8e09800,24,29),(0xba49b0a8dff17d19e4,24,32),(0x1413928e86651b9f45a8,24,35),(0xe2cbdd7b32adfa259bc,24,36),(0x293784b063ec061ac,24,42),(0x3466febe099b96be74c,24,50),(0x107ccdc031de6da8afaa,25,43),(0x27a4064b099148a00,25,54),(0x5bfed13de74fafb55d6,25,55),(0x7f7ef43313f0e430a70,26,32),(0x11bbae49140fb41b8f04,26,36),(0xa2e0977a6843b52aaa2,26,47),(0x75888343daee74d41a4,26,53),(0x1bff1c7196e663e6222c,26,55),(0x175aa5aed5b6932d268,28,32),(0x7e44fb1860bba6726ac,29,29),(0x248ba5a23faaf10054,29,38),(0x14d1440e359674383c,29,39),(0x1449547b4f2fd1c155b6,29,46),(0x8892cd1894845101034,29,50),(0x5cdf3b6531d6a95d96,29,52),(0x12ed4d003eb76c395f8,30,32),(0x4d2bd93996e4ecc39f8,30,55),(0x24559e25a85924da774,31,33),(0x1e39423dc2fcada8996,31,51),(0x85bcfffde2606d35dc,32,40),(0x8f9c4e5ab2d2fcfd6c,32,41),(0x77726b7c824b050f556,32,43),(0x2f8b128ef4628f843c,33,39),(0x5f2c0d879187ce8f842,33,53),(0x2fdb900fe83c5741f6,38,49),(0x135a23b6e625ee3287e,38,53),(0x6d9d2d3157b3429329,38,55),(0xeee74f9bb33a6d31b6,39,46),(0x6559f6ba3da8757dc,39,52),(0x1aafba38f06a64cb35,39,53),(0x11852922220162e8a00,39,54),(0x142119f5cdfa0c9fd12,40,46),(0xa96d37bbe2634f0cef,40,51),(0x4704a56d576b97a83f,42,48),(0x5b57adaca0123dfe0e,42,51),(0x58da3fb7b7cb1dc768,42,54),(0xd2c62a80bbfd9ca5637,43,50),(0x17f5b5a71429db7e026,46,49),(0xe1c4dcb561575d48fb3,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6168

namespace W113Vega13.C00.N6170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2d2c21b036edc534a3c20,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013602]⟩,⟨2,0x56e9105432057eaf93a8,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380201360132013006]⟩,⟨2,0x5a800f7cc37f23d6a0ca,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x1a704f0044eff9554c04c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0xa9cdf48e9cf1cb0d02a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x2d4eb94b0e7cc768342c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x15e06fa2de7ca628c512,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x66dd8ac9fad57733fca8,0x1001010100112,[.raw 2 0x1f777d7 10 0x1360132013006013802]⟩,⟨2,0x5d52c6aa3554de820274,0x110101001112,[.raw 2 0x35ddf57 8 0x135020a04012d02]⟩,⟨2,0x8e3edc68359ec439e5ea,0x110101021110,[.raw 2 0x35ddf57 10 0x1380137013606012d02]⟩,⟨2,0x4cd5baffcfb3a45da124,0x1001010121001,[.raw 2 0x1f7777d 10 0x1380136012d06013702]⟩,⟨2,0x19f09c2a84fbadee57ac4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0xb7567bb9c40df4ae1fe6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x2234f50420bde5419b0a,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020133012f012b06]⟩,⟨2,0xcdff272352df408b33a2,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013602]⟩,⟨2,0x180c10b9b7c86fe47928,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201380137013606]⟩,⟨2,0x4d51477ee09bea9d63ce,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xb25f2d3919b96a46d93e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020135020a04]⟩,⟨2,0x9edbe06ffb111e3041ac,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06012f02]⟩,⟨2,0x4bf9ebc121a1d84bd5d2,0x111021000011,[.raw 2 0x357dff5 10 0x12c020133012e012b06]⟩,⟨2,0x8d33aee561d38a17097a,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x14435e2a0623f028557c2,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201380136013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6170.length) := [(0x112ea81b2e839a40abac68,6,29),(0x5586c374559b8c3f84b4a,13,53),(0x1a94f90e58486e5dff384,14,36),(0x25f9e4f472a210bca25fa,14,47),(0x35231ff55d5adc7d916fc,14,48),(0x14d09b660e1232bb124e,14,53),(0x1c0d670da29f4efdf66ae,14,56),(0xbfe0fc1f48e309a0b738,15,47),(0x26d0b2b4004059519508,15,53),(0x1078cc518176b70087482,15,56),(0x1970d649bfcc27817de22,16,47),(0x159ba397860e659aecd58,16,51),(0x6f059479299b27b457bc,17,35),(0x24968c569ffa64b44da20,17,36),(0x351dca0226608d260344,17,47),(0x2623b776aa954606ccac,20,39),(0x11c8b0701ffe5afe84e46,20,51),(0x52b3b36c1eacee3f48ac,21,36),(0x1c62b6cd70ac5c6ae6c30,21,44),(0x2ca5f7faa824760ad1d3c,21,48),(0x11617c81f16a1d95e8038,22,36),(0x29d5bfe2d7509487b024,22,39),(0x1acdc1477f5ce7947aa4,22,40),(0x28e254692ddb38ffbdb3c,22,48),(0xfa2e89f7914e6408d8d0,22,51),(0x14f4519af0539e9830c76,22,53),(0x6ce45cd05449f8621cda,22,56),(0x1ed391b27a5930ee7958,24,39),(0xed1ab1cff31739bac700,25,32),(0x64a0efdb34b30a99e6ac6,25,45),(0x7659b8f87c83fa3d61d0,25,52),(0xde2ad744142580fdbae0,26,47),(0x25829e3bdfe232435be0,26,56),(0x615b9603a8a9ed32a55a,27,56),(0x325356ce39d8d1a91bb6,29,39),(0x2d60cb460cc6d74919c4c,29,46),(0x1b069c0fe0e0d0c8dc884,29,50),(0x6bceb0a07de970a404684,32,35),(0x6da1ab2152ea38b4ed700,32,36),(0x2698ba0a69b2c0edbf6a,32,42),(0x1a98d73500b058a3609ca,32,43),(0x407ae699cd76a3e2a03ba,32,44),(0x205570f8862388cf87fa6,32,45),(0x490f797939f91f22459f6,32,50),(0x68635e54d9b08bfd42cb0,32,53),(0x1b908218c8bd3d724348c,33,48),(0x3d0b15e2f8e7e8e76b70,33,52),(0x3a0e3f178449e1051a330,33,56),(0x45e2f2b4982fb3792ed0,35,38),(0x527cb37db3a549cbcd5aa,35,43),(0x21693bccbf8c99ce3de9,39,46),(0x2949cc2b6da7263c2fb2,39,49),(0x297d53bf6345a4f3c4ae,39,51),(0x5ae82702dabd263948cb,39,55),(0xd1a54099db7248f5ee10,40,46),(0xc2be7c8f6416304e6ba4,40,56),(0x5334ab7becc6e0a8cdb4,42,46),(0x7b039a42b858324ed33,42,50),(0x18a02f7dfa9cfa8a5839,42,51),(0x191df9bf3b95f4aaecc1,42,56),(0x6f9eebf2a45b271b0c916,43,43),(0x2586a4d6eb4f1ed7fdb99,44,46),(0x96d30da35664730d268c6,47,47),(0x58fa87948693b51dd46af,47,53),(0x17dba9c7ad6f69929467e,48,53),(0x4ecdd34c867d2ce1076a4,49,52),(0x1f244310f25eca871e502,49,53),(0x169c74edc4518ee7a73c2,52,55),(0x603e8cf149ca4f4a30113,53,55),(0x671551fdd05068884866a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6170

namespace W113Vega13.C00.N6172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34bc91a3f82eac551564,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201310224020306]⟩,⟨2,0x308b7f231ce2b0ff5ba,0x210110101100,[.raw 2 0x3dd775f 10 0x133012c012b06012f02]⟩,⟨2,0xc17344abc28e3b6d040,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x2d1528ed179218f9bd4c,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1380201340133013106]⟩,⟨2,0x4c34b621cd0489b95fb0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a7aea7f465eaa1aa4ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x35cf819061c5334b8310,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x633930cde072d68df44,0x101201010011,[.raw 2 0x377ddf5 27 0x28381e352834052f1e2e052c232b012914241e1d02196e17013302]⟩,⟨2,0x24560c51eb464abe2fa4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x115e49a08c00f3ed737e,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020304013702]⟩,⟨2,0x15297eefd8f76f94978c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x1733eaccf1c090375e84,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8f9b187db5df30647e0,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020137020304]⟩,⟨2,0x15fda0d970ededd11ad0,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013106012d02]⟩,⟨2,0x12befdae103155972b06,0x110201010011,[.raw 2 0x35fddf5 12 0x13102240401380134013306]⟩,⟨2,0x35a2c68f39d1caccdfea,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xb03845ea00b4bbbb614,0x110101211001,[.raw 2 0x35ddd7d 14 0x13401330131022402230a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6172.length) := [(0x1e708fe6cd196e7cdfc9c,3,3),(0xab4339b3d50676e43da0,3,24),(0xb04d1ccf97f93fed520,3,38),(0x760aedba9e3a2bf4470,3,40),(0x3fa778b13789e276b4804,3,47),(0x2bcb1d598bdae2a1ef97c,3,52),(0x223d1fb8031d02a9b290,6,16),(0x255ea0faabe8220ae3c8,6,29),(0x17bf5aa09c6cb17006bb0,6,56),(0x13c57de7e345af2e1ac8,12,16),(0xb2f2accad31fc0f5ee68,13,47),(0xecdcb84bec7cd9e6addc,13,51),(0xa606c1d28e6d8750417c,13,57),(0x1152e6561f693d4eb9a14,14,36),(0x94ba62ba1882b6909a94,16,51),(0x3c9bfef6154fb61631d4,16,53),(0x2118875062a918260662,21,48),(0x51df286ba0e7b83598e0,22,46),(0x22c85343fc7d23067862,22,53),(0x2beb4eb77fc878c05d1a8,24,35),(0xf21f08c459264deecab8,24,36),(0x57023b74443ec09e2626,25,45),(0x54b6f3de346db04bd36,25,46),(0x872b65e3c3679864f52c,25,52),(0xf0aa51f145635a5d3db0,26,51),(0xcb38b133a6123f87e02,26,53),(0x15222e86d23f351785c6,28,51),(0x59f269de39969361d08,29,29),(0x541b38ea0b5528fadf0,29,32),(0x2871dd2a863ed3038164,29,46),(0x39a9e5b8993c580ed62a,29,51),(0x10e0eeec0fc66c4bb0018,29,52),(0x3ebffdf4f712ebc78274,32,34),(0x249971371f242381522e4,32,35),(0x23dcd987d61ba3f25e7ec,32,36),(0x50041245ba3e5d6a024,32,39),(0x14574b6730a391e6eec,32,40),(0x13573cb3e5d25c5f32f40,32,44),(0x7c7c3db94391e712cbb6,32,53),(0x8defd7bffbe721202c6c,33,51),(0x75af5dc673b0b6127874,33,53),(0x1be3c3d872463986636,35,38),(0x38b974daa07d589861080,35,45),(0x15d5c8a615e34b616589c,35,48),(0x284918edebd945eafc2ac,35,53),(0x5ee8cf5efa1e61b60fe,36,38),(0x99ebfe11c1d04eaa12c2,36,46),(0x252670f6072e2d4be4ab0,36,50),(0x1f22c8768fd1c96af7b96,36,52),(0x25decd60018adaeef5da2,36,57),(0x3c24d4b87e9912fec,39,39),(0xc84c4bd933434c903ab,39,50),(0x83e0b619a29f1f0c04a,39,56),(0x10e63afeeba0c938a631,39,57),(0xb9071487d5d333f42f7,40,46),(0x59270ccb1e6c7bf3ed6,40,51),(0x8d2aa66a0c55c1d5494,40,52),(0x135e0fab0160c3da4c,41,46),(0x5152b74b3ca6fe0fdb55,43,50),(0x23086c5d3da462a9c3bd0,44,46),(0x1ccf4fd9e3a8d9a79bb5e,44,57),(0x16937cfaab219e773bd9,45,45),(0x2504ddd8b8ec03c8e76c,46,46),(0x2925a46f418ec0cb52549,47,47),(0xea5affc1f53d13d8ba6f,47,48),(0x1c7d45e37dfeb00a4624,47,53),(0xc49d79820575bfa4215b,47,54),(0x9c9afd46c614d66e4a0b,48,48),(0x12995f91323492bb7b114,48,53),(0xe565c2a86f95379139b,50,52),(0xe7d2552154293ea8d5f3,50,56),(0x91af22ada2c33ee5eaf6,51,52),(0x83724c78cf97140b490c,53,54),(0x1252212d39ca1df232b5b,53,56),(0xd1bc89db2a84cc2e3d52,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6172

namespace W113Vega13.C00.N6173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe1e6cbaa5a4,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0x37bdcf358e90,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13802013401330131022402230a]⟩,⟨2,0x69da25af3db4,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201310224020306]⟩,⟨2,0x4f1d7d84ddc8,0x1001210101100,[.raw 2 0x1f7775f 12 0x13801340133060131022404]⟩,⟨2,0x51ad1f6dc09c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013802]⟩,⟨2,0x11ecc61ee8ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9108598d0688,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb504d3d5c50,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020304013702]⟩,⟨2,0xde02a721e3e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x5c7becf1b8f2,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x9ace900b09c,0x100101211001,[.raw 2 0x37ddd7d 14 0x134022402230601380133013106]⟩,⟨2,0x274b4e5a7fcc,0x110101001112,[.raw 2 0x35ddf57 10 0x1350133013106012d02]⟩,⟨2,0x36d327dd4ecc,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350133013106]⟩,⟨2,0x5fc4ea57bdf4,0x210010000111,[.raw 2 0x3df7fd5 14 0x13002013901360134013301310a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6173.length) := [(0x4fcfa9e1541c8,2,3),(0xa2e08bb81730,2,35),(0xc163023b070b4,2,57),(0xb30a5e7d1b0,3,14),(0x11c7c60725c78,3,22),(0x453c6b8ce2c60,3,24),(0x9da60794fbd8,3,32),(0x158e634a01698,3,33),(0x124dcaa37a1674,3,47),(0xa477bc4e8f5e4,3,48),(0x6a867484e42fc,3,51),(0xbc2955cdd9a54,3,52),(0xad6933b65810,6,22),(0x21f47fb44aa84,6,48),(0xb64fee15585c,6,56),(0x8d324e2014658,12,12),(0x30bd3a665a30,14,35),(0x142c70874e7b8,14,36),(0xf18bbd93c28c,14,44),(0x7dd2cee28640,14,46),(0xd64d5d41c3c4,14,49),(0x4e456759133e,16,51),(0x3420ed1d3e58,22,32),(0x402bdb9cb88,22,39),(0x68fcfdaba460,22,44),(0x884709e255da,22,51),(0x47a61093f208,22,57),(0x268a7ee084ef8,24,35),(0x8a53c7163168,24,36),(0x24b83af234,24,40),(0x1d6f872d693e8,24,44),(0x3dc21151bb78,24,50),(0x1249380faa670,24,51),(0x3ce6417d0ec4,24,57),(0x1dbe1a9b98d8,29,32),(0xa1aea5136ab4,29,46),(0xdfe65f6e6eac,29,52),(0x1fec27ecdcc6a,31,51),(0x289f68871e0e8,32,35),(0x415aba3902488,32,36),(0xe104fc2e970,32,40),(0x12e93d984f5c0,32,53),(0x1f70de98ad78,33,47),(0x39d48240bec,33,49),(0x4c46eed853354,35,45),(0x103c77c9d5a24,35,48),(0x318cb683327ec,35,56),(0x1f7935042d1c8,36,45),(0x27b469ee6e044,36,47),(0x7577e270850d0,36,52),(0x631ea0cba12,38,53),(0x7d998f7b128,40,45),(0xbeb4cd6eca8,40,46),(0x104b83b6534b8,44,46),(0x23d8fc5270b66,45,45),(0xb608801dc808,46,46),(0x244d480df7e24,46,48),(0x4cfb07109c68,46,49),(0x14832014fc695,46,51),(0xef79e2237304,46,52),(0x2f367ffa39aa0,46,53),(0xe3af42e10e9e,47,48),(0x289af34697def,47,51),(0x19da329c7d79a,47,57),(0x29e6ffe640b5e,48,48),(0x61995f83126,48,49),(0x1e6bb77ff7a92,48,51),(0x388a61750750a,48,53),(0xa6d3b4ecf03e,49,49),(0x26ab475906d2a,49,52),(0x6a40864ec0f6,49,53),(0x1be4c6c15e33e,50,56),(0x206fda47a7d4e,51,51),(0x1c7013c989837,51,53),(0x7a477bb940af,51,54),(0x130e0a696e156,52,57),(0x2779e3579c398,53,56),(0x1ee32b564a096,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6173

namespace W113Vega13.C00.N6179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf289cc9127282500dd0,0x110101021000,[.raw 2 0x35ddf7f 29 0x13a020a350a3223300f2f0f2b0621081a08190c180815041404133719]⟩,⟨2,0xf19becc7403506d68cc,0x120101011000,[.raw 2 0x37ddd7f 28 0x13a023c3546326930232f232b022a0a210a1a26161c151c1401e117]⟩,⟨2,0x43df426e9b1c3e37252,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053a053505330f2e0221021d02160215020d1413]⟩,⟨2,0x891241a69d65136342c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0xfaa1f259ab5dec210dc,0x110101001112,[.raw 2 0x35ddf57 6 0x13902012d02]⟩,⟨2,0x2e04d4881a98626c6ca,0x101001012011,[.raw 2 0x377ddf5 6 0x13702013302]⟩,⟨2,0x347fd241362c391bf90,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x3dc524f1661320bcaea,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x3c6d42babd876298a82,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x26791edb898531a74c,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x4b0c9c5e808e97e7182,0x1021010100111,[.raw 2 0x1f777d5 28 0x3c3546326930232f232b022a0a210a1a26161c151c1401e117013a02]⟩,⟨2,0x1247e46dfe095b9a010,0x111021000011,[.raw 2 0x357dff5 10 0x12c020133012e012b06]⟩,⟨2,0xfacd60596f4220183e,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x4c24d843e6b41cef4f4,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013902]⟩,⟨2,0x2354e6b89216f9e0614,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0xdcc892014446250341a,0x210010000111,[.raw 2 0x3df7fd5 32 0x130022d3a0f3714350a2f0a2b02270a190818021406131c120e11061001821b]⟩,⟨2,0x4fea69dab561ad1c5aa,0x110020000111,[.raw 2 0x35fffd5 25 0x1300201e13a02290b2702261421141a5a195a186e1703f413]⟩,⟨2,0xb2f6f22c1ab3469290,0x1011011020011,[.raw 2 0x1d75ff5 23 0x53a053505330f2e0221021d02160215020d1413012b02]⟩,⟨2,0x47a91ee76e37b20b6c2,0x120010000111,[.raw 2 0x37f7fd5 21 0x13002143a0a32052f0a2302180216021504140f11]⟩,⟨2,0x2d11bfdb98170b25b9a,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370133013206]⟩,⟨2,0x42eaac817e1108f864a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6179.length) := [(0x1d5b4949ca9a2d28f134,2,39),(0x73ad7198d813321729f8,6,29),(0xd5e5b0d4a66431dcd2,13,48),(0x7120cd88e39d2742cf8,13,55),(0x99e47b6e2614c69d30,14,29),(0x1f436aa66f66da97f2ec,14,47),(0x3b917a1fdb79e474702,14,58),(0xe391b5469f077cd5a18,15,58),(0x1b82965e8cbe6af6d5cc,16,22),(0x1a8089eafb874cb1b924,16,47),(0x1b44326c21fc20f903b2,16,57),(0x35c19bab74deadcb0234,17,36),(0x223436a758ce072e0434,17,43),(0x462fbe57797ae04be78,18,22),(0x2598896b66770f4f2e6a,18,47),(0xe774bfa6abf2962ccfc,18,51),(0x139df2916d5e788b6e28,19,43),(0x3e7be3dec974d3c394,20,39),(0x1fe452100ef23a07e292,20,51),(0xd5d88db730894524318,20,52),(0x11fc5af2f8d6851e2548,20,57),(0x8ff8dbc050e3b3b0fd8,21,29),(0x17042bbb06764972ea0,21,39),(0x14c98562cf480ecad8,21,42),(0xbf5e1e832d6620924,22,22),(0xe0a5c62ab93d8765b8,22,40),(0x53bdee5b7e513eaef9c,22,51),(0x4d0eb37954be6f403bce,22,52),(0x13bc70fb84fb9fce1b50,23,36),(0xa572e0912cd3f7894ae,23,45),(0x8031224e244b49c0014,23,54),(0x4eab686b81e1777a258,24,30),(0xaf13464d7db2e6650,24,39),(0x2ce77e71a4d2412d71fe,24,55),(0x1217419e57f119f50738,24,57),(0xba94ca5388a19aa2af8,25,25),(0x1cf3721d53744574bce,25,42),(0xf777f054ace3a9b4390,25,45),(0x42dfe88b4aaba108f1a,25,48),(0xcd7bd0f5886b7124e76,26,48),(0x6812d54fbe85a0e4d20,27,46),(0x7626225ce11937c3364,29,31),(0x1764b7470dadfe7565a,29,39),(0x321b9afac496934ea3f0,29,52),(0x147953e6f7467ee94fce,29,55),(0x8e170d2ae6b7fc7bbb0,29,57),(0x12735347c7761d6f4b06,29,58),(0x9b0cf598848f85dd8e0,30,50),(0x257d7641c61d0f751690,31,36),(0x3cb976032c11bd67a7fe,31,48),(0x4f3256ebf863892ee1a,31,54),(0xc52a777eb78556f566c,32,43),(0x18eea12a37782b20a028,33,36),(0x117af36a30240f786606,33,43),(0x2095b09519cd20aec290,33,47),(0x7eb27eab66dfba0ac38,33,48),(0xcc83d286c293069e402,33,52),(0x238b3de6226f7b639996,33,58),(0x760b5705164c2b50d82,36,38),(0x18cb378092d7a06fecc,36,40),(0x173f3e9bdcb86c10540,36,42),(0x14bc3939c8094b3f088,39,48),(0x23ccec2c57ae6841d3,39,50),(0x1536b126c38524835a,39,53),(0x527ce112c2e37d3692,40,48),(0x4c8cfbf90e57913b4a0,40,58),(0x14f2a90262e2d518312,42,50),(0x2a164e52abad748fda5,42,58),(0x1c8f73562b0ece9cc732,47,55),(0x659d7713b9fa0c66573,48,55),(0x392de4b0e2f906dab1d,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6179

namespace W113Vega13.C00.N6180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xda1a225d55ddde5ca4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x96f35da3eedbf02110,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x478809bbcbed285c0,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x1c3037eb08cfb143f0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x17ab193b35070637c36,0x110101010002,[.raw 2 0x35dddff 10 0x13602013a0137013306]⟩,⟨2,0xd1564032df3f574cc,0x110101011200,[.raw 2 0x35ddd7f 6 0x13802013a02]⟩,⟨2,0xce408fcd3914efb3c,0x1001010101112,[.raw 2 0x1f77757 10 0x13a0137013306013602]⟩,⟨2,0xa7b28c1f43d1537c7e,0x110101001112,[.raw 2 0x35ddf57 6 0x13902012d02]⟩,⟨2,0x5f81cd515eea5616e0,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0xe26d017e0bf98bdb0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x1d2d19ae18ac43beea,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0xa13d92d189e82d2246,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013802]⟩,⟨2,0xf7db2f9c2e06af3a60,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6180.length) := [(0xcf91a301f1099c18e,3,40),(0x1597d7c10666af07528,6,20),(0x25d8d6cfae09fbcd598,6,29),(0x220996eae348f278eda,6,53),(0x4cb8a8b019977c1f0a,12,47),(0x164cd5b41434fe25592,12,57),(0x5a6b7bb8a68a042920,14,20),(0x384c644acfec3c8710,14,22),(0x1d81a3f1a2967e55226,14,47),(0x1d594ce2a8d3717d1c0,14,48),(0x21bf7abe6b4f4be61ac,14,55),(0x1eb0ac4ff7fa20856f0,16,47),(0x672f9f29dffa673f2e,16,51),(0x137f045af1ed2a34850,17,35),(0x48b014272e724990150,17,36),(0xce219aeffc7f8bbcde,17,47),(0xb0ce3aa88e6b13563a,18,51),(0x30807125699c43a18b6,18,55),(0xb111ab19851acee1a,20,39),(0x1cdb5288d4be89b1202,20,48),(0x173ff9d9fc8af974e68,20,51),(0x3c9af96cccf2f1e7b0,20,52),(0x1138b16285f19d3a80,20,54),(0x1695d7ca774ca2f1a4,21,39),(0x217ae61e4c55a15db2c,21,48),(0x42e82b62ec923e07dc,21,55),(0xabe949bfa7493cf1c,22,39),(0x23c86872a84ae5ce136,22,51),(0x74adfb4778acd138b6,22,52),(0x1c46e5b531a490b8f88,22,55),(0x1ae1cd56259dc63602,22,56),(0x144e74e1d423074fbc,23,54),(0x284d98d29c7d17584dc,24,35),(0x685e0e99df101ea088,24,36),(0x14efaebf7f4ca7914c,24,39),(0x2beb22d6b2bbc4283a,24,48),(0x91384a7106018b5844,25,25),(0x758a4b1925a8bf3ac4,25,45),(0x631e6c99e983bd7334,26,47),(0x28e154c90463948010,27,36),(0x34bf1859ebdfd382ff0,29,36),(0x1c04d824610c913248,29,39),(0x23d47792340bc8dbdb2,29,52),(0x15b08d1bb925fce4454,31,36),(0xaa08fd6c59017ec94,31,47),(0x18581656ca3a8a3b58,32,39),(0x19331014cab9a149926,32,43),(0x1a9c47924ae77e6aca2,32,55),(0x36c8d0c466fdf8d4fc,32,58),(0xf3f41d8f2d919165aa,33,36),(0x2f5e5dcc377856d3e,33,39),(0x34039fce0cc9323928,33,47),(0xea84f3e1a7665cc3c8,33,52),(0x13497948c0498986478,35,35),(0x2d580864eaca5c25d42,35,43),(0x457eb677bff8e37ef7,36,38),(0x8fa6c40ef904761ae96,36,54),(0xccc21dbb294b4a40921,36,56),(0x189ed081a493bc3833,38,55),(0x12aadf8867d47debbc,39,46),(0x5f153d097087a5b123,39,50),(0xf9f2bd5ce9b17362,39,53),(0x7c46552fde60103525,39,56),(0x204211e9f80fc1a182,40,46),(0x3a9b50646ae00d08ab,40,51),(0xa122705854985b446e,43,43),(0xb5dc87ab42e0d34e5e,43,47),(0x1bd35e83e5b3d6c3edd,46,46),(0x4654bd8827d5086bafe,46,52),(0x90d49690c1a7cf16ba,47,51),(0x146779a121a2b7387f9,47,57),(0xaec4351d27fe37c706,48,50),(0x4fc002e2ce245461f9e,48,56),(0x6481a45b96262ff3319,50,53),(0x59756abad841bc321d4,50,54),(0x3b06b14ecc1e926c8bd,52,53),(0x18ddc4cb48616869760,52,54),(0x129a0b6f6352bea81c9,56,58),(0x2081f64f4c82adc215,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6180

namespace W113Vega13.C00.N6181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x36ef4f80bb7db28444,0x110101020001,[.raw 2 0x35ddffd 14 0x13602013901370133020202010a]⟩,⟨2,0x272263bb88cb046746,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc8b14d0287a335f58,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020138020104]⟩,⟨2,0x442fc1d3f5f69c8ce,0x110121000111,[.raw 2 0x35ddfd5 30 0x3730372e032a6e24082116201e1f1e1b0819080f01cd1501390137013306]⟩,⟨2,0xb89ebc3aba4e422fa,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013902]⟩,⟨2,0x7f680272357b96c00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xcaba035e3a2dfcb54,0x1201101110000,[.raw 2 0x1f5d5ff 25 0x143914360532052f052b012706130611281101370133013006]⟩,⟨2,0x2e416da73fb775bae,0x1201101111000,[.raw 2 0x1f5d57f 25 0x193905380537052f01270a240621022002140c122315013002]⟩,⟨2,0xe156e6d3deea245e2,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0xbf03f8e3fa1aefba,0x1001010120011,[.raw 2 0x1f777f5 27 0xf3905370530052d1424041d041a04190416021302101e17013802]⟩,⟨2,0xff9c581aeb697b0e8,0x100101021011,[.raw 2 0x37ddf75 10 0x1370224040135020204]⟩,⟨2,0x5e2299c3409b4e2fa,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0xbb096dc258a93bb04,0x1001010121110,[.raw 2 0x1f77757 14 0x13901370133020202010a013602]⟩,⟨2,0x44d888761550761d4,0x210010000111,[.raw 2 0x3df7fd5 25 0x13002193905380537052f01270a240621022002140c122315]⟩,⟨2,0xb280ff2904f63cda,0x210010001111,[.raw 2 0x3df7f55 25 0x1370133013006143914360532052f052b0127061306112811]⟩,⟨2,0x21b9213030618281d4,0x110020000111,[.raw 2 0x35fffd5 25 0x13002193905380537052e01270a24062102200c1702142315]⟩,⟨2,0x6dfbf08d5f49b7f30,0x1001020111000,[.raw 2 0x1f7f57f 30 0x13901370133063730372e032a6e24082116201e1f1e1b0819080f01cd15]⟩,⟨2,0x820dedbf6eab9f068,0x1001120111000,[.raw 2 0x1f5f57f 23 0x23391e370534053301283c240a180c143c110130020604]⟩,⟨2,0x2afd63a281b824cb2,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1330131012e06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6181.length) := [(0x399b0d540f9936adb0,2,39),(0x3ed06ff3a4d9172e6,3,40),(0x9d1c67e22dde78ea8c,6,20),(0x2efaef1d48ee4d6616,14,48),(0x1903777aa9e43db534,14,55),(0x45ec3ba66478c7bb7c,16,47),(0x1dbc01059e20fc95ec,16,51),(0x28764363e8dd838928,18,22),(0x1970bc8950f051e5da,18,47),(0x747c659d17c60c3092,18,56),(0x3cccd3893de3ed8e2e,20,43),(0x3cd0a15b4d8ca944f6,20,50),(0x24adac20d4625b06,20,52),(0xbb122010caf275d08,21,36),(0x3250abfe96f5d400c,21,39),(0x82d6bf0a2f6d18e2,21,42),(0x2d46b82fc770904f82,21,55),(0x1320a10fa0a685e988,21,57),(0x5d2d2a1c83be76849c,22,35),(0x19b676dd6096973f4,22,43),(0x40160bd99b38083e28,22,47),(0x3c479427513042113c,22,48),(0x6a22c4c959946ec770,22,51),(0xc3474a688848c3fa62,22,54),(0x445f2948ad8bd4099c,22,56),(0x62d0a5f01d3b58cc90,22,57),(0xe2c32408b5bd87e60,23,55),(0x3013cae1e975ae5354,23,57),(0x16781492a1021871e8,24,35),(0x5d4db7457768f2736c,24,36),(0xf84201f1efd44fcc,24,39),(0x3459b277875e73d640,24,57),(0x367a36af190c67a00,25,25),(0x5d9520051bedd6234e,25,50),(0x626350beb70c3e7374,26,36),(0x2eccb82ef80b494df6,26,55),(0x194c41bc79fe8eddf8,29,32),(0x8f3c55f3005379910,29,39),(0x56597a4053e46a8aa4,30,36),(0x140f60c5664b4536c0,31,48),(0x5a33bb0d3f22a1bdf2,31,55),(0x1bc9771543ffe24410,31,57),(0x81f556c5833d73d7c4,32,36),(0x4c57f926289d341ce4,32,50),(0x1fbaaf118284f87e,33,39),(0xfa1b1be6103b75ff4,33,48),(0x2b514bc81bbd32e60,35,42),(0x1d14e05f4723b1dbc12,35,43),(0x49b4a7b575ead6e816,35,48),(0x85e5f3ec0a0a8777a,36,38),(0xe51db8a0e2fc522f6,36,39),(0x5045fef4e3344faa5,39,48),(0xa2ac29cf298e7d636,39,51),(0x787c89d99ee5eaf8d,39,54),(0x4244b121ef5773abe,39,56),(0x3a3e339d3800368e5,40,51),(0x3e8951238f9c78074,41,55),(0x402f1e945c9a5005f,42,55),(0xcb919653fa9a4b95bf,43,43),(0x93bb9c3b7a33d663f5,43,47),(0x4f61034fcd60e0bc27,46,48),(0x1eb541186f2344240a,46,57),(0xc8b0e1957465b2fb18,47,47),(0x7f25cc642affc5c245,47,54),(0x2a1cfe6d03ee04aa7f,48,48),(0x5d4d8c1e3c95e6f646,48,51),(0x8fe0451ccdfd8c2335,50,57),(0x19333f5b2e76164f32,51,51),(0x7455c3f75832583d0a,52,53),(0x1b8eb8871519a4ac41,52,56),(0x6e67a6d89d14796b9b,52,57),(0x296d31f0bf7a4ff3ff6,54,54),(0x32fa67f53da1bf2b2e,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6181

namespace W113Vega13.C00.N6182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,71896,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,21237,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020138020a020606]⟩,⟨2,0x383a4,0x110101010002,[.raw 2 0x35dddff 12 0x13602013801370133020208]⟩,⟨2,68161,0x110101011002,[.raw 2 0x35ddd7f 12 0x13701360133060138020204]⟩,⟨2,52905,0x1011010200011,[.raw 2 0x1d77ff5 10 0x138020a04012b020604]⟩,⟨2,37496,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,37359,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,83343,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x21c82,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,86499,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370133013206013002]⟩,⟨2,99562,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040138020a04]⟩,⟨2,72863,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6182.length) := [(17658,0,0),(34832,0,1),(34526,0,2),(34959,0,3),(34099,0,4),(33740,0,5),(34451,0,6),(35037,0,7),(34847,0,8),(34996,0,9),(35574,0,10),(35039,0,11),(35127,0,12),(17222,1,1),(34440,1,2),(44807,1,3),(35291,1,4),(35366,1,5),(34563,1,6),(34519,1,7),(34997,1,8),(34546,1,9),(34300,1,10),(34477,1,11),(34877,1,12),(0x505bc5,1,51),(17274,2,2),(35171,2,3),(35391,2,4),(35421,2,5),(34467,2,6),(34195,2,7),(35432,2,8),(34662,2,9),(33558,2,10),(34711,2,11),(35481,2,12),(0x2c25e,2,48),(0x25236b,2,54),(17200,3,3),(34054,3,4),(33914,3,5),(35012,3,6),(35222,3,7),(34247,3,8),(34945,3,9),(35737,3,10),(35084,3,11),(0x3e196,3,12),(17171,4,4),(34492,4,5),(35392,4,6),(34940,4,7),(34602,4,8),(35084,4,9),(34883,4,10),(35092,4,11),(34336,4,12),(17393,5,5),(35565,5,6),(34850,5,7),(34675,5,8),(35141,5,9),(34562,5,10),(35113,5,11),(34202,5,12),(17331,6,6),(34337,6,7),(35265,6,8),(34693,6,9),(33858,6,10),(34521,6,11),(34943,6,12),(0x81e07,6,24),(0x1c77e2,6,29),(0x1c553,6,32),(17359,7,7),(35144,7,8),(34750,7,9),(34769,7,10),(34478,7,11),(34976,7,12),(16907,8,8),(34573,8,9),(35448,8,10),(34831,8,11),(34024,8,12),(17242,9,9),(34799,9,10),(34524,9,11),(34646,9,12),(17559,10,10),(34315,10,11),(35253,10,12),(17361,11,11),(35220,11,12),(17448,12,12),(0x184348,12,43),(0x2e5160,12,46),(0x7dca7,12,48),(0x21def,12,56),(52435,14,48),(0x2ab23,16,55),(0x6b577,18,55),(0x33861,19,55),(0x491bd,20,46),(0x257f0,20,51),(0x73368,20,54),(36053,20,55),(0x60b4d,20,56),(0x1b15f,21,56),(0x35fdc,22,56),(0x63f27,24,35),(0x77e26,24,36),(16100,24,47),(0x32f18,24,51),(0x45070,24,55),(45087,26,55),(0x1fa5b,29,36),(0x26e51,29,52),(62029,29,54),(0x63047,32,36),(0xb8aa3,32,52),(0x3eda4,32,56),(31107,33,39),(0x495ca,33,48),(34084,33,54),(0xa7b25,33,55),(0x9abc8,33,56),(0x286eb,34,55),(0x118e51,36,36),(64865,36,39),(0x242581,36,43),(0xc72b9,36,50),(0xdb4d9,36,51),(0x3966e,36,52),(0x22de06,36,53),(0x5e0a90,36,54),(0x309c26,36,55),(39168,39,46),(6780,39,47),(15711,39,50),(0x310b1,43,47),(0x69fbb,43,55),(0xfb486,46,46),(0x138d90,46,48),(0x25ab98,46,52),(0x31f40,46,53),(0x50580,46,54),(0xf3cdf,46,56),(0x52aab,47,48),(58308,47,53),(46992,47,55),(0xbf0ef,47,56),(0x1dd85,48,48),(0x225ac,48,52),(0x37286,50,53),(0x27501,50,54),(0x3709f,50,56),(0xd366f,51,51),(0xe25e3,52,53),(68986,52,54),(0x7052c,53,55),(0xe3c53,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(782,![13,-7,30,2,-6,-12,-4,-12,-12,-10,-21,27,40]),(900,![26,-15,14,4,21,25,2,4,-40,-30,9,-13,-15]),(1297,![39,-7,-21,20,-17,-33,-24,13,-2,0,40,-3,12]),(554,![12,-26,-40,37,33,30,-31,-21,35,-9,-36,-21,28])]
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
theorem conclusion : AffineWireTree.Solves t6182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6182

namespace W113Vega13.C00.N6186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a665ab46be44ec5939ba,0x120101011000,[.raw 2 0x37ddd7f 27 0x13a0214370a350a300a2f052b012a0220081d0a1a101606154617]⟩,⟨2,0x12820878d9321828e040,0x110101021000,[.raw 2 0x35ddf7f 27 0x13a021e371e301e2f052b012a0a200c1d221a0c190c1802155a17]⟩,⟨2,0x1138320c3d71e84a8aa34,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0x6727d3d0e00cc77b83a0,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x1f9bda577fb8d3770224,0x100100121100,[.raw 2 0x37df75f 29 0x12b026e3a37375035028e2e01282a21161d2c1620150a14200d02de17]⟩,⟨2,0xe9d95ea507f26d18af04,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053a323805350530052f052e322c022714160e0d5f15]⟩,⟨2,0xdf014c2dc23d6a1831d8,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013a0202020106]⟩,⟨2,0x736d032fa671853f86d4,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0xbdd8afaa5fd1a4cd5368,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x513f9b00c4d8ca0a4e86,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x22f387fae25bdb8dbfea6,0x210010000111,[.raw 2 0x3df7fd5 35 0x1300204a63a01af3501af2f01af2b01291d27501a46194618461302a212501109fb19]⟩,⟨2,0x2d75dc0260849c12700c,0x120101000111,[.raw 2 0x37ddfd5 8 0x139020135020304]⟩,⟨2,0xfce8e3937cf4e0d26a4,0x1001010120101,[.raw 2 0x1f777dd 10 0x12d020204013a020104]⟩,⟨2,0x179925dc3cf8078932988,0x210101011000,[.raw 2 0x3dddd7f 27 0x13a02193819344b30322f192d4b2b022a032714190a181e166417]⟩,⟨2,0xea45e5cf0e5eb36a428e,0x1001010120011,[.raw 2 0x1f777f5 10 0x12d020104013a020204]⟩,⟨2,0x7f663eec6d17aba874f6,0x1010210100110,[.raw 2 0x1df77d7 8 0x137020104013402]⟩,⟨2,0xdfeaa4b06a641dcca478,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x2ba86803d1016ce9601e,0x1021010111000,[.raw 2 0x1f7757f 8 0x135020304013902]⟩,⟨2,0x15319ef563d61dc92f2,0x110120100100,[.raw 2 0x35df7df 12 0x137012c012b06012e020304]⟩,⟨2,0x18d404c581786cd32738,0x1021010110000,[.raw 2 0x1f775ff 8 0x135020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6186.length) := [(0x8702330d4ca7fa24904c,2,39),(0xd5dbbaa5c85a665656f8,3,40),(0xe449819ac34b738d2274,13,22),(0x7e602428a1b23cd7824e,13,52),(0x353cf3d6a05e79f61fa8,14,29),(0xf5fa8d18a33460907da0,14,47),(0x30b94998055c5fa638c6,14,48),(0x284a708e7d77dd44f06bc,16,22),(0xad2074407e16a9335d2c,16,26),(0x205627ffb6442dfdfabd6,16,47),(0xfad90f0472f30a9e505e,16,56),(0x1b8c604bb96e060b4531c,17,29),(0x3894028601e052e058470,17,43),(0x27804ce5bc54eeb03c5f2,17,47),(0x7dae6f19f819c651bd36,18,47),(0x3818b4fb66eeb1fe9360,18,48),(0x15c4b9b840273208d5cee,19,58),(0xca22aeb4ceab1645e210,20,31),(0x20f992417b23884ed04e,20,39),(0x66179622e1b70f9a1e68,21,24),(0x225e1b6a71cb316833bd0,21,29),(0x51894f2199a0d09af3e6,21,39),(0xb413c0fff773a2ce56ee,21,48),(0xa96dc6d4c0fcd9102ddc,22,22),(0x8a5ba6173a24ab4ce3e0,22,24),(0x4bbb398610c07af61be,22,40),(0xbd298da54c6d1dc027ea,22,48),(0x5fde805fee3b0cbabe974,22,52),(0x101e9fa3a31a47220da64,23,55),(0x9d81df026c671f2a2440,24,31),(0x960f3edbed6cc295e4,24,39),(0x12159c39742782d633f08,24,57),(0x114e729fcec479340f0c0,25,25),(0x4489ee66b29340bd79c4,25,27),(0x6d97a6bd30c4350db16c,25,30),(0x2000bb750aa91ecd7fe,25,38),(0x3739fd8930d87578ac9c,25,42),(0x1899e53d9300d51d48fde,25,44),(0x4da950d1d8672463ff24a,25,45),(0x1f98ea64ba80c64052438,25,48),(0x2e64c8d3cde2bb06d39c,26,39),(0x498d2cb8f352d3a0afde,26,47),(0x2231b9df5ec3f07420fac,26,48),(0x1f3c7b4b82206912008c6,28,58),(0x16df81e33e52e35f6424c,29,31),(0x334b46f2febf8bd13f38,29,32),(0x3c3473b87eebae9e99a94,29,52),(0xb875d2d436811af0347e,29,57),(0x1dc9d7059905406f316c,31,45),(0x85693e4e7d01d34a6d4a8,31,48),(0x226c5494c046ed4797f5a,31,55),(0x1e7385609689ab2952d2,31,56),(0x3a4e4b5bb57e0ad7365d4,32,43),(0xee38f493d507be39d96,33,39),(0xab2bdc82aa68cde46f8a,33,43),(0x2846b9d22b7af3361da54,33,47),(0x853b92ee019a59a3be70,33,52),(0x2f8c20727012ebe0725c2,33,56),(0x3295320fbfd910765ba8,36,38),(0x89acdb66bb016f69b30c,39,43),(0x6465fa794cb9dd2fa2a7,39,47),(0x280b719a0f6094f4b693,39,53),(0x3f35d21e01fa55003519,39,55),(0xc8ec70df1529e64a20d8,39,57),(0x658e68627cb4eebd35b,40,56),(0x31328242b1072cd9004b,41,52),(0x3f47531568d4b8c8a56b,41,56),(0x2a6f064747a6eb30b2c,41,58),(0x68d5403189bfae7105eb,42,55),(0x15763c06d6cc4860018f,42,57),(0x810583a8fde298936869,42,58),(0x3df8a09868c378e2ba89b,47,47)]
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
theorem conclusion : AffineWireTree.Solves t6186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6186

namespace W113Vega13.C00.N6187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7c434fd3b4f050e23f848,0x110101010002,[.raw 2 0x35dddff 8 0x13602013a020304]⟩,⟨2,0x40fa40780d18bfee821fa,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x1958f8906d931f9ba7a2e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x145c2c897f52398dfd3fe,0x1001010100112,[.raw 2 0x1f777d7 8 0x13a020136020304]⟩,⟨2,0x17b3802901fef55c42f38,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304013602]⟩,⟨2,0x4373ee69c7540437708bc,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b021938053505310530052e142c01270816040d0a032815]⟩,⟨2,0x1d571067c4c2483735a32,0x101201011001,[.raw 2 0x377dd7d 8 0x134020137020104]⟩,⟨2,0x3406555ba52837f5395fe,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0xf93044ec16367cc45c2e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0x6019e1412dbdfafbfc52,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020133012c012b06]⟩,⟨2,0x4863f351392f5f27f73b6,0x210010000111,[.raw 2 0x3df7fd5 33 0x13002323841351e342d32322f502b06270820081d0e1902180a1201e60301aa1b]⟩,⟨2,0x26c492e1879ecad665e4c,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,0xc774d3b92dad8898efc2,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0xc1234a77262412e20cf4,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201330131012e06]⟩,⟨2,0xc6b281fa6d2f0bf384ee,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6187.length) := [(0x4e3f7069813f766b8e10c,1,14),(0x28e7bd25852234059a8e8,1,17),(0x2ab42f013b983c9c95482,2,39),(0x157984b8e6b5086aa48ff0,3,22),(0x19c726913d02c63257ac80,3,33),(0x3a2b862c3c427a443872a,3,40),(0x1c2f6a67b468fec79cb4d0,6,29),(0x12e4fd9c2722f9bacb5ea,13,57),(0x1fb8722a6d022e5c63fce,14,47),(0x34cdc7393035aea362eca,16,48),(0x88fbcfe822050e3402282,16,56),(0xe7290dc059d2494e144e,16,57),(0x216c7bfa469f859709e,17,43),(0x46b069e29450625b056e6,17,47),(0xf178e483ba118300c180,18,56),(0x1a5e64bd247e0a0e9b000,20,20),(0x3579ad99df8933bb117c,20,39),(0x428413894f75e28085ae,21,39),(0x4036a26fcdd405c7e8204,21,48),(0x24fd0cd32f8ba99d36d36,22,46),(0x503af608bc5e46030f468,22,47),(0x55629efc52fd9dceb1e6c,22,48),(0x971f5b1c66b9c98fcf2ae,22,53),(0x5ba1e0ab829a3f76bae8,24,25),(0x9aa6ec2872870fc8d0a52,24,57),(0x2639997782e98296d37c,25,25),(0x1bdc0f3f4e39b53f84c98,25,32),(0xc23e0cbff6877d813f544,25,35),(0x1f9e3567d05cce0ae2666,25,43),(0x3469a6e105c35713a633e,25,44),(0x65d2c862c80638f3d50b2,25,45),(0xe7476878f0b7c168987a,25,48),(0x3b0edf3010733ac3028e8,25,52),(0x1674fa509965e6d0d8bd64,26,35),(0xa5c38bdc6f08be7fec66c,26,47),(0x1c3128f7fe262937ed952,27,46),(0x3d23fb260116650ad38c,29,50),(0x3c1a81e24eb44d0cdc93a,29,52),(0xd55f76c263639628ca21c,29,54),(0xa48a4be539c23564150fe,29,55),(0x7692b619850afcd1c7484,29,56),(0x5da21d989e10a66f043c4,29,57),(0x92770fd00d9f47df1b752,31,46),(0x4459a68e92c4ec943204,31,47),(0xa85fb9e705f2e037c4392,31,48),(0x6239f6071c43ee9f0a6f4,32,34),(0x5189ac776aadba311fdf8,32,36),(0x7b37e04d0faf568464d0,32,39),(0xe16670e8b992856bfe6ee,32,43),(0x6108330b90585a4e8701c,32,52),(0x135574c635e0205406de6a,32,58),(0x8a0017c9a4000a5e3cbe,33,39),(0x1ce86f59f693579918dd2,33,47),(0x8b35a01d39c70890b3b74,33,56),(0x31f230b84f0b368f892ce,33,57),(0x612c4d9e6b376a166210,35,38),(0x73b55959d8d43b8e7a64,35,40),(0x2ebcc531cbe8a26f80c34,36,38),(0x3f00929316de64e15b4a,39,46),(0x1768d39f6c1722ea13f69,39,49),(0x6ce38862238f7051f0e6,39,53),(0xbc70cb9c63cbda272b59,39,57),(0x2a48b734f7d8fd0066d,40,54),(0x521f12fa6f1d62e8dea2,40,56),(0xf51abc9cd169eee5e10e,42,46),(0x280a909bb8ec552d4197,43,43),(0x3bf758bc52640ef42f8d,43,56),(0x18d2b68e4d8cc1a20c5d5,43,58),(0xaa4339a8369d08f5dee0d,46,52),(0x16ec331f6f58129751e94e,47,47),(0xacd2582e6b5912e4f3cc,47,58),(0xc959e0dd799b02edf93e4,48,48),(0x228e9cf09f91739dc5d052,49,52),(0x146f09208c0d31203291d6,50,53),(0x9282cf29ff9c7fb0e4784,52,53),(0x8870cf4c46c9bb52df32b,54,54),(0x1ce73689e596e63a3b78e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6187

namespace W113Vega13.C00.N6188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2068ea7339fe360d6,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201390202020106]⟩,⟨2,0x5013900a678bfe30,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390202040136020104]⟩,⟨2,0x222cb37a2e82716e,0x1001010121110,[.raw 2 0x1f77757 10 0x1390202020106013602]⟩,⟨2,0x1ad5408f417c51ad0,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205391438053605310530052e0f2c01270816040d2315]⟩,⟨2,0x1185732e5da36501a,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13902373837373730012a2021201f161e361b20190a0f028e15]⟩,⟨2,0x60362959ca3fac52,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0xb3b92fefbebb7308,0x101201011001,[.raw 2 0x377dd7d 8 0x134020137020104]⟩,⟨2,0x13b143abce1debec0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x1d32f23661d11ed0,0x110020000111,[.raw 2 0x35fffd5 30 0x1300201e13901e12e01290e2701c8240a215a20281d3218018c1704bf15]⟩,⟨2,0x4424bdc463caa0e4,0x210010000111,[.raw 2 0x3df7fd5 29 0x1300204bf3901af38022817275a214620461d5a13018c125a1107cf15]⟩,⟨2,0x76fa3965972e1cc2,0x110121000111,[.raw 2 0x35ddfd5 26 0x373837373730012a2021201f161e361b20190a0f028e15013902]⟩,⟨2,0x9c644a6aa6358ec4,0x110101020111,[.raw 2 0x35ddfd5 17 0x53705300421021d021902110a0d013902]⟩,⟨2,0x2539ef414429c64e,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x704a6fc3ce2c4ac0,0x110120000111,[.raw 2 0x35dffd5 27 0x143805346430012a3c242822101f121d12180a1478150139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6188.length) := [(0x1e230f73cc21bd270,2,25),(0x16551a52946f49030,2,39),(0x4d1efa6a16551eaa0,3,16),(0x157d87e0f5a87d96c,3,25),(0x245a75bf76f87a1ac,3,31),(0x607f4286538e13b20,3,33),(0x18b49c49fdb4e8c50,3,35),(0x64c57fc7eaab9634a,3,48),(0x21aa16d7712c8ee5c,3,54),(0xdab5b3dad45e52358,3,57),(0x2ecb52989b2cef3b0,6,25),(0x4b9512ad894fd62bc,6,29),(0xbc1486fe60ab2bb8,6,39),(0x29d5e694a82f96436,16,56),(0x3691b86d035efeb6,17,50),(0xacaa3444c7c73278,18,35),(0x7b9b11f5a59a52fe,19,47),(0x43d8d17f3358a278,21,29),(0x114f78236267a8a6,21,39),(0x24ae5c51ea617d8,21,42),(0xbac386ea33e6f01e,21,43),(0x6b3133ab10a331a4,21,50),(0x748f355048490206,21,52),(0x20b95289d8e0362c,22,22),(0x17224e6cfe44a1d58,22,33),(0x500d1031dd8145e4,22,35),(0x10ce297dd719fd428,22,47),(0x8988476885c4865e,22,48),(0x1c355c490eb4e1b68,22,49),(0x61900a8be30de1b7c,22,54),(0x2a65fbba95fe59724,22,57),(0xd786e3e042748c30,23,57),(0x202eaaa10845f6364,25,35),(0x248cda2bff8a1ee60,25,43),(0xa291a34ef5eb5692,25,46),(0x37d53bc3cde42094,25,47),(0x1bced9bfc9ff509e0,25,57),(0x509b397b75ec6946c,26,35),(0x13d88c9e30e185094,29,32),(0x395f2c038506b6dc,29,39),(0xa06a5472e3546aea,29,49),(0x5e410df255903e974,31,35),(0x15dbed933fcce7828,31,47),(0x4834893417828c9a0,31,48),(0x4f5a0e775d3ad83a8,32,34),(0x565c8b7a11f4fe3bc,32,36),(0x475efa31e740276,32,39),(0x791d689a5dea66bc,32,50),(0x49970e758e7e5350e,32,52),(0x8667231f49c3bfc38,33,35),(0x271b8204a0b8d0cc4,33,36),(0x3689166661250df6,33,39),(0x321138867c1f3776,33,44),(0x6798a26a403c17d2,33,48),(0x78a070bcf9de7e774,33,56),(0x151d14c2f64a5653d4,35,35),(0x22722f3cd776365bc,35,56),(0x2d79ce49985fb381a,35,57),(0x167dc46c048eef680,36,39),(0x4e4ba30cff696fd8a,36,57),(0x833c83587ef4046,39,43),(0x3fa5046468add6cf,39,48),(0x5223c29bd8d657e3,42,47),(0x82740a383974ecea0,43,43),(0xd6ef18d2646b020ae,46,52),(0x43e4bbc6b4c6d3bc8,47,47),(0x5ffeedfe54f845d51,47,48),(0x14845ee77e39fbeaa,47,52),(0x2dcf63cb48602e818,47,56),(0x2b02b1b599e3c195a,48,56),(0x45bf4e14f49789b2c,49,52),(0x432aa5d7575b7b177,49,54),(0x61c8f9909dc21effe,49,56),(0xae9e5eec908b6563,50,55),(0xdf36dc86df12b66a,50,57),(0x10fb25a1e65cf5224a,54,54),(0x26cafb495e30dece6,55,55),(0xe518796b865e5170d,56,57)]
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
theorem conclusion : AffineWireTree.Solves t6188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6188

namespace W113Vega13.C00.N6190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29b02cfbaa8346943844a,0x100101211001,[.raw 2 0x37ddd7d 14 0x134022402230601380137012f06]⟩,⟨2,0x6117d6336cd14f492960e,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020c04]⟩,⟨2,0x17f4cd226108ce6bdcd9e,0x110101020001,[.raw 2 0x35ddffd 12 0x136020138012e012b020c08]⟩,⟨2,0x2288c36d6098876c24158,0x120101011000,[.raw 2 0x37ddd7f 27 0x1390214370a350a300a2f052b012a0220081d0a1a101606154617]⟩,⟨2,0xae1df1223a640e6b8b22,0x110101021100,[.raw 2 0x35ddf5f 10 0x139020204012e022204]⟩,⟨2,0xda899331fadf0f6a9b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x70e9f31d2bee3bbefcba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x111ff648af264be3b34a6,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201390202020106]⟩,⟨2,0x48541d0d938d0eb928410,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x12d0219390a380a370f30232e142b022706210e1f021e02184117]⟩,⟨2,0xbf175a3ee5c11d887fb4,0x110101021010,[.raw 2 0x35ddf77 10 0x139020104012d020204]⟩,⟨2,0xa953745e8498fc138ea6,0x110101021110,[.raw 2 0x35ddf57 10 0x1390202020106012d02]⟩,⟨2,0x338f9d92b7fd94e63a60,0x1201101111000,[.raw 2 0x1f5d57f 35 0x4a63901af3501af2f01af2b01281d27501a461946185013029812501109fb19013002]⟩,⟨2,0xf0d353bfac866651a3ee,0x100100121100,[.raw 2 0x37df75f 29 0x12b026e3937375035028e2e01282a21161d2c1620150a14200d02de17]⟩,⟨2,0x307c098312ca21a042586,0x210010000111,[.raw 2 0x3df7fd5 35 0x1300204a63901af3501af2f01af2b01281d27501a461946185013029812501109fb19]⟩,⟨2,0xb3532258eae072d6c6e8,0x110020000111,[.raw 2 0x35fffd5 25 0x1300201e13902290b2702261421141a5a195a186e1703f413]⟩,⟨2,0xc7c8f0b024ca22707752,0x1001010121110,[.raw 2 0x1f77757 12 0x138012e012b020c08013602]⟩,⟨2,0x127e4f1db5a7494b61c4e,0x1011011020011,[.raw 2 0x1d75ff5 29 0x6e3937375035028e2e01282a21161d2c1620150a14200d02de17012b02]⟩,⟨2,0x2c8e3bd98751eb03c0a5c,0x120010000111,[.raw 2 0x37f7fd5 23 0x130021439053805370a32052f02190416021402110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6190.length) := [(0x3102a32ee5a1c17b08632,2,39),(0x1770ab76e0cf839b72276,3,40),(0xfb3b2ef7a9884c2acd72,6,42),(0x58f3849c720f60701b8ae,13,52),(0x9ff9ee83c1893bd6e6c8,14,22),(0x10dd8a25b9308bcc39f78,14,47),(0x7a30b03bfae6663b5999c,14,48),(0x58f3849c720f60701b8ae,15,47),(0x1a5caa7eb67a3894950cc,16,22),(0xc0800d9bdd64646f1e64,16,33),(0x7f3c314f554dc1a6a75c,17,29),(0xcc5d3e25ab0e9252691c8,17,43),(0x243b0ecced76e93fc179c,18,22),(0xd938d8a7607ffe489fe66,18,47),(0x12cd113a42822559588c2,18,57),(0x203ca632045a78dc627e4,19,33),(0x39ff90324767971655c14,20,36),(0xdbadead3de35858027b2,20,39),(0x56ee716bdaf87cf9d9fa,21,39),(0x6168135537a826847981c,21,48),(0x131b51b59950eec5f9028,21,57),(0x18d21cd7ddc5c63cccc6,22,39),(0x556de627e45380f978a4,22,40),(0x7ce6bdd10355c6a8a3e2,22,51),(0x1c8d3d209150c291675ec,22,52),(0x1234435798f7dcc7d497a,22,57),(0x1adc88e30d829c6389e52,23,45),(0x18ff0d44963d7159940f4,23,46),(0x86c938bf40b1488e25cb8,23,48),(0x1280812038665391707b2,23,55),(0x164d00281d4440a53a48,24,26),(0xf8700ff0ae84584a7118,25,25),(0x1105ae1e13057116d50ac,25,27),(0xb653a45a5e239a7609ec,25,29),(0xe06ab70e103d73d087bac,25,50),(0x2a313e6158bfb650086a,26,43),(0x39e8f9b7dc0b4418c2412,26,52),(0x89d57de0ef3baabb94094,28,57),(0x2f53fe2f60ed1769dab4,29,33),(0x25b7cc1ef9e13b1de294,29,39),(0x3809a8f94fe6d5b6c569c,29,50),(0x6df3b1c1ec5e697df56c,31,31),(0x2854f9ac6e274f4a2e70,31,33),(0x1c66d43f83e9833204bfa,31,48),(0x47f142ec907addd21ecc,31,55),(0x126b91d36489e6df7502a,32,43),(0x59ee91c08f4fac3b1b20e,32,54),(0x965bbce13c1d69fd3100,33,36),(0xb0140f3ed7824551cedd0,33,47),(0x860c19e3f553e2b3fd70e,33,57),(0x34d5dc63bfd8ecea3e70,35,42),(0x28dcf0a91a3b4ffc15540,36,38),(0x11dfa20923950f6b035a0,36,41),(0x1a5d8b72bfcb7e2d2f06,38,43),(0x1a609d4a1762e7718e,38,47),(0x1f8e11370d607cefe73a9,38,50),(0xacb6de7c40ef265ad5ce,38,52),(0x3a5ab08c2c8812f8a88,39,39),(0x62a47f7209c41398b04,39,42),(0x2ee7d1eb1be8882a46ac,39,43),(0x138add868987be974321,39,47),(0x476de14c085280632000,39,50),(0x1ae3544f6e03a3a2aa1,39,56),(0x34c38b4fd7256f6143c6,40,47),(0x847a08563c4374e3fa1b,40,48),(0xa7aff8ac3f394af1e9f,40,51),(0x81f1fdc0c5b53067a16e,40,57),(0x4b8b13a2de660d833e23,41,46),(0x34504a7f78ed0b238272,41,47),(0xfbd91d513fbf92cd3b85,42,47),(0xce3b3072efc6f46dd10e,42,56),(0x1ff20f613ac8d8eaab934,42,57),(0xaabb7aff0bfe440b4918,51,51),(0x220fb9c9cca49629a3977,52,53)]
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
theorem conclusion : AffineWireTree.Solves t6190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6190

namespace W113Vega13.C00.N6194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x711fe2931f59161622,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020c04]⟩,⟨2,0xd13a8b88591e90b2e,0x120101011001,[.raw 2 0x37ddd7d 14 0x13c013401330601380137012f06]⟩,⟨2,0xeac10026c42329d84,0x100101210001,[.raw 2 0x37dddfd 12 0x13a02240223060138020c04]⟩,⟨2,0xb29dd7e26afde18d2,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0x3b700390fc960cf9c,0x1001010100112,[.raw 2 0x1f777d7 10 0x13902013c0134013306]⟩,⟨2,0x13e645d122908b6b0c,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0xe23b247479a1784a2,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013702]⟩,⟨2,0x1b292292b4612d2876,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x118162ad9382a1b872,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x6936401d2936ff38e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x210a54ee2fd6f43e36,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5038918baab77fe156,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x8c969ba5e6c113d90,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0xf16113ff3f0f6a924,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6194.length) := [(0x1e8455a5cc36e352ce,2,48),(0x355513735158e42608,3,18),(0x135f8f64034e1ab35c,3,22),(0x33d9862879cfde2c2a,3,40),(0xeb3e078d810e0327c,3,42),(0x2011493629a037c8850,6,56),(0xc3db61f43bd7a62fe4,15,36),(0x52a076af81b79d43e,16,47),(0x12ca837e20c610f04d0,17,36),(0x96b167149b41ca23c6,17,43),(0x794dfc9733510d5734,17,48),(0x70ef913a1a48c72066,17,52),(0x400d28536f0828197e,18,46),(0x5a2fac859199a9a1a,18,47),(0x1df6695dbf4ccf89b0,19,60),(0xbbddb63123b9cb9acc,20,36),(0x94d15d21cbd07cf6,20,39),(0x59904db4b77dc2cb6e,20,52),(0x3fe43556fb07c6ebcc,21,35),(0x86f3f00f782451db52,21,48),(0xab8deac07f8b01e650,22,35),(0x418e9df764211cb9da,22,45),(0x5591567ea5983be04e,23,46),(0x3637ebaee6f4f363ba,23,56),(0x11ee089a9ce7cf9418c,23,60),(0x213de75c7596de4224,24,25),(0x2076ee797866041908,24,31),(0x12509309c721d21c5d8,24,36),(0x421d72cb6262412992,24,46),(0x12de7691243ca118,25,29),(0xc6ca590abf367508,25,32),(0x32b7f40e784073258,25,43),(0x5cea5e2a9560d3994a,25,50),(0x21f362d9e76ef9e1ea,25,54),(0x19ef2e838467fb9be4,25,55),(0x9fd7511f72e36869e,25,58),(0x2587dacd48decaf360,27,46),(0x10094b36f3b273a17e8,29,36),(0x2a4c6615a55ef2b08e,29,46),(0x48eb3adf63ab042a42,29,58),(0x47969d9f4f2a91c6e,31,43),(0x1748fd88f5c856b4a,31,47),(0x42480fdd67fed0ec82,31,60),(0x4f068c4af8beb83984,32,36),(0x417ffceabc615cc044,32,43),(0xaac985da42af312fa6,32,58),(0x460384027eab30ee3c,32,60),(0x8334f30334714611b8,33,35),(0xb37b3a6b69e267bb8,33,39),(0xca33ad40d4a428cc8c,33,46),(0xee18f88c8b1b4b5658,33,48),(0x8bca8ea4a59c318f78,33,60),(0xcdd95e1087a80899e,36,38),(0xa386e85134b8cff50c,36,53),(0x10c152f5c2c31744b,39,39),(0x282f6f16736d801446,39,50),(0x14124c7a1ae3cf90ec,39,56),(0x6f37db732439edbf4,39,57),(0x1c3af39af48d95241b,39,59),(0x5879a3df0497f73cd,40,46),(0xbc6eb5ca6aa513098,40,50),(0xce797f3851c07009,40,56),(0x23240b46c1e299272,41,60),(0xbfa890d2b438c8c1d,42,46),(0xc4f5c1a34c986be3b,42,60),(0x26a4a34abf4c90286e,43,43),(0x1e241ddf3958ea7dd28,43,60),(0x7f12afad75bcdd0628,45,50),(0x11c82670047c4803906,45,59),(0x1045540b52e95b7e580,46,58),(0x124ceec2287f1ec64fa,47,47),(0x1e383156cbf71dc5d,48,57),(0x128d32c5947de240beb,48,59),(0x852903b0b74b5f72b4,52,59),(0x189cb19eddb9996a695,53,58),(0x1332752d6388f97eb5d,54,60),(0x98db58a2c3c5b7ce49,55,56),(0x2e76eb4e09bda646a9,56,58)]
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
theorem conclusion : AffineWireTree.Solves t6194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6194

namespace W113Vega13.C00.N6196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18ae78aa70a4,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02323d193732304b2f192c0129022802270a0e019613]⟩,⟨2,0x2374702fc9c,0x100100121100,[.raw 2 0x37df75f 25 0x12b021e3d0f373235412e1621061d0217081502140a0d7815]⟩,⟨2,0x287447599e0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x5b783b354f0,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020136020304]⟩,⟨2,0x18de99e9010,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0x8157b345042,0x110101020001,[.raw 2 0x35ddffd 14 0x1360201380133012f012e012b0a]⟩,⟨2,0xbeba84b4c8,0x110101021001,[.raw 2 0x35ddf7d 16 0x13602030401380137012f012e012b0a]⟩,⟨2,0x1dd163ebfe96,0x120101010001,[.raw 2 0x37dddfd 10 0x1360201380133012f06]⟩,⟨2,0x117db9f58f20,0x110101010002,[.raw 2 0x35dddff 8 0x136020139020304]⟩,⟨2,0x76d97502b0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0xd7034760d50,0x1011011200011,[.raw 2 0x1d75ff5 29 0x7d3d4b371936032a0227322401c8231e1d0a1c3219141601fa17012b02]⟩,⟨2,0x4782f152b40,0x1211011000011,[.raw 2 0x1d75ff5 24 0x323d193732304b2f192c0129022802270a0e019613012b02]⟩,⟨2,0x1a2af0a5100,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x190348377000,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x10680bc61c0,0x12110101100,[.raw 2 0x3dd775f 10 0x13a0138013306012f02]⟩,⟨2,0x795d7e30680,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x121dd20570a0,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6196.length) := [(0x2b7bc30af40,1,39),(0x14b27aa841020,2,48),(0x2119e18effa,3,40),(0x5ff135c6d780,6,25),(0x1d73a65305e80,6,56),(0xb5e07f7f100,15,36),(0x30235341540,17,47),(0x769633b2b34,18,43),(0x314ad011476,19,46),(0x4d65c9120f8,20,61),(0x54978668ecb0,22,35),(0xa23828bc28e,22,61),(0x6b1be402ec00,24,36),(0x110646e97c0,24,47),(0x2a1d17ed68,24,61),(0x257c4809ee00,25,35),(0x3427552c24e0,25,45),(0x1ff657c6eeb4,25,51),(0x2bb11483a360,25,54),(0x954f79293ac,25,55),(0xc43a5d2e390,26,35),(0xa5d17c84960,26,45),(0xfd4309f9868,26,46),(0x452eedf4b0bc,26,61),(0x77853ecad380,29,36),(0x23f063aab622,29,46),(0x18d2abe0f2e0,29,58),(0x21960c29b710,29,61),(0x1676b757e6d2,31,46),(0x138a3cfcb3c0,31,47),(0x2bb8505ded80,32,36),(0x2cf2853f4ea0,32,48),(0x6f582d24d340,32,58),(0xf6326719a100,33,35),(0x11b5a422dc2c0,33,36),(0x72682adb820,33,39),(0x16d78bdfd2f6,33,46),(0x2956f0f605c0,33,48),(0x6e298a1738b6,33,52),(0x19a11fbb3b20,33,54),(0x7acfd9072aa,33,58),(0x224463965400,35,35),(0x3cab1e31fb7c,35,43),(0x5bca826aede0,35,56),(0x843f0dfd100,36,38),(0x6554dbff400,36,39),(0x1b52ccc95e70,36,46),(0x15c5fdd7c8fe0,36,53),(0x4a84be3b640,39,50),(0x6b95eb6b980,39,56),(0x1e7818bae10,39,57),(0x66f37f93380,39,60),(0x5c0f4c8e799,40,61),(0x5dd7f9bad1b7,43,43),(0x14cbc315174e0,43,45),(0xb092a604455e,43,47),(0xe60161fb060,44,50),(0x15ced82873d9,45,61),(0xdce0c8ed3dfd,46,47),(0x8e54039d2f7,46,48),(0xa13d288211d3,46,52),(0x6a9ad06609b5,46,57),(0x37b429953ca0,47,47),(0x3ac240b58b90,47,58),(0x350b2e80c140,47,60),(0xa697a354c90,48,54),(0xa5ac100b9020,48,59),(0x1f180ebf4420,48,61),(0xf87234b28e10,53,58),(0x538744beb6d4,53,61),(0xa51e549084b9,54,61),(0xc813026a3f0,55,56),(0x55a386fbdfe0,56,58),(0x4c781420ba10,56,60),(0x55bd016e0bfe,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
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
theorem conclusion : AffineWireTree.Solves t6196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6196

namespace W113Vega13.C00.N6198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x84a20d5deb3e3a846e49,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020136020304]⟩,⟨2,0x33b1a30fa49b87d766d46,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d0138012e020c080136020304]⟩,⟨2,0x40140d6ff595effadcb99,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0x1039fb7c14c7017aacbfe8,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020c04]⟩,⟨2,0x1f60eb75a605d935ef93e,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602030401380137012f06]⟩,⟨2,0x3891fcb63fcb5be3f5628,0x110201010001,[.raw 2 0x35fddfd 8 0x13602013c020104]⟩,⟨2,0xb818ff82ebada23f7c14,0x1021010100110,[.raw 2 0x1f777d7 12 0x1380137012f060136020304]⟩,⟨2,0xe20172b0419cf793db18,0x1021010101110,[.raw 2 0x1f77757 8 0x138020c04013602]⟩,⟨2,0xca6323d3756c09c39a05,0x100100110200,[.raw 2 0x37df5ff 10 0x13d02013b0206020306]⟩,⟨2,0x60e8e8d32076046041b0d,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x95f6808e72995185bb809,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013e020304]⟩,⟨2,0x3712e1b51029e7d6a43e3,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013e02]⟩,⟨2,0x63af8ac992fedd4eaefb8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012b020604]⟩,⟨2,0x1b6a6fee02c1f0a3ad962,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4ff392a071f9dba3e791c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x545564a6605175cb4c336,0x110101000112,[.raw 2 0x35ddfd7 8 0x13e02012d020304]⟩,⟨2,0x3f1d66580139c7d362156,0x110101001112,[.raw 2 0x35ddf57 8 0x13e020304012d02]⟩,⟨2,0x47798d9d457bd72060d84,0x101201010011,[.raw 2 0x377ddf5 8 0x13a020104013302]⟩,⟨2,0x1df7f11e45e56c0a249c,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x7bc8e2ca2c11bc435274,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13b0201340224022306]⟩,⟨2,0x1a231961728cccf2f95e4,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0x333c8659586d0185c2bbe,0x100101210001,[.raw 2 0x37dddfd 12 0x13a02240223060138020c04]⟩,⟨2,0x22c26a13a494ea8cd2f38,0x12110101100,[.raw 2 0x3dd775f 10 0x1380137013406012f02]⟩,⟨2,0xa5b9dda05ea3a4653192c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x74c1a2a3c4d69c60e81f6,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138022404]⟩,⟨2,0xde4503b942a7d7e9d6e2,0x11011020011,[.raw 2 0x3d75ff5 12 0x1380136012e06012b020c04]⟩,⟨2,0xd7fdcc9975b546094248,0x11011021011,[.raw 2 0x3d75f75 14 0x1380136012e020308013d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6198.length) := [(0x413b934fbf437713a87b8,3,38),(0xa58113b76d1a212a0b134,3,40),(0x2922fb281eeaf2908fb35c,6,29),(0x21c92c60f139fb7d899b0,6,30),(0x865d59c50be56c3acbe5e,6,39),(0xfc3c49a20856bdf6f563a,14,48),(0xdb592d017dc815cb70a0,15,36),(0xab652f361b2af4342a5d2,16,47),(0x345667f8c79da8758630e4,17,36),(0x4dd3f2c029866b2c2bd42,17,43),(0x1a5fed202157be06921afc,17,47),(0xd49c1c945af58c20ba9fe,17,48),(0x1eaddae4bf6e91b3a68854,18,46),(0xe89b4919c9ad4e58fffc8,18,53),(0x40a65b522ce07845f4bbe,19,47),(0x12e8b7ba32bda55391808,20,39),(0x12d453a63f91bba3a393da,21,48),(0x9f7572c5e2c620e66e944,21,56),(0x92250a906fc613d09f670,22,35),(0x7e977de88bb2492185e38,24,35),(0x299bd5ee069f47c29179a,24,39),(0x5c6fcf215bd52e2e83fa,24,47),(0x4b497fd9eba0c6aa65608,25,25),(0x287cd7b355ea6bd5c7651c,25,35),(0xe1ac2c8c1bd9f3226bd94,26,35),(0xff737188e3501830da068,26,47),(0x6610e633ae940dfc31ee,29,39),(0x16d729bad39cff6ba60ed4,29,46),(0x9a609213b7acbecf2cb4e,29,54),(0x117bb8fb7f24112f40c94e,29,58),(0x5e908e1d240f178ab37d0,30,55),(0x26378125add825a1a65d0,31,33),(0xaba537fa4b19e56832c7c,31,46),(0xa726683b97503e7140e08,32,36),(0x57c496bbf8c74c38a524,32,39),(0x16c6a2c0661f327501b5fe,32,43),(0xb28853a534928e89d6bd8,32,52),(0x2d438bc41b0fac214e9130,33,36),(0x190e92804241678dae1e,33,39),(0x1b4100e2d2c0fa20d74c70,33,47),(0x1ee7df7bb0396e542eaae6,33,48),(0xa39d8a6adadab12d63d1a,33,58),(0x5864db71498990ecb9fb4,35,38),(0x4ed16bb11b36b681deca8,35,40),(0xd90462003fd70de1d36f8,36,38),(0xdc190d9172d8ec7dc810,38,62),(0x32274cf47eb03feb042,39,39),(0x2bddcc649e2aa3ab82837,39,56),(0x2c6b3417dcfcb60c0b16f,39,58),(0x2b1eb7fd83010cc4e8f59,39,59),(0x49ba05a945ab959b03226,39,62),(0x279ba66faa2796caf0b3e,42,46),(0x783aa8e233eeba8c34470,43,43),(0x208fd35646a25228d386ae,43,47),(0x36d984f4a87bc13e131520,46,58),(0x29c844cc4ec9edade32f09,48,59),(0x32776f1de2c4cf097ce1e,48,62),(0x2dab493ac28ab8170f5d33,49,52),(0x386a600c84829108a95524,50,53),(0xc24d8c3a14e332350600,51,56),(0x468efcaac38742316d37c0,53,58),(0x2bf4e2f314e4354278e508,54,54),(0xc6e5b86b7bcf5e50f5503,55,56),(0x6c5003f9e5762f2e2b06b,56,60),(0x1e91dc747d209bf398e521,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6198

namespace W113Vega13.C00.N6199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x41428664a9fc9721f5ea0c54,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020136020304]⟩,⟨2,0x21be243e0af97464914d8248,0x1001010120110,[.raw 2 0x1f777d7 14 0x13d0138012e020c080136020304]⟩,⟨2,0xf342916827ad3b4037b08922,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020c04]⟩,⟨2,0x150b94ea03067704d1a00e74,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602030401380137012f06]⟩,⟨2,0x1f05b54d47cbd6cfadf7f7a4,0x1011010001211,[.raw 2 0x1d77f75 10 0x13b020304013d020604]⟩,⟨2,0x13f7815b8617768eac5012d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x39172928c82c7892b1cd0b7e,0x210010000111,[.raw 2 0x3df7fd5 27 0x13002323e0f360a2f0227142406210420041d06130e120a115517]⟩,⟨2,0x20b623579ba30faf78e8c17e,0x210010001111,[.raw 2 0x3df7f55 23 0x130020304323e323d32363232322f012904270a117d11]⟩,⟨2,0x3a98b0746bb9d6b963315194,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x20cd079a22b7ca7e644cddbe,0x100101111002,[.raw 2 0x37dd57f 10 0x1340224022306013b02]⟩,⟨2,0x1dcf75c8547f70d63224813c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013b02]⟩,⟨2,0x41edd170ff78de645744aeba,0x110101020111,[.raw 2 0x35ddfd5 26 0x553d3c37022a7021181d18190a180a150e0e140d01ff15013e02]⟩,⟨2,0x1734130c0342e0b0798386d6,0x100101210001,[.raw 2 0x37dddfd 12 0x13a02240223060138020c04]⟩,⟨2,0x12852cfc79d92d285a4611f8,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1380137012f0601340224022306]⟩,⟨2,0x740fda629b284e110b8ab80,0x110101020011,[.raw 2 0x35ddff5 10 0x131022404013e020204]⟩,⟨2,0xb44c34c091f5c1d5afb690a8,0x1001020111000,[.raw 2 0x1f7f57f 30 0x13e022d3d2d37053605300a2e022a1221361f021e121b1019100d01be19]⟩,⟨2,0x23d14a64f0d8f6d835a5a81c,0x1001010121000,[.raw 2 0x1f7777f 26 0x13e02553d3c37022a7021181d18190a180a150e0e140d01ff15]⟩,⟨2,0x2cbec319f1199cf14e050276,0x1011010020011,[.raw 2 0x1d77ff5 14 0x13e013b0131022408012b020604]⟩,⟨2,0x1d3ef5b0a105ebdcbd7f6096,0x110120000111,[.raw 2 0x35dffd5 28 0x53c193a6e30012a6e240a1f161d14180a160a10018715013e020604]⟩,⟨2,0xde92cc8687e7611b1769aba,0x1012010100110,[.raw 2 0x1df77d7 10 0x1380137012f06013402]⟩,⟨2,0x202f2252f08e67bf3162d09a,0x1101001020011,[.raw 2 0x177dff5 29 0x12f020f3e14380a3714360530142404210420021f021a021906181e19]⟩,⟨2,0x1d11512db489c72774125900,0x10210101110,[.raw 2 0x3df7757 10 0x138022404013a020c04]⟩,⟨2,0x35fb2bd553595b2c22d24988,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x8f1b8b52645cae51f2428a6,0x1010210100100,[.raw 2 0x1df77df 8 0x137020134020104]⟩,⟨2,0x3a4fe902b586e1c294dd8b1a,0x12110101100,[.raw 2 0x3dd775f 10 0x1380137013406012f02]⟩,⟨2,0x38f34218201724274be34aa,0x11011020011,[.raw 2 0x3d75ff5 12 0x1380136012e06012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6199.length) := [(0x9b7adff28b046a13b36099c0,3,40),(0x153e443fc654f608d72bc97e,6,40),(0x2708d51e3767413f5cd3534e,13,47),(0x167fdde8c42e6dd59120db4b8,14,48),(0x11cc04a78a073b4c47b70752,15,47),(0x7043abf64a917cd3732ff968,16,33),(0xa6db81a2f16c837dc215f6a8,17,47),(0xcbbf7e8751b5256d4bc5dda4,17,61),(0x2c83b7dafc08f3867cf63af4,18,32),(0x7b7f8c1a68c214dd69a81312,18,47),(0x1b40c41697796699227e81fa,18,62),(0x1181035da208d7a75738caeca,19,47),(0x828fbd61970931e724650d4c,20,55),(0x2a87026f23b6e0a0a10bc2d0,21,25),(0xe4ae7fe8fdaaf4f8c0b8edc,21,39),(0x5f52c9c29d949e0805a96b1a,21,44),(0x1717912b4c4d937ad5230da8,22,25),(0x1b23f7a379e1e9d864283a686,22,48),(0x1198640968edf223ff5aa3786,22,55),(0x5854a42947a67e996be0066e,22,62),(0x1ca4d835064f8ce16ad16d9b0,23,35),(0x8e02256533880a75466f0f8,23,47),(0xd2e0847bc2fd1447c2d80db4,24,61),(0xf25c63300d7f27ef86167bc,25,27),(0x751602c917195dfe548ea5c,25,52),(0xa6704f091958815d19af1a94,25,60),(0xdb87e8784caf986d4d875bf4,26,35),(0x998a6f60286fb61ef30fe9d0,26,36),(0x4ad7d3ca2dc47b30a234ac1e,26,47),(0x9cf0c7820e3844b68bf554a2,26,62),(0x70c3b8ba0d01f69adcae05fa,28,55),(0x218e536078a8623e637390b4,29,29),(0x77afd82856929e91450ddda,29,39),(0x1469123001a5f4969f083a36,29,46),(0xecb6133e22a31d66fcd995fa,29,54),(0x499883d29eb9f7787fc1e776,29,58),(0x2ad47fbb5057830933446154,31,35),(0x223ae9797e6bdeef4142660c,31,47),(0x4bf4bef00775947b039772c6,31,48),(0x2b79577bc88f21cea8c04d70,32,32),(0x4c35369b536ac5bf2f7d220e,32,43),(0x4fcd749dd02745069dc2de8,32,52),(0x128a0e1d32a3b079b744df3e,32,60),(0x3a5a9806791b0ce1e7488e68,33,36),(0x1292f029ef519e5f4b7fc740,33,39),(0x1ab0f935b1edf675c5bed57c,33,47),(0xf0c0dc106b0f3042a2ed7dc,35,38),(0x29c2b0b6147c898c8500178c,35,42),(0x8cacc2f73524d4e210cd21ec,36,38),(0x42f1240e425161fda5384eac,36,39),(0x212e716f0ea79af1c4dda23,39,39),(0xc71a50abde52ef8cb0db79,39,46),(0x1263a78f2326f7a7b1cbb22b,39,56),(0x1ef880bb45d25e82d5a0d88c,39,58),(0x4bb910fda11a49ae512fb4fe,39,59),(0x43dc5dbe0cb9cf5e89a2ea2c,39,60),(0x10a324c7de913b073806502e,39,61),(0x6bd26e9b56c71732917f387,40,46),(0xd00a2a8ba152973cccf9301,40,54),(0x196e7399a540fca044f1b3bc,40,62),(0xc61fcbf9b7d0a917cf585c4,41,59),(0x5c88e4bb6a7f7fdecee2b4d,42,56),(0x1cc60a756fc3458b8c59234,42,62),(0x40d454ce6697f325d16025937,53,58),(0x14ae4892b680889606eee151c,53,60),(0x63c72fe93d93085b522eb5bf,61,61)]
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
theorem conclusion : AffineWireTree.Solves t6199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6199

namespace W113Vega13.C00.N6200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x12f7466ec3b004da4aa12,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020c04]⟩,⟨2,0x87047da80295fa87bbe0,0x110101010002,[.raw 2 0x35dddff 8 0x136020139020304]⟩,⟨2,0x5448e0d8dc367c369a06,0x110101011002,[.raw 2 0x35ddd7f 8 0x136020304013902]⟩,⟨2,0x63562e8fc098ab50ce6,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0x1777a729813b9819b1e4,0x1001010121110,[.raw 2 0x1f77757 12 0x138012e012b020c08013602]⟩,⟨2,0x14c66fee962621e13438,0x1001010120110,[.raw 2 0x1f777d7 16 0x1380137012f012e012b0a0136020304]⟩,⟨2,0x8aea778ef441447d5566,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3669ec2595937c49b6,0x1100101210001,[.raw 2 0x17dddfd 12 0x13b01320130020c08013802]⟩,⟨2,0x4ee5ce75dc81b4ed35b0,0x1201101111000,[.raw 2 0x1f5d57f 27 0x1963b193519347d2f0428012732140a123211320c02ac15013002]⟩,⟨2,0x1e1969c53eecb0199c5e,0x101201010001,[.raw 2 0x377ddfd 8 0x13a020133020104]⟩,⟨2,0x42f3b862904259c8c4c6,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x84a103d269df06cf084,0x1021010100110,[.raw 2 0x1f777d7 12 0x1380137012f060136020304]⟩,⟨2,0x5344378fd0992485586c,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53914370a350a300a2f012a0420081d0a1a101604154617013b02]⟩,⟨2,0x1dfa5c0509e758e6028a,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300201963b193519347d2f0428012732140a123211320c02ac15]⟩,⟨2,0x2b3a58a598069ca2c0b8,0x110020000111,[.raw 2 0x35fffd5 29 0x130027d3b19351934193301962e022703260a200a1832172814029317]⟩,⟨2,0x71a6f24f4f0fae86ae,0x1001010201111,[.raw 2 0x1f77f55 12 0x139020304013b0137013106]⟩,⟨2,0x1c99cab2943616d24c,0x1201101110000,[.raw 2 0x1f5d5ff 27 0x143b143a143714350532192f052b0127061306113c150130020304]⟩,⟨2,0x12a93cf5618ed91a3164,0x11010201111,[.raw 2 0x3d77f55 23 0x53a0a380536052b021f021906160f0f013b0137012f06]⟩,⟨2,0x6650f0a6da3e5bc5dca,0x1001121111000,[.raw 2 0x1f5d57f 29 0x7d3b19351934193301962e022703260a200a1832172814029317013002]⟩,⟨2,0x3e54bb6d553ed05cfecc,0x100101211000,[.raw 2 0x37ddd7f 27 0x13b02053914370a350a300a2f012a0420081d0a1a101604154617]⟩,⟨2,0x7458cb928e7ab1759ba,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1330131012e06012b02]⟩,⟨2,0x3412817980eb49a53d80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x32b7c7977886432571f6,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x9e0a3ab700453442b04,0x11011020011,[.raw 2 0x3d75ff5 12 0x1380136012e06012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6200.length) := [(0x2397253ff77411862954,2,39),(0xadd6fedf7aac4a6fde,3,38),(0x90e3502f28ce2a593816,3,40),(0xa5ffaf6f2ca7fe2ed16,3,42),(0x5e34f46d470f4487681c,13,46),(0xdcc1c3c18347176147a6,14,48),(0x2bd70ac86da723c6ba610,15,36),(0x968da928bd6c4e90ff38,15,47),(0x652a76cf8d56ae3c2824,15,48),(0x10a325837185511e74546,17,47),(0x2d2f3d4e2a6b95cb47f2,17,59),(0x1b3f9bc9d364c9cd7f424,18,47),(0x182764addc85328ad620c,19,46),(0x19e836b74ae5722bc7c0,19,47),(0x1c8d9200358763b05960,20,20),(0xff3ab1ebd622e6f966e,20,39),(0xd631fcc1acad07d8f40,21,56),(0xb7ce86c9e742679c8bc8,22,22),(0x23eee1a9f4a56d37e394,23,47),(0x87cc67b6d3495860350,23,53),(0x49703437af0d91c8c580,24,25),(0x102a5e83c5452fc703098,24,46),(0xaebb9d5577e64a4f5b4,24,47),(0x36de713f30a8e106f518c,24,59),(0x709f5d80de7220e08eae,25,45),(0x38b6085ecada505b2cfa,25,50),(0x3995289846befb957438,26,43),(0x12ddb19120765a523630a,26,47),(0x137244cf305010b07c530,26,48),(0x685335226b9d8ddc871a,26,59),(0x2e7b9595c37506fed4c48,27,46),(0x12e371a1e65967ddd0fd2,28,59),(0x2132b89e790eab195e80,29,29),(0x18f1fb3cbf2a0e0094ec8,29,36),(0x9ee38c6676009b13f3ee,29,54),(0x979acedf4e6f6a4cc2a6,29,58),(0x3a9b12b944befad51520,29,59),(0xadadcd56f97ac80a9bc,31,32),(0x13d069fd1b66656799e34,31,33),(0xa85f23b0e058b334f04e,31,47),(0x1fc9eead147ab912b01a,31,48),(0x1d9653adcf47a39e17bb6,31,53),(0x66aec3f0187498a1962,32,42),(0x2b61cad889b9acefd86c,32,43),(0xeb4c73783c65ad9720fc,32,55),(0x2706973658a98620904fe,32,57),(0x1d3a5f6d40bf45641491a,32,58),(0x1abba6db1aeba97329574,32,59),(0x21abc225531d69c2d538,33,36),(0xebb3794eb1fb40fec70,33,39),(0x500479e922d16cfca130,33,47),(0x6666d6439de381c644d8,33,58),(0x27f08bee99d3d0fcf85ac,33,59),(0x4a8e8f05b3d1f7361ad4,36,38),(0x3c4d7bb9110730383d0,36,41),(0x3f20878cb1cd8df9d0b,38,48),(0x1825540553acbf9537a,39,39),(0x1f86063cbfd31e0baaab,39,55),(0x2f77ee307ba33993cf3d,39,58),(0x182b5267744fc273fa03,40,48),(0x1f5739ab7ae120f65158,42,56),(0x11c747201ee045983535,42,59),(0x60560b9b9dc8200945e1,43,43),(0x7a2f6b975e23c055a7d7,46,46),(0x711daf16e6d00cbbad6,48,48),(0xf8beecfb435410f45be9,49,58),(0x4a2f5a282d32884a19a1d,50,53),(0x45ff56be094b67acd3ab9,52,53)]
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
theorem conclusion : AffineWireTree.Solves t6200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6200

namespace W113Vega13.C00.N6202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,41037,0x110101010002,[.raw 2 0x35dddff 8 0x136020139020304]⟩,⟨2,12880,0x1001010100112,[.raw 2 0x1f777d7 8 0x139020136020304]⟩,⟨2,63526,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0x2c903,0x120101010001,[.raw 2 0x37dddfd 23 0x136020a3a0a380535052f021604140211020e0a031e13]⟩,⟨2,0x20f4b,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602030401380137012f06]⟩,⟨2,62904,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a0132012c06]⟩,⟨2,10442,0x1011011200011,[.raw 2 0x1d75ff5 10 0x13a0132012c06012b02]⟩,⟨2,31227,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,5746,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,92652,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,52703,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,7819,0x1010210100100,[.raw 2 0x1df77df 8 0x137020134020104]⟩,⟨2,31258,0x1101001020011,[.raw 2 0x177dff5 23 0x12f020a3b0a380536053305300a240620021802170f13]⟩,⟨2,59803,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020138022404]⟩,⟨2,0x2db4d,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,23269,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6202.length) := [(429,0,0),(789,0,1),(759,0,2),(786,0,3),(836,0,4),(759,0,5),(805,0,6),(682,0,7),(904,0,8),(788,0,9),(829,0,10),(769,0,11),(740,0,12),(386,1,1),(844,1,2),(805,1,3),(869,1,4),(760,1,5),(744,1,6),(803,1,7),(731,1,8),(727,1,9),(692,1,10),(806,1,11),(685,1,12),(438,2,2),(779,2,3),(847,2,4),(694,2,5),(819,2,6),(819,2,7),(753,2,8),(793,2,9),(652,2,10),(850,2,11),(689,2,12),(0x1f67e2,2,35),(0x264efa,2,48),(377,3,3),(784,3,4),(793,3,5),(809,3,6),(782,3,7),(776,3,8),(802,3,9),(767,3,10),(779,3,11),(792,3,12),(0x72e0f,3,51),(0x10a47f,3,58),(0x282f34,3,59),(401,4,4),(785,4,5),(783,4,6),(728,4,7),(834,4,8),(788,4,9),(855,4,10),(745,4,11),(712,4,12),(404,5,5),(800,5,6),(773,5,7),(830,5,8),(800,5,9),(818,5,10),(782,5,11),(853,5,12),(374,6,6),(790,6,7),(746,6,8),(742,6,9),(758,6,10),(770,6,11),(817,6,12),(0x21c73,6,24),(0xb85ef,6,27),(0x1c9322,6,51),(0x75535,6,55),(0x22b030,6,56),(0x19494,6,59),(425,7,7),(753,7,8),(797,7,9),(745,7,10),(853,7,11),(802,7,12),(375,8,8),(761,8,9),(789,8,10),(723,8,11),(805,8,12),(382,9,9),(785,9,10),(795,9,11),(797,9,12),(420,10,10),(740,10,11),(859,10,12),(394,11,11),(783,11,12),(449,12,12),(4921,14,48),(36546,15,58),(0x31726,18,52),(0x74eb8,18,58),(0x73486,18,59),(87044,19,52),(0x3e89e,20,36),(26489,20,39),(54655,21,46),(67829,22,46),(77627,22,58),(69199,23,58),(0x2b9ef,23,59),(0xe9ec0,24,36),(57578,24,52),(0x3d70a,25,52),(42747,25,59),(0x3dec6,28,52),(0x5e2b8,29,36),(3684,29,39),(0x437f5,29,46),(97800,29,52),(5513,29,54),(0x3e95d,29,55),(0x1d231,29,59),(0x374f3,31,47),(0x3ad1d,31,59),(0x11973e,32,35),(0x332d2c,32,36),(0x1d692,32,47),(0x1154d7,32,52),(0xbfe24,33,35),(0x30cb1,33,36),(44941,33,39),(30634,33,46),(0x36c15,33,47),(0x4b26f,33,48),(0x87c70,33,52),(0x61246,33,54),(0x3e390,33,59),(0x45fa77,35,50),(0xd61a3,35,56),(0x98bfc,36,46),(0x6135c,36,47),(0x15ad36,36,50),(0x1e291f,36,59),(0x18ba6,39,50),(0xf75ac,43,47),(0x6ad9b,45,58),(0xba912,46,46),(0x8d8de,46,54),(0x8653a,47,47),(0x1422fc,48,58),(0x2f9e6,49,54),(0x127e0b,50,54),(0x1b0450,50,59),(0xfb85f,52,53),(0x99a16,54,54),(0xcb58c,54,58),(0xeb86a,54,59),(0x29a7b,55,56),(0x5d5a0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12328,![4,-2,2,0,-2,0,0,0,-3,1,2,1,-1]),(202,![7,-22,-40,0,-5,19,0,-11,13,7,30,-16,30])]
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
theorem conclusion : AffineWireTree.Solves t6202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6202

namespace W113Vega13.C00.N6203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf2f85f6,0x120101010001,[.raw 2 0x37dddfd 23 0x136020a3a0a380535052f021604140211020e0a031e13]⟩,⟨2,0x6d1bea0,0x120101011001,[.raw 2 0x37ddd7d 12 0x13602030401380137012f06]⟩,⟨2,0x4557ed5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb616f5,0x1001010101112,[.raw 2 0x1f77757 8 0x139020304013602]⟩,⟨2,0x2b1e2c3,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x3c642c2,0x1001010210001,[.raw 2 0x1f77dfd 8 0x12d02013b020104]⟩,⟨2,0x1b77f7a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5b4d590,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x4363177,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a0132012c06]⟩,⟨2,0x16d4e25,0x1011011200011,[.raw 2 0x1d75ff5 10 0x13a0132012c06012b02]⟩,⟨2,0x15ec69f,0x10110121100,[.raw 2 0x3dd775f 19 0xa3a0a381436052b021f021906180f0f012f02]⟩,⟨2,0x16a7543,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x4e7417,0x12110101100,[.raw 2 0x3dd775f 10 0x1380137013406012f02]⟩,⟨2,0x7b15f4e,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x160fa7c,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0xdbebb2,0x110101201110,[.raw 2 0x35ddf57 8 0x13b020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6203.length) := [(73694,0,0),(0x2503b,0,1),(0x24c18,0,2),(0x24a47,0,3),(0x24361,0,4),(0x24a0b,0,5),(0x25102,0,6),(0x24b3b,0,7),(0x251c1,0,8),(0x2517a,0,9),(0x2463d,0,10),(0x24c92,0,11),(0x24b4d,0,12),(0x112760ea,0,47),(74228,1,1),(0x24801,1,2),(0x24ba4,1,3),(0x24fd2,1,4),(0x24e6a,1,5),(0x244e1,1,6),(0x24b6e,1,7),(0x246e2,1,8),(0x2489d,1,9),(0x24cbc,1,10),(0x245eb,1,11),(0x24940,1,12),(74848,2,2),(0x2490b,2,3),(0x24f1d,2,4),(0x24fd2,2,5),(0x24c12,2,6),(0x248e7,2,7),(0x24760,2,8),(0x24736,2,9),(0x24b0b,2,10),(0x2481a,2,11),(0x2484d,2,12),(0x71dd8891,2,47),(75270,3,3),(0x24bc0,3,4),(0x24a23,3,5),(0x24951,3,6),(0x249f2,3,7),(0x24c53,3,8),(0x248e1,3,9),(0x24abe,3,10),(0x249d5,3,11),(0x24ca6,3,12),(0x8aa9315c,3,52),(73685,4,4),(0x24511,4,5),(0x24db7,4,6),(0x24d62,4,7),(0x24f6d,4,8),(0x2543d,4,9),(0x247e6,4,10),(0x24f97,4,11),(0x24b6a,4,12),(73924,5,5),(0x24c40,5,6),(0x24de2,5,7),(0x24d88,5,8),(0x24b57,5,9),(0x24b2d,5,10),(0x24e84,5,11),(0x249ca,5,12),(74785,6,6),(0x24add,6,7),(0x242bb,6,8),(0x2498f,6,9),(0x24d0b,6,10),(0x24a72,6,11),(0x2477b,6,12),(74408,7,7),(0x24649,7,8),(0x24936,7,9),(0x24ae0,7,10),(0x24cdb,7,11),(0x24ca8,7,12),(74098,8,8),(0x24932,8,9),(0x24d80,8,10),(0x24bad,8,11),(0x24dc1,8,12),(73494,9,9),(0x24d92,9,10),(0x2467f,9,11),(0x249c2,9,12),(74738,10,10),(0x24b01,10,11),(0x24b78,10,12),(74231,11,11),(0x2474d,11,12),(75262,12,12),(0x13f6272e,12,58),(0xfebdf1b,20,58),(0x2bd774b2,22,46),(0x247b7014,24,35),(0x5a1605eb,24,36),(0x8c4b7b5,24,44),(0xc771b01,24,52),(0x479618a,25,46),(0x3bf0ee4,25,52),(0x1bd25f3f,29,46),(0x1481fc07,29,52),(0x974127,32,35),(0x9aa17e17,32,36),(0xb56c35,32,48),(0x26e8c531,32,52),(0x278a18d2,33,35),(0x2d10835,33,39),(0xae6a278,33,45),(0x17f9d0eb,33,48),(0xfb02d7f,33,52),(0x1f96777d,33,54),(0x17534197,35,47),(0x5967c181,35,50),(0x2f0d6214,36,46),(0x77de930b,36,47),(0x3080900a,36,52),(0x66cbc2a,36,53),(0x52779585,36,56),(0x40f7b33,39,50),(0x7fe948,39,56),(0x24ac640,39,58),(0x25a5be0a,43,47),(0x4d829bb3,43,52),(0x21abe60e,44,46),(0xb4848bb,44,50),(0x368138e,44,59),(0x2f14a87,45,46),(0x1de85b1a,45,58),(0x10900f16,46,46),(0xad4a6c3,46,48),(0x339475,46,50),(0x360f56db,46,52),(0x2f166a40,46,54),(0x1723ed55,47,51),(0x491ca614,47,52),(0x10f6f4df,47,54),(0xe413e02,47,59),(0x804ee06,48,50),(0x344ff053,48,58),(0x4882d689,48,59),(0x216914b4,50,52),(0xb7a7242,50,53),(0x1461db7c,50,54),(0xca435f6,51,58),(0x4a5ed5eb,52,53),(0x6b322e90,52,58),(0x2dfc3297,53,59),(0x9c4743e,54,54),(0x86fcf340,56,59),(0x143cd3cf,57,58),(0xec020f2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd79ac,![40,-16,-12,12,20,8,-29,-6,-26,-20,15,-6,2]),(0x1ca58,![8,-21,33,0,-8,-3,12,11,-40,21,3,11,-19]),(0xd69af,![1,27,1,0,0,-2,-1,-39,-26,-1,0,40,26]),(41763,![2,14,32,12,-37,-40,-3,20,7,22,-7,21,5]),(0xc08af,![12,-12,27,-24,6,-1,13,7,-28,-5,0,7,-40]),(0x278ea,![33,-1,6,24,16,-9,-40,0,-21,-13,-2,-1,4]),(0xe4629,![8,14,-2,-10,9,-29,10,3,22,-40,16,0,-2]),(0x54ecc,![27,-31,11,-2,12,3,-18,0,-40,6,15,3,-11]),(0xd8ec8,![4,9,17,5,-40,-35,-17,20,1,40,3,18,-1]),(0x9979d,![15,-4,40,-1,-12,-32,-6,16,-29,9,6,23,-26]),(0xaf98a,![37,-12,-2,-2,40,2,-21,1,-16,-40,-1,-17,-6])]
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
theorem conclusion : AffineWireTree.Solves t6203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6203

namespace W113Vega13.C00.N6205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,70178,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370201360132013006]⟩,⟨2,0x1ccc0,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013602]⟩,⟨2,4115,0x1001010100112,[.raw 2 0x1f777d7 10 0x1360132013006013702]⟩,⟨2,36902,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013702]⟩,⟨2,0x1c867,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,34142,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013602]⟩,⟨2,0x2dbef,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,27884,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x2cc37,0x110020000111,[.raw 2 0x35fffd5 14 0x13002013601350134022402060a]⟩,⟨2,40467,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,94914,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,9350,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,2699,0x1001120111000,[.raw 2 0x1f5f57f 14 0x136013501340224080130020604]⟩,⟨2,25405,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370136013206]⟩,⟨2,22186,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,26242,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6205.length) := [(5087,0,0),(11166,0,1),(11108,0,2),(9832,0,3),(10595,0,4),(10674,0,5),(11313,0,6),(10728,0,7),(11528,0,8),(11522,0,9),(10534,0,10),(11147,0,11),(10708,0,12),(5333,1,1),(10532,1,2),(11278,1,3),(10863,1,4),(10822,1,5),(10511,1,6),(11132,1,7),(10814,1,8),(10916,1,9),(11324,1,10),(10643,1,11),(11164,1,12),(5018,2,2),(11243,2,3),(10534,2,4),(10580,2,5),(10185,2,6),(11341,2,7),(11198,2,8),(11272,2,9),(11905,2,10),(10446,2,11),(11361,2,12),(0x42aaba,2,35),(0x2bd222,2,36),(93576,2,39),(47653,2,44),(4926,3,3),(10427,3,4),(10401,3,5),(11353,3,6),(10618,3,7),(11615,3,8),(11545,3,9),(10543,3,10),(11482,3,11),(11000,3,12),(17547,3,24),(0x1e0fb6,3,45),(0xb95e7,3,47),(0x1aa053,3,48),(0x4773e,3,51),(0x3a9866,3,54),(0x4d70d,3,55),(5254,4,4),(10838,4,5),(10802,4,6),(11123,4,7),(11501,4,8),(11499,4,9),(11144,4,10),(10637,4,11),(10789,4,12),(5602,5,5),(10747,5,6),(11110,5,7),(11265,5,8),(11233,5,9),(10685,5,10),(10546,5,11),(10236,5,12),(5148,6,6),(11283,6,7),(11070,6,8),(11004,6,9),(11693,6,10),(10402,6,11),(11095,6,12),(0x3e352,6,29),(0x9a6f5,6,46),(5322,7,7),(10693,7,8),(10692,7,9),(10241,7,10),(11140,7,11),(10504,7,12),(5034,8,8),(10008,8,9),(10589,8,10),(11021,8,11),(10779,8,12),(5035,9,9),(10517,9,10),(10955,9,11),(10788,9,12),(5009,10,10),(11773,10,11),(11003,10,12),(5348,11,11),(11444,11,12),(5866,12,12),(29393,12,48),(183,21,39),(38173,21,46),(0x6a897,22,36),(6373,22,39),(0x4efd1,22,55),(73263,24,25),(0x6f819,24,35),(0x13504e,24,36),(0x38ea8,24,54),(0x1b09b,25,51),(0x3c0a7,26,36),(0x2dd55,29,46),(0x2779a,29,52),(32688,31,53),(0xca93f,32,36),(0x406a7,32,48),(0x54257,32,52),(0x1db7d,33,35),(0x104470,33,36),(47381,33,39),(4323,33,40),(0x3f63f,33,45),(0x7b8a6,33,52),(0xaa2c2,35,43),(0x15dbcf,35,50),(67045,36,43),(87744,36,45),(0x128cf5,36,47),(0x4b2d5,36,51),(10117,36,53),(15426,39,46),(7078,39,48),(9285,39,50),(0x30115,43,47),(0x2fcb8,43,50),(0x2c0b0,43,52),(0x41330,44,46),(0x5a1ce,44,51),(0x85255,45,55),(0x335f7,46,50),(0x31683,46,51),(0x97219,46,52),(0x94590,47,47),(0x1b04f6,47,48),(0x48848,47,52),(0x297f7,47,54),(0x110a59,48,48),(0x563d3,48,53),(397,48,54),(0xb628e,50,53),(0x7a767,51,53),(0x6f362,51,55),(0xaead1,52,53),(31096,52,54),(0x18af7c,53,54),(0xb49ab,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4891,![0,1,1,1,-1,-3,0,-1,0,0,2,2,4]),(735,![3,-6,-12,-12,8,29,-3,11,3,3,-17,-19,-40]),(846,![29,-1,19,32,27,16,8,-11,-40,-40,-15,6,-2]),(22,![27,-19,-34,33,-3,1,-31,20,-1,-1,40,-27,9]),(0x2a78f,![4,0,-4,-3,4,-4,4,0,0,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t6205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6205

namespace W113Vega13.C00.N6206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc3b272b,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x6d69063,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201310224020306]⟩,⟨2,0x92c9355,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020131022404]⟩,⟨2,0xee4015,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x73a3d7,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x6ca48c2,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0xa6f884,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x1297c6a,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x3d674e6,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013702]⟩,⟨2,0x29b7b89,0x110101211001,[.raw 2 0x35ddd7d 12 0x13402240223020a08013702]⟩,⟨2,0xc85b34,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x370d94,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x892ee71,0x110020000111,[.raw 2 0x35fffd5 14 0x13002013601350134022402060a]⟩,⟨2,0x237d433,0x110021000111,[.raw 2 0x35fdfd5 14 0x130020604013601350134022408]⟩,⟨2,0x101862c,0x1001120111000,[.raw 2 0x1f5f57f 14 0x136013501340224080130020604]⟩,⟨2,0x2223b7a,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6206.length) := [(0x819b3,0,0),(0x10307d,0,1),(0x102fc2,0,2),(0x10312c,0,3),(0x103045,0,4),(0x102e87,0,5),(0x1030c9,0,6),(0x102fb7,0,7),(0x1029e6,0,8),(0x102d96,0,9),(0x103123,0,10),(0x10318e,0,11),(0x102e7c,0,12),(0x81910,1,1),(0x103033,1,2),(0x102fe7,1,3),(0x102f4c,1,4),(0x102cd2,1,5),(0x103154,1,6),(0x102e62,1,7),(0x102bb9,1,8),(0x102fcb,1,9),(0x1030d8,1,10),(0x10322f,1,11),(0x10302d,1,12),(0x8194b,2,2),(0x23614611,2,3),(0x102dff,2,4),(0x102f77,2,5),(0x102f29,2,6),(0x102f11,2,7),(0x102ba4,2,8),(0x102c22,2,9),(0x10332d,2,10),(0x103256,2,11),(0x102ea8,2,12),(0x7bc47a3d,2,35),(0x31201b137,2,36),(0x42df57f0,2,44),(0x81ed3,3,3),(0x103132,3,4),(0x103095,3,5),(0x102deb,3,6),(0x102eb8,3,7),(0x102bf3,3,8),(0x102b6e,3,9),(0x102f29,3,10),(0x102fda,3,11),(0x1030a3,3,12),(0x3e8a0ed7,3,24),(0xe4e4e50,3,32),(0x400e381f,3,45),(0x4ca85473,3,46),(0x5b4c8065,3,50),(0x386f253d,3,51),(0x8190c,4,4),(0x102e48,4,5),(0x103142,4,6),(0x102e62,4,7),(0x103078,4,8),(0x102f92,4,9),(0x102dd4,4,10),(0x102f1d,4,11),(0x102fc3,4,12),(0x81a5a,5,5),(0x102b21,5,6),(0x1031af,5,7),(0x103121,5,8),(0x102eed,5,9),(0x102d4c,5,10),(0x102b0c,5,11),(0x102fea,5,12),(0x81a38,6,6),(0x102d94,6,7),(0x102c83,6,8),(0x102faa,6,9),(0x103194,6,10),(0x103361,6,11),(0x102e47,6,12),(0x1bdd66c0,6,46),(0x3dbc40e3,6,47),(0x263e3066,6,52),(0x81a10,7,7),(0x102eac,7,8),(0x103035,7,9),(0x102ec6,7,10),(0x102abb,7,11),(0x102e0d,7,12),(0x81eea,8,8),(0x1033ba,8,9),(0x10286a,8,10),(0x1028f2,8,11),(0x10309b,8,12),(0x81aa7,9,9),(0x102ac8,9,10),(0x102b9b,9,11),(0x1030fe,9,12),(0x81b6f,10,10),(0x103603,10,11),(0x102cef,10,12),(0x81ceb,11,11),(0x102ed4,11,12),(0x819bf,12,12),(0x6a0973c,12,48),(0x51154d,14,48),(0xabc9e6f,22,35),(0xba77fe,22,39),(0x4edda4,22,40),(0x5ee203,22,53),(0x5c19082b,24,35),(0x36357e,24,36),(0xf8fcdeb,25,51),(0xc8c81e3,29,46),(0xef38272,29,51),(0xcfa6eb5,29,52),(0x132089fb,32,36),(0x6ef14ae,32,48),(0x506a02a,32,52),(0xe3350e0,33,36),(0x1900a35,33,39),(0x169768e,33,40),(0x6f88947,33,47),(0x16c78fbc,35,45),(0xddc51ee,35,46),(0x375552c5,35,48),(0x4108a458,35,52),(0x4e440706,36,45),(0x2502d35,36,46),(0x124bcdfd,36,50),(0x2346f883,36,51),(0x82bb2ea9,36,52),(0xdb9a6fa,36,53),(0x5f1177,39,45),(0x12ee949,39,46),(0x340410,39,50),(0xa7f4c,40,46),(0xccfae,40,50),(0x5a591b3,43,51),(0x39a7046,44,45),(0x9c63b,44,46),(0xab0017d,45,53),(0x2f1a1e34,46,47),(0x1be671d5,46,50),(0x174c8f5,46,53),(0x53fc2467,47,48),(0xc9fe47f,47,49),(0x32bc882d,47,52),(0x1abb9bb4,49,52),(0xa00fe1a,50,52),(0x4b961904,50,53),(0x2401ad16,51,53),(0x37c4ccb3,51,54),(0x30767c2c,52,53),(0xa56b23c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x874f1,![12,12,17,25,12,-18,24,-4,-40,-27,28,24,-6]),(11728,![7,4,12,-40,-17,-2,-8,-7,14,-27,11,19,-10]),(0x4b405,![26,17,-23,-40,12,-14,17,-4,-27,24,-14,7,27]),(0x193e51,![2,-9,-15,-1,9,8,-1,24,15,14,-22,-40,-11]),(0x383bef,![12,2,-10,8,5,-40,-7,22,13,-7,24,1,-3]),(0x207cb3,![16,-6,-1,40,10,7,-14,-11,6,-17,-13,3,1]),(0x52613,![7,21,13,20,-25,5,-20,28,-40,12,2,-12,12]),(0x137b0e3,![2,1,-2,0,1,-4,-4,0,2,-3,3,2,4]),(0x168083,![22,1,8,-4,-7,0,6,10,-40,-15,26,18,-23]),(82656,![5,-14,7,38,-2,40,-31,16,-16,-20,-4,-24,18]),(0x20c2a,![9,15,-6,40,11,-15,16,-12,-14,10,-10,10,9])]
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
theorem conclusion : AffineWireTree.Solves t6206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6206

namespace W113Vega13.C00.N6211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x202ea,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x2cfad,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,95714,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,64612,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,70039,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x345d1,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370133013206]⟩,⟨2,0x1c6fb,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,6635,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x1c12a,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,1003,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6211.length) := [(11147,0,0),(22238,0,1),(22301,0,2),(22289,0,3),(22265,0,4),(22360,0,5),(22329,0,6),(22359,0,7),(22302,0,8),(22307,0,9),(22397,0,10),(22310,0,11),(22386,0,12),(11155,1,1),(22309,1,2),(22345,1,3),(22281,1,4),(22398,1,5),(22231,1,6),(22357,1,7),(22365,1,8),(22362,1,9),(22287,1,10),(22244,1,11),(22352,1,12),(11206,2,2),(22332,2,3),(22314,2,4),(22231,2,5),(22293,2,6),(22334,2,7),(22321,2,8),(22286,2,9),(22226,2,10),(22277,2,11),(22351,2,12),(11144,3,3),(22324,3,4),(22277,3,5),(22305,3,6),(22274,3,7),(22277,3,8),(22292,3,9),(22282,3,10),(22311,3,11),(22267,3,12),(72168,3,35),(11158,4,4),(22375,4,5),(22256,4,6),(22280,4,7),(22346,4,8),(22297,4,9),(22322,4,10),(22261,4,11),(22249,4,12),(11157,5,5),(22234,5,6),(22259,5,7),(22276,5,8),(22325,5,9),(22283,5,10),(22248,5,11),(22178,5,12),(11240,6,6),(22315,6,7),(22282,6,8),(22301,6,9),(22396,6,10),(22461,6,11),(22382,6,12),(0x1c8cbb,6,29),(65787,6,39),(0x1edfa,6,44),(0x76b91,6,46),(11160,7,7),(22272,7,8),(22287,7,9),(22296,7,10),(22317,7,11),(22327,7,12),(11137,8,8),(22310,8,9),(22268,8,10),(22294,8,11),(22268,8,12),(11181,9,9),(22269,9,10),(22275,9,11),(22321,9,12),(11164,10,10),(22371,10,11),(22313,10,12),(11231,11,11),(22378,11,12),(11163,12,12),(0x2d54e6,12,54),(25594,14,36),(0x79e1e,15,36),(0x40b98,15,55),(0xabc73,16,36),(0x31e77,17,36),(7078,17,52),(0x3b35c,17,55),(0x3e431,18,55),(0x91287,20,53),(3836,20,54),(0x5bedc,22,36),(93999,23,52),(0x1fea2,23,53),(10800,24,40),(0x1ac42,24,45),(0x26389,24,47),(31796,24,48),(0xa11e1,24,52),(0x42297,24,54),(75529,24,56),(0xdd84b,25,51),(0x4b09f,25,55),(0x443fc,27,36),(0x44636,27,52),(0x197626,28,36),(65370,28,53),(0x4df92,29,35),(0x101ef4,29,36),(0x36e21,29,43),(0x67ff6,29,45),(0x45321,29,53),(5745,29,54),(61268,30,52),(0x9fd02,30,55),(0x104d2d,31,52),(0x71f94,31,53),(0x3f235,31,55),(0x1fbf2,33,36),(15289,33,54),(0x324345,35,52),(32173,36,38),(4203,36,40),(0x2e0284,36,51),(1488,38,52),(11705,39,47),(19972,39,50),(56242,40,53),(0x1b4054,43,51),(0x19f460,43,52),(53892,43,54),(0x3a9bd,43,55),(0x192363,44,50),(0x228287,44,53),(0xd6e8d,45,51),(0x14d5a0,45,55),(0x3da14,46,46),(0x1aad7,46,47),(0x25756,46,49),(0x104f76,46,50),(0xa3630,46,56),(75804,47,47),(0x1eecbe,47,48),(0x10b981,47,54),(0x76d90,48,53),(0x5988c,48,56),(75852,50,51),(0x15ff57,50,54),(0x179652,51,53),(85596,52,54),(0x22e7f,53,53),(0x3e0be,54,56),(0xf85c2,55,55),(0x1f1d6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77638,![2,-3,-4,0,3,2,1,2,-3,-3,4,-1,-2]),(456,![13,-16,24,-5,-20,-38,40,12,-15,-15,16,33,30])]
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
theorem conclusion : AffineWireTree.Solves t6211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6211

namespace W113Vega13.C00.N6212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x91a85e175966fa9317ab8,0x210010000111,[.raw 2 0x3df7fd5 12 0x1300201380133012f020908]⟩,⟨2,0xc2dc3287ae16ad4fbb1a,0x110020000111,[.raw 2 0x35fffd5 28 0x130027d381935193319327d2e0128012703260a1814171e1401c817]⟩,⟨2,0x6fa91385e133d29f2f826,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0xd6d61c9d30c363a4b29e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x7797b05f4c00a51c7134,0x1011011200011,[.raw 2 0x1d75ff5 17 0x13601340132012c020a0206020d012b02]⟩,⟨2,0x4847c885a303ead271d6c,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1340209040138020004]⟩,⟨2,0x5389323b4db6349e7b522,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x4a1893f233fec4e2cfdb0,0x110010000112,[.raw 2 0x35f7fd7 10 0x1300201370133013206]⟩,⟨2,0x24a2ddd53f06fbbe5c60,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c020133012f012b06]⟩,⟨2,0x223808ce40e356c2d9c6,0x1011010002111,[.raw 2 0x1d77fd5 10 0x1350133012f06013802]⟩,⟨2,0x54fa006730efff648704c,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1434142d052b012a04210220081d021a041810160215040e3c19013802]⟩,⟨2,0x280dd881652570c26a9ee,0x10110101120,[.raw 2 0x3dd775f 34 0x1c83801f03501af341432142d142b012a028424181e1a1d12182214029819012f02]⟩,⟨2,0x63fc61d1ba7f123eb0ef,0x210110101100,[.raw 2 0x3dd775f 27 0x4b3832354b334b30192d322b012a0128022701260a1d7d17012f02]⟩,⟨2,0x4332f01f34b25a8e1c6b,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x5ad3b08c6a5c9f519c18,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x121dd8325ae7996d8e5c0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x2cc01177f83a5c96e3256,0x1101001010021,[.raw 2 0x177ddfd 34 0x12f0201c83801f03501af341432142d142b012a028424181e1a1d12182214029819]⟩,⟨2,0x1d2394a51178fa4237a6e,0x11010101120,[.raw 2 0x3d7775f 14 0x13801350134020908012f022404]⟩,⟨2,0x8022c3ec51f32ca386ac,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x938b554f13f1882bd436,0x1001010201011,[.raw 2 0x1f77f75 21 0x1360205380534053205300420021d0218020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6212.length) := [(0x1b98956fc574fee9d3c30,2,39),(0x46efa1a6717b87f5ca7e0,13,33),(0x930c6bb91fd78dbac6c92,13,46),(0x553307dc00f6240ab0fef,13,47),(0xd78e0d62007c7b5d65ce0,13,53),(0x371ef6843daf0e1da9248,14,29),(0x9ee55d79db6bdcfdf5406,14,46),(0x16952ab21c20a2da118144,15,36),(0x84ed63128c2bbc705bac8,15,52),(0xfa5d46fd63ccebb6afb94,16,47),(0x2f009e4ac4b66313ebde8,16,53),(0x7c40d8c8901b81819c10,17,39),(0xd73b49997f81f3c9a3d22,17,56),(0x932a5f51289dfd13ce17c,18,54),(0x65733a62b63a7734457c9,19,47),(0xbe1914bfe2fb7c392840c,20,36),(0x2ee721e51277317ce6ce,20,52),(0x8036bd1304daf223c4be0,20,53),(0x1325143d8afdfb5cf9e10,21,29),(0x624436e82e2749c1cdd86,21,46),(0xa44b7f5d6e6e61e17a962,21,52),(0x1fd3529ddcfa6ecf7f5dfc,22,36),(0x15ffbbfb18b380283c6ae,22,53),(0x16607775b4549c2246d4aa,24,50),(0x142c9d651ae1386bd2f202,24,52),(0x61d60e4b8d0e10afec224,24,54),(0x1952f481699ba0875ce090,24,55),(0xa71e3b0864e34fcb4b6c4,25,53),(0x103066d6ebcc765644359c,26,36),(0x1812675dd2525db7ff789a,26,52),(0xee812ba9ffcc9217a34c4,26,53),(0xec4c73d7d6e5cb0fadd06,27,52),(0x1ef74e8973be7a37fefc0,29,29),(0x21b4427658b5e30b66a40,29,32),(0xbe4c0e5eec4dd28cfa044,29,46),(0xd3112f2043aa050c81f64,29,50),(0x6b7ffb5203ea40b0b4fba,30,52),(0x1c387f6b12c6c66c03d8a6,30,53),(0x6baef72fc5bf9e387a722,31,53),(0x295b8884b6bf054daa050,32,45),(0xd2a0dfca58de818270a7c,32,48),(0x31098310265e50606a6eb0,32,56),(0xcfe2a320479630931f5b4,33,36),(0x984b675703d027b8d344,33,46),(0xd86b7853cb21f057726e2,33,51),(0xd73d9db8aefdbffdabc90,33,53),(0x38891806c87769bd87c34,36,38),(0xd8aab70ed47e8c9fe25e,36,40),(0x50e88d77e67e9c17cc838,36,41),(0x2dea3bcbac8989e4a5406,36,42),(0x1b9c12c0908d9004f07a2,38,52),(0x518caa35986f583d990,39,39),(0x11857c97fc600a5addc,39,42),(0x5f0084719283b78000f2,39,43),(0x1722a54d7449b9a8879a,39,47),(0x177fb3992d7a88870b5a9,39,50),(0x1bf309353772fc5e1cbe5,39,53),(0x227c4d740524355074b12,40,45),(0x1759a1bfda018c4cce6d6,40,46),(0x2a6f3997bdbc84c0cd76,40,48),(0x34f4bba11e6d734dff02d,40,53),(0x6598be748f9dfa591f1f,41,52),(0x2bad9a75d40c508a5bb22,41,53),(0x176485b2c10f9388df4ad,42,56),(0xe06964ddc0b1cb27b873a,43,54),(0x14b4fa2fdf33121ebc31e,45,55),(0xe3ceb22eaa4754e68e54c,45,56),(0x1bba2e38ff99066848c224,47,47),(0x25388df581a53c058bb287,50,54),(0x38f2ffe444c36b9afbb08f,50,56),(0x99a9c701b84affb79a7a1,52,52),(0x36427c73b1c42c1a32d28,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6212

namespace W113Vega13.C00.N6213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8a94cb6,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1370135012f020608012b02]⟩,⟨2,0x965c321,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x26f2561,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x415971f,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1370135012f06012b020604]⟩,⟨2,0x1767364,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0xfba8637,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xe524d2,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x55c02b9,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x27a4f3a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x2d3160d,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x301fa8a,0x1001010201011,[.raw 2 0x1f77f75 17 0x13602053705300420021d021902110a0d]⟩,⟨2,0x1083407,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x23d48ab,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6213.length) := [(0xaeb83,0,0),(0x15d39d,0,1),(0x15d998,0,2),(0x15d9cb,0,3),(0x15d60e,0,4),(0x15d4bc,0,5),(0x15db0e,0,6),(0x15d2e7,0,7),(0x15dc7f,0,8),(0x15dc6e,0,9),(0x15d7d2,0,10),(0x15db6d,0,11),(0x15cecf,0,12),(0xae9b8,1,1),(0x15da09,1,2),(0x15d474,1,3),(0x15d9bd,1,4),(0x15d9ed,1,5),(0x15d57b,1,6),(0x15d8e2,1,7),(0x15d31b,1,8),(0x15d316,1,9),(0x15de8f,1,10),(0x15d772,1,11),(0x15d4fc,1,12),(0xae69e,2,2),(0x15d94c,2,3),(0x15d944,2,4),(0x15dce3,2,5),(0x15d856,2,6),(0x15dd79,2,7),(0x15d26c,2,8),(0x15d282,2,9),(0x15daa8,2,10),(0x15d161,2,11),(0x15dbb3,2,12),(0xaecba,3,3),(0x15d8f3,3,4),(0x15d25a,3,5),(0x1120a823,3,6),(0x15d302,3,7),(0x15db38,3,8),(0x15db41,3,9),(0x15d4ee,3,10),(0x15dbbf,3,11),(0x15d27e,3,12),(0x69d3c0f7,3,25),(0x9fabd2b4,3,35),(0x431443cb,3,36),(0x5884392d,3,43),(0x734a5c9,3,47),(0x43715830,3,48),(0xae881,4,4),(0x15d6e8,4,5),(0x15db2a,4,6),(0x15d3e3,4,7),(0x15ddeb,4,8),(0x15ddb4,4,9),(0x15d332,4,10),(0x15d8c5,4,11),(0x15d4c5,4,12),(0xaebf0,5,5),(0x15d224,5,6),(0x15d8e4,5,7),(0x15d447,5,8),(0x15d433,5,9),(0x15d5f4,5,10),(0x15d68b,5,11),(0x15de90,5,12),(0xaeb0a,6,6),(0x15d569,6,7),(0x15d857,6,8),(0x15d866,6,9),(0x15d4ee,6,10),(0x15da4d,6,11),(0x15d671,6,12),(0x377c7e82,6,29),(0x1518d7a,6,39),(0x44a4172c,6,44),(0x772cb7e7,6,52),(0xaeb86,7,7),(0x15d70d,7,8),(0x15d755,7,9),(0x15d74f,7,10),(0x15d75e,7,11),(0x15d9ae,7,12),(0xaeb45,8,8),(0x15d6ad,8,9),(0x15d939,8,10),(0x15d90a,8,11),(0x15d337,8,12),(0xaeb5c,9,9),(0x15d95e,9,10),(0x15d907,9,11),(0x15d32f,9,12),(0xae74a,10,10),(0x15d64f,10,11),(0x15e07d,10,12),(0x16efe715c,10,36),(0xaeb6c,11,11),(0x15d5a2,11,12),(0x2622cbee,11,36),(0xaeac5,12,12),(0x9524619e,12,46),(0x113cc418b,12,54),(0x22422b3b,13,53),(0x1656abf6,16,53),(0x413c86ca,18,36),(0xc63078b,20,53),(0x7a0e399,23,53),(0x1844991,24,46),(0x127a0526,24,47),(0x1f1eded7,24,52),(0xd42e9b1,24,53),(0x1215f1e0,24,54),(0x39655f4,25,29),(0x1e56e6a3,25,52),(0x73a3d01,28,36),(0x2342dca3,29,35),(0x4c473ce5,29,36),(0x13e3b007,29,43),(0x21382a7d,29,46),(0x4d5ce33,29,54),(0xd956953,30,53),(0x2d9c7d2,31,47),(0x29f39f44,31,52),(0x1946a14a,31,53),(0x230e19a,32,46),(0x412d33c,36,39),(0x22cb869,36,40),(0xb6ea0ffa,36,43),(0x2d449eee,36,48),(0x5d3c7834,36,51),(0x6e83c0a4,36,53),(0x56fb8b8,39,47),(0x1567109,39,50),(0x8ea7cd,39,52),(0x1a916a93,43,51),(0x966a49b7,43,52),(0x6078a30e,44,50),(0x1d0baf60,44,52),(0x95deb819,44,53),(0x11b8f1b7,45,46),(0x10a3418f,45,54),(0x1935962a,46,46),(0x57603d02,46,50),(0xfb96c8c,46,51),(0xf95dee4,46,53),(0x259486c4,46,55),(0x17662c75,47,47),(0xa01949ff,47,48),(0x195d7690,47,54),(0x206fb11d,48,50),(0x51809644,48,52),(0x3c70e2f3,50,54),(0xd9bc017,51,53),(0x290a8ba,52,54),(0x68234e5d,52,55),(0x24805804,53,53),(0x198b3c87,53,55),(0xab99e6e,54,54),(0x15dbe68d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9be792,![1,-2,-4,1,3,1,0,2,-3,-3,4,-1,-2]),(0x6695f,![12,-22,-40,13,34,13,3,20,-28,-28,40,-11,-15]),(0x80f82,![17,-14,28,-14,40,-37,-37,-4,-18,-18,-11,19,18]),(0x332aa96,![2,-4,-1,-4,0,0,-2,1,3,3,0,-3,0]),(0x5b31b,![30,30,-35,14,4,-5,-2,14,-1,-1,-33,-17,40]),(54536,![36,-20,-21,35,19,-35,22,-24,29,29,-17,23,-40])]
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
theorem conclusion : AffineWireTree.Solves t6213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6213

namespace W113Vega13.C00.N6218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa992e5814005669adbb3784,0x1010010001112,[.raw 2 0x1df7f57 10 0x13a020132012c012b06]⟩,⟨2,0x1f596a53f2ddd2ed2ff4172,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323a19384b37643501963401fa3201962c032807276424019623141902ac19012b02]⟩,⟨2,0x238896566137b20b2e55966,0x1211011000011,[.raw 2 0x1d75ff5 25 0x7d3a4b397d2f01c82c0229052808271e19320e03c213012b02]⟩,⟨2,0x4a107f4d68691a8ce68ff26,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b027d3a4b397d2f01c82c0229052808271e19320e03c213]⟩,⟨2,0xb160c4b9d51c663cc8061c4,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x5707767a2c1a7e489fbc10,0x110010001112,[.raw 2 0x35f7f57 10 0x13a012c012b06013202]⟩,⟨2,0x3e27c4ba516e7d2939076a0,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040136020104]⟩,⟨2,0x202e70b9fff9adc8e7781c4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x4711a7fe445f50441474c20,0x1001010120001,[.raw 2 0x1f777fd 29 0x12d02053a0538143714360a350a32052e0f2b01270a24021814011919]⟩,⟨2,0x2c619b0c01b7e97e3625328,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,0x33336b2bad60a072b0d589e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x2653885755eaebe29216562,0x1001010120011,[.raw 2 0x1f777f5 17 0x1e3801293c220a1a0c19550b0136020304]⟩,⟨2,0x5e5caf44d7e52e4ea0bda4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x3884a15b0f1a3a86a0f2082,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x3184568f62fff360a297672,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x132020134012c012b020308]⟩,⟨2,0x2c01e5f0642f52807b6c6c,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x13202013a012c012b06]⟩,⟨2,0x2fa4341e258b448671b2490,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6218.length) := [(0x267137e0054e85ebbae3916,3,40),(0x8378ce1c3da195bef916f3a,13,53),(0x43ae966048f4366499252d8,14,43),(0xda8fecf7b143274ae844644,14,47),(0x378ad8ccc065bb65b2169de,14,58),(0x6449bfd780fe13d52f2fdd2,17,43),(0xe3b8861144535e34eebd1d0,17,47),(0xbc4843790d24b38923b7ae,17,56),(0x4ff3db6b3dbeae14c123f90,17,58),(0x12efcca6bebb1d9b3fde4f44,18,36),(0x119b5babdc1ae472fa2464fc,18,56),(0x70f34dda5558122c4b6a80,19,39),(0x3e1839669e8ec526e132154,19,54),(0xd564217f8532bd974e8a44,20,53),(0x1771a58e5103141f323a4a0,20,55),(0x23aacda3b1fca86ad93b5bc,21,29),(0xad73ae486ce5cfc2e86ad8,21,39),(0x7e0fe8b741cb47f09fef9b2,21,44),(0x38e2c5344f3a6efbf123a78,21,48),(0x956f8a4a9c0db355516fe22,21,53),(0x876e685f8874238fef7ff6e,22,54),(0x202e826cfe43019aecafda72,22,56),(0x8a3cf250e5a7f7eb6d5c4c,23,23),(0xb6e3dad1c6d71219cb0260,23,40),(0xf51c1cda4cbd416fff994a8,23,56),(0x7fa9dc793f5259ad6bfc660,24,25),(0x22ac17ed459f7a1ab99f55e,24,56),(0x82be94c39f438f8b48141ce,24,58),(0x930b036e5e633d6d0f69380,25,29),(0x1e36ee5e49d8c22bae7d6a,25,39),(0xb4cada6eb03dba1d0a3902,25,40),(0x1eb400f1be1ba9224ea22ac,25,45),(0xaa253022476d58f55e214c0,25,50),(0x19eca51ec1e312a8b56b442,25,57),(0x18f80dde0716811278f521fe,26,52),(0x3000b69eec13759a45198f4,26,58),(0xa68f2a03a0b139002b7138a,27,52),(0x5ff31da73ffcfb135e3b260,28,32),(0x6d5f045d9415106d69f1af4,29,29),(0x206c23612db31dca12dc8e8,29,31),(0x48ebe0f8225ea88d5167e9c,29,44),(0xd91ac373e4fae77c427142e,30,50),(0xeec9bebbe50a475d26b45c6,30,52),(0x613e1c5d9f600c729ff6a8,31,39),(0x9e9ab9e6d3aabbc93ad3ee2,31,47),(0x1e546516970662fb9bbe0ce6,31,53),(0x207e5900dcb10fe8c1a22c0,32,32),(0xd55b33c139f15ba19afa7b0,33,58),(0x25ff2f3bcea9e65e6a72666,35,39),(0x1a0eecd33691b9d466ef3ee,36,40),(0x3c97ef54828553bd30cb83e,36,42),(0x24c6a0a676787b5b2c3042,38,43),(0x356a2008cf5bc80d94ba75e,38,53),(0x114da1647e6bfc3f1462621,38,55),(0x1ea313955ecc658d8ed207,39,39),(0x1b966a5a572744e49a5f6,39,42),(0x461c429e348b12606bfbfd2,39,43),(0x322bacc902aee053cca8559,39,50),(0x6b95f9c082e473bdf597cd,39,52),(0x1493b48465017469458381e,39,53),(0x2875908da0f944f8c3918e6,39,58),(0x99ed046714697c32b1074b,40,50),(0x535770e2b49098227f4489,41,53),(0x5c4bc9dc5700d1cd743f43,42,46),(0x162e87f0555935ac91919b8,42,54),(0x5cb81031018776a9016a31,42,55),(0x2fa73f5df69c14fa364de12,42,56),(0x1e02ddcf4cb99084bb2ed7f0,43,52),(0x30dd0f2d500b74500fb0d85c,43,57),(0x1bed6fdb8c06fc084b9df12f,44,50),(0x2b5344e8f0e04d55f4e3da4,46,57),(0x285e6d91fc126c7c6b84bdd9,47,47),(0xa1b7b209094aec04983b8b1,47,58),(0x3916b69e66a093f3bad6ae5,55,57),(0x26e07d0cf7bf3a3809316d7a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6218

namespace W113Vega13.C00.N6219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x298ef493236b5f231bd43ff2,0x210010001111,[.raw 2 0x3df7f55 12 0x130020304013a0133012f06]⟩,⟨2,0x34f05ae83d70e57522a7141a,0x1012010001111,[.raw 2 0x1df7f55 10 0x1350133012f06013a02]⟩,⟨2,0x1885b3e77bcd9b2cabb7cc9e,0x110020001111,[.raw 2 0x35fff55 12 0x130020304013a0133012e06]⟩,⟨2,0x5d3691dd3141c5ee189b5d6,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013a0133012e020308]⟩,⟨2,0xcd75d5d5b9738c2b5f640252,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013a0133012f020308]⟩,⟨2,0x1e524d61e2610b96063c2d90,0x110021000111,[.raw 2 0x35fdfd5 14 0x130020604013a01380133020308]⟩,⟨2,0x271ac758406116af17ad0d88,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x1b12a120ec09b1bd2fe8404e,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x66daf513c9dbf66bb932c88a,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x997c2143fb87cee119ba1b6c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x127549bd3125f8058065c77e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201340132012c020308]⟩,⟨2,0x2cdbf7ff4896878e7f64900a,0x100100121100,[.raw 2 0x37df75f 31 0x12b0219394b3732354b343233193201c82e01280426281d0a160a1501e119]⟩,⟨2,0xd56ab018c898473f13f4156,0x1010010200111,[.raw 2 0x1df7fd5 10 0x134020004013a020304]⟩,⟨2,0x6bfb719bc7b97f2e09af198,0x110101021110,[.raw 2 0x35ddf57 10 0x1360203020106012d02]⟩,⟨2,0x2f0ce840aefe61fdb80794f8,0x1001010121011,[.raw 2 0x1f77775 23 0x1e3819370a2b01272822061a02190a1704163213013602]⟩,⟨2,0x12e35f23d2d8f2e004a88ec2,0x1001010120011,[.raw 2 0x1f777f5 17 0x1e3801293c220a1a0c19550b0136020304]⟩,⟨2,0x38499e2696db78d8da94d768,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x132020134012c012b020308]⟩,⟨2,0xcef9d3070a3e5688c3c6da2,0x1010010200110,[.raw 2 0x1df7fd7 19 0x13402053a0535052b021f021c021904120f0f]⟩,⟨2,0x13eceb2daa11802782c0732c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x56c5b2e45fb709aef5743132,0x1101001010021,[.raw 2 0x177ddfd 14 0x12f02013a01350134022402030a]⟩,⟨2,0x4d1c333ab6de6b43022ec12,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13a013801330203080130020604]⟩,⟨2,0x430a089b3116a7420cc3cc1e,0x1020010100110,[.raw 2 0x1ff77d7 19 0x13402013a0139013601350132012c0603020f]⟩,⟨2,0x12fc664eb519430c1846fb96,0x1010010101120,[.raw 2 0x1df775f 14 0x134020304013a0135012f022408]⟩,⟨2,0x1e76ddca8dd96151c41cbbac,0x110001021011,[.raw 2 0x35fdf75 28 0x1370219384b361934192d192b042a01290a1d0a1a0a19501801c817]⟩,⟨2,0x27844cd48b00029ce2af1fe8,0x1001010121010,[.raw 2 0x1f77777 14 0x13a013801340403080136020004]⟩,⟨2,0x128fbe65a51d62c61f776d5e,0x1110100020001,[.raw 2 0x15dfffd 18 0x13902013a01350134012e012b020602030e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6219.length) := [(0x962ba336fe1cadc36c07830e,2,39),(0x2170a774207691603ead984a,14,54),(0x1ae24ecda21bf27a9e52c6798,14,56),(0x2d55b012191b185849ef3e3a,15,57),(0x6a6b3b4d923d9fb7c260df0e,16,52),(0x90d45e5b30efb324841a072,16,57),(0x170df36ed3f218a6c680bbd6,17,39),(0x12e4499fb680f4207cf72cf56,17,43),(0x4fd563246cb8bb550cf4e2a2,17,55),(0xc50d853d7da0590d66330e3e,17,57),(0x5ee402f87019a29d7c82b264,18,57),(0xc71bb931312fc24d1e829f4,20,52),(0x3b36eb7918450e36f7618de6,20,53),(0x589434a5486a0564c00e37e,21,39),(0x85adf3e9f7083d424a3ab454,21,58),(0x108792458c03910c95279cd5c,22,56),(0x669ead33bd695239d745868c,23,23),(0x248513f906eb7d47b40471e,23,46),(0xa4e4b1199197e9b4fe2a66c2,23,56),(0xe3d0d12e59724270171e9eb2,24,52),(0x28660b4e0b5c62c93ee228f4,25,25),(0xd1aa23b932d3e54682fdc4c,25,29),(0x1ba997798cba97669b75ab46,25,50),(0x2370236304df61f9363ffff54,26,52),(0xce89be9136e0d0dfbd861b80,26,56),(0xf370d3bd1587872ba80bc0a,26,57),(0x364c0d1571dba7ba0fca4668,27,53),(0x9e99ff901115a222e55e4e3c,29,46),(0xb1f65ce62f4b1f080cd78842,29,47),(0x1ef49904bca34edfdcbeb420,31,31),(0x401a49a4414f5ee8b8b1b9fc,31,48),(0x10b4b039d01bc33edb0e3deba,31,52),(0x25b4f04da3f6b86c537793d94,31,53),(0x549d2b5d9053aff7a33a7b8c,32,32),(0x11ab1b5f5e7e72b43780f7434,33,55),(0x15aed678b0c5ed78ae8b9c0c0,33,56),(0x5327d9893f5a6e92cea79bc,36,38),(0x4fb8e38a99c5c6011f19ef58,36,39),(0x1647accbd8db9e4dabc8e8ae,36,40),(0x877a59a1de4f09055856834e,36,41),(0x1db8021ab6a570c717bfe9e0,36,42),(0x16dbd17af43719965f108b4,38,50),(0x455c70bd4d22a66c1aa5363a,38,53),(0x2e041e86fa5fce8140f0f76e,38,55),(0x3009e4ebf023654cea2a2a,39,42),(0x1d2022039bc97117e6e106e5,39,47),(0x123856bf42e17dddd0ed4ae9,39,50),(0x1b7094e5615b0e3eda0c7206,39,52),(0x290a01d1dc28f8ff34f513be,39,53),(0x256ca19fca870c71c8d11ae4,40,50),(0x23064a3bbab3621979f4fb11,40,52),(0x1d872af337d938dff6fbf7f6,40,53),(0x1826721abfc237af69fad2d0,40,55),(0x4800e6e9a3b0d3b6db28293a,41,53),(0x1490af6d2ac802829c46557f,41,56),(0x1bb8f31d31d0168df1558d37,42,52),(0x254f165c2aa8780097746e21,42,54),(0x1fba72da3bff98d37eb2c616,42,55),(0xc0f04e2e4c1cc9370b4b8f,42,56),(0x108cf251ad6f0d9573df1b1e,42,58),(0xd0fa8f7c2ff356ea66368d5d,43,43),(0x16821ec487d1c79aea9ebda09,47,47),(0x2b6742c234863c37503ff0f50,50,58),(0x422c8efeb78c5145c45edbc5,51,51),(0x14f69ed4e6f91259580f68fbf,55,57),(0xea0f40b2256675fce04a915d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6219

namespace W113Vega13.C00.N6221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xda9b88166184fa46707c7b0,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x33ba7ac649f846ddf43480c,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x5fc866dffb6f85107bcb782,0x100100111200,[.raw 2 0x37df57f 31 0x12b0201963a323819367d354b32192f032702260a1d14150a11140e029319]⟩,⟨2,0x290566f8c2b0d1ee74d5e32,0x1010011000211,[.raw 2 0x1df5ff5 8 0x13a02012b020904]⟩,⟨2,0xbc3199920f2567e08388d2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x1937b4abbad8cc057ee075a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x4b1feea2055beba00ff5182,0x1010010200110,[.raw 2 0x1df7fd7 19 0x134020539052d052b021f021d021c04120f0f]⟩,⟨2,0x706827431cd7ec83520ae92,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,0x64fe7d8dcab0b655cbb0a72,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x22dd272187d83e5b13ea2f0,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0x75880ac72fa80dc82961fa,0x1001020111001,[.raw 2 0x1f7f57d 31 0x12d020304283946387d363730282c052701be24061f0c1e061b061901c317]⟩,⟨2,0x313ccfa970f14e45fce4594,0x101101210001,[.raw 2 0x375ddfd 12 0x132012c012b060134020304]⟩,⟨2,0x6fed51e7a59c121ec17cd16,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x3c550d87ba593107e6ab288,0x110121001110,[.raw 2 0x35ddf57 34 0x4b3901c8387d3701af36193532334b2b02280d276424641f141e0a1803901b012d02]⟩,⟨2,0x520055d1a79f438bfa63cd6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0xa598b5b91fe6d0f5e3400,0x1001110120100,[.raw 2 0x1f577df 28 0x19384b361934192d192b042a01290a1d0a1a0a19501801c817013702]⟩,⟨2,0x947df557f05c02f329b5c0,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0x11b7780b6be4bb85905b570,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x132020130020304]⟩,⟨2,0x9a2d41d68a9a66b783bb72,0x110001021011,[.raw 2 0x35fdf75 28 0x1370219384b361934192d192b042a01290a1d0a1a0a19501801c817]⟩,⟨2,0x3b4a98cb9352692bf4adae4,0x1001010121011,[.raw 2 0x1f77775 31 0x193950383237232b01282822061a0c190a170e160a140a120a107d1b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6221.length) := [(0x4a7553922894182e095b764,3,40),(0x17dd91c549d8d11f160b3d1a,13,53),(0x13acbc6807469f94f85811f0,14,43),(0x479e725b3d0f4927f1a38d8,15,43),(0x192bf522e51a242c2f69b14,15,55),(0x164df5f9af57b56585449814,16,36),(0x11a029c84b9d723cf079f64,16,51),(0x399afeb11ab125ba1c23310,16,52),(0x1185c899957683c3af0cd40,16,55),(0x138f3c524ad6de470898352a,16,58),(0x1539583a10e19f313fb23878,17,43),(0x69e0ebef2a933a7fc2803bc,17,48),(0x2b0019ac990d9522491355f4,18,36),(0x3af7ed6825c66f9e705137c,19,54),(0x17d01c32cba97c6afc6c084c,20,36),(0x10b7f42845ac9c0bceb86526,20,52),(0x3d7cdca240a09cf8d7c07a6,20,53),(0x6eaacfdaf09b168f812b71a,21,53),(0xb6bf5fd5b11bde687c9829c,21,56),(0x11030c94787286212a2a736e,21,57),(0x9759592775f4353f1daf952,22,48),(0x776bdf1ffa0c44cd6f0a46e,22,52),(0x1f19313f9be8a391b03d7a1c,22,56),(0x11f5c3a901b77d61bd643560,23,50),(0xc43f92e3189a279929db9d6,23,56),(0x2257fb0ef670309fe64b090,24,45),(0xd5bcdb42ef6e2eda775764a,24,56),(0x831509ab49d408be604fd5c,25,54),(0x8628d1c5bf375dbb1ad0fd2,27,54),(0xd18c4d9d6a4bf7f45bb47f2,27,58),(0x7ff01414765404c30856a80,28,54),(0x9d6cf84fb7f42b0211e96,28,57),(0x68d22bc377240ca797b2c80,29,54),(0x104bc83dc8e5fff00e9e65ba,29,57),(0x48b6f459e98deca1972dac4,29,58),(0xa0cfadb5533873e7cdac098,30,53),(0xbecedbbfca7447459b52b6c,31,47),(0xe2d80f06dec07d5eef89cce,31,53),(0x5b08aa54d59b84969ff9cca,31,55),(0x2bd91db019db2e8d9fe9dc4,32,32),(0x4feeb6deb53666c5f43fcec,32,43),(0x1fc5c0be7cfcd26e2626977a,33,48),(0x49bcb5a3dd41f5c9454cce2,36,39),(0x1960a07dcdce05af36193ee,36,40),(0xdd00aa868103282a3f9efe,36,41),(0xbbc59caffa2e8156382a1e,36,42),(0x1c5dfbabdb4c985c1644f2b,38,53),(0x22b2a73646026d6996e78e0,38,55),(0x1c18de05f734c09e779423,39,39),(0x2d589dad108bc1b735b8e9d,39,47),(0x1dc954d9c176036b4811348,39,50),(0x3b8bd97491dfe7662bc5d5,39,52),(0x39390ce835140f2dab80288,39,53),(0xef4c6ed1ba3eef67d3ca0f,39,57),(0xc9cbbbbd04e36070fab1de,39,58),(0x2fb612bd47be52a98f77ebe,40,50),(0x86789a34071518388f0f3d,40,53),(0x1b553a9ebaefd8ac254fe2a,40,55),(0xeaefd870550b4a05f85233,40,56),(0x195fd66ba28865272343d95,40,57),(0xd71fbcc60466e75ae447a2,41,54),(0x9fa4dc8c9c252156568e78,41,56),(0x9e809e6790c58bee0bc3ff,41,58),(0x19395a4450d97098cf7ff99,42,47),(0x149bd43e9de472103e3c6d,42,54),(0x619787d2d5d497973e11c,42,58),(0x538223f65ae3908035c0fe3a,44,50),(0x6ec62b6fac67100bf714fb35,47,47),(0x18440fb8f77e3da2519c7329,48,58),(0x697948117be2120b1b9dd64,50,57),(0x9d37ec1a6af4cd1a125dce8,52,52),(0xc0d1a7610cf38442c2cbd6b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6221

namespace W113Vega13.C00.N6222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x66562d39ba4bd93ac31616,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013a0133012f020608]⟩,⟨2,0x11dd72c2f4309194ce8e42,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1330130012f06013a020604]⟩,⟨2,0x5b3bb2b51f09358ea1786e,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xd8f0ff575fb7375735c52,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0x3bd18a64e56b35ee999604,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x2030dff33b2c43693d6b38,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x23848748a74e16b69be5bc,0x100100121100,[.raw 2 0x37df75f 32 0x12b02643864371936193519344b331932642e0128012703261e1d1e1501c81b]⟩,⟨2,0x22f83dc01a051829ed7ba4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x9500e608975f4e9296058,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1340132012c020308012b02]⟩,⟨2,0x26efc35b685edef0dab530,0x1001101210001,[.raw 2 0x1f5ddfd 37 0x1320201963a01963901af3764344b3301fa30192b0128022702260196230a18321003901b]⟩,⟨2,0xbc0dcdd95cc73ea193646,0x110121001110,[.raw 2 0x35ddf57 33 0x193a323901963864377d363233192b0927012632245a1f141e0a1802c51b012d02]⟩,⟨2,0x14267141360b501e3512a8,0x1001120111000,[.raw 2 0x1f5f57f 12 0x13a0133012e060130020604]⟩,⟨2,0x103dd5652ba109508911b6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0x5c77d96cf16f477b2c518,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩,⟨2,0x982bfde5b30773c4be740,0x1010010200110,[.raw 2 0x1df7fd7 19 0x134020539052d052b021f021d021c04120f0f]⟩,⟨2,0x3ca888e55e0a1b47be99ca,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,0x53dff3a6420b038b026076,0x1101001010021,[.raw 2 0x177ddfd 29 0x12f021e3a1439053728352334143364240420041e061d041902144619]⟩,⟨2,0x676064cbb6eef3df49e00,0x101101011021,[.raw 2 0x375dd7d 27 0xa3a0a39053805360a350f2f1e24021f041d041214031917013402]⟩,⟨2,0x27ddf5773401b746f5d61a,0x1001010121011,[.raw 2 0x1f77775 21 0x53a05380537021a02190217021602100f11013602]⟩,⟨2,0x1f754cf86aec66b84fee30,0x11010001121,[.raw 2 0x3d77f5d 14 0x13502013a0134012f022402060a]⟩,⟨2,0xdf0de39a8c264b860ffb0,0x1010010100120,[.raw 2 0x1df77df 27 0x134020a3a0a39053805360a350f2f1e24021f041d041214031917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6222.length) := [(0x24362a44163bf38f1a91fc,2,39),(0x1d653f4039a0657fd58368,13,53),(0xf50246538cee3b4478f24e,13,56),(0x10379e50bd320748b44a4,14,48),(0x6223134ad17c2a71e42db2,14,56),(0x2d02fec8e6b6d2c2504e0,15,52),(0x609ac05d3a4a41c10b6cce,15,55),(0x4be9a70c213203b759821e,16,47),(0x10560ca65b820b4ccfb2a70,16,51),(0x1a731f73ab9b929000fbe,17,39),(0xddb8bcf05922e22bdc2ec2,17,43),(0x2708cc2ac034509a92a04e,17,47),(0x457a352f06befc4a0bdee0,17,58),(0x26cc0ee7be78c460a081c0,19,47),(0x22d03ca0cd53e87fda9ebe,20,55),(0x4eb1422caafb23a4aea984,21,54),(0x180c4d7200b303c5c71a18,21,56),(0x4a0406ba625c70f87a56c0,21,57),(0xc944e968be610dc0b650a,21,58),(0x19cc0a5b55db3cfe6aca5fe,22,56),(0xb5bec6b947c445f80c33e,22,58),(0x255f88c975d9f40f757b58,23,23),(0x31b3b99b998b766afdbba6,23,46),(0x5844d8c348085d02b43442,23,56),(0x213fa7fb1d91a595ba4698,24,55),(0x986cc3124485c59c485d26,25,50),(0x67453586ad6f4710cc6e7e,25,53),(0xd8b84eab2293b55c6a1d98,26,36),(0x1a419de6245b8b167faca00,26,52),(0x2d2a07a2c506a48c5588ce,26,56),(0x3fce412ae51c11666d8b0a,27,52),(0x28b6fb53a296e5277aef80,28,52),(0x82e36e78ed8119597003f8,29,46),(0x6abe2d8e535eb3048e6c7a,29,57),(0x65c3acb1c72b43c11de938,30,53),(0x144b49dfe7ea5daf6a3417a,31,53),(0x1360c5f2e40554a2a6f254,32,32),(0x16ff27e79128edc5423690,33,36),(0x460bfb8f9a20f01b6b5e8,33,39),(0xcafb54e2542b01d7623fd0,33,55),(0x5fee35ef393b18ceb6ced8,33,56),(0x14e4c5cf5aab169b430f94,36,39),(0x45d837375ec9f2b16c07c4,36,41),(0x1e35704a3d2400c41bae34,36,42),(0x52fa9cc3772e10b003908,38,52),(0x1c63a8657e1baa1d4edb82,38,53),(0x2ed734ec15a23abd7a72a,38,54),(0xfa414e3e7de08593f6a14,38,55),(0x27f9df38dfaf1639ea05c,39,43),(0xc48fc886320229329e1e1,39,47),(0x15fa9d98bd0c5ef210a4df,39,50),(0x28e17d570cf65af4d80ee2,39,52),(0x1eb6b79ccc6c1ebbcb78f7,39,53),(0x39c4d7aafabbff52ecc87,39,54),(0x7d43faf29de029305af0b,39,57),(0x28a4b32e57ce78c37be4fc,40,50),(0x626a419860e803233fe56,40,51),(0x7efea4d43153f799fecc4,40,52),(0x15682af05a86e52a546e9f,40,53),(0x1865f899b278dd4cdb6d51,40,55),(0xb6eaf1f485033bb397f68,40,57),(0x12817339ec683f8b7de181,41,53),(0xc6d3125731097c6785b4d,41,54),(0x1248f5371855b804189325,42,54),(0x678127d2ed57f51cf68cb,42,55),(0xd055adb9a9bdde22aa983,42,57),(0x14dcfbf3e878c05bdd44c28,47,47),(0x371fa7bf4a7a34dc6e4946,48,48),(0x1786764569e96c2997f144e,50,58),(0x3f788c8da187eccffccd37,56,56),(0x1fe7df4d3f1baa2860fb01,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6222

namespace W113Vega13.C00.N6223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x17253216b07f0118,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x1042ff25ad648fa0,0x110101001112,[.raw 2 0x35ddf57 12 0x1380135012f022408012d02]⟩,⟨2,0x60f2f248fffc4c0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x5977df7f78ec254,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1340132012c020308012b02]⟩,⟨2,0x5ce75dc78373054,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x5dbdab43252a038,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x87947f3d4683788,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x7a1c61b6c456928,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x6a5587b184cf3dc,0x101101211001,[.raw 2 0x375dd7d 21 0x5380535052c0a2b021d0219021704120f11013402]⟩,⟨2,0x240d8fc930ba92c,0x11010001112,[.raw 2 0x3d77f57 12 0x135020138012f012d022408]⟩,⟨2,0x4febe430dd4b4c8,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,0xc160261bcb96bc,0x1001010121011,[.raw 2 0x1f77775 10 0x12d0203020106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6223.length) := [(0x2391d464b94dd01c,1,54),(0x199f372885c179e0,3,18),(0x84259bb023044e8,3,51),(0x85eff1793afd8fc,13,52),(0x23a55eed0dfbbb8a,13,53),(0x5450614f29e15838,14,36),(0x51bcd82d052bdb8,15,55),(0x4a26943f01c12998,16,36),(0x1ea7ff321d8376,16,47),(0x32b974a216b93a8,16,52),(0x3b574c7b3869bc10,18,36),(0xedefca8e207220c,20,51),(0x2a3edd4045fbaba,21,55),(0x63dfc8043a12300,22,36),(0x3042e688e9b59ca,22,47),(0xb58431cc04f466e,22,55),(0xcb4b329b475fb0,24,50),(0x195fcecf6db74c4,24,53),(0x52284565b7e3abc,25,45),(0x15bbe43fe2b755b2,25,52),(0x4f8715698a8720a,25,54),(0x173d360fc051d584,26,52),(0x311fe4fb0d6d504,27,53),(0x36834a29118dade,28,55),(0x219922101baaae80,29,35),(0x207b9d4b93b9c810,29,36),(0x1c54d92fb833106c,29,43),(0x747c8bf89cc1bf44,29,46),(0xde94e7500d153fc,29,50),(0x1d7b07163b4e1d8,29,52),(0xc8251955f36f36a,29,53),(0x1163b43669165c9c,29,54),(0x59bdc0936daea8c0,29,56),(0x66cd59e48f9e12c,30,52),(0x1e8bbf213bd870a,31,53),(0x15bedc59e2a563f0,33,36),(0xa83d9f4b713ddc8,33,47),(0x2e1087ae7dd134f8,33,53),(0x13ad48f01ec6b228,33,55),(0x61c249f699eada0,36,39),(0x73d1168a40f9a828,36,51),(0x6881f63a8a708744,36,54),(0x5a46127ef9002e10,36,56),(0x19628de1b78f32,38,53),(0x2a49a1a80eb8b70,39,46),(0xa70e5b1cbb8f59b,39,47),(0x25b46e659bc137e,39,50),(0x373e972cf394d17,39,52),(0xea406100b4954cf,39,53),(0x409ca10cfad7b3d,39,54),(0x9526a17cbec291e,39,56),(0x12626601f15763e,40,46),(0x549cf707fb06685,40,55),(0x12ad0dd63690649,42,55),(0x89d75917e707b8e5,43,47),(0x3e8f9afd4d8e60c6,43,48),(0xbc4a5f70c04d629,43,52),(0x6b9bf001faba943,43,54),(0xa326b5b7539786d4,43,56),(0x5fd820f937deb686,44,46),(0xb144a62feb889f84,44,50),(0x4338c3e7f1be2eb8,45,50),(0x2a395017bafb06a0,45,55),(0x7560b9e48ea1c54,46,50),(0x7dfc55903533fbe,46,52),(0x9901c1be9c52cd0,46,56),(0xba03d6d02211bf4d,47,47),(0xaa946ccbf5de0ca2,47,48),(0x4a4a9a30fcb0433c,47,51),(0x32dcb97bd85c83d,47,52),(0x21c829b8fcc6e1de,47,56),(0x3361ff1c8c6de9fc,48,52),(0xde9e9853c8ead972,48,53),(0x60fcb6b8b4a060aa,48,54),(0x553c29aad9e4b710,48,56),(0x14f8fb390d2137f3,50,55),(0x1ae5686467ae4947,52,52),(0x393b023fbe17547,52,54),(0x5e7987b47508a82,53,54),(0x1a7f6e96d0638a16,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6223

namespace W113Vega13.C00.N6225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x21647930b5166d0dd7a0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201340132012c020308]⟩,⟨2,0x24ff2dd7e0701e13f0d4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x1de602c5ac6a5359bccc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x681149504a226e53174c,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020131022404]⟩,⟨2,0x1bf2c8d097f22d87a1b6,0x1001010101210,[.raw 2 0x1f77777 8 0x138020136020004]⟩,⟨2,0x2d454e4507e0d672a446,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x4d0b3256c5a95df6d762,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x25e01fbc72fe9cd80eba,0x110010000211,[.raw 2 0x35f7ff5 12 0x13002013801360132020308]⟩,⟨2,0x491f9ac5b42a7040f7e6,0x110101010201,[.raw 2 0x35dddfd 8 0x136020004013802]⟩,⟨2,0x85c9daecf00e360f6a4,0x110101010021,[.raw 2 0x35dddfd 8 0x131022404013802]⟩,⟨2,0xaa07c60c00af2f1f0de,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201360203020106]⟩,⟨2,0x1a01e5a120552a52b420,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040136020104]⟩,⟨2,0x11f63d9a8d631c4085ea,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x12d0201380136012c022402030a]⟩,⟨2,0x160d122f8f6f09aacab8,0x110121000110,[.raw 2 0x35ddfd7 14 0x1380136012c022408012d020304]⟩,⟨2,0x20f7d519d2c3c88d8500,0x110121001110,[.raw 2 0x35ddf57 14 0x1380136012c022402030a012d02]⟩,⟨2,0x397f50b5b2671e3c1e46,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302012f02]⟩,⟨2,0xca5bb0224d373a25fa8,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0xf72a4f3edbaca7b3d0c,0x1010010200110,[.raw 2 0x1df7fd7 12 0x134020132012c012b020308]⟩,⟨2,0x1babbb6ce4efba523ccc,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,0x29046833078e9f7885c,0x110101020110,[.raw 2 0x35ddfd7 10 0x136020104012d020304]⟩,⟨2,0x10905f0d51fab663cff6,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x1a331e5627ea15b1d2c2,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x5c66b5cd4354848fb76,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x13801360132060130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6225.length) := [(0x31ff83655a242c5603064,3,14),(0x8bf01f25abfe48bf2120,3,15),(0x9680ee573fe1288af498,3,16),(0x92676d96c8db0080dc,3,26),(0x561902dbde8583d33788,3,31),(0x671d4652a790dc90ada8,3,33),(0x5bdd3e9483597a9b7144,3,40),(0xecbbc3814f87b0cfdcec,14,36),(0xbc5c2fbe5c633e6d8a30,14,47),(0x100cda5b69026856c2b7e,14,48),(0x7cbb5390990f8f934b18,14,52),(0xdff2e21389a75a9190c,15,47),(0x3ba7a648968391cf8d20,16,47),(0x7415041799a55f8b6012,16,51),(0x5940c9e01fcddd3f8694,16,53),(0x19405e69060f6e58a35a,17,43),(0x63750c2d9c59cf5395a8,17,52),(0x1edfd0a3e4fb5706afdc4,18,43),(0xae2b38942d49bf387b6a,18,54),(0x2109c6dc965ca2475050,18,56),(0x9c9f4820e3cf72761ae,19,54),(0xa219b2075c7c352c62fc,21,36),(0x60ffcb0fa4a23923350,21,44),(0xcdf0327cbf34cabe8760,22,36),(0xb9c86c8614845c41aaa4,22,48),(0x2b63961e06d622962dc2,24,50),(0x173b582a5f341f271aa32,24,52),(0x44f158ab5b32150161ac,25,53),(0xb752b96182787c8f60a,25,55),(0x35057e52609f0dfabfaa,26,52),(0x5c992fd3a2d60501a6e,27,52),(0x6a9299beb8e63abc308,29,39),(0x6dff1f090f2aca62e78,29,44),(0x10fd7a85fcfa81d52fb40,29,46),(0x178f7047a4bb2b1c83300,29,54),(0xbb8fc50d004428bc1d6e,29,55),(0x531fd27fe5087b598da4,30,54),(0x103481023474a7a8413fa,31,54),(0x49e2622eeb2b3a9e36cc,32,54),(0x26c0123ecacf5f06af154,33,36),(0x35dfbd6cd498b98d9e86,33,48),(0x815a5110f2910b4b9caa,33,52),(0x18ede7739e8c5216afce,35,38),(0x7b87de5f8dc43c762634,35,55),(0x25a332bc6955b7001398,36,38),(0x374780293b4a4dd08de,36,39),(0x1a398cff1e8e5fe576b,39,39),(0x542f9f1a5c5bedadc54,39,43),(0x1e696e62126887c59bcd,39,50),(0xc0f343e3f7fcfab5c59,39,53),(0x265a2717b0477995c03d,40,46),(0x246dd782bad5a067574f,40,50),(0xe8f26ac6b950375933c,40,51),(0x1a10a6b92def5a7561f4,40,53),(0x35de65cec01f4a6ced0,40,54),(0x6953b22b0a0f57caf3e,42,52),(0x70108ad8598a1fb073f,42,54),(0x20bf9a9bf4370ff58b357,44,50),(0x1fefd47e26266f52c8da5,44,53),(0xa0be618b5e7e137bc0af,44,54),(0x43daa5257ceed65061a,45,45),(0x59e3105e35e5d76141e1,46,46),(0x18fb5188afe4c835c0cb2,46,50),(0x7044f36420b74d523b31,46,53),(0x271a6294a0769228cd820,47,47),(0x50d7032b6edae1114ec4,47,48),(0x231684ea9daafd843683,48,52),(0x15ec5211eb435614f1f82,48,54),(0x18496a3c0872522593d06,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6225

namespace W113Vega13.C00.N6226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5073d231f50b848f18be42,0x100100111200,[.raw 2 0x37df57f 19 0x12b0201380137023501340133022f0406020f]⟩,⟨2,0x5fab8061d78ada31663b80,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0xeddd66800c4f8004f5090,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013202]⟩,⟨2,0xc076dc5fb1e303b92a38a,0x110101021001,[.raw 2 0x35ddf7d 32 0x138020304193623355534193119303c2f3c2b02270a1d061a22192c18018719]⟩,⟨2,0x68942424de5197472b3e6,0x1001010100112,[.raw 2 0x1f777d7 16 0x1370135012f022402230a0138020304]⟩,⟨2,0x3a847d846fe8045d7f38dc,0x1021010100110,[.raw 2 0x1f777d7 10 0x1340209040138020304]⟩,⟨2,0x20fba0f507351c7e5cd3b4,0x1001010101112,[.raw 2 0x1f77757 16 0x1370135012f0224022302030c013802]⟩,⟨2,0x4108cadad7f7b07cc4c1a6,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201340209020306]⟩,⟨2,0x1b4f5cd50b441c98a4a722,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380203040134020904]⟩,⟨2,0xa53a0c476551813a2123c,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201370203020106]⟩,⟨2,0x9fee732b769ec91dbd276,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x85f249b8b3e3525cf8762,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x180192596df8f742a2cb00,0x110101020110,[.raw 2 0x35ddfd7 10 0x136020104012d020304]⟩,⟨2,0x5f184f16cfc80aeb53ee2,0x110010200110,[.raw 2 0x35f7fd7 12 0x134012c012b060132020304]⟩,⟨2,0x5123461593dd17aa9d91b4,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201360203020106]⟩,⟨2,0x14c6600c6fd46f9716c6ae,0x2010110100100,[.raw 2 0x3dd77df 15 0x1380137013401330209012f020304]⟩,⟨2,0x32b1cabb516cdab32f3ab2,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,0x35f70b7f5e9e777843806,0x1002110100100,[.raw 2 0x1fd77df 8 0x137020131020304]⟩,⟨2,0xe8db6285089c0506555ee,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020133012c012b06]⟩,⟨2,0xb9e44bebd631b839d26ca,0x1011010000211,[.raw 2 0x1d77ff5 19 0x1380137023501340133022f020d012b020604]⟩,⟨2,0x1aefd050959e084be87558,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1340132012c020308012b02]⟩,⟨2,0x4a20042c8b8c41eb37994,0x10110100102,[.raw 2 0x3dd77df 16 0x13801370135022402230a012f020304]⟩,⟨2,0xa1aab9ed137ca14196184,0x10110101102,[.raw 2 0x3dd775f 16 0x138013701350224022302030c012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6226.length) := [(0xd2b068d2c7a9e5cff02ea,1,39),(0x511c0e1c3766c67796d7f0,3,16),(0x23555531ae7fde1c6694a0,3,39),(0x20c16f311383ee48e21436,3,40),(0x268abac170313af773b15c,3,41),(0x17dbb550fdafbcc3867726,3,42),(0x2f04428282e0b7e7393a956,6,44),(0x36a54a7ed27490440459dc,13,53),(0x2cf08af36b3780aefb58ca,14,43),(0xa906aa5be1fb2833ea3c44,14,47),(0xcbd0a5937a28aa847962e0,14,48),(0x5b0e49f1d9525d767c974c,14,53),(0x74d036c3bb4d66754b2160,15,36),(0x19590001a048f664db632c,16,43),(0xb1bfab163bcf4d4097d3e6,16,47),(0x3a681b61dda6b33aa590b0,16,53),(0x134e1a2ca7ab8a9e0b82f30,17,43),(0xbd5d1b1c9f7c9848f056f0,17,48),(0x102b65c7476c2c2f8aec84,17,52),(0x1d659ea41eefed25a824902,18,46),(0x43a804c0567188985a4d0a,19,54),(0x258470f78e336450763f94,20,36),(0x7d5004048c1746ec4458ca,20,55),(0x54026547cbd480e00bb12a,22,52),(0xf255383dc3f169494bd946,23,45),(0x733658898be2f770d2728,24,36),(0x167bfc63c3caacdd00c89a,24,53),(0x379f10e9c517e299b073fc,25,25),(0x72cd075bc42646d2c814fe,25,53),(0x63406a1c55550b038fe520,25,54),(0x2e3e0af8e4dd2df1b4e47e,26,52),(0x2478eb9800f86a73f537c6,26,53),(0x11b3f5e485314bc4a8ae6,28,46),(0x24eb301df3c76f390ae30,29,39),(0x4f008c0b122cb322231018,29,46),(0x62ddac6eca1522c0a7e4,29,54),(0x25a283ee9ffe91f78b5454,29,55),(0x11690344765668c14437af8,29,56),(0x576a92da54b7fa5cecd9c4,30,54),(0x7b2263d27858033437448,31,47),(0x1220780704c0c01e5fc4ad6,31,52),(0x126b5ca28894b865073203c,31,53),(0x315620437e924768a416e4,31,54),(0x369a73f0403da223172e0,32,39),(0xf515d0bb7d0d52b20597a,32,44),(0x198677b2e3eb8dfe3b160ec,33,36),(0x1eab55fde3502a300f272,33,39),(0x776ef3da80082b399aa6cc,33,47),(0x1ab68f0b5abcb6ccafea0,33,48),(0x18a6ee2a2ec263e4f2a4a2,35,38),(0x3ecebdacd7e0bce671dcce,36,38),(0x20943b03b33f0915318bb,39,39),(0x7c2f1102c23eadd62caf8,39,43),(0x1f1465fa21e29cd068b442,39,47),(0x4bbb5c4eb51bd7a8c5f41f,39,50),(0x6617fa3d45c6f81f55f17,39,52),(0x30e1ad0b07ccbea159c5d2,39,53),(0x88e8a81a732b12128db93,40,53),(0x2247e1189b606112b964a,40,55),(0x13ad3b38a650379e6e27af,41,55),(0xee67d906e4ec0f36d227e,42,46),(0x4bc6984b227c8b149450,42,47),(0x1d4312011e403650f9c6ff,42,52),(0x18b85d0ec6d279cc6048473,44,50),(0xa221f0584a2490a1c881d0,45,55),(0x120462cf4c0150bea366a65,47,47),(0x2d0ab2eab614e2362277a3,48,53),(0x17afb86d8bdd00da67761db,52,55),(0xc22d69afcb2e9e7b044918,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6226

namespace W113Vega13.C00.N6230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14efa54a1108fcc0,0x210010001111,[.raw 2 0x3df7f55 12 0x13701330130060135020904]⟩,⟨2,0xc561b3a8aed4fb6,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370133013206013002]⟩,⟨2,0x16e64ad9c531aad8,0x1001010101120,[.raw 2 0x1f7775f 12 0x13701360133060131022404]⟩,⟨2,0x8bab8e7c88e7480,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020a06]⟩,⟨2,0xff00775f7803958,0x1201101111000,[.raw 2 0x1f5d57f 25 0x3a93801af35032911276421461d01aa12641106d211013002]⟩,⟨2,0x7683ab9088643c4,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020a06013602]⟩,⟨2,0x2785fac5a1d33360,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a380a24011d011b0118011401120a0f]⟩,⟨2,0x5357e262ba4f128,0x1001020111000,[.raw 2 0x1f7f57f 26 0x138023730372e032a6e24082116201e1f1e1b0819080f01cd15]⟩,⟨2,0x11b488696817d2f2,0x1001010121000,[.raw 2 0x1f7777f 17 0x13802053505300421021d021802150a0d]⟩,⟨2,0x210f9b05d30562a2,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380202040131022404]⟩,⟨2,0x16c3489403967d2,0x110101020111,[.raw 2 0x35ddfd5 17 0x53505300421021d021802150a0d013802]⟩,⟨2,0x17ba95dac09de8c6,0x110101010021,[.raw 2 0x35dddfd 12 0x13102240401370136013306]⟩,⟨2,0x6efa45132735504,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x30f0b8f700a411e,0x101101210001,[.raw 2 0x375ddfd 14 0x132012c012b0601370134013306]⟩,⟨2,0x10b322aa1274c1c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0xc60eafa7d4d92,0x1200101111000,[.raw 2 0x1fdd57f 12 0x13701350133060130020904]⟩,⟨2,0xb1f9324f6c50eac,0x1010010200110,[.raw 2 0x1df7fd7 23 0x13402053705360532052c0a2b021f041c021702121413]⟩,⟨2,0x64f15e7c13d4596,0x1010010201110,[.raw 2 0x1df7f57 14 0x13701340133060132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6230.length) := [(0xd01dcda5c91145b0,0,45),(0x194eb58ebc090771c,0,56),(0xbf63192e02cea92,2,39),(0xefd4d7260a82a38,3,40),(0xb276e705ec7906,9,39),(0x16606e722ec9a23ec,12,33),(0x20587d3a9971ce,12,40),(0x25e2f924a3e22f4c,13,51),(0x809d3d4845040338,14,35),(0x178cfaa482f8e3a,14,39),(0x4e45c5a20c4b8ba8,14,44),(0x3dd9f5eee2fd0e4c,14,48),(0xdd6a3737718d27a,14,54),(0x8c1b150b4f046c,15,51),(0x23a33444df9b491a,16,51),(0x2aad9cab5bc918d4,17,43),(0x3d76b1f75ea115f6,17,52),(0x4f7d8d5b796949d2,17,53),(0x1b8fd227b1363d30,18,22),(0xe0b502d01a5d688,18,32),(0x3cd4f78539a1dcf0,18,45),(0xac1fbe5f53471d4,21,55),(0x25d79718bec719a4,22,35),(0x19a336e4b153300c,22,36),(0x216ffe5a23aa250,22,39),(0x2a822ee12f6e9916,22,48),(0xb43f7755dd41818,22,51),(0x74894adce1f3131a,22,52),(0x76368bd5fec1c1e2,22,53),(0x38006778e902c84c,22,54),(0x91e276da71deb4da,22,56),(0x278fe097718ff6,24,40),(0x432132cf00dac990,24,45),(0x668df8406141275e,24,52),(0x83b6ac149412cd4,24,53),(0x6088cd9f34eea766,24,56),(0x6d63d7e9f06aada,26,48),(0x1ae86d68891797e4,26,51),(0x2476b14110a61588,28,50),(0x329896269ef6c158,29,29),(0xfe33e81a138cf34,29,32),(0x35bfef36259c25d0,29,47),(0x6a3ed7904a416468,29,50),(0x3a7040bac4cdc07a,29,51),(0x55cc9afb9ddfeb74,29,52),(0x5e545c28186828c,29,53),(0x250e03868dcf4032,29,56),(0xf9a1f4df5ec9224,31,32),(0x3712b1164b6129a0,31,56),(0x37a30a8497da0b00,32,43),(0x36eb14ef436b634,32,47),(0x226add145b7785b0,32,54),(0x144d49c6e0fd7bd4,32,55),(0x104682764afcc38,33,33),(0x370d361c88cce088,33,36),(0x5de8bbcb621419ca,33,48),(0x9a5a6e4f19adefd2,33,51),(0x80f6b2100d97c3bc,33,55),(0x2943dff7e2bf60c2,36,56),(0x4e59f7b36eafcca,39,50),(0x140275b1ba72dd6,40,50),(0x1f3e7f4288d4b64,40,51),(0x9abfc33647405b,42,50),(0x2f824caf631fa651,43,47),(0x639475580988eb85,45,55),(0xb183734f75593469,47,47),(0x5549562580f100d7,47,53),(0x2247188b48ed4f63,47,56),(0x456c5cf6de4af8b5,48,55),(0xf0d2fed3702d535,51,55),(0xfb2b1bd802c672e,52,55)]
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
theorem conclusion : AffineWireTree.Solves t6230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6230

namespace W113Vega13.C00.N6231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x597e6bc8fb15b55c937e603218,0x1001010101120,[.raw 2 0x1f7775f 12 0x13701360133060131022404]⟩,⟨2,0xd02a34909333460800b04f33c,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201370224020a06]⟩,⟨2,0x3ba950d36eab13b768ed3063dc,0x210010000111,[.raw 2 0x3df7fd5 12 0x13002013701350133020908]⟩,⟨2,0x17f3b8fcaf258732fe51b1b30,0x110101010021,[.raw 2 0x35dddfd 12 0x13102240401370136013306]⟩,⟨2,0x1cde6b1ced51e5e4923cd52234,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020a06013602]⟩,⟨2,0x63864eb71c5b09f65f866d89c,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370133013206013002]⟩,⟨2,0x241fb0b571a97734cc0f1341a0,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩,⟨2,0x16a01d6ebe95a6156ef8918714,0x1201101111000,[.raw 2 0x1f5d57f 12 0x13701350133020908013002]⟩,⟨2,0xb9d849f74c6b62bd15ea64874,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201370133012d06]⟩,⟨2,0xc70ca68e01d750fa6269f7b40,0x1001010111002,[.raw 2 0x1f7757f 10 0x1370133012d06013802]⟩,⟨2,0x2fdd13a1758fe581d0b931ad04,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133012e012b06012c02]⟩,⟨2,0x60ffc678bd622686f44e2e270,0x111001020011,[.raw 2 0x357dff5 10 0x131020133012e012b06]⟩,⟨2,0xd051a08097f459d0d1e766bd0,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6231.length) := [(0x216f828560466252b258898114,2,53),(0x2d226a194f08cfa952abe8bf970,3,22),(0x2cbd90a286d39d704aa423e0a00,3,45),(0x155317850104ff177dd0471c28,6,22),(0xf400983c282174c73ce794d2d4,9,46),(0xa7bbde53bd89ce88a5135f3ce0,12,32),(0x336c212830b624245bd23d608,12,40),(0x5c20fdbd6b5dddc6a0722719c,14,29),(0xe6c372fd4c4fd1f6ebfedd0c88,14,36),(0x8b1166059b61e976afd02fac,14,39),(0x2174e9982bbdff22b880322b2,14,40),(0x565e3085b21200577a8c4d5584,14,44),(0x2408ca874fe4d92c66ce95c8e,14,47),(0x11519b6b19e67cad8b0bf01f9d0,14,52),(0x240e1a17ed4f16c313db739dee,14,53),(0x55ab54dd8b6a01f0a717a94c8,18,32),(0x318e6368b9f188bd384534a512,18,45),(0x45032b469f361042451ea37cf4,18,47),(0x9672b2d03e5734edcf5f565f4,18,49),(0xebda5b26ccad664f8ef10d4f50,22,35),(0x2c8eca4736404cfe88a8a1b70,22,39),(0x747b8ae20681149ca6355cf834,22,44),(0x50fe049172bf6fedb13cbaedae,22,45),(0xbb05e24461228f83346e30900,22,46),(0x518994430922f9d83e2bf5ebb8,22,51),(0x120dbd3717156dfc0fb205ce664,22,53),(0x6ad19314c053d50ef8021094e8,22,54),(0xdf88c6974d5edc5e5510e9648,24,35),(0x1da6f6c2cdc9dc5c5c9d9187fa8,24,36),(0x3d4a244dcfb96965c9fec9ef4,24,40),(0xc2891c9719e08c0c51f21be410,24,50),(0x7d8419ab5a2cc981dcbab1599c,24,51),(0x17a3535f1b499f900afd16a3758,24,52),(0x3b890268f7853d63ad402b29d4,24,53),(0x177f3a8496ac343caf41a0022fc,24,55),(0x41f35e9497c157a331dd6d6d9e,26,51),(0x2282320327e7bb4f59bbcdd148,28,46),(0x4317061cfeecb14e5c46b1638,29,29),(0x61633690810ad80e88476b3f0,29,33),(0xa5fc9a00dde70ce96c59645f0,29,46),(0x3932ed7156511bf859df27f9b0,29,50),(0x225b31f877643befb03e5ed998,29,56),(0x10e61179762afe3226e8617792,31,45),(0x11a156b126a01899c27c50ca680,32,36),(0x5e8bd643d1529e51531d8bcea4,32,43),(0x7f4c37d9009f9f1bc617a42bc,32,47),(0x3bba574d2fd0ce822ddfeea568,32,53),(0x591af2f50f78b0468c00a029c4,32,55),(0x6b2113bdad960e5494d7035668,33,36),(0x46f32283fa20c1249ad55dec,33,40),(0x42e92b3a60b477b89f8a329b18,33,51),(0x395facde8f734b4c7d6ea22934,33,55),(0x5ce66839fdd41262182b1d00a,35,45),(0x6255f40d28b82ecb7782cdc4c,38,50),(0x3015aca39ff4431f727425c42,38,55),(0x5bbf51040fa33143d9d1976a6,39,50),(0xb42050401379ffb8ae8e86cd,40,51),(0x1f3e766025166deb4395d0e2aa,43,45),(0xa957f0d18199129b49cdda3452,43,51),(0x360e65888906b96e60bd509882,45,54),(0x750af24086d37d8262a4299a73,45,55),(0xb16714105206bf691e931664b,45,56),(0x162df0ce0d7b555ffdfc7f2073c,46,48),(0x762ae4c9a5140e80756b6f5c3e,46,55),(0xb4320ffcf02a2aa88e9594553e,46,56),(0x1aabb9555e302f36aa974e1bf4,47,47),(0x2b4cbb627feac433ae7617ed970,47,55),(0x1375e3aad6d8c4bb11cce73b774,48,51),(0x7a7c4f5a5de8c4088682809050,48,56),(0xe5de66342bd0eac98ca71b65ea,50,52),(0x3095aeb45943f6db7ac1ace1c77,51,55),(0x62a1e32fa17aadbe9fd6ec7a50,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5ecdde5e5dfdae57cce9bb7c,![35,33,-30,-40,28,-33,30,-28,-32,30,-34,30,-26]),(0x2c954659ffde147990e407e2f0,![0,2,3,1,-1,-2,-2,1,-1,-3,1,2,-4]),(0x592d179e8014868942c3e68c,![33,-1,-19,4,0,7,-33,38,-40,14,-2,-15,11]),(0x2f92242303545c6742256edd14,![2,1,-1,0,3,-3,-1,0,2,-4,1,0,3]),(0x1bb9eacc6f2c5ad69ee22606f8,![3,1,0,-1,-1,-4,1,4,0,1,4,-2,-3]),(0xd209757bff43bee2d65b2ed4,![11,-13,-27,-40,19,6,4,0,6,23,-10,-15,14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 126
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
theorem conclusion : AffineWireTree.Solves t6231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6231

namespace W113Vega13.C00.N6233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe067b7df8b13c2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040131022404]⟩,⟨2,0x1d9bdac2c5c8b0a,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201310224020306]⟩,⟨2,0x13b9edc4e2f1652,0x1201101111000,[.raw 2 0x1f5d57f 25 0x3a93801af35032911276421461d01aa12641106d211013002]⟩,⟨2,0xbba732cff0d8fe,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300203a93801af35032911276421461d01aa12641106d211]⟩,⟨2,0x15fb302af1f8868,0x210010001111,[.raw 2 0x3df7f55 23 0x1300203040538053705360a35052c041d021204111411]⟩,⟨2,0x257310b40908ec2,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380202040131022404]⟩,⟨2,0xa66905aa18e276,0x1001020111000,[.raw 2 0x1f7f57f 24 0x13802373737353730012a2021361f361b20190a0f028e13]⟩,⟨2,0x1afcafc595a1480,0x1001010121000,[.raw 2 0x1f7777f 31 0x138021e370536053505322330192f012a28210c200e1d0c190c18020e641b]⟩,⟨2,0x2c4cac4ba41ef0e,0x110021000111,[.raw 2 0x35fdfd5 21 0x1300206040a380a24011d011b0118011401120a0f]⟩,⟨2,0x16fe56fe53a52f6,0x1010010200110,[.raw 2 0x1df7fd7 12 0x134020132012c012b020308]⟩,⟨2,0x321c998773c4f4e,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040136020304]⟩,⟨2,0x6d4f8d09f9e758,0x1200101111000,[.raw 2 0x1fdd57f 10 0x1350203040130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6233.length) := [(0xc932870aed5d7c,0,40),(0x1b2c8951e925527c,0,56),(0x6ae971543bfd2,2,39),(0x166779a355651cc,3,13),(0x34914db890fec20,3,31),(0x758af19e047b7c0,3,33),(0x8df743d8f7b56a,3,40),(0x276717e8015b74,9,39),(0x1b820e6d6ea643ac,12,33),(0x31ad6e14c0638f4,13,51),(0x1cd9fef50c24d54,14,30),(0x133c50d2bbccb0,14,31),(0xb49538ecd2f41f4,14,35),(0x1f5032155ea664,14,39),(0x306fb7c8ccd950c,14,44),(0x1de79356c4a0a74,14,48),(0x146e7c2f773b060,15,47),(0x108d36f6d759ba8,17,43),(0x2a33cbeb745655c,17,52),(0x749570f7dd8e364,17,53),(0x1a6baa5ac2dbc7a,17,54),(0x60227047284134,17,55),(0x2a324df0fa8f6ec,18,22),(0x150ca8dfdc316e0,18,32),(0x34b543651aa1c5a,18,45),(0xce779b5e31a3ea,18,47),(0x258b847e9d32ae,18,48),(0xbbac4fc25e3434,18,50),(0x26d0314ec837b6a,18,55),(0x23987315ac7576,19,55),(0x45f01df9c2ca688,20,55),(0xc90d79a5dbb14c,22,25),(0x20601fe16f5cd28,22,35),(0x42e6a416b96850,22,39),(0x37854c055d46af8,22,48),(0x5e447df3b458908,22,52),(0x77b0b60c3b29a60,22,53),(0x3d2f6b13d0110ec,22,54),(0x8ea34bdf3dc6396,22,56),(0x1780b5ef333cd64,23,48),(0x279ca34f9acd0,24,40),(0x1be009777259ba2,24,45),(0x261f8e46afdcd6a,24,48),(0x407447fba6dfbf8,24,52),(0x108563ba521083c,24,53),(0x1b05c706716b7e2,24,55),(0x95bbe4ba313bfca,24,56),(0x1780b5ef333cd64,25,50),(0x341e59728207bd4,26,48),(0xdf3e3dc772f4c0,28,50),(0x2f612e8cc683a6,28,54),(0x3c71206c0efef0c,29,29),(0x125ba09f888cef0,29,32),(0x4b0735ab9bed2be,29,47),(0x4f229a2b412e1f8,29,50),(0x74f1f4fb07650e6,29,55),(0xf24a44da7e4170,29,56),(0x1592ebc32cf7ab4,31,32),(0x2c6f01f2701c35e,31,48),(0x4c9b2f0203a59b2,31,56),(0x108210e318d4eec,32,36),(0x5fe7f9015772332,32,43),(0x51e67b8397e1a4,32,47),(0x38cc961bce2e8a8,32,54),(0x8fdb2c17ef0fdc,33,33),(0x320804f95017ce0,33,36),(0x1a9168fc6f69b6a,33,48),(0x43b7fbdc655cef2,33,51),(0x47ec4eeb7063cb,39,50),(0x214d2e0737e3aa,39,55),(0x229601371e64c4,40,50),(0x4f0b0e0c9b0210b,43,47),(0x10220237963b72e6,47,47),(0x2749712f447d172,47,55),(0x32d18a5578e711a,48,51),(0x109cdf45b0df7fa,48,56),(0x24f5a94bb1072e5,50,53),(0xa8c068ad895eb5b,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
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
theorem conclusion : AffineWireTree.Solves t6233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6233

namespace W113Vega13.C00.N6235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3d335761680fddc66,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201310224020306]⟩,⟨2,0x377a18877f3f053d8,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040131022404]⟩,⟨2,0x150d2cfb60b8ea11a,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x36fcdf436eaea6ba8,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201350209020306]⟩,⟨2,0x4296b797a06571e98,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040135020904]⟩,⟨2,0xa5a5f16187223d0c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1340132012c020308012b02]⟩,⟨2,0x2885473e31ec45fb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e37554a8e1f1496,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201340132012c020308]⟩,⟨2,0x2c613f4cc439007f0,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013602]⟩,⟨2,0x14991bc8abaa1d9b0,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x2f72e6f1432ad6f50,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x161755dc824426428,0x1010010200110,[.raw 2 0x1df7fd7 12 0x134020132012c012b020308]⟩,⟨2,0xe12f954adbac2ea8,0x1000110120100,[.raw 2 0x1fd77df 12 0x137012e012b060131020304]⟩,⟨2,0xbf8c8d2588490520,0x1000110121100,[.raw 2 0x1fd775f 10 0x133012e012b06013102]⟩,⟨2,0xa9d7697fb21840a8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133012e012b06012c02]⟩,⟨2,0xcbc1518dcdc6163e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x26d522c27048d6eae,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x7f475bcbe3f298b6,0x111001020011,[.raw 2 0x357dff5 10 0x131020133012e012b06]⟩,⟨2,0xa0f62f8a9c818934,0x101101211001,[.raw 2 0x375dd7d 12 0x132012c012b020308013402]⟩,⟨2,0x2e8eba9f68014a62,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x10cc519e0958cea12,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0xa467c66ec70cb7c4,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6235.length) := [(0xc789615fc6914d674,3,22),(0x197622fd52d37d0ebc,3,26),(0x8d974e13b31117566,3,38),(0x21e332c0292e2ad4c,14,29),(0x5e6ba6945b3735f60,14,36),(0xeff2db7868c080ec0,14,52),(0x1b9816298326ac5a2,15,48),(0x12f4ac742e4bdd59e,16,48),(0xa87fd43a36d848c24,16,57),(0x168380793c26e03e4,17,35),(0x73dbd0dc8d6184aee,17,53),(0x1813a9e18f927d9f0,18,43),(0xa3e3b5dc1f332cf8,18,45),(0x2ac136f16584d6d1e,18,54),(0xc1b3e964c64b2fb04,21,44),(0x1525a69acc22d506,21,46),(0xa604c4ff6647ddb5e,21,54),(0x153973bdee7388a04,22,45),(0xb7c8903ea528c5bc6,22,53),(0x172dd2ad185ef0ae0c,24,35),(0x46af37c9ad1ae60,24,39),(0xa0ece452290316288,24,52),(0x51f5a08bb28147f20,24,56),(0xb4d32bf3c58bc640,25,32),(0xc17f7344eac92c350,25,45),(0xafd6a5c95b40b8d80,25,55),(0x48d1604ab32cc7ed0,26,52),(0x2cb085a2a9ca1a1e8,29,29),(0x14751a6859fe59a38,29,32),(0x28fc3524eea0b734,29,38),(0x27b99ca8967e98a,29,40),(0xc96b927c4212d184c,29,46),(0x45e87965be489dbd4,29,50),(0x5e90546dc4f0fe2fc,29,56),(0x387e8ae268ffa506e,30,55),(0xbc8d4364ab3e31e8,30,57),(0x9dd569d6db61ccfb0,31,46),(0xc330ac1e0c733f438,31,48),(0xcbdd5aedd52a97f8,31,52),(0x134b93b5c9fad298,32,39),(0x3a0779d9382378038,32,52),(0xda95f14080fad192,32,54),(0x17d7edaaef7f5521d8,33,36),(0x2854a98e8dc4694b8,33,46),(0x599b85572a619abde,33,52),(0x3445d7ea5b4ce6904,33,53),(0x29b86fe8890d5e74e8,35,35),(0x75654dff3ddd996a4,35,54),(0x1ea092651be43ded0,36,38),(0x7637980ab651c6612,36,55),(0x2b96124bdcfd2055ae,36,57),(0x1d398717f56f06a5e,38,56),(0xb796ead8b8e2263b,39,50),(0x142f3d67136211bae,40,45),(0x3b8861b4fd7f35f5,40,46),(0x10b87b21ea0136b86,40,57),(0xa4d23ec51ba7f5f8,43,52),(0x106194cba46a1757c4,43,53),(0x3bc275bc4e3b4014b,43,55),(0x119e0e1437b63198a8,44,57),(0x35a999ca5f6ce092a,46,56),(0x1c434abe80920dbf12,46,57),(0x1fdfde84ec50c4bc2a,47,47),(0x46d716a405173e3ba,48,48),(0x3827b8a2a3ae21563,48,51),(0x7fa4583f2afd647ce,48,52),(0xa140a64cf1c3c025d,50,53),(0x96a272d7a7d484dc3,53,56),(0x1096a4b3b7bd2cbf22,54,54),(0x8a00918ac354bb1a2,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6235

namespace W113Vega13.C00.N6236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1245b0d2774900,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201310224020306]⟩,⟨2,0x39b59d561d6400,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040131022404]⟩,⟨2,0x10018a90ece2a4,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13602013901330131020302000a]⟩,⟨2,0x28f7f3fcc324fc,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060139020304]⟩,⟨2,0x2d02e18b024710,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201350209020306]⟩,⟨2,0x50ddc8e5a6ec8,0x1201101111000,[.raw 2 0x1f5d57f 10 0x1350209020306013002]⟩,⟨2,0x2492c215b51da8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f0e7cd56e49c8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133012e012b06012c02]⟩,⟨2,0x13cd2d00979d80,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x7adde46d452b8,0x101101210001,[.raw 2 0x375ddfd 12 0x132012c012b060134020304]⟩,⟨2,0xf6742ca4db36c,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13402090401390203020006]⟩,⟨2,0x2456acb9fa496c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013602]⟩,⟨2,0xf10459dffb9f8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x8fab2e4db96ac,0x111021000011,[.raw 2 0x357dff5 10 0x12c020133012e012b06]⟩,⟨2,0x22dd4b6ab0c178,0x111001020011,[.raw 2 0x357dff5 10 0x131020133012e012b06]⟩,⟨2,0x2315b2b8a8e7d0,0x1001121111000,[.raw 2 0x1f5d57f 14 0x1390133012e020902030a013002]⟩,⟨2,0x3fafbf1a0387c,0x110101211001,[.raw 2 0x35ddd7d 14 0x13901330131020302000a013602]⟩,⟨2,0x1873c478cdce40,0x100101211000,[.raw 2 0x37ddd7f 31 0x1390203040f370f3405300f2d012a04200c1d0a1a121602150211040e4b19]⟩,⟨2,0x6586ab2bed1f8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x135edae790dcfe,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x39401c84d3a9e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6236.length) := [(0x150179ddd6bb26c,2,52),(0x663601fbacdc618,2,57),(0x93ae5b189064f0,3,14),(0x1f6189f126bab54,3,15),(0x1df7399a6b9b81c,3,24),(0xd1ab9364134334,3,26),(0x2d51acd5e71f91c,3,33),(0xa74e9f7ce6296,3,40),(0x8e582b4463c1dae,3,45),(0x11d272db9aecdfc,3,46),(0x13b207cff7051e2,3,47),(0x1d34da2870b6232,3,51),(0x3701da71ce19cc8,12,12),(0x77304660b09ca0,12,22),(0x72849d6a911fa0,12,33),(0x1aeb169eb391ff0,12,47),(0x2509ab19c5f1be0,12,48),(0x495ca2c1b16d04,13,56),(0xea4f109d68d548,14,36),(0x15ad36527ab5660,14,46),(0x38e21cc3737bfc,14,48),(0x2079e1b74ef5ce,14,51),(0x430f116c4ef5dc,14,52),(0x58b648a1aaf70,17,52),(0x9c99c683de820,18,32),(0x4e2f574b15e4,22,38),(0x22ba71b7904b4,22,39),(0x6338aaaa65748,22,47),(0x10f6403f9f06efc,22,54),(0x18eec5254305480,24,36),(0x9966d58b487dd8,24,46),(0x9eaf8af9d4c920,24,50),(0x3a1c1d4f1cbf16,24,51),(0xbb62663ee539a0,24,52),(0x906783b9354adc,24,57),(0x2b77e2d20193ae,27,55),(0x10c8dd467e1740,29,29),(0x165b754fee4cb60,29,46),(0x33ede67e848b64,29,50),(0x4d167aada6cdb4,29,56),(0x10a56d7e52155d8,32,36),(0x3fa5ea2721da30,32,47),(0x10e111cc4234dc,32,55),(0x624342224b1b8,32,57),(0x13bc52ac3d9ae50,33,36),(0x1eb239c656e34,33,40),(0x760f6b30898f16,33,51),(0xe8f394743b2de8,36,45),(0x6bd83452523a8,38,56),(0x6dd1a1a9efada,40,50),(0x2e940940e964a,40,56),(0x199fd59d89999c,43,43),(0x1d5732b1df10d64,43,47),(0x39101f528359b3,43,55),(0x19715c97eb09032,45,45),(0x5bd29fb47c5b8c,45,46),(0x1c61a6758d4f98,45,47),(0x82de96ca3c7e,45,50),(0x88c900589796d6,45,51),(0x896bb9797c9750,45,53),(0x3c1e44e14ad4c4,46,50),(0x85ed62c8f6948a,47,47),(0x13d6a264bc66b4a,48,48),(0x170a4cbdcebcba7,48,51),(0x39f9aca23ed0,48,56),(0xb66f6adf860c20,50,52),(0xa1b007be538a82,50,57),(0x2cc38ca5bfd93a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19de969bca4318,![2,-2,-3,0,2,2,-1,-1,0,-1,4,1,-3]),(0x26218a7768d398,![3,1,-1,0,-1,0,-2,3,-4,2,1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t6236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6236

namespace W113Vega13.C00.N6238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x453bf,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020134020904]⟩,⟨2,0x43f68,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201350209020306]⟩,⟨2,8514,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040135020904]⟩,⟨2,31604,0x1010010201110,[.raw 2 0x1df7f57 12 0x1340203040132012c012b06]⟩,⟨2,19988,0x1200100111100,[.raw 2 0x1fdf55f 10 0x133012f012b06012c02]⟩,⟨2,0x24213,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,13257,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201340132012c020308]⟩,⟨2,0x1a794,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020908013602]⟩,⟨2,29884,0x1021010100110,[.raw 2 0x1f777d7 8 0x134020904013602]⟩,⟨2,21025,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013302]⟩,⟨2,13330,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133012e012b06012c02]⟩,⟨2,2614,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1340132012c020308012b02]⟩,⟨2,41404,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6238.length) := [(6707,0,0),(14183,0,1),(13883,0,2),(12470,0,3),(13226,0,4),(13132,0,5),(12201,0,6),(11893,0,7),(12496,0,8),(12730,0,9),(12486,0,10),(14085,0,11),(13697,0,12),(6191,1,1),(12780,1,2),(13409,1,3),(13685,1,4),(13061,1,5),(12910,1,6),(14118,1,7),(12365,1,8),(12585,1,9),(13455,1,10),(12860,1,11),(11798,1,12),(0x135378,1,24),(6503,2,2),(13193,2,3),(13377,2,4),(13067,2,5),(12907,2,6),(13798,2,7),(12552,2,8),(12751,2,9),(13353,2,10),(13177,2,11),(12055,2,12),(53614,2,39),(43223,2,44),(0x3e9a8,3,3),(12511,3,4),(13002,3,5),(13394,3,6),(12865,3,7),(13824,3,8),(13553,3,9),(13354,3,10),(13332,3,11),(13484,3,12),(0x27ac7,3,24),(0x25f035,3,29),(0x381634,3,43),(0x1593b3,3,45),(0x126d93,3,47),(0x929ec,3,49),(0x77777,3,52),(0x1c446b,3,54),(0x4768bf,3,55),(6675,4,4),(12868,4,5),(12804,4,6),(12023,4,7),(13381,4,8),(13176,4,9),(12646,4,10),(13460,4,11),(13774,4,12),(6345,5,5),(13446,5,6),(13609,5,7),(13587,5,8),(13440,5,9),(13404,5,10),(13144,5,11),(12434,5,12),(6864,6,6),(13079,6,7),(13721,6,8),(13639,6,9),(13137,6,10),(12570,6,11),(13983,6,12),(0x82eaa,6,43),(6159,7,7),(13375,7,8),(13616,7,9),(12969,7,10),(13869,7,11),(14187,7,12),(6715,8,8),(13292,8,9),(13087,8,10),(12041,8,11),(14046,8,12),(6681,9,9),(13141,9,10),(12369,9,11),(13387,9,12),(0x3f7d2,9,52),(6570,10,10),(13289,10,11),(13723,10,12),(6725,11,11),(11871,11,12),(6089,12,12),(0x132b55,12,43),(48017,17,43),(66317,18,43),(0x1cd60,18,49),(10426,21,39),(4473,21,44),(0x2980b,22,24),(0x684e1,22,52),(30940,24,25),(0x23467,24,31),(89237,24,35),(0x97258,24,36),(78998,24,47),(89075,24,52),(0x208ef,25,48),(6239,25,55),(1372,27,39),(8661,29,39),(3946,29,47),(17033,29,48),(0x29e71,29,54),(0x19c27,29,55),(73820,31,43),(16934,31,44),(0x3998c,31,46),(0x146dee,31,52),(0x6a665,32,36),(0x4f07a,32,43),(60949,32,47),(17186,32,50),(0xb8853,33,44),(0x71420,33,53),(0x3763a,35,43),(14627,35,50),(0x1f957e,36,43),(0xde726,36,46),(0x2a4c03,36,49),(274,39,39),(4101,39,52),(20734,39,55),(20275,43,51),(87180,43,53),(0xe76f3,44,48),(0xd4c32,44,50),(0xb16fb,44,55),(0x53ea1,46,46),(0x10cf1c,46,48),(0xb87d7,46,50),(0xbe236,47,49),(0x37fd0,47,52),(0x72501,48,48),(0x87219,49,50),(0xd7271,50,52),(0x1266d3,50,53),(0x1d389,52,55),(0xf2837,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(514,![40,-33,-19,16,36,-2,-5,32,-27,-24,3,-23,-33]),(1092,![1,0,-1,0,-1,2,-3,-1,-1,4,1,1,-2]),(62811,![2,-1,-2,3,2,-3,-1,-1,1,-4,2,-1,3]),(69,![22,-8,-19,30,23,-31,-14,-11,9,-40,18,-7,31]),(1100,![23,-40,-26,-13,16,40,-7,-17,-18,8,4,-16,-2]),(1433,![20,-14,-12,-10,5,-26,11,15,23,9,15,-5,-40]),(192,![29,14,16,-5,3,0,-30,7,-40,-26,-1,30,-32])]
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
theorem conclusion : AffineWireTree.Solves t6238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6238

namespace W113Vega13.C00.N6239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10bd411783fff74fcd1ca,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020134020904]⟩,⟨2,0x3fa0852d9618344dcc6c,0x110101021001,[.raw 2 0x35ddf7d 12 0x136020134012e012b020908]⟩,⟨2,0x8a0d8b79884cefc9a734,0x210010000111,[.raw 2 0x3df7fd5 10 0x1300201350209020306]⟩,⟨2,0x21f6037f2e10026221c4,0x210010001111,[.raw 2 0x3df7f55 10 0x1300203040135020904]⟩,⟨2,0x21864f40a784134cdc1c,0x110020000111,[.raw 2 0x35fffd5 14 0x1300201370133012e020902030a]⟩,⟨2,0x4bc3ec30941f7830fd76,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020133012f012c06]⟩,⟨2,0x28ecf8b1961663dd32aa,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133012e012b06012c02]⟩,⟨2,0x1cea8e8e36e43cf7e6b6,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13402000401370209020306]⟩,⟨2,0x2d14610a23698701db0a,0x1011010200111,[.raw 2 0x1d77fd5 31 0x1434053205300f2d012a02210420081d041a04181016040e3c190137020304]⟩,⟨2,0x6a86d5ceac1e96425170,0x1001010120110,[.raw 2 0x1f777d7 12 0x134012e012b020908013602]⟩,⟨2,0x6db9d8353d340b6b8c3c,0x1001121111000,[.raw 2 0x1f5d57f 14 0x1370133012e020902030a013002]⟩,⟨2,0x407384d5e668b2263e8,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013002]⟩,⟨2,0x163100e07b42900ce144,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013302]⟩,⟨2,0x153614006c6c1a1eef7c,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020132020304]⟩,⟨2,0x3870864ff40419494,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6239.length) := [(0x7bf4b9c8ba320561d890,1,24),(0x992fcb614b5fc884ad46,2,39),(0xf6af44f5038ba6d7d7d0,2,45),(0x49c46b4e7896d61c8d5e4,2,55),(0x3d6f9a4d599151323bb84,3,15),(0x52bf9669135e62acc08cc,3,24),(0x60058a8435f1bdd2da788,3,29),(0x1ae52ce10734b76ebe7c,3,33),(0x6deee953a564712d040fa,3,43),(0x2b5f2b50bd4aa46275dfe,3,48),(0x37601e4740d465daecb60,6,29),(0xc8569a6c90c4eeba2c54,12,22),(0x5de918e75f4f08a271e8,13,47),(0xc9e734131b4130bb910,14,47),(0x7fb2bbca260d1ebb063e,14,48),(0x1162a43f26a0bd4cba18,14,50),(0x7333cc1af0bb64cd032c,16,43),(0xa4e814b19513be70e0f8,16,47),(0xfc0480755b380d3fdce2,18,49),(0x134f25210184c1af6a46,18,52),(0x4df1eb69386693a135d8,20,20),(0x91f62f7b73002d0d490,20,39),(0x382e606c0685af369052,20,47),(0x1e0e2d5dcc7a8754800,22,22),(0x14a78ee9063ec253231de,22,45),(0x7d96fccf11c8efec9e06,22,51),(0xae23974a2e7e700415d4,22,52),(0x84dd239ae8219b0d7ec,24,25),(0x8dda096c75fc32930048,24,26),(0xa7406a8c68f4f9b99014,24,31),(0xba460f5aaee2c19741d8,24,33),(0x1f0ad6d87b21c67d27d30,24,36),(0x16399e8110b2d6752d43c,24,46),(0x9cc9b65c2da21764208e,24,47),(0x19403adf86bccab3c8764,24,52),(0x2f9b60e864249f3628f4c,24,55),(0x109b750e75e9ec8b93650,26,47),(0x23981dd552113b95a856,26,48),(0xef5c758563f6281030a,27,52),(0x1c7d1aeadb55bec27db8,27,55),(0x17db10e1b6ee6eca0500,29,29),(0xac965b25c9c9b1e48cdc,29,31),(0x635b8b951f0e6cc4ce,29,39),(0xe31a8f456f28d7af23e,29,55),(0x1ef2b651e970f14fcd528,31,46),(0x471c2441373cec96a022,31,48),(0x59c3ab0c6b7d9f3cd9a50,31,52),(0x1392d16adf84b6c58ef04,32,36),(0x5e12c3ef3641425726e,33,45),(0x15cf033bec9c134948ae0,33,47),(0x16a3d324d8ffe26e42e6a,33,55),(0x94502a3c950c7d4c2dd00,35,48),(0x44c33473a034597919562,36,49),(0x21e9bb2797f25bf0f5c7,38,50),(0xabbeb30f8fdff454448,39,43),(0x1f44719616317a8c140cd,43,51),(0x2c716c7c7b58b5ff0509,43,52),(0x10e1bf2674b8eb0305c8c,43,53),(0x634fe60e553823301e8b,43,54),(0xa13a610ca939fbf4a6be,43,55),(0x225996c19b9b8021fc9e8,44,48),(0x7c53a96b6fd776e384bd,44,50),(0x229d99c997830c93be171,45,50),(0x239a744eed400ec5f1fea,46,50),(0x1c389f4ae071a31c99863,47,47),(0x4f0aa95046d216e4c384,47,48),(0x244cff6cdfde366f40182,47,52),(0x2055d02893a98f9300aa4,48,48),(0x6628c0e1d06f92967ff4,48,54),(0x3e0b9c4e00ff842f6c574,49,50),(0x58adce4073fb5018e040b,50,52),(0x5c127ef6e66059c1e0fe7,50,55),(0x3709acb05699a81623ed7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d02308a82ae0813453c,![2,0,-2,2,2,1,-4,-2,-1,-2,2,0,2]),(0x1ec65c783d7f504df0,![30,-37,12,-15,17,-15,31,13,-6,-40,4,-28,21]),(0x542d0eb81653ef0aa4,![24,-10,-16,11,34,-29,-20,25,18,20,-16,-14,-40])]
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
theorem conclusion : AffineWireTree.Solves t6239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6239

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6239 : AffineWireTree.Solves t6239 goal := N6239.conclusion
theorem solve6238 : AffineWireTree.Solves t6238 goal := N6238.conclusion
theorem solve6237 : AffineWireTree.Solves t6237 goal := AffineWireTree.combine t6237 l6237 goal solve6238 solve6239
theorem solve6236 : AffineWireTree.Solves t6236 goal := N6236.conclusion
theorem solve6235 : AffineWireTree.Solves t6235 goal := N6235.conclusion
theorem solve6234 : AffineWireTree.Solves t6234 goal := AffineWireTree.combine t6234 l6234 goal solve6235 solve6236
theorem solve6233 : AffineWireTree.Solves t6233 goal := N6233.conclusion
theorem solve6232 : AffineWireTree.Solves t6232 goal := AffineWireTree.combine t6232 l6232 goal solve6233 solve6234
theorem solve6231 : AffineWireTree.Solves t6231 goal := N6231.conclusion
theorem solve6230 : AffineWireTree.Solves t6230 goal := N6230.conclusion
theorem solve6229 : AffineWireTree.Solves t6229 goal := AffineWireTree.combine t6229 l6229 goal solve6230 solve6231
theorem solve6228 : AffineWireTree.Solves t6228 goal := AffineWireTree.combine t6228 l6228 goal solve6229 solve6232
theorem solve6227 : AffineWireTree.Solves t6227 goal := AffineWireTree.combine t6227 l6227 goal solve6228 solve6237
theorem solve6226 : AffineWireTree.Solves t6226 goal := N6226.conclusion
theorem solve6225 : AffineWireTree.Solves t6225 goal := N6225.conclusion
theorem solve6224 : AffineWireTree.Solves t6224 goal := AffineWireTree.combine t6224 l6224 goal solve6225 solve6226
theorem solve6223 : AffineWireTree.Solves t6223 goal := N6223.conclusion
theorem solve6222 : AffineWireTree.Solves t6222 goal := N6222.conclusion
theorem solve6221 : AffineWireTree.Solves t6221 goal := N6221.conclusion
theorem solve6220 : AffineWireTree.Solves t6220 goal := AffineWireTree.combine t6220 l6220 goal solve6221 solve6222
theorem solve6219 : AffineWireTree.Solves t6219 goal := N6219.conclusion
theorem solve6218 : AffineWireTree.Solves t6218 goal := N6218.conclusion
theorem solve6217 : AffineWireTree.Solves t6217 goal := AffineWireTree.combine t6217 l6217 goal solve6218 solve6219
theorem solve6216 : AffineWireTree.Solves t6216 goal := AffineWireTree.combine t6216 l6216 goal solve6217 solve6220
theorem solve6215 : AffineWireTree.Solves t6215 goal := AffineWireTree.combine t6215 l6215 goal solve6216 solve6223
theorem solve6214 : AffineWireTree.Solves t6214 goal := AffineWireTree.combine t6214 l6214 goal solve6215 solve6224
theorem solve6213 : AffineWireTree.Solves t6213 goal := N6213.conclusion
theorem solve6212 : AffineWireTree.Solves t6212 goal := N6212.conclusion
theorem solve6211 : AffineWireTree.Solves t6211 goal := N6211.conclusion
theorem solve6210 : AffineWireTree.Solves t6210 goal := AffineWireTree.combine t6210 l6210 goal solve6211 solve6212
theorem solve6209 : AffineWireTree.Solves t6209 goal := AffineWireTree.combine t6209 l6209 goal solve6210 solve6213
theorem solve6208 : AffineWireTree.Solves t6208 goal := AffineWireTree.combine t6208 l6208 goal solve6209 solve6214
theorem solve6207 : AffineWireTree.Solves t6207 goal := AffineWireTree.combine t6207 l6207 goal solve6208 solve6227
theorem solve6206 : AffineWireTree.Solves t6206 goal := N6206.conclusion
theorem solve6205 : AffineWireTree.Solves t6205 goal := N6205.conclusion
theorem solve6204 : AffineWireTree.Solves t6204 goal := AffineWireTree.combine t6204 l6204 goal solve6205 solve6206
theorem solve6203 : AffineWireTree.Solves t6203 goal := N6203.conclusion
theorem solve6202 : AffineWireTree.Solves t6202 goal := N6202.conclusion
theorem solve6201 : AffineWireTree.Solves t6201 goal := AffineWireTree.combine t6201 l6201 goal solve6202 solve6203
theorem solve6200 : AffineWireTree.Solves t6200 goal := N6200.conclusion
theorem solve6199 : AffineWireTree.Solves t6199 goal := N6199.conclusion
theorem solve6198 : AffineWireTree.Solves t6198 goal := N6198.conclusion
theorem solve6197 : AffineWireTree.Solves t6197 goal := AffineWireTree.combine t6197 l6197 goal solve6198 solve6199
theorem solve6196 : AffineWireTree.Solves t6196 goal := N6196.conclusion
theorem solve6195 : AffineWireTree.Solves t6195 goal := AffineWireTree.combine t6195 l6195 goal solve6196 solve6197
theorem solve6194 : AffineWireTree.Solves t6194 goal := N6194.conclusion
theorem solve6193 : AffineWireTree.Solves t6193 goal := AffineWireTree.combine t6193 l6193 goal solve6194 solve6195
theorem solve6192 : AffineWireTree.Solves t6192 goal := AffineWireTree.combine t6192 l6192 goal solve6193 solve6200
theorem solve6191 : AffineWireTree.Solves t6191 goal := AffineWireTree.combine t6191 l6191 goal solve6192 solve6201
theorem solve6190 : AffineWireTree.Solves t6190 goal := N6190.conclusion
theorem solve6189 : AffineWireTree.Solves t6189 goal := AffineWireTree.combine t6189 l6189 goal solve6190 solve6191
theorem solve6188 : AffineWireTree.Solves t6188 goal := N6188.conclusion
theorem solve6187 : AffineWireTree.Solves t6187 goal := N6187.conclusion
theorem solve6186 : AffineWireTree.Solves t6186 goal := N6186.conclusion
theorem solve6185 : AffineWireTree.Solves t6185 goal := AffineWireTree.combine t6185 l6185 goal solve6186 solve6187
theorem solve6184 : AffineWireTree.Solves t6184 goal := AffineWireTree.combine t6184 l6184 goal solve6185 solve6188
theorem solve6183 : AffineWireTree.Solves t6183 goal := AffineWireTree.combine t6183 l6183 goal solve6184 solve6189
theorem solve6182 : AffineWireTree.Solves t6182 goal := N6182.conclusion
theorem solve6181 : AffineWireTree.Solves t6181 goal := N6181.conclusion
theorem solve6180 : AffineWireTree.Solves t6180 goal := N6180.conclusion
theorem solve6179 : AffineWireTree.Solves t6179 goal := N6179.conclusion
theorem solve6178 : AffineWireTree.Solves t6178 goal := AffineWireTree.combine t6178 l6178 goal solve6179 solve6180
theorem solve6177 : AffineWireTree.Solves t6177 goal := AffineWireTree.combine t6177 l6177 goal solve6178 solve6181
theorem solve6176 : AffineWireTree.Solves t6176 goal := AffineWireTree.combine t6176 l6176 goal solve6177 solve6182
theorem solve6175 : AffineWireTree.Solves t6175 goal := AffineWireTree.combine t6175 l6175 goal solve6176 solve6183
theorem solve6174 : AffineWireTree.Solves t6174 goal := AffineWireTree.combine t6174 l6174 goal solve6175 solve6204
theorem solve6173 : AffineWireTree.Solves t6173 goal := N6173.conclusion
theorem solve6172 : AffineWireTree.Solves t6172 goal := N6172.conclusion
theorem solve6171 : AffineWireTree.Solves t6171 goal := AffineWireTree.combine t6171 l6171 goal solve6172 solve6173
theorem solve6170 : AffineWireTree.Solves t6170 goal := N6170.conclusion
theorem solve6169 : AffineWireTree.Solves t6169 goal := AffineWireTree.combine t6169 l6169 goal solve6170 solve6171
theorem solve6168 : AffineWireTree.Solves t6168 goal := N6168.conclusion
theorem solve6167 : AffineWireTree.Solves t6167 goal := AffineWireTree.combine t6167 l6167 goal solve6168 solve6169
theorem solve6166 : AffineWireTree.Solves t6166 goal := N6166.conclusion
theorem solve6165 : AffineWireTree.Solves t6165 goal := N6165.conclusion
theorem solve6164 : AffineWireTree.Solves t6164 goal := AffineWireTree.combine t6164 l6164 goal solve6165 solve6166
theorem solve6163 : AffineWireTree.Solves t6163 goal := AffineWireTree.combine t6163 l6163 goal solve6164 solve6167
theorem solve6162 : AffineWireTree.Solves t6162 goal := AffineWireTree.combine t6162 l6162 goal solve6163 solve6174
theorem solve6161 : AffineWireTree.Solves t6161 goal := AffineWireTree.combine t6161 l6161 goal solve6162 solve6207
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v5987 : Valid t5987 x := by
      refine push_valid 38 t5986 ⟨l5986, false⟩ x v5986 ?_
      change 0 ≤ evalLinear l5986 x
      rw [e5986]
      exact hpos 6739 (by decide)
    have e5987 : evalLinear l5987 x = signedMass w 3207 := eval_mask w 3207 l5987 (by decide +kernel)
    have v5988 : Valid t5988 x := by
      refine push_valid 38 t5987 ⟨l5987, false⟩ x v5987 ?_
      change 0 ≤ evalLinear l5987 x
      rw [e5987]
      exact hpos 3207 (by decide)
    have e5988 : evalLinear l5988 x = signedMass w 3667 := eval_mask w 3667 l5988 (by decide +kernel)
    have v5989 : Valid t5989 x := by
      refine push_valid 38 t5988 ⟨l5988, false⟩ x v5988 ?_
      change 0 ≤ evalLinear l5988 x
      rw [e5988]
      exact hpos 3667 (by decide)
    have e5989 : evalLinear l5989 x = signedMass w 3214 := eval_mask w 3214 l5989 (by decide +kernel)
    have v6055 : Valid t6055 x := by
      refine push_valid 38 t5989 ⟨negLinear l5989, true⟩ x v5989 ?_
      change 0 < evalLinear (negLinear l5989) x
      rw [evalLinear_neg, e5989]
      exact neg_pos.mpr (hneg 3214 (by decide))
    have e6055 : evalLinear l6055 x = signedMass w 2643 := eval_mask w 2643 l6055 (by decide +kernel)
    have v6161 : Valid t6161 x := by
      refine push_valid 38 t6055 ⟨negLinear l6055, true⟩ x v6055 ?_
      change 0 < evalLinear (negLinear l6055) x
      rw [evalLinear_neg, e6055]
      exact neg_pos.mpr (hneg 2643 (by decide))
    exact solve6161 x (fun j => hw.nonneg _) (weights_mass w hw) v6161
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
