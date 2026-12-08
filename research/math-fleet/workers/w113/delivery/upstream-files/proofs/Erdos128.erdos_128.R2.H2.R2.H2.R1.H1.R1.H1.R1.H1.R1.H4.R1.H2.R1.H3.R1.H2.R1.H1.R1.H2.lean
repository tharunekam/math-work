import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
def t6271 := AffineClosure.negative t5987 l5987
def l6271 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t6272 := AffineClosure.positive t6271 l6271
def l6272 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6273 := AffineClosure.positive t6272 l6272
def l6273 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6399 := AffineClosure.negative t6273 l6273
def l6399 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t6400 := AffineClosure.positive t6399 l6399
def l6400 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6401 := AffineClosure.positive t6400 l6400
def l6401 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6402 := AffineClosure.positive t6401 l6401
def l6402 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6403 := AffineClosure.positive t6402 l6402
def l6403 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6404 := AffineClosure.positive t6403 l6403
def t6405 := AffineClosure.negative t6403 l6403
def l6405 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6406 := AffineClosure.positive t6405 l6405
def t6407 := AffineClosure.negative t6405 l6405
def t6408 := AffineClosure.negative t6402 l6402
def t6409 := AffineClosure.negative t6401 l6401
def l6409 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6410 := AffineClosure.positive t6409 l6409
def l6410 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6411 := AffineClosure.positive t6410 l6410
def t6412 := AffineClosure.negative t6410 l6410
def t6413 := AffineClosure.negative t6409 l6409
def l6413 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6414 := AffineClosure.positive t6413 l6413
def t6415 := AffineClosure.negative t6413 l6413
def l6415 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6416 := AffineClosure.positive t6415 l6415
def l6416 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t6417 := AffineClosure.positive t6416 l6416
def l6417 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6418 := AffineClosure.positive t6417 l6417
def t6419 := AffineClosure.negative t6417 l6417
def l6419 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6420 := AffineClosure.positive t6419 l6419
def l6420 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t6421 := AffineClosure.positive t6420 l6420
def t6422 := AffineClosure.negative t6420 l6420
def t6423 := AffineClosure.negative t6419 l6419
def l6423 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t6424 := AffineClosure.positive t6423 l6423
def l6424 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t6425 := AffineClosure.positive t6424 l6424
def t6426 := AffineClosure.negative t6424 l6424
def t6427 := AffineClosure.negative t6423 l6423
def l6427 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6428 := AffineClosure.positive t6427 l6427
def t6429 := AffineClosure.negative t6427 l6427
def t6430 := AffineClosure.negative t6416 l6416
def t6431 := AffineClosure.negative t6415 l6415
def t6432 := AffineClosure.negative t6400 l6400
def l6432 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6433 := AffineClosure.positive t6432 l6432
def l6433 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6434 := AffineClosure.positive t6433 l6433
def t6435 := AffineClosure.negative t6433 l6433
def l6435 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t6436 := AffineClosure.positive t6435 l6435
def t6437 := AffineClosure.negative t6435 l6435
def t6438 := AffineClosure.negative t6432 l6432
def l6438 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6439 := AffineClosure.positive t6438 l6438
def t6440 := AffineClosure.negative t6438 l6438
def l6440 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6441 := AffineClosure.positive t6440 l6440
def t6442 := AffineClosure.negative t6440 l6440
def l6442 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6443 := AffineClosure.positive t6442 l6442
def t6444 := AffineClosure.negative t6442 l6442
def l6444 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t6445 := AffineClosure.positive t6444 l6444
def l6445 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t6446 := AffineClosure.positive t6445 l6445
def t6447 := AffineClosure.negative t6445 l6445
def t6448 := AffineClosure.negative t6444 l6444
def t6449 := AffineClosure.negative t6399 l6399
def l6449 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6450 := AffineClosure.positive t6449 l6449
def l6450 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6451 := AffineClosure.positive t6450 l6450
def l6451 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t6452 := AffineClosure.positive t6451 l6451
def l6452 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6453 := AffineClosure.positive t6452 l6452
def l6453 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6454 := AffineClosure.positive t6453 l6453
def t6455 := AffineClosure.negative t6453 l6453
def l6455 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6456 := AffineClosure.positive t6455 l6455
def l6456 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6457 := AffineClosure.positive t6456 l6456
def t6458 := AffineClosure.negative t6456 l6456
def t6459 := AffineClosure.negative t6455 l6455
def t6460 := AffineClosure.negative t6452 l6452
def l6460 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6461 := AffineClosure.positive t6460 l6460
def t6462 := AffineClosure.negative t6460 l6460
def t6463 := AffineClosure.negative t6451 l6451
def l6463 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t6464 := AffineClosure.positive t6463 l6463
def l6464 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6465 := AffineClosure.positive t6464 l6464
def l6465 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6466 := AffineClosure.positive t6465 l6465
def t6467 := AffineClosure.negative t6465 l6465
def t6468 := AffineClosure.negative t6464 l6464
def l6468 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6469 := AffineClosure.positive t6468 l6468
def t6470 := AffineClosure.negative t6468 l6468
def t6471 := AffineClosure.negative t6463 l6463
def l6471 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6472 := AffineClosure.positive t6471 l6471
def t6473 := AffineClosure.negative t6471 l6471
def t6474 := AffineClosure.negative t6450 l6450
def l6474 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t6475 := AffineClosure.positive t6474 l6474
def l6475 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6476 := AffineClosure.positive t6475 l6475
def l6476 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6477 := AffineClosure.positive t6476 l6476
def t6478 := AffineClosure.negative t6476 l6476
def l6478 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6479 := AffineClosure.positive t6478 l6478
def t6480 := AffineClosure.negative t6478 l6478
def t6481 := AffineClosure.negative t6475 l6475
def l6481 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t6482 := AffineClosure.positive t6481 l6481
def l6482 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6483 := AffineClosure.positive t6482 l6482
def l6483 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t6484 := AffineClosure.positive t6483 l6483
def t6485 := AffineClosure.negative t6483 l6483
def t6486 := AffineClosure.negative t6482 l6482
def t6487 := AffineClosure.negative t6481 l6481
def l6487 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6488 := AffineClosure.positive t6487 l6487
def l6488 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6489 := AffineClosure.positive t6488 l6488
def t6490 := AffineClosure.negative t6488 l6488
def t6491 := AffineClosure.negative t6487 l6487
def t6492 := AffineClosure.negative t6474 l6474
def l6492 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6493 := AffineClosure.positive t6492 l6492
def t6494 := AffineClosure.negative t6492 l6492
def t6495 := AffineClosure.negative t6449 l6449
def l6495 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6496 := AffineClosure.positive t6495 l6495
def l6496 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6497 := AffineClosure.positive t6496 l6496
def t6498 := AffineClosure.negative t6496 l6496
def l6498 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6499 := AffineClosure.positive t6498 l6498
def t6500 := AffineClosure.negative t6498 l6498
def t6501 := AffineClosure.negative t6495 l6495
def l6501 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t6502 := AffineClosure.positive t6501 l6501
def l6502 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6503 := AffineClosure.positive t6502 l6502
def l6503 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6504 := AffineClosure.positive t6503 l6503
def t6505 := AffineClosure.negative t6503 l6503
def l6505 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6506 := AffineClosure.positive t6505 l6505
def t6507 := AffineClosure.negative t6505 l6505
def t6508 := AffineClosure.negative t6502 l6502
def l6508 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6509 := AffineClosure.positive t6508 l6508
def t6510 := AffineClosure.negative t6508 l6508
def t6511 := AffineClosure.negative t6501 l6501
def l6511 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6512 := AffineClosure.positive t6511 l6511
def t6513 := AffineClosure.negative t6511 l6511
def l6513 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6514 := AffineClosure.positive t6513 l6513
def t6515 := AffineClosure.negative t6513 l6513
end W113Vega13.C00

namespace W113Vega13.C00.N6404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x727ba37691355cb71df0d2,0x110101010002,[.raw 2 0x35dddff 8 0x136020135020104]⟩,⟨2,0x3f08b01505845bc722bc58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x76fb6d904671e48ad9b56,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2257f70cfe2b8ca8520ee,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x1b9e7b018ae53df6d09b4,0x1001010121100,[.raw 2 0x1f7775f 10 0x134020c040136020104]⟩,⟨2,0x198c9227206f6700aab9ae,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x6a3509c747a10b5473196,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x6774f3723e180529e5c74,0x1001010121110,[.raw 2 0x1f77757 10 0x134020c020106013602]⟩,⟨2,0x108d89838072019d67f14c,0x110101020011,[.raw 2 0x35ddff5 10 0x1360201040134020c04]⟩,⟨2,0x8cb98bc73850d7925e150,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x586badd7e383d7e1c5192,0x10110121100,[.raw 2 0x3dd775f 10 0x1340224020a06012f02]⟩,⟨2,0x1e4fef7099c7215f0a04d8,0x1101001020011,[.raw 2 0x177dff5 10 0x12f0201340224020a06]⟩,⟨2,0x6034452f55eb7d2b190a8,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6404.length) := [(0x59075910b44995b72c37f0,1,19),(0x105700f7c16dd5910d93b4,1,33),(0x3e76b11f907b5d0d070b10,13,20),(0x2566dd4eaaa26c79662c82,13,45),(0x1cbb89cb571cd0e44152ac,13,53),(0xa2c8d7f54374afd3a4a172,13,56),(0x10105e69a3e9873e0b7490,14,22),(0x148ad372bce6f70eb587e,14,39),(0x879ead2f17f788593238ec,14,44),(0x3dc41fcd3202bd89f7f6a6,15,56),(0x11da3bb3b11f566d6725b8,16,16),(0x1c996011368bbbd331fa4c,16,24),(0x46a24bb6a1c87685f6303c,16,46),(0x3b0fdb3e4d3711017184f0,16,47),(0x14c258e5025c2deefef170,20,32),(0x94c4c2f78ef03bfc348a,20,40),(0x147b71a1e06e74e81328c,20,48),(0x459f76b49d79f8128b713a,20,50),(0x8baba56fac152bea9a0f32,20,54),(0x27b91577aa2717d7b478e0,20,56),(0x28cafc7cccbf86662738a,21,39),(0x5ef4b2db786511145bee94,21,56),(0x26b7d524fcc4dcce28ab50,22,22),(0x242e920adda31bb42842a0,22,32),(0x5f188e910dbd8f3c3da1e,22,39),(0x48f824fc0cbb496d9d2250,22,49),(0x1832c670c90336844f668c,22,56),(0x8b953ed623892656618a78,23,52),(0x15347084db9de3a9de46a4,24,52),(0xf67dc73e1c9fed47cb5f0,25,33),(0x43ed937e41ce43c9b81f4,25,47),(0x14906e5421fa28ae0ba9f0,25,52),(0x156e4d923706a47e01f78e0,26,35),(0x3feb45ace85f63acc35508,26,46),(0x60661c4f355d0a74dc817c,26,47),(0x1d56adafb4b3fa7ff4ee2c,26,56),(0x11ba22b1e5d0d1ae83c53a,27,49),(0xaa4787873eb9cd48dc104,29,29),(0x9062a562a081b19ebfa488,29,36),(0x86ff30b4fa20ee4a699f0,29,39),(0x43f7a1420ae5381052c860,29,51),(0x26acc2982c692ce0a8bcf6,29,54),(0x43345a51d774357ef94c0,30,30),(0x46bde1826f524de3b66d8,30,32),(0x2cde9c2e7c916480cbe4fe,30,43),(0x58eecbacf492013d66014,30,56),(0xddf499ddf219e3c782f468,32,34),(0x5a8ffc39718fab4e270d38,32,36),(0x483687db8db890c8c153c,32,42),(0x24b7921c052ac8b33f7434,32,43),(0x47f14945e0d69595d5bc4a,32,51),(0x27875892a09a85c985dd00,32,53),(0x911428764d79e5792aba74,32,56),(0x65977230fe581a26235208,33,35),(0x2e6b2d7a2c9fd45fc618e,33,39),(0xfd2abbb2d344b3cc5f3a28,33,56),(0x153ff9ad82a7804025a8d2,36,38),(0x1116c626512d015351f18a,36,41),(0xf565b84456f91ddca6845,38,56),(0xb4eb2a6042fbc16a010c,39,39),(0x790840292a4b45f2fa215,39,46),(0x3ffbcb36945d5d57e68b9,39,47),(0xf7e4c683723cfa5e8c30f,39,49),(0x12d224cd54962430b375e8,39,50),(0x132833a34bab03dc61312f,39,52),(0x5f56ba54764784944dda,40,52),(0x8fae62f539cc2c7d245ea,41,51),(0xe0c63d08bb4ae80f32709,41,56),(0x7b90e6a8ea86cbd626a89,42,49),(0xf186b66df507501d4977b,42,50),(0x7ea3071ff59be007adab3,42,52),(0x88f99e0c77bc4ce11ca4a,43,43),(0x80034ad9345f982e2b19e6,43,52),(0x5f57d6401826a836af0146,44,44),(0x4a6392ef30d46af283ae95,46,47),(0x29aa4deef9aa5a3c64ea92,47,47),(0xbb50effbaf4fa0fcf2ace9,50,53),(0x38722e44b9f5875511028e,51,51),(0x194c79d5074d84ea873525,52,53)]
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
theorem conclusion : AffineWireTree.Solves t6404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6404

namespace W113Vega13.C00.N6406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x17bf66935716ed35192,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11c3f2ab291dc63bdfa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15ae48cba8f2aa3856c,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020304]⟩,⟨2,0x15355bb8a40ac7835ba,0x110101010002,[.raw 2 0x35dddff 8 0x136020135020104]⟩,⟨2,0x46cf4966aee9c818,0x101001211001,[.raw 2 0x377dd7d 12 0x13702230203060138022404]⟩,⟨2,0x15f4fd7171f23e142c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x26eed6b3cf45cd2bee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x62f503b790c4770234,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013602]⟩,⟨2,0x4a784d9e1d116c5fc8,0x1001010121110,[.raw 2 0x1f77757 10 0x134020c020106013602]⟩,⟨2,0x156be8680ea9e79250,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x193552193ca0fefb10e,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,0x6593df8fad9a25c27e,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x7af0dc61747d082822,0x120101011001,[.raw 2 0x37ddd7d 8 0x136020304013802]⟩,⟨2,0x2cdd51936aec680df4,0x101001210001,[.raw 2 0x377ddfd 12 0x13702230401380224020306]⟩,⟨2,0x3b3b819d59d5e5c01a,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x783d30120d95ae70fa,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x20e18a81feeb00d2c,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6406.length) := [(0xa260d13fdf3fea3688,3,14),(0x1191813b299479337ca,3,40),(0xc31ed3a8f3dce69ef0,3,53),(0x1658905637bec7fde54,13,57),(0x2106bd7ffbe7c80eb26,14,57),(0x4770d69a222341e114,15,36),(0x17c7ae2f87e4333e10,16,54),(0x19b0b58c2514b2b1e84,19,57),(0x21af67af081d468d14,20,39),(0x109fb253b743ded280e,20,51),(0x182430809d3843629a2,20,54),(0x3150766f64bac9113b4,22,35),(0x1591e882444161ef5a,22,39),(0xd6fd9f0a9759ae53c,22,47),(0xb757405058543c5694,22,49),(0x30b671b8dc02f13325c,24,57),(0x24ba190e265dcfffba,25,51),(0x2c132f0412e80fbdac,25,52),(0x10ebe44f4bedc49493e,25,57),(0x626fca0f5e21c5026c,26,35),(0x347074b9acd474a1680,26,57),(0x3192489d7e76ff7294,29,35),(0x113cb8e6ba4c1772ca8,29,36),(0x1670cc7086d5456b12,29,39),(0x29635bfd35470ce83b4,29,51),(0x67617e67ab319c50dac,29,54),(0x7fbea7700d2f439f8,29,57),(0x116de9b377bd63bde0c,30,51),(0x2ed96ebfb26be4e8fba,30,52),(0xe6ef1475406b0d715c,30,54),(0x15cd014c760a354e4b8,30,55),(0x297724d93c5a0d41aea,31,49),(0xaa4b7d76029d2be704,32,34),(0x7e0c9a83ab616793090,32,36),(0x2a58102983c37d09da,32,43),(0x16959f29e99bf405fde,32,53),(0x70873af4e399f40b2e,32,55),(0x6f5fe579130a1d24b2c,33,35),(0x52de2c7cceafbb68f2,33,39),(0x235467a08932edb3bb8,33,57),(0x8f5b54772baf1dd95f4,34,46),(0x1b63bb00f20dedc06750,35,43),(0x2cc504615c8b0006bbe,35,50),(0x13d9606152ae01a15b7a,35,51),(0xebabe98e99a58d17084,35,53),(0x12c1c65d56544d986e4,36,38),(0x5f49fbb3e0b4e01526,36,41),(0xfda16b1716e4b164f9a,36,43),(0x7ffe578063a5e6791,39,50),(0x22146fc513f98e07e2,39,51),(0x60fc3a9a90064aafd1,39,52),(0x763e5916b3ff14ed9e,39,56),(0xad4ae273694564d49,40,50),(0x5df3cdf74e0b2ef814,40,52),(0x580fcf728ee334e64b,40,54),(0x426400057b3e70a1c,42,52),(0x8bd65431f8ebda7bf0,43,43),(0x22ba1b52a1309d5116c,43,49),(0x7c5a1dd806cf8b89917,44,46),(0x720f9e188963a60ed0a,44,49),(0x382574d225deecf3643,44,52),(0x7d5cda5c067fff6ca93,45,46),(0x980dfba6d917e2e480b,45,50),(0x27c0b983a237f7f7f2,45,57),(0x39fb1efb39f691b64c,47,47),(0x21d4c63700c6ca26f18,47,57),(0x59f4640ce6fc870b3cc,49,53),(0xf4f7bac2f7b6644c59,49,55),(0x99bf5c846d83ca5a398,50,53),(0x3851a1fcc6f83a9980a,50,57),(0x3ace3451993ca24f45f,51,51),(0x65511a966bdb99f492d,52,53),(0x47934d96abf4b6a878a,52,54),(0xb5e2fae5ba499d22eeb,52,55),(0xcdd58b1fb64a6a827da,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6406

namespace W113Vega13.C00.N6407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf5681482644d3c98,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb4c843850026aad8,0x120101010001,[.raw 2 0x37dddfd 8 0x136020138020304]⟩,⟨2,0xbe063444d020c2dc,0x110101010002,[.raw 2 0x35dddff 8 0x136020135020104]⟩,⟨2,0x8eecaf050e0442c,0x101201010011,[.raw 2 0x377ddf5 12 0x13702010401390224020306]⟩,⟨2,0xf7afb49b36aa0bc,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013602]⟩,⟨2,0x9fd490b1716a95c0,0x1001010121110,[.raw 2 0x1f77757 10 0x134020c020106013602]⟩,⟨2,0x7e5364234212bad4,0x2101001010011,[.raw 2 0x377ddf5 10 0x12f0201390224020306]⟩,⟨2,0x7d3bbb7bee0aed78,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x12f020139012c012b022402030a]⟩,⟨2,0xa29820c77863f108,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x5e2f2affc1ffbb0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x327611cf3ffa4be4,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x12e020139012c012b022402030a]⟩,⟨2,0x72a569fd1bbe0a48,0x2010110101100,[.raw 2 0x3dd775f 10 0x1390224020306012f02]⟩,⟨2,0x232cc3fbe593e504,0x10110121100,[.raw 2 0x3dd775f 12 0x1340132012c022408012f02]⟩,⟨2,0x28b542c9f9731de8,0x210110101100,[.raw 2 0x3dd775f 14 0x139012c012b022402030a012f02]⟩,⟨2,0x55fd6cb6cfa0971c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x21c9ea23bdb75e80,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0xe8d327fa70fe30c,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6407.length) := [(0x855b278e6633ac64,1,39),(0xc572a395ba4916f60,1,49),(0x579dc7ea87b9822c4,1,51),(0xe500882a36f2cc198,1,53),(0x65ed5e5501ae6930,3,13),(0x2121b9d370b940e8,3,24),(0x457b3c1482735a0f8,3,26),(0x276852c647317f6a4,3,33),(0x35f07a29c07cd4ba,3,40),(0x24b38c0131295c908,3,47),(0x117e542db441c86c0,3,50),(0x1d737d0620eb6fbc86,3,54),(0xf3bb564c9b7b59b0,13,53),(0xbfe7aedc29620438,14,52),(0x57fab44684c23a18,16,52),(0xd549bbf23792e050,18,52),(0x37ce8a464f3974b08,19,36),(0x1376d2fd4c9f94a98,20,36),(0x125a3d9ef8754cb88,22,35),(0x12f9bff55eb87400,22,39),(0x7268bae05298056c,22,49),(0x241b5e8d1706150c,22,53),(0x1b75c70645e60f48,24,35),(0xd55698ca424cc800,25,36),(0x245b4edd45402ed70,25,43),(0x4844ad591dff124c,25,51),(0x2e3998792b9ed9394,25,52),(0x174b60ff0c6928568,26,35),(0x1018c15dd11da71a8,29,36),(0x2dff9a59a4fc8ae4,29,49),(0x2a3ddbdfa7e6c5344,29,51),(0x1076e9cc4cf91da78,29,54),(0xeaf68916a6caf44,31,46),(0x1607a0881fe962148,31,47),(0x248f4f902fbfc22f4,31,49),(0x3d35639c951802ed4,31,52),(0x2c2825656b4882860,32,36),(0x80aab2cd5843e4c4,32,43),(0x142d30d41d35ba214,32,55),(0x339b87ee166fb5e8,33,35),(0x240e78618b5bdc120,33,36),(0x1bbfae4cb1f2b374,33,39),(0x1a09988810b475374,33,44),(0x68fcca22ebb8f4ec4,35,43),(0x98701b61d90411310,35,51),(0xa6feb69c24af8ad50,35,53),(0xc954fd21605468758,35,55),(0x1c683fd7527a7568,36,41),(0x3da0ba17e20b0ae4,36,43),(0x51b158d812a53e6e8,36,50),(0x12e588031361c344,39,51),(0x17265dc025f11bbc,39,52),(0x50ed11e5c8c8d7c,40,46),(0xe01e3cf85157640,40,52),(0x3338c2509823242,42,52),(0x50111d718a4d54cbe,43,43),(0x1ad186dddfb0e1e3e,43,50),(0x1134c6d583052fb56,44,46),(0x2b457f44e8cb3c990,45,46),(0x27627a9c055141aae,45,50),(0x3937419bef96f3fd8,45,54),(0x2431d7f961af83e0e,46,47),(0xfee4b9312a4d9cc2,46,53),(0x63a96e2a619ceb98,46,55),(0xa27dc3926a0a32010,47,47),(0x1534e9c2cda88333a,47,53),(0x1da36b17b0ccec7e1,48,48),(0xd7d3c03f1575bfa0,49,52),(0x86363f1c5e10b186,49,53),(0x46293c1f35afc75a6,50,53),(0x14af8ee7a9d64d9f3,51,51),(0x11979a279492de062,52,53),(0x14f73c56ead8ba60,53,56),(0x3a1c5eb48db46463a,54,54),(0x152af1ad6d9e7fa18,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6407

namespace W113Vega13.C00.N6408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x58718f07b86312,0x120101010001,[.raw 2 0x37dddfd 8 0x136020137020904]⟩,⟨2,0x2384b6435b3914,0x110101020001,[.raw 2 0x35ddffd 29 0x1360232372d342d2f052e052b012708210a1d0a1a0819121808105f19]⟩,⟨2,0x477f80a63a08c,0x110101010002,[.raw 2 0x35dddff 8 0x136020135020104]⟩,⟨2,0x3ffa21459b8d06,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x547355bfaed54c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xd5fadc0fe09dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x104abe477ef038,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2dc590b75f77c4,0x1101001020011,[.raw 2 0x177dff5 21 0x12f021e373c365534193201293c240a1f0c145511]⟩,⟨2,0x17fad403568e6e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x2d1f9388db344c,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x7b9fb6bf2b216,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a3705360a330f2c0a2402190416021502121413]⟩,⟨2,0x155e7a06d92db0,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013602]⟩,⟨2,0x728d5c1ed9a7e,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013602]⟩,⟨2,0x4f76536c5fb3e,0x1010010201111,[.raw 2 0x1df7f55 27 0xf370a360535052f14240a23021f021a061619130133012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6408.length) := [(0x133cd032c3bd8ec,3,24),(0xf411874fdb4ca,3,40),(0xcbb89267074b52,3,45),(0x489ffee0883bede,3,47),(0x1736d2c14953d10,3,50),(0x871f54d8165156,3,53),(0x8c6bdded5ef84c2,3,54),(0xff7891c9491208,15,36),(0x44a391a1c8ddc,16,55),(0x8a09f1e5cfcb8,17,43),(0x6a432097097e9a,18,43),(0x4a075ab4103820,18,52),(0xa6a3868a382e84,18,55),(0x158fd51281eca,19,43),(0xc35efff4ef6a34,20,35),(0x54b403b6c1c7b8,20,55),(0x45b4c4fa6e42,22,39),(0x6879279e339fe4,22,47),(0xbec00dbe06ac98,24,35),(0x127e82a122fce0,24,36),(0xd0837cc429d1e2,25,43),(0x12d381189160b6,25,45),(0x1e73e1cdcb6e52,25,47),(0x8495e481eec192,26,43),(0x5a284d582fc7e,26,47),(0x1ce87ba5e1513d0,29,35),(0x2186e85fa3d0938,29,36),(0x11f739684086cc,29,39),(0xae810a02a7e37e,29,45),(0x7917bb81eb3868,29,46),(0x70dc9a2a5285a2,29,47),(0x1ca50ff8012f10,29,53),(0xe644db5304aaba,29,54),(0x2ce3573ef3c53c,29,55),(0xf50244e07f6abc,30,36),(0x4d84c59442b60,31,39),(0x72cae94900b48,31,49),(0x1918b30424edf0a,31,52),(0x1204d9045b108c,32,36),(0x12f8e06223c5dac,33,36),(0x2d18e6666577c2,33,43),(0x1927628517085ae,33,44),(0x52444dda6903b4c,34,51),(0x62d23d7cf8205c,35,45),(0x77ea3499217cb4,35,47),(0x1672cd141ac5560,35,51),(0x1abf14206b5618e,35,53),(0x32f118e504eb02a,36,46),(0x15995c6b4f45db0,36,55),(0x315a230b9de17,39,52),(0x19345ce330ecf,39,53),(0x992592c7ea6c9,40,52),(0x8d19a0726e21a,40,55),(0x45c5b9f5abf7b,42,43),(0x367dd3f10e3c7,42,55),(0x19c4eeea029a22c,43,43),(0x18d257771c40c6,43,47),(0x152ba848ef41f16,43,50),(0x2ef7004ea9d0f7,43,54),(0x82839cbadcbdd,44,46),(0x15123a0558e380,44,49),(0x117e7593ed0d094,44,52),(0x1d8d4255313e55d,44,53),(0x15953b4a87b19fb,45,45),(0x316669a11d36b4,45,47),(0x46e1b40f779200,45,48),(0x1b3b3a60180f295,45,54),(0x1046b5b93c939c,45,55),(0xf18a2a89699ed6,46,46),(0xebb047f5774230,47,47),(0x50b4f75452147,47,52),(0xb42494b3b6e21d,48,48),(0x77fb81b86763e6,48,53),(0x3ff74a81afc325,48,54),(0x1ba023fa5c0394f,51,51),(0x2000579d136b8f,52,53),(0x2f77794f28f0a59,53,55),(0x1c0ae0426f8b67e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6408

namespace W113Vega13.C00.N6411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x14bd11ebb2ef190778,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6637244009efdfac0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370136013206012c02]⟩,⟨2,0x53b1b6bf6fc6e215c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x83ec392436806d300,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224020a06013602]⟩,⟨2,0x15262656b20fa9d11c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201380224020a06]⟩,⟨2,0x2c2e77f601ae00aa0,0x110101010201,[.raw 2 0x35dddfd 10 0x1370132013106013602]⟩,⟨2,0x153ee215a5fe62fd2c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xdcbb920b954986a28,0x101001020011,[.raw 2 0x377dff5 8 0x138020132020704]⟩,⟨2,0x35399b2ed2be6eb00,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201360224020a06]⟩,⟨2,0x26558960cd5e92524,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7464854e2e8f199cc,0x1002010101110,[.raw 2 0x1ff7757 8 0x136020137020a04]⟩,⟨2,0x468f87158286c638,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x7a1ee44764ad662c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4f9bcebc1424bd578,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x2831825580cdf6b8,0x1101001020011,[.raw 2 0x177dff5 10 0x12f0201340224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6411.length) := [(0x6fe5ce0f6aeaf35290,3,3),(0x4e886a4a599ced7e8,3,38),(0x354dea16fbc7f47e4,3,40),(0x573d18301839d2ca20,3,46),(0x44cf508376f4c22588,3,47),(0x1b3e20f19ad62d8d68,3,48),(0x4548898260c19f3920,3,52),(0x1ea2d6f5af026f80bc,3,53),(0x7d1d3b3a3b71cfdfe8,12,12),(0x9b5f1c4ed74b127414,12,47),(0x2593960cf024ee3188,13,45),(0x87731dc11ecd13900,13,47),(0x15df574a2177268930,13,56),(0x43ddd76e310e9b644,15,45),(0x77f5f8f5059a2f5d4,16,45),(0x65dc50f94e9ecd644,18,36),(0x309c58aa3fad56b28,18,52),(0x2657090787cc03f110,20,35),(0xff9f13de326f99f38,20,51),(0xbbd3d06336a8cac18,22,51),(0x7384045e3f52bdba0,22,53),(0x2f839b400d460c7b50,24,35),(0x6dab3d63c076e700f4,24,36),(0x8fa9f46f35b071c568,26,36),(0x4d8c8a4aa65b91e780,27,36),(0xe2a3dc5a9a4ce1f74,28,36),(0xe945891558d223570,29,44),(0x24164f14281ed3a50c,29,45),(0x2a29841acaa6510a8c,29,51),(0xe8d765009dceeadc0,31,49),(0x5049326fc7d7b329c,31,53),(0x5a2f6e87cb79b1cba4,32,36),(0xe1ab414f037c701c8,32,55),(0x123fe96e22ce2fad10,33,36),(0x88e2c734b812d6c824,34,51),(0x16914dba319f1d4644,34,52),(0x23b1cc996eaa1e2e0,35,39),(0x1278965b939fa0893f0,35,43),(0x1e59ed24a5fff45e28,35,48),(0xeb4062c9b92c789176,35,50),(0xa497546bd7f9265980,35,51),(0x129e849bd100794a198,35,53),(0xb64186783f7d8ac290,35,54),(0x1193eb735e89f1025e8,35,55),(0x1e825d715c95c4c86,36,38),(0xf0eb1d6ecfa99ad4,36,40),(0x6f17a607556810d334,36,43),(0x53d17ca66aad35e3e0,36,52),(0x15f6f8b8e39799f70d0,36,55),(0x219f180e32ddbd830,39,50),(0x48ddf84b19730fc2,39,53),(0x8100584fd50fab4,40,40),(0x262e385711df057ba,40,45),(0x186d226ad532dbf00,40,46),(0x4cf98524069c6f3a,40,49),(0x6f8a675590f6e60b1,40,50),(0x183c590d8beede3a2,40,55),(0x314c28ec3e6750f1e4,43,50),(0x346badeab8556d3f44,44,44),(0x254a8c341bab0ee81c,44,46),(0x7e1e49af7ed8ab7bdc,44,49),(0x7848c20d33df447066,44,52),(0x126a25201c21ae931e,45,45),(0x132575dd57111a57d1,45,50),(0x338e9d17e56c15a9,47,50),(0x3ac710f29762e2c74c,48,52),(0x108bc8a56d24ea1ca8,48,56),(0x557685695f3d41070b,49,50),(0x20d1e7da913fe43afb,50,53),(0x111193bcb1f3eabb91,50,55),(0x4471639a5c096b6412,51,51),(0x58bb2ec57e8e842cb2,52,53),(0x246ac2947dd4428d20,52,55),(0x279e5c68421534364,52,56),(0x563d72786992316b98,53,54),(0xafe168f38185f705e,54,54),(0x46034d5e95203c70da,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6411

namespace W113Vega13.C00.N6412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3a606,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020138012f012c06]⟩,⟨2,4842,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370136013206012c02]⟩,⟨2,28079,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138012e012b06012c02]⟩,⟨2,62619,0x110101010201,[.raw 2 0x35dddfd 10 0x1370132013106013602]⟩,⟨2,80508,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,63628,0x101201010011,[.raw 2 0x377ddf5 21 0xa370a36052f052b0a24021f061d02191411013802]⟩,⟨2,6835,0x1010210101100,[.raw 2 0x1df775f 21 0x138020a370a36052f052b0a24021f061d02191411]⟩,⟨2,30506,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,44605,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020138012c012b06]⟩,⟨2,0x19587,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,72688,0x1002010101110,[.raw 2 0x1ff7757 8 0x136020137020a04]⟩,⟨2,0x22527,0x1001010101210,[.raw 2 0x1f77777 10 0x1360201370132013106]⟩,⟨2,15732,0x1001010201110,[.raw 2 0x1f77f57 12 0x13602013702240223020a08]⟩,⟨2,2851,0x210110101100,[.raw 2 0x3dd775f 10 0x138012c012b06012f02]⟩,⟨2,59869,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,43731,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020138012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6412.length) := [(4836,0,0),(8721,0,1),(8333,0,2),(8951,0,3),(8549,0,4),(7834,0,5),(8810,0,6),(9099,0,7),(8300,0,8),(8223,0,9),(9193,0,10),(8926,0,11),(9365,0,12),(4655,1,1),(9302,1,2),(7848,1,3),(7874,1,4),(8591,1,5),(8513,1,6),(8782,1,7),(8685,1,8),(8660,1,9),(8190,1,10),(8807,1,11),(8360,1,12),(4939,2,2),(8283,2,3),(7848,2,4),(9087,2,5),(8623,2,6),(8368,2,7),(8577,2,8),(8618,2,9),(7746,2,10),(8971,2,11),(7792,2,12),(5248,3,3),(9401,3,4),(8394,3,5),(9230,3,6),(8328,3,7),(8186,3,8),(8210,3,9),(9221,3,10),(8992,3,11),(8858,3,12),(0x4cbcd,3,32),(0xfa451,3,43),(0x14502b,3,45),(0x28877e,3,47),(0x10c7f9,3,51),(0x22bb8,3,53),(61157,3,55),(0x19e9b7,3,56),(4715,4,4),(8647,4,5),(8815,4,6),(8508,4,7),(8698,4,8),(8641,4,9),(9204,4,10),(8505,4,11),(8956,4,12),(4732,5,5),(8316,5,6),(8255,5,7),(8900,5,8),(8885,5,9),(8083,5,10),(8442,5,11),(8121,5,12),(4527,6,6),(8559,6,7),(8525,6,8),(8468,6,9),(8883,6,10),(8832,6,11),(8497,6,12),(4554,7,7),(8601,7,8),(8620,7,9),(8918,7,10),(8579,7,11),(9062,7,12),(4433,8,8),(8896,8,9),(8507,8,10),(8416,8,11),(8456,8,12),(4465,9,9),(8498,9,10),(8393,9,11),(8509,9,12),(4692,10,10),(8613,10,11),(9300,10,12),(4456,11,11),(8581,11,12),(4828,12,12),(0x1b481,13,45),(674,22,51),(50249,22,52),(0x916fa,28,36),(89810,28,52),(0x2a552,29,51),(0x234db,29,53),(0x58a51,29,55),(0x25217,31,36),(0x151d16,32,36),(16727,32,45),(55191,32,53),(0xc7336,33,36),(11001,33,40),(0x2431a,33,44),(0x159ba9,34,36),(0xbb55b,34,51),(46777,34,52),(0x2a476d,35,50),(0x1d9e37,35,52),(0x10c05c,35,53),(0x5584d1,35,55),(0x275aeb,36,36),(0x436f6,36,43),(0x103806,36,45),(0x1394cd,36,50),(0x291f6f,36,52),(0x13aa92,36,53),(0x18d8af,36,55),(9967,39,50),(6689,40,43),(22342,40,45),(15262,40,50),(3465,40,52),(0x471e2,43,45),(54802,43,46),(0x45863,43,48),(0x73ef9,43,53),(94044,43,55),(0x2186f,44,50),(0x11ebd0,44,52),(92167,45,45),(0x24c9b,45,46),(30382,45,47),(0x82102,45,48),(0x3e630,45,50),(0x80b23,46,47),(0x8a291,46,55),(0x561ad,47,47),(41649,47,55),(0x67d81,48,51),(0x4dd58,49,49),(0x2d323,50,51),(0x6d41c,50,54),(0x1a3ad,50,55),(0x46a57,51,54),(0x334a7,52,53),(0x4ae9a,52,56),(0x8a015,53,54),(0x1b7e2,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4517,![0,1,2,-3,-4,3,1,-2,2,2,-1,-3,-3]),(45855,![2,-3,-2,3,0,1,4,0,0,0,2,-2,-1]),(1948,![22,17,-11,-28,-12,-40,22,25,6,6,14,-3,-9]),(716,![25,-25,-38,40,26,-24,12,8,-11,-11,35,3,32]),(1100,![0,2,-1,1,0,2,2,-3,0,0,-3,-1,4]),(557,![40,26,-2,-38,-28,-20,-20,29,-8,-8,2,5,35]),(264,![25,16,40,37,-19,-16,22,-9,-24,-24,-10,31,-17])]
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
theorem conclusion : AffineWireTree.Solves t6412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6412

namespace W113Vega13.C00.N6414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28391,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,23547,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,6407,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4b814,0x1001010121000,[.raw 2 0x1f7777f 29 0x13802053323322d31052f192e1e2b012a14240c21121d021a14025019]⟩,⟨2,55150,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,26510,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2c57c,0x1010010201110,[.raw 2 0x1df7f57 29 0x1370219351e330f31052d192c232b1e240a230c1d021c021904122d19]⟩,⟨2,76953,0x101101210001,[.raw 2 0x375ddfd 29 0x19351e330f31052d192c232b1e240a230c1d021c021904122d19013702]⟩,⟨2,37118,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,47366,0x110010201111,[.raw 2 0x35f7f55 12 0x137012c012b020008013302]⟩,⟨2,2170,0x1001010201101,[.raw 2 0x1f77f5d 27 0x13502053814370f330531052f0f2c0f2b1e240a230220081d1417]⟩,⟨2,18917,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1370133012c020008012b02]⟩,⟨2,8061,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,42151,0x1101001020011,[.raw 2 0x177dff5 10 0x12f0201340224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6414.length) := [(3766,0,0),(5991,0,1),(6490,0,2),(7920,0,3),(7034,0,4),(6898,0,5),(7712,0,6),(7113,0,7),(6848,0,8),(6745,0,9),(7126,0,10),(6906,0,11),(6749,0,12),(3774,1,1),(7659,1,2),(5445,1,3),(6847,1,4),(7079,1,5),(6061,1,6),(7390,1,7),(7116,1,8),(7817,1,9),(7441,1,10),(6543,1,11),(6364,1,12),(3664,2,2),(6161,2,3),(6888,2,4),(7044,2,5),(6430,2,6),(6971,2,7),(7098,2,8),(7261,2,9),(6990,2,10),(6934,2,11),(7067,2,12),(4274,3,3),(7091,3,4),(6885,3,5),(8193,3,6),(7163,3,7),(6776,3,8),(6626,3,9),(7105,3,10),(6961,3,11),(0x2f4ae9,3,12),(0xcd461,3,32),(0xfa168,3,36),(0x1d16c2,3,45),(0x436f8,3,50),(3479,4,4),(6962,4,5),(7078,4,6),(7003,4,7),(6978,4,8),(6963,4,9),(7030,4,10),(6994,4,11),(6963,4,12),(3490,5,5),(6894,5,6),(7005,5,7),(6985,5,8),(7022,5,9),(6998,5,10),(6982,5,11),(6965,5,12),(3908,6,6),(6969,6,7),(6798,6,8),(6521,6,9),(6890,6,10),(7032,6,11),(7001,6,12),(3269,7,7),(7023,7,8),(6596,7,9),(6519,7,10),(7341,7,11),(7504,7,12),(3492,8,8),(7087,8,9),(7009,8,10),(6926,8,11),(6942,8,12),(3398,9,9),(6628,9,10),(7231,9,11),(7415,9,12),(3242,10,10),(7310,10,11),(7555,10,12),(3355,11,11),(6561,11,12),(3083,12,12),(0x85600,12,33),(74443,12,43),(0x5c39a,12,52),(0x40621,12,54),(0x981f1,12,55),(7154,13,53),(77124,14,51),(0x4ee3e,14,53),(0x2fa69,14,54),(19818,14,55),(0x38c49,14,56),(0x83123,18,36),(0x37c96,18,43),(0x54ad1,20,55),(71551,22,50),(0xc5ac2,24,35),(0x1c488,24,55),(42223,25,50),(0x465be,29,35),(0x6b8dd,29,36),(0x9e747,29,45),(9929,29,46),(0x36074,29,47),(0x138b8d,29,49),(0xacfe4,29,50),(0x6b699,29,51),(0x415c7,29,53),(0x1938f,31,56),(0x2708f,32,43),(0x57f16,32,53),(0x2b45c,33,50),(0xc4e00,34,47),(0x81e36,35,50),(0x2e5052,36,36),(40967,36,39),(0x8d770,36,43),(0x321a7e,36,53),(0x3aecb7,36,56),(33107,39,46),(24035,39,52),(11575,40,43),(3129,40,51),(39807,40,56),(0x1ad64,43,47),(0x7533e,43,50),(0xb17fe,43,51),(0x4bd2a,43,53),(0x1d3aa,44,51),(0x69c50,45,48),(0x199611,45,53),(0xfe2fd,45,54),(0xa1098,45,56),(61535,46,56),(0xc0ab0,47,47),(54536,47,48),(0x69e44,47,50),(0x326f0,47,51),(0x6fef6,47,53),(0x126617,49,53),(0x7e49d,49,56),(0x4f755,50,54),(0xc890b,50,55),(12733,50,56),(0x124c2e,51,51),(0xeb707,51,53),(0x1150fb,53,56),(0x4a451,54,55),(0xaeec1,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67449,![3,-3,-2,4,0,0,3,0,0,-1,0,0,0]),(313,![25,-33,-20,40,3,-3,30,0,-5,-13,-1,2,0]),(362,![12,33,-2,11,2,0,-2,-30,2,-26,-31,23,40]),(86697,![2,-3,4,-1,-2,1,1,-2,1,1,-3,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t6414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6414

namespace W113Vega13.C00.N6418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4a68b35f02c2d3df419e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1aaea0d4cc3532a9bcea,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7c9bdfd84197ef7e6c6c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x38bed9f73cb2d1d5a622,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1232f6c4009f92762ab4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x125297de65d2cb91431a,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1555ccdb8342c7e8eb30,0x110101011021,[.raw 2 0x35ddd7d 12 0x13b0132012c022408013902]⟩,⟨2,0xed4851f0523a00d5488c,0x1001010100120,[.raw 2 0x1f777df 12 0x13902013b0132012c022408]⟩,⟨2,0x4e0b9a4ac39000f69702,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x12b88bcdf69f7b8683a6,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801370130012d012c0a012b02]⟩,⟨2,0x1403d922916d4e3ee954,0x101001011021,[.raw 2 0x377dd7d 24 0x13b0205d53a0b2a04290784242821461d6e186e1407e811]⟩,⟨2,0x41d4191805d511fb3582,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2e46418e91dd7f93aa2a,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x286f127dc03ed90c6e76,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6edc34188ae9b7e3fda,0x101101210001,[.raw 2 0x375ddfd 27 0xf3805350f330a2d142c192b021d021c0219021702121e17013702]⟩,⟨2,0x1b459ddbfb5617e58a42,0x101101211001,[.raw 2 0x375dd7d 23 0x1e3b05350533052c1e2b012a0a240c1c0a173c13013a02]⟩,⟨2,0x16c1749014b4343fc10c,0x1010010201110,[.raw 2 0x1df7f57 27 0x137020f3805350f330a2d142c192b021d021c0219021702121e17]⟩,⟨2,0x580b1e1288bf59b74b4a,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6418.length) := [(0x691abc5c213b33028fd8,3,13),(0x40220347a2772215b326,3,40),(0x6252a5d7a6178c6abed66,3,59),(0x33ead6975d781b312400,12,22),(0x1876b1d1004d857a40628,12,50),(0x12c1baa26151da0b8e179a,12,59),(0x2ecce3cff7efb1df490ac,14,36),(0x1411fae4ab5dddbcd9488,14,58),(0x20d80609dd373ec98945c,15,36),(0x76681006d94ab3915c4,16,36),(0x7fbde9aa90a251bc187a,16,45),(0x445ef39a739d4e6852fa,16,50),(0xe6a4585af0c8c397e5da,16,58),(0xce805137a12a49d29b36,16,59),(0x11b0916dc68d1add0d0fe,18,45),(0x14dafab39a4271deb39a,18,58),(0xd99a94fb4649df34393c,22,36),(0x10a760a2cbb38de4b4f8a,22,45),(0x44fa5eb7cc290ac36892,22,58),(0x4e071b195715c11e1de4,24,28),(0x9291d0756b86fb68f4cc,24,34),(0xf03465b5fe86cf2a417c,24,35),(0x73d3da0f363ded70da9a0,24,36),(0x381fff789c491529dcf16,24,55),(0x101f4acdf636f2b9710c2,24,59),(0x544d20090d6fa125d92c,27,36),(0x2f3addfc7431108ae0cc,29,36),(0x2dffa9bdba5c4251bf4,29,38),(0xa91280c48c7a642723a,29,39),(0x1cb2175794771d5dde814,29,46),(0xad87c3d2f8b1c96d69c,29,58),(0xba4a1254b837b9723958,30,53),(0xda6763297b82fb365be6,31,44),(0x6fc27e1a877e86c7eca8,32,43),(0xf6e0ff06aed1672d166,32,44),(0x20c1c8e3a0273cc3ac638,33,36),(0x14d16138d84c9bf7ac2a0,34,47),(0x6d54b581088cc0d4b7214,34,51),(0xf5ec33a451b1ec4d3a0,35,39),(0x42dc2f447c04e3a54fa82,35,57),(0x20d168683efc8929e9c4,36,42),(0x93ee5f5a041e18c68ba,38,44),(0x29f9beeaaa49c183764c,38,53),(0x428279c44f007287626,38,56),(0x1355195ce54cf4511f3,39,51),(0x16d7116f6ab060325020,39,58),(0x51de293da1893ac15b5,40,46),(0x41aa36c0f44ed9ef9b10,40,50),(0x158f078688ce3c1b0cfe,40,52),(0x5e65b4cdf460487b951,40,59),(0xe412f04f436a431f2e8,41,53),(0x6eec8eb1389821dd2d3,42,53),(0xac8421f4846e0f45ea4,42,58),(0x2122f6c1e7fa3a865235b,43,43),(0x20f9cc80c4403abf2c2c5,43,51),(0x16e3afa9793e1e49ace9b,43,56),(0x2f23bb315886340094131,44,44),(0x1d870d82bbb474e2edf8e,44,51),(0x1e12085b2c5e4ba24692c,44,52),(0x164afdcb287d5006d3a1f,45,45),(0xc87992bab58a4c5a1fc4,45,47),(0xec0dd0f433db6459539d,45,53),(0xc3e8a3edcbaf78c98c81,47,47),(0x1cd92f9ebdfce02ad4c5e,47,50),(0x278e3c0e602b570bb63b7,47,55),(0x16260b7219c9d40d63ef1,49,53),(0x10ca709870d6f41563a3f,49,56),(0x2f2bdc2861618fa1947b1,50,55),(0x1274b6f300710e5ab8cda,50,58),(0x45215db84938f9244c60f,51,51),(0x56d1b759771246c858d,51,53),(0x1686358fdadef6f2164ef,51,57),(0x412c26166d73428e07147,53,57),(0x8ffe418d7d16cbc72051,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6418

namespace W113Vega13.C00.N6421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x64b89de5257809670c849e4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c020130012c012b06]⟩,⟨2,0x3411e0b202d3c4b256a9782,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013002]⟩,⟨2,0x1620b02bb1dfb29f3ee24a8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0130012b06012c02]⟩,⟨2,0x8907f04d0c4e2a51b7a5a3a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0130012c06]⟩,⟨2,0xa2e5341d25f74f2ed24ee98,0x1000120111100,[.raw 2 0x1fdf55f 31 0x283d193c05350a340a32232e0a2d0a2b01286e24042110202018781b012c02]⟩,⟨2,0x2d5cdc19634907e21d4401a,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0x70d3b9b8b2c73e8f9264a0a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x49eb826a94eba49981da3a6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xdcf5ade401af146eff03c8,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x6b3675ab3651e0a98c11092,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c0134013006013802]⟩,⟨2,0x1aa0fce702ac3b3f312505e,0x10110101120,[.raw 2 0x3dd775f 19 0xf3d0a3b0534021f061d021c0a030a0f012f02]⟩,⟨2,0x4a2788c4838d58c17abf77a,0x110121100,[.raw 2 0x3fd775f 10 0x134022404012f020a04]⟩,⟨2,0x7ec3b2d0c434eecc25bbbe4,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,0x880c3ce1316392e9cf3208,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f02013b012c012b020308]⟩,⟨2,0x2bd63632545755c46b2edba,0x1010100121100,[.raw 2 0x1ddf75f 10 0x13202012e012c012b06]⟩,⟨2,0x23cbb78dac3e8d44803838,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x13b021e3d05380a340f2f0a2c052b0221041d0a1c021902121917]⟩,⟨2,0x60f7dd4e49a56914b446172,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x245097d0a763f0d5d8e4520,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x49957b7424f9dc8f3e30d3a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0130012c06012b02]⟩,⟨2,0x3f359af7dae7d0e1eb70f4,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x87e63199600ac90679fcfd4,0x110101000211,[.raw 2 0x35ddff5 10 0x13802013c0134013006]⟩,⟨2,0xadfe90cece18256698ef6d4,0x1000010101120,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x109c5df3eae4a1b0b6077638,0x1000010201110,[.raw 2 0x1ff7f57 25 0x13d0201e12d0b2a0229022614215a205a1d6e1c141a03f413]⟩,⟨2,0x9ce28ab0e9f35f8257ec9ec,0x1001010201101,[.raw 2 0x1f77f5d 33 0x1350203db3d4b3a3233192f192d4b2c322b0c290328642401aa2001d21d03c219]⟩,⟨2,0x434721107a4ba83762c7948,0x101001010211,[.raw 2 0x377ddf5 12 0x1380134012f06013b020304]⟩,⟨2,0x611eb6ac9b2b61931327dd8,0x1110010000121,[.raw 2 0x15f7fdd 19 0x13c020f3d053405330530021f061d021c0a0f]⟩,⟨2,0x2a01b7901ef2aaa6d12777a,0x1101001020011,[.raw 2 0x177dff5 10 0x12f0201340224020a06]⟩,⟨2,0x183a0ee53f9a7c044bfb6a8,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f020f3d0a3b0534021f061d021c0a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6421.length) := [(0x432b891c7f3f5bc428725d6,3,38),(0x424c1cda2bec0aa027c755a,3,40),(0xdbb121582072bb38bb40b98,13,47),(0x17ac0797b8ec72c2912bd1c,14,31),(0x17b1fb02261a92c375560c,14,39),(0x17849d8c7f3aec1459148a46,14,44),(0x9a15a973ac2362021101bd2,15,50),(0x20804149564f581c208ae548,15,61),(0x17b9c27623007ab83ea63828,16,50),(0x143247527ca53ee02c5b0b56,17,61),(0x7c8794057aaa16c16f89972,19,47),(0x215b1d0d5dc2b0d85fb653fa,19,51),(0x1777aca72620652827e6f48c,20,46),(0x5ec80dd1312eebd3515930,20,50),(0x147123eb115c75bedbcab5a4,20,59),(0xc3a5cca180e6488758e1e8,21,29),(0x7912efe8c661c6cf0bc39f0,22,24),(0xcd86214647e93fcab772ea8,22,46),(0x2ca279050dcb5e03e12981a,22,52),(0xc52929123f1a7c1492e3f20,24,50),(0xc6a2be30b203d902f4667e0,24,51),(0xda4557f5c481d2495a74cd2,24,58),(0x2b0c53496f70369089cc14c,25,29),(0x60dee9c655815b2b93b5eba,26,45),(0x3c2bd1050f48da220f1dc6fc,26,61),(0xfb56e8fcc503879d2bb74ac,27,59),(0xb3ea254f8f25bf1abb6f61e,28,52),(0xd900d1412bbe8937f4b15ee,28,59),(0x3dbf68d78d1b6c6bbfab77a,29,38),(0xd6ba0e24c7aa62cc2a04134,31,31),(0x8863c37007758fcf855e4bc,31,56),(0x2743daca40c5d95ed8a2108,32,32),(0x6046dad5aafed1435fcd28,32,39),(0x100beb0c29200b44d885820,32,40),(0x19fbcffa706df1d2f487caa4,32,43),(0xa30f61931973548150c380c,32,51),(0x29c3cc5a7ec8cba788477a0,33,40),(0x1a7b770bcb537d92452c0d9e,33,47),(0x531ec3a54fad70837eae5ca,33,61),(0x80e427fbfc859cc7b8c22e,35,40),(0x1036e3ded9a909aac5f2435,38,48),(0x1f8fa1d74e3359ac0d85851,38,50),(0x25a633d2d0b16f62d652281,38,52),(0x85baa369ebd130ab7205d3,38,53),(0x200fb28ddf8e884989a6313,38,61),(0x49098d8553929acb9f32063,39,49),(0x12920d613b5a01991bbda66,39,51),(0x174d39612731b958d592736,39,52),(0x115f41a211c5b37100275e2,39,53),(0x6dca3b6ab7a13817c6b322,39,56),(0x3c5c6fbedf54b5a95ae5042,39,61),(0x7568d8fde02e43eafeafb2c,40,45),(0x41dec5dbb0ee345f450f20,40,46),(0x49c41b3c29b745020f6945,40,50),(0xe85e9eecea37b7238e8387,40,52),(0x32ee2ddd1e61772382c4a86,40,53),(0x6ba0d5efb928a890704436,41,45),(0x263f42b7769116aa5fbee33,41,53),(0x15cecc8e9f14aca5032e12e,42,43),(0x155949fe5db0705abd9ed2a,42,52),(0x795d1dc2e1a1dc0645d58b,42,61),(0x2f28794062eb8321eb595133,43,43),(0x33d2c625372f7f4495ca3256,47,47),(0x1cf60a3e84dafcb20f3835eb,60,60)]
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
theorem conclusion : AffineWireTree.Solves t6421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6421

namespace W113Vega13.C00.N6422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x378b76985f9ba79b7c140,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013002]⟩,⟨2,0x46b2481911954aec8d40e,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c020130012c012b06]⟩,⟨2,0xf269b8fee612593400a4c,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13902013d02240223020308]⟩,⟨2,0x587cc16c2e61ab67b77be,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b012e012b020308012c02]⟩,⟨2,0x4f966f71e31ecb84f10cc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0130012c06]⟩,⟨2,0x4327e9ccfd49f59a56358,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370130012d012c0a]⟩,⟨2,0x69de49ebdb005e30d4138,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304012f02]⟩,⟨2,0xf5e72488e683c8ae23ac,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c0134013006013802]⟩,⟨2,0xff27b74b821427753450,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013c02]⟩,⟨2,0x6d966e48d31013dbf43ac,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xcc9d436d9e5a33063e394,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x3a20a6142831c9debfab0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x105b66f26af334ffa15c0,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x49456d271f9b7136386e6,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308012f02]⟩,⟨2,0xa1d70e845f89c1fab737a,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,0xd19e23a9d52106b271e2,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013b02]⟩,⟨2,0x36d51112b8bd01c97f20e,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f02013b012c012b020308]⟩,⟨2,0x76ce458032961615ec9ba,0x1001010110200,[.raw 2 0x1f775ff 12 0x13c01340133060138020304]⟩,⟨2,0x2beeb4080c4b9ebeb58ac,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x21c53f1f84d698039e89a,0x110101000211,[.raw 2 0x35ddff5 10 0x13802013c0134013006]⟩,⟨2,0x5f1a558ec3d0dfb640e6,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13902013d020304]⟩,⟨2,0xbd584fc9514d07f4c20a,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x26f944000e95a73b2c6a6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0130012c06012b02]⟩,⟨2,0x73a9f823186903e7141cc,0x1002010101110,[.raw 2 0x1ff7757 6 0x13602013d02]⟩,⟨2,0x5a895b8be2550cc1ef80,0x1000210100110,[.raw 2 0x1ff77d7 10 0x139022404013d020304]⟩,⟨2,0x3d4c721d0d2f395a5a7b0,0x112101010001,[.raw 2 0x35dddfd 6 0x13d02013602]⟩,⟨2,0xbf7abefbf8032a48c96e,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801370130012d012c0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6422.length) := [(0x5a4f078f8670b920d0be,3,38),(0x606db8b4717abaaf652fc,3,40),(0x209b85d5f660f6d1c4057c,14,36),(0x7e0e481554addaf06fcf4,14,55),(0x154e3ec300cd2f9fc38852,16,50),(0x173f036e22eddeed35e978,16,53),(0xb6526fb67276c1e0f458c,17,36),(0x9d8c4b31c6be698fb8310,18,36),(0x1623cafc3b002ee6f8e700,18,43),(0x1f9bd60513bb13ae477a8a,18,52),(0x5ac1dae2ed5b847fcc1ec,19,51),(0xbabc2c1670c4583b4a74,20,55),(0x193d2b4fd915b706e53bc,22,24),(0x266ea811b1d1a0db89f366,22,46),(0xc28b01ddc71e44f4f9dc,22,52),(0xcb23839c0f9d2b4cfbd00,22,55),(0x315e266507603a47cf22a,23,48),(0x114fbc7d755e11799d8020,23,51),(0x7d96b7fad8835c6595e04,24,51),(0x39917b262ad034f8f5421a,24,55),(0x14e4cab64514af442175f6,24,58),(0x5654605fe4407c73499ec,25,43),(0x48c104f5906d908520f0e,25,51),(0x1d81ba54c254ae611cd192,25,53),(0x20fc4a1645557b0a39dee,26,51),(0x195ecc1b4bf032d6e5b6,28,40),(0x13ab0324dafd10c98e58da,28,45),(0x726daeffbabae49071da,29,38),(0xbe162557dc110ce110e8,29,40),(0x3ff195def7b5b6c364b36,29,46),(0x2786ac1b17be2836628e56,29,51),(0x52c49844824b593c90c48,29,52),(0x3bea16cc071d0d7373d2de,29,59),(0xbb6ff20f56d2a14552ac,29,61),(0x9d8cf8c7869d65a823c04,30,53),(0x6a1fd1d0fb9422e1d3fc0,31,31),(0x5170fb5cb317c06c63256,31,59),(0x6ec753e2c33da5f181632,31,60),(0x1ee4f088dd1aeabbe81410,32,36),(0x8528d5cc344557351af62,32,43),(0x829cea64127724a759628,32,44),(0xce00bf0a223e62ac1722,33,39),(0x846914fef1826aef36d6,33,40),(0xe0347bd0ff996cad84002,33,60),(0x6e473232314c22b5188b6,35,38),(0x389f2b26cf7405664a0,36,38),(0x3a3fa9b6f2432810c150a,36,42),(0x18c6c85425a6e59c38c198,36,50),(0x1ce3f9bf0cd5da37e46332,36,53),(0xcffb162fae3b036ebecf,38,56),(0x25e0b0beca28bf586df62,39,46),(0x16c48bb3dd2c39651c58,39,49),(0xa01ca5fd3928eb38fbc8,39,56),(0x4185d3e57cc616c73c7ac,40,45),(0x2f655090492640fa12546,40,50),(0x327653d5f7a1a017525ee,40,53),(0x38039bdc77826a95241,41,53),(0x1a91283f04d85758afbbe0,43,43),(0x5e2cbc326734530531252d,44,44),(0x1da1ae13eee5f438829709,45,50),(0xa5b78c1cb93eaf2c2301e3,47,47),(0x761b987b263152789db53,48,48),(0x285055d586f4170ec7a832,53,58),(0x4e703193981c12187e5722,57,57),(0x22d9295e2554d9e18dd372,60,60)]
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
theorem conclusion : AffineWireTree.Solves t6422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6422

namespace W113Vega13.C00.N6425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,11292,0x1101211000,[.raw 2 0x3f5dd7f 24 0x13c02643d323a1938322d322b032a022964230a21019613]⟩,⟨2,66830,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c020131020c04]⟩,⟨2,55553,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13c02013d02]⟩,⟨2,6097,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1c84c,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020c04013802]⟩,⟨2,0x26468,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,34845,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13d013b01340130012e012b0224020f012c02]⟩,⟨2,9692,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308012f02]⟩,⟨2,0x2bfb0,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304012f02]⟩,⟨2,18776,0x1210010001111,[.raw 2 0x1df7f55 10 0x13d020133012c012b06]⟩,⟨2,76101,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13d02013c02]⟩,⟨2,4034,0x1110010200111,[.raw 2 0x15f7fd5 24 0x643d323a1938322d322b032a022964230a21019613013c02]⟩,⟨2,94929,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,29926,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f02013b012c012b020308]⟩,⟨2,21311,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,6833,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,1108,0x110101000211,[.raw 2 0x35ddff5 8 0x138020134020c04]⟩,⟨2,14029,0x2101101011001,[.raw 2 0x375dd7d 8 0x13e020304013a02]⟩,⟨2,94913,0x1010010201110,[.raw 2 0x1df7f57 25 0x137021e3c0a3805331931232d0a2c232b012a0a1d0c124115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6425.length) := [(513,0,0),(1625,0,1),(1440,0,2),(1325,0,3),(1476,0,4),(1183,0,5),(1407,0,6),(1026,0,7),(1821,0,8),(908,0,9),(1730,0,10),(1139,0,11),(1635,0,12),(527,1,1),(1257,1,2),(1188,1,3),(1371,1,4),(1374,1,5),(1232,1,6),(1607,1,7),(890,1,8),(1711,1,9),(1269,1,10),(1468,1,11),(1032,1,12),(690,2,2),(1275,2,3),(1250,2,4),(1313,2,5),(1369,2,6),(1454,2,7),(1148,2,8),(1523,2,9),(1122,2,10),(1393,2,11),(1151,2,12),(401,3,3),(1319,3,4),(1388,3,5),(1320,3,6),(1393,3,7),(1413,3,8),(1386,3,9),(1301,3,10),(1120,3,11),(1358,3,12),(0x2d3ed,3,52),(635,4,4),(1509,4,5),(1319,4,6),(1320,4,7),(1461,4,8),(1098,4,9),(1054,4,10),(1425,4,11),(1307,4,12),(634,5,5),(1244,5,6),(1229,5,7),(1386,5,8),(1291,5,9),(1621,5,10),(1206,5,11),(1552,5,12),(711,6,6),(1403,6,7),(1135,6,8),(1580,6,9),(1293,6,10),(1420,6,11),(1142,6,12),(550,7,7),(1704,7,8),(1053,7,9),(1580,7,10),(1125,7,11),(1679,7,12),(306,8,8),(1905,8,9),(1123,8,10),(1608,8,11),(843,8,12),(451,9,9),(1396,9,10),(1171,9,11),(1696,9,12),(345,10,10),(1647,10,11),(1157,10,12),(568,11,11),(1478,11,12),(563,12,12),(66110,13,53),(0x29dba,13,60),(0x447ee,15,60),(0x21b94,17,60),(32422,18,43),(0x18e1b,24,50),(0x11517d,24,53),(97212,24,56),(0x36ac8,24,58),(0x1d6bf,29,36),(0x686e7,29,52),(0x6d226,29,55),(0xcfac6,29,59),(0x71f9b,29,60),(0x3ba23,29,61),(8740,32,61),(6137,33,39),(0x6e2dc,33,61),(0x6a7c7,33,62),(0x7068b,34,36),(0x53643,34,43),(0x233b66,35,36),(0xb5894,35,45),(1266,35,46),(0x28de5f,35,52),(0x218fc2,35,57),(59745,36,39),(0x3271f,36,43),(0x253698,36,50),(0x2b989c,36,53),(22027,39,46),(51645,39,52),(6636,40,52),(38335,40,53),(0x465d3,43,43),(0xf0e91,43,47),(64788,43,61),(0xf2aa2,43,62),(0x10fd4c,44,47),(0x127977,44,53),(0x6f66a,45,47),(0x68c37,45,50),(88363,45,53),(0x25078,45,55),(0x37a17,45,60),(0x52c0a,45,61),(0x35139,46,47),(43154,46,53),(0x17b018,47,47),(0xa49ca,47,52),(0x14f09c,47,53),(0x94623,47,60),(81722,47,61),(0x18cd09,47,62),(0x148a80,50,52),(0x6241e,50,54),(0x58ad7,50,55),(0x81115,50,60),(0x942d1,50,61),(0xa287f,51,60),(0xce002,52,60),(35595,53,62),(0x1df517,54,58),(0x20243,56,57),(0x129d27,58,61),(0x22803e,58,62),(0x105b23,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1221,![6,12,-6,0,-26,17,7,3,14,-18,-40,12,6]),(587,![16,-6,-40,1,28,26,-36,1,3,-22,8,-2,22]),(646,![30,-23,-11,0,-2,9,-9,24,-40,30,-21,19,-28]),(1469,![2,9,3,40,4,-7,-2,-5,-7,-4,0,14,3])]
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
theorem conclusion : AffineWireTree.Solves t6425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6425

namespace W113Vega13.C00.N6426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x243bd358ce5e4feb2be278,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13d02013c02]⟩,⟨2,0xaf31686653237ec4d3178,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013c02]⟩,⟨2,0x9e03d21074943ba86e05a,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x573fadd656e62635bc408,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1044b7920d5a9c07c6f5a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c020131020c04]⟩,⟨2,0xc9f0ec3d5c1837cbba9d2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x238dbe30a184571ce7abb6,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,0x298c4ff562ae3db9aafb0,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x427017941a42bf28ccfe6,0x1110020001111,[.raw 2 0x15fff55 12 0x13d0201340133012c022408]⟩,⟨2,0x938b6622eb93d9d11884e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x1f57269aa6bd2f247569c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe020d6a8e48bfff93b16,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f457cd7d7c064ae6b1b96,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13d013b01340130012e012b0224020f012c02]⟩,⟨2,0x135f0bc8457968a7e99fc,0x10110101120,[.raw 2 0x3dd775f 29 0x1823e053c052d192b012a6e240c1f141d0a180817161401a017012f02]⟩,⟨2,0x1ae9d2419a713f85b90c42,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308012f02]⟩,⟨2,0x72201d6d94e8c823e24d4,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304012f02]⟩,⟨2,0xe6c2d8fbf67bf7709b29c,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020c04013802]⟩,⟨2,0xe9b7a5388bb94d1fa94fc,0x110101000211,[.raw 2 0x35ddff5 8 0x138020134020c04]⟩,⟨2,0x19455b8355ee71c3d28f6,0x1011011200011,[.raw 2 0x1d75ff5 31 0xf3e053a14380a37053519330a2f052e142c01280a2404190816281b012b02]⟩,⟨2,0x8529f1761de21e8158f8a,0x1010010201110,[.raw 2 0x1df7f57 25 0x137021e3c0a3805331931232d0a2c232b012a0a1d0c124115]⟩,⟨2,0xe3c7cda81df3b4e9282ae,0x1001010201101,[.raw 2 0x1f77f5d 31 0x135027d3e193a3233642f192c322b0329012801270196241e201e1d019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6426.length) := [(0x4e683ad33b01ce23d77b0,13,53),(0x846409c93f04da3d94af4,13,61),(0x39254fba37765940d1ac90,14,44),(0x19b943bd1350d6b632cdfe,15,62),(0x14e9fc060f8fafa9bd25d8,16,36),(0x4f358f8fc39add1a8333e0,16,50),(0x52b454dac385909cf9c6ce,16,53),(0x52ce11c716a86b7b2062ba,17,47),(0xbf31f955d3b64f8af82498,18,36),(0x26608e0564de6ee34b0014,18,45),(0x1b410e61eb223f4741da88,19,47),(0x5b0f6992c2ddd7d5e9f7be,20,62),(0x39e84bc61125a745a6c5a0,22,36),(0x361efe97ad9f47ff3f04ce,22,45),(0x19f1e781f54eb1917fe04e,22,47),(0x1a9a66459bdbe34e3cb2ac,23,36),(0x5c6324a3fec37f9b121aa,23,62),(0x266c96877d1d3f5656780,24,48),(0x95cca4e313843ef687be52,24,50),(0x15d6064dea6eee343b14f4,24,51),(0x283eea80518f49ba97cf50,24,53),(0x32b5ebddf92eb1652a4d42,24,58),(0x317308652e5eab0dc9bd4e,24,59),(0x22592107b4c5933ad7dbb0,24,60),(0x862821d3d647c89d7bc46,26,58),(0x81c036b75d1a35234af80,29,29),(0x1bc402749aafaaf015a250,29,32),(0x41b3495bddb30dbd72920,29,40),(0x606becb42fab476cf1f8,29,51),(0x3e08c522f279c711e35508,29,59),(0xc7ac83194695738e57cbc,31,56),(0x25e29f7aba5e89ba435d1c,31,59),(0x51dfcb0466e5dc84c9c026,31,62),(0x2f9e6d5d6429dbd4cfbbe8,32,43),(0x536f5a2c57f05d6bd966,33,40),(0x5a59b2d9201e9bdaa3f67a,33,61),(0x1454a9b4f7419827dbcd50,35,43),(0x115428a04cca26817202bc,36,42),(0x6d69bd474de65cac82bea,36,50),(0xe2957af2aaf0e1ef727d9,38,60),(0x642d1606cc5c5de1ccf6e,38,62),(0xc24f4392ba1b53d7417a1,39,47),(0xb29158666594bc15bb27c,39,52),(0xf2008552f1db4c1dad573,39,56),(0x2677f4b8602fbed88ea49,39,60),(0x3347c20fbf916dbb848b4,39,62),(0x618906bef1f954a46385,40,45),(0x3b927e7c4fce463a4a1d4,40,46),(0x1fd8cccd0044f17d7dc9e,40,50),(0x3fc2d15abf672046d5984,40,52),(0x6dd7059447cc8958502e6,40,53),(0x4f4de21590962ed237e4e,40,60),(0x578106e4bc05885705942,40,62),(0x277f1e213244d3ce6064b,41,53),(0x9e1f40dc8ea2be597bfc4,41,62),(0x1c0d07ec251648b1c343b,42,62),(0x706cb825207db54f2825c8,43,43),(0xb8c21fc6d296839c854522,44,53),(0xd683445bf9b0401bd04d0,45,45),(0x1846a1fd4ec704dc8a4626,45,53),(0x1819507d8d0ca0ea0dd2e7,46,48),(0x767a28da2c70ac5167d5a2,46,50),(0x6c9ee0004711fc3d3ea601,46,61),(0x6aff86cabae8ce1b3bb778,47,47),(0x99cd725a82ef8ebe0f444,48,60),(0x40a15350924aa3c52c9ef,50,61),(0x4cf9ea6e0ebcde734efeb9,53,57),(0x1657a552a140afcfb6a852,56,57),(0x4bd33aba2e4eb0c70f8a76,57,57),(0x12823ecd0ab57057c28413,57,58),(0x2221c22240ff1b51045fcc,61,61)]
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
theorem conclusion : AffineWireTree.Solves t6426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6426

namespace W113Vega13.C00.N6428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3e7452fe765a9d5e36,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x23c74212c4496a23038,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013e0133013106]⟩,⟨2,0x1e2b6b4612dcf719ba6,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xefb0dd952794858262,0x1101210000,[.raw 2 0x3f5ddff 31 0x13d02053e05381e370f351431192f0a2b012828220421021f06100a002d1b]⟩,⟨2,0x12d3aaafd0e18896d36,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304012f02]⟩,⟨2,0x92c08e7dd475e2afe,0x1002100110100,[.raw 2 0x1fdf5df 16 0x13e013d013b012f012b0a012c020304]⟩,⟨2,0x3336bb94303db26e50,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0133012b06012c02]⟩,⟨2,0x14928c840ac595cb352,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32caddccad85415dff6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0xf59b3be0fe25fbd90c,0x1001010110200,[.raw 2 0x1f775ff 12 0x13b0134012f060138020304]⟩,⟨2,0x4b0129b1897bc2f25a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x1b19130c3850af7c46e,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020c04013802]⟩,⟨2,0x91dd6fd3058c055094,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13d02013e020b04]⟩,⟨2,0x176d08d895e9dc89f4a,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308012f02]⟩,⟨2,0x7a248532020ed41574,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013c02]⟩,⟨2,0x3c34f3cf2588856e68,0x1110210001111,[.raw 2 0x15f7f55 10 0x13e0224020b06013d02]⟩,⟨2,0x263e4efe191fbb72a72,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,0xd2562d2174471c2b48,0x1112010000111,[.raw 2 0x15f7fd5 14 0x13e013b012f012c012b0a013c02]⟩,⟨2,0x16bd8bcac0d0f2975a2,0x101201010011,[.raw 2 0x377ddf5 18 0x13e013d012f012c012b02240c013b020304]⟩,⟨2,0x145c08b60c75ffba9de,0x1011010001211,[.raw 2 0x1d77f75 10 0x13e0201330131012b06]⟩,⟨2,0xb1c942c1fcdf402e84,0x110101000211,[.raw 2 0x35ddff5 8 0x138020134020c04]⟩,⟨2,0xe442bff7104590c302,0x101101010021,[.raw 2 0x375ddfd 16 0x13e013d012f012c012b02240c013702]⟩,⟨2,0xb892cbdfe817b6e2d4,0x1010010200110,[.raw 2 0x1df7fd7 27 0x13a02053c05350534052c0a2b041f021d041c0219021306121e17]⟩,⟨2,0x119a912d2617cc01c24,0x1010010100120,[.raw 2 0x1df77df 16 0x13a02013e013c012f012c012b02240c]⟩,⟨2,0xb3abd2b7c5037bec3e,0x1010010101120,[.raw 2 0x1df775f 16 0x13702013e013d012f012c012b02240c]⟩,⟨2,0x60286a03fd52d6eeba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6428.length) := [(0x1ab148243dbd6ad4d8,3,38),(0x23f2e147db7cbf87896,14,62),(0x100d73c0ca0c7002ee8,15,43),(0x345a4d3cc9283840de8,16,36),(0x4f91a061f6b136c4920,16,53),(0x48d94ebe9c825a7e9b6,16,58),(0x28dda776dfd71840d78,17,43),(0x3b2c12a72dddc1eeb2c,17,47),(0xd8e5d36798f117e07b8,18,36),(0x591c2c051a77415c25a,18,43),(0x86d4ebbc3d181668212,18,46),(0x2f707a2bb6cc8ccfc38,20,61),(0xe21793a2a4bfe8652d4,24,35),(0x148ab0c0e62cfd66302,24,47),(0x455f9c24dba010f32fe,24,50),(0x11e1fd7a1c4a644c488,24,53),(0x219c46e6589612fc3a0,24,55),(0x20c746a2ecb68470cd0,28,52),(0x6f58ee943137401f722,29,46),(0x39b94ff5abee6d78efc,29,52),(0x4811855b1b9e4437d2e,29,58),(0x1e998e77af021635aea,31,53),(0xb767a7c734eb6d011a,32,43),(0x264d6aeafe555044b98,32,62),(0x1a6445011019a92d8c,33,39),(0x2b7f414f180aad7c64,33,59),(0x1ef417477f53e2948d66,34,45),(0x6e99734ccd7ed08f694,34,46),(0x1bdb2b1fcce752c9af5c,35,45),(0xbcdf8c7ca83a8dc752,36,39),(0x47a43defda2a077cce,36,42),(0xb9c382bcafee01c7270,36,56),(0x15488cf3082e244a7418,36,59),(0x2479bfa431e6075d7c,38,43),(0x10378361331d4903c30,39,46),(0x7c4eb581d342f0640c,39,52),(0x58a345fa223b17f4d2,39,53),(0x821b2aaaf2cf737a64,39,58),(0x405470965884a71d18,39,61),(0x78beef327bf966b9b5,40,52),(0x4d87a42a29a33d6f47,40,60),(0x8982c8c48e81871299,40,62),(0x530e4b1ddc5b7504dcc,43,43),(0x527bacd07808b6b3d53,43,47),(0x91bc25d447e8bea60e0,43,50),(0xf4b6844bff90ee84161,43,55),(0x800ca7e2815fe686315,44,49),(0x5e71fcfccb2dbd6a439,44,53),(0x9834018b930a9e059c5,45,45),(0x154b92a33323ddf86ed7,45,50),(0xf46c408e0fa636d0d1a,45,60),(0x1be769429e7589001102,46,53),(0x1aa316aac43117d2a9c0,47,47),(0x203a95b17966730780b,47,52),(0xcb71fca4c6abcbcf72,47,54),(0x50ae9e858dbac9d9a5a,47,57),(0x8f82b5ee63c689c0133,48,60),(0x48916015b532939df60,50,60),(0x177686e188ed75e3878a,53,57),(0x1028c0e2f3cc6a2eeb8e,54,58),(0x325c3b8a3e3f3a690d5,55,60),(0x3cdc8468c7e5fbd38d8,57,58),(0xb14376f8d34a9d234db,57,61),(0x3674fa220f68008f338,58,61),(0x8c2f9796d741e7cb1d4,61,61),(0xb76be872a5f818c14f5,62,62)]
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
theorem conclusion : AffineWireTree.Solves t6428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6428

namespace W113Vega13.C00.N6429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x33cbfeaa81f35e8d4afb14,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13902013e0132012c020302000a]⟩,⟨2,0x1540f70a5c42cc2b9720fa,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x6685500046274f255b810,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x9706fafed9d97fed9dc84,0x1001010201110,[.raw 2 0x1f77f57 12 0x13602013e0132012c020008]⟩,⟨2,0x63a84dfef16525c78dbac,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c020131020c04]⟩,⟨2,0xf70a2a5563c090bb05996,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x1ba1eae5f8c4a9af1b5662,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa9bbd5a3ba0885bc742a0,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13b012e012b06012c020304]⟩,⟨2,0x27f07f744d19a1ad93f00,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x232b8ac7698d69ba77950,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbe5fa4c51bd54f749f924,0x1001010110200,[.raw 2 0x1f775ff 12 0x13b0134012f060138020304]⟩,⟨2,0x1008be26d0ef3caebb51ae,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020c04013802]⟩,⟨2,0xf355858f273e2a07c009a,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13c0201310222020c06]⟩,⟨2,0xfb78584c2f2a73d78e252,0x2010110101100,[.raw 2 0x3dd775f 8 0x13b020304012f02]⟩,⟨2,0x260a42211049e6bc74e204,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f02013b020304]⟩,⟨2,0xc86e84bc4735348788efe,0x210110101100,[.raw 2 0x3dd775f 12 0x13b012c012b020308012f02]⟩,⟨2,0x3a1c48fff18d09862ac6c,0x110121100,[.raw 2 0x3fd775f 12 0x1340224040132012f012c06]⟩,⟨2,0x59c4f4c7e153bc21025a6,0x10110121100,[.raw 2 0x3dd775f 12 0x1340132012c022408012f02]⟩,⟨2,0xa8c4cc3fc2a6bcc0d176c,0x1001010211001,[.raw 2 0x1f77d7d 29 0x12d020304233e0f3a0f391e38012704210820021e061d0a1602133c17]⟩,⟨2,0xe9293cae198979dbab93c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x7b0f8c2977c1b907da022,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013c02]⟩,⟨2,0xa9ab22d753898b7c0062a,0x1110010201111,[.raw 2 0x15f7f55 10 0x137020b020006013d02]⟩,⟨2,0xff8fc3a7c29a9fd0cc380,0x110101001211,[.raw 2 0x35ddf75 12 0x138020304013b0134012f06]⟩,⟨2,0x53b85d68f7fe805aa8536,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0x75850c6d752675621b002,0x101001010211,[.raw 2 0x377ddf5 12 0x1380134012f06013b020304]⟩,⟨2,0x36096343b94ce8cf872fe,0x1010010201110,[.raw 2 0x1df7f57 28 0x137026e3e3c351934192d022a0a21221d0a1c0a1b0a1a141201a017]⟩,⟨2,0x99b38134cf100ce5fd618,0x1011011200011,[.raw 2 0x1d75ff5 31 0xf3c143a14380a3705350a330a2f052e142c01280a2404190816281b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6429.length) := [(0x11bbbf8da327c8a08ac200,3,38),(0x3b1161851ea3e4f41c6e6,3,39),(0x44d5fbbef3730c0f30b68,3,40),(0x10946b6b8432380b69d24e,14,62),(0x25a24e6d307db5b900005a,16,50),(0x326257553c8080ebaef64,16,52),(0x1272a9d666916e55781714,17,36),(0x582c9647f0ec4a6f1cc1d2,17,62),(0x2bd25ba5ead7f32b4fed0,18,36),(0x2cb9fda2079145778257ae,18,50),(0x138118887722687079dd24,18,52),(0x3f1841a32152c53cdb54a,18,60),(0x19dc6695c4fb876e1df6c,19,50),(0x54c89ff6309170e0ae34f6,20,58),(0x28047aa972116b0d857248,22,24),(0x8bc6375f12c989497f8ae,22,45),(0x2435e3e563fb3fdedae954,22,58),(0x3af5d0fd262b42b689fdc,23,50),(0x1729666b4cfd8dc409bfce,23,53),(0x155dac2ab8d6ab076ccaa6,23,60),(0x5cfc9800ee1cfb1e900eb8,24,34),(0x106af34961a80803242e04,24,45),(0x1fa5cda521f7188e1b0010,24,50),(0x54d413fb1715e8efed2dc,24,53),(0xa948a63c0fea92c8b07d34,24,55),(0x1799f76e824cf5fba10cc0,24,58),(0x582c9be82b501cdd7b6730,24,62),(0xf941755e010e4c0bc32ba,25,47),(0x2a55707c15c39884beaa52,25,53),(0x7a3aec1718abf27b355d0,26,43),(0x4d429813cdcca3575965d4,26,47),(0x5320e478327379b7870bc,26,53),(0x2d6966597e56b4aec8262,29,38),(0x3292dae3040b042072750,29,40),(0x4a37fce1338b40ea685ef8,29,46),(0x49f7e80b99af91bf7f941c,29,51),(0x7d23c317a7c1868a55ef06,29,58),(0x219452cbfc5388e347587a,31,53),(0x4d62cf4a359d6cd80e7fae,31,56),(0x954bb40ae8b5bd1071654,32,44),(0x2795329c0679be189c0cc,33,40),(0x143000bc41306092f8e282,33,53),(0x5867f9a5e479ad760e2090,33,59),(0x117bbc72912e008e4bbaa4,36,42),(0xfd6de8102888c4d215ef8,36,53),(0x31520711710d9b007e08,38,62),(0xb130561c2c24cfc3b0b4d,39,46),(0x8398fea149ac2d4b847d,39,47),(0xfa98ef4e18b3d8a3956b8,40,45),(0x766a2c63e35935a291692,40,50),(0x8860ad88eb433b51057eb,40,52),(0x842d67f59a1d0bff2e23,40,60),(0xc8e31b4e8c3c6e3f50b9a,41,53),(0x4204d5c0c0becefc35f0c,42,43),(0x8d02f4174c52db840502c2,43,43),(0x10f1ec2541b521dba13cf1,43,53),(0xddf3781de454b94a660cac,44,44),(0x7bee783bb0b9379fd898e8,45,50),(0xee1326e13615f10e0fe97,45,51),(0x2700bf2d750ff726918e4c,45,61),(0x1645065ff82b824ff0c551a,47,47),(0x1c31f92bec704509ce56b7,48,60),(0x106a6b5c5bda08f71ec9257,57,57),(0xf71bce5ad4b54a33fdae0,57,58),(0xdc1da4d34ad4c3c238f4a6,61,61)]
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
theorem conclusion : AffineWireTree.Solves t6429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6429

namespace W113Vega13.C00.N6430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1fcc8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,57341,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,24220,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x1fcb1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,18492,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0139013206012c02]⟩,⟨2,80237,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,92544,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13902013a0132012c06]⟩,⟨2,0x1aea7,0x1001010100210,[.raw 2 0x1f777f7 10 0x13902013a0132013106]⟩,⟨2,49606,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13902013a0132012c022402230a]⟩,⟨2,19055,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370133012c020008]⟩,⟨2,10217,0x112101011001,[.raw 2 0x35ddd7d 10 0x13a0132012c06013902]⟩,⟨2,9171,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,8648,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,46377,0x110101011201,[.raw 2 0x35ddd7d 10 0x13a0132013106013902]⟩,⟨2,0x23384,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,34388,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,7867,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1370133012c020008012b02]⟩,⟨2,26856,0x110010201111,[.raw 2 0x35f7f55 12 0x137012c012b020008013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6430.length) := [(4477,0,0),(8783,0,1),(9513,0,2),(9126,0,3),(9256,0,4),(9342,0,5),(9028,0,6),(8664,0,7),(9110,0,8),(8964,0,9),(8946,0,10),(9416,0,11),(8819,0,12),(5139,1,1),(8828,1,2),(8533,1,3),(8263,1,4),(8313,1,5),(9589,1,6),(9659,1,7),(9493,1,8),(10113,1,9),(8831,1,10),(8207,1,11),(9876,1,12),(4894,2,2),(8167,2,3),(8733,2,4),(9206,2,5),(8823,2,6),(9181,2,7),(9356,2,8),(9203,2,9),(8217,2,10),(8829,2,11),(9546,2,12),(4447,3,3),(9902,3,4),(9791,3,5),(8770,3,6),(9154,3,7),(9361,3,8),(9248,3,9),(9026,3,10),(8478,3,11),(9779,3,12),(60073,3,40),(5267,4,4),(9939,4,5),(8354,4,6),(8428,4,7),(8816,4,8),(8301,4,9),(9216,4,10),(9744,4,11),(8835,4,12),(4830,5,5),(8604,5,6),(8653,5,7),(8723,5,8),(8252,5,9),(9370,5,10),(9936,5,11),(8450,5,12),(4896,6,6),(9750,6,7),(9349,6,8),(9627,6,9),(9434,6,10),(8556,6,11),(9349,6,12),(4697,7,7),(9121,7,8),(9494,7,9),(9476,7,10),(8966,7,11),(8923,7,12),(4466,8,8),(9063,8,9),(9311,8,10),(9399,8,11),(8794,8,12),(4695,9,9),(9471,9,10),(9097,9,11),(8991,9,12),(4739,10,10),(8486,10,11),(9413,10,12),(4329,11,11),(9753,11,12),(4271,12,12),(0x15a4a0,12,29),(22470,12,45),(31530,12,52),(0x739270,12,55),(26679,13,53),(0x67817,13,58),(0x4d4aa,15,36),(33983,15,53),(32230,16,51),(69652,16,53),(0x9a7bf,24,35),(0x6dc04,24,36),(46643,24,51),(0x3dbfa,24,53),(0x45c13,24,55),(0x53446,27,36),(46625,29,36),(2886,29,38),(9065,29,40),(67522,29,51),(0x19902,29,53),(57059,29,58),(53986,30,36),(22242,31,36),(0xbab25,32,36),(0x27967,32,58),(0x4e96f,33,36),(21744,34,38),(0x28199,34,46),(0xbc16c,34,52),(57396,35,40),(0x17c498,35,50),(75976,36,38),(0xc7251,36,43),(0x153f68,36,50),(0x803e2,36,56),(0x36e68f,36,58),(11636,39,50),(31410,39,52),(20603,40,45),(27910,40,50),(36662,40,52),(31353,40,58),(0x3ffa1,43,48),(97806,43,51),(0x79c55,43,53),(0x50370,43,58),(0x77af8,44,49),(0x187a5,44,50),(0x2c579,45,47),(0x13a933,45,48),(0x3b52b,45,55),(0x5a8c7,45,56),(29355,45,58),(23937,46,47),(38501,47,51),(0x1c8ce,47,57),(0xc917b,47,58),(0x7ca45,48,50),(24216,48,51),(0x1254bb,48,58),(0x42ad3,50,55),(0x399ea,51,54),(0x353dd,51,55),(0x3ee69,51,58),(0x47161,52,56),(0x1bb76d,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1255,![8,-40,7,-15,-24,15,24,19,1,-5,24,-3,-25]),(744,![12,-3,40,-22,-15,-4,-11,-9,3,-5,-29,10,0]),(2017,![40,5,-11,-1,0,-17,-11,21,-2,-20,8,5,8]),(1090,![8,-38,-3,13,40,32,-27,-20,-7,-25,-5,18,-8]),(744,![7,-21,-24,-38,8,22,-9,11,20,18,-21,-40,40])]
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
theorem conclusion : AffineWireTree.Solves t6430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6430

namespace W113Vega13.C00.N6431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x37b2c9a8378f44ad6e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11541def1687136cfe,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3928383737053537330a2d3c2c01280a240e19101602125a19]⟩,⟨2,0xd1a72439f37fb1a14,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1330201390136013106]⟩,⟨2,0xada9e8f1c90ad210c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x59c453f5454511f14e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013902]⟩,⟨2,0x4b6c3176b58b3cb5a0,0x110101012001,[.raw 2 0x35dddfd 6 0x13902013602]⟩,⟨2,0xe1a6976413e34a092,0x110101011002,[.raw 2 0x35ddd7f 10 0x1390201380136012d06]⟩,⟨2,0x22fe58f501f1b8a00,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390138013606]⟩,⟨2,0x39012dbc414ba9601c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390136012d06013802]⟩,⟨2,0x5d1c9b81be45f2bfe4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x37f66d8cd2e91f632a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1c4e0ef3c8a7fb3afe,0x101101210001,[.raw 2 0x375ddfd 27 0xf3805350f330a2d142c192b021d021c0219021702121e17013702]⟩,⟨2,0xedb2d36cc1f0bb67c,0x110012001111,[.raw 2 0x35f7f55 10 0x1390136013106013302]⟩,⟨2,0x60a550ab3b32ab2ba6,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,0x252b92d545a0b61190,0x1001010100112,[.raw 2 0x1f777d7 10 0x1380136012d06013902]⟩,⟨2,0x1dfc8d792bb239cd7e,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa3928383737053537330a2d3c2c01280a240e19101602125a19012b02]⟩,⟨2,0x43b86924e54c65f60,0x10110121100,[.raw 2 0x3dd775f 12 0x1340132012c022408012f02]⟩,⟨2,0x15f7331b309693f6d4,0x110101001112,[.raw 2 0x35ddf57 10 0x1390138013606012d02]⟩,⟨2,0x14d3dfca88df35484,0x1010010201110,[.raw 2 0x1df7f57 27 0x137020f3805350f330a2d142c192b021d021c0219021702121e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6431.length) := [(0x8d3f0bd0154e3f17c0,12,29),(0x132039791140e034950,12,55),(0x1163c07d2bea938622,13,53),(0x409aa6981bcb6e75f2,13,57),(0x12aa6222259593d4fc8,14,36),(0x104fe0a240f6b4384e,14,44),(0xa548dbccbb6c826b1c,15,36),(0xbd8097eadcec561cbc,16,54),(0x14fac166ba708c5c50,16,55),(0x17c21c49b6c25b44b9c,17,36),(0xf216fb40f959408ae2,20,55),(0x71752821537749564c,22,45),(0x39fe419404c1fa90dc,24,34),(0x520769146b66a40c38,24,35),(0x19a460e9f4b0d1ab8f4,24,36),(0x1379e4ff84e4504ec20,24,54),(0x63258fc7b340745a6c,24,55),(0x139718022bffb5d639e,25,45),(0xb3815244ca7bda5cf2,25,57),(0x9be50fbf4bbeb35010,28,51),(0xa45410dac9446dbeb4,29,36),(0x16ad73baf688b6ffd6,29,39),(0x8986b9fd397ddd3708,29,45),(0xb4694eedbc85d3c06a,29,46),(0x1276d51a1aed5d42ada,29,47),(0x9d0dc82a548572c99c,29,51),(0xb5f17483a9c949cae2,29,53),(0x635b49a4146609aba6,29,55),(0x3abacd5cff0be83ee0,32,43),(0xc9f9461ef14d159fa2,32,53),(0x1cc6700d849356c35e0,33,36),(0x63071caef203bc1968,33,45),(0x10620e7616cfb34de0,34,38),(0xba72ece2e3071503c8,34,46),(0x1c925a5a500b57341c8,34,51),(0x217c647623ee536102,35,38),(0x37639b5be0c9fc7d08,36,38),(0xa35fc03d397d207fc6,36,43),(0x14dce0d6b3974521f5,38,53),(0xe420ceb628cc18ce,38,56),(0x224ee7a3789fe371a,39,51),(0x33603ade07eb8949c8,39,52),(0x1693da505a066436d,39,54),(0xba5169a78ecd5efbc,39,55),(0x12868bc545a2f226a9,39,56),(0x2306618daa060d67a,40,52),(0x15e61e74c79cef7a72,40,55),(0x24b9dbeb7c7633e666,40,57),(0x1ea04cbd08b5b0bd98e,43,43),(0x313b6209a883315d649,43,45),(0xff4a090e32fbd1e9c8,43,47),(0x331e0dec71982d6afe,43,56),(0x17c4f7290ae933cc09b,43,57),(0x226c38e425c7b2050cd,44,49),(0x127c2b34cd0aef44434,44,51),(0xda4c59e682ce6ca7dd,44,52),(0x28df86b333cf082612c,44,53),(0x420981433c65edcd29,44,56),(0x2bd8f31936f6e6049d2,45,53),(0x5fae33155988d3ea77,45,56),(0xdefa2b4224123a584,46,57),(0x197e68afd5205666ccd,47,47),(0x4d5a5b89bdf3d086538,47,54),(0x2e8012184e9a94a8641,47,55),(0x10f2fa6e8147c0347b5,47,57),(0x2cd47b5145ed9f1c2ff,49,56),(0x1a737dc0aa24f7da448,51,51),(0x42d028e7c0997b79b0,51,52),(0x22990054c5c77590c,51,53),(0xdb2fb415e3770016,52,53),(0x101bc8b295c4a687a35,52,57),(0x2885d6ff4890bfe4ab7,53,55),(0x2294075aaf121b415b5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6431

namespace W113Vega13.C00.N6434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ee26c3e4726f4d4e72,0x110101020001,[.raw 2 0x35ddffd 10 0x136020134020c020106]⟩,⟨2,0x8aa2d1f99efcee8470,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1ecacd4014cbe4c22b6,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x64b6cf31ab5ad908b0,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0xcc258bdb9672ce63a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x70aba02017ca7b0f0c,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,0x177883951c62191a8c,0x110101021110,[.raw 2 0x35ddf57 10 0x1350203020206012d02]⟩,⟨2,0x4bba81d687c7d53ec0,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1330201310222020306]⟩,⟨2,0x709ea92927eb06972c,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x1192ef2457799a7a0c6,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,0x406b85c049d6ea693a,0x110101020011,[.raw 2 0x35ddff5 27 0xa360a35052f0a240a220221021f021d0219021619150134020c04]⟩,⟨2,0xb95e16271cc27af88,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x4d926eacd6108eae72,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xe9ee0c0d9bb261ae0,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6434.length) := [(0x117b023db1f6353aa63e,1,47),(0x963a1f0fe526f4b770,3,13),(0x28ef7ff89663429fee4,3,18),(0xace60ea61ee9ee7398,3,33),(0x96b60d7f1e0845cc98,3,40),(0x467e3998b416af47c96,3,55),(0x21e1e97e7a0ba70d9d8,12,22),(0x2e6a15f505fac8ebfc,14,22),(0xdda119e239cde64b6e,15,43),(0x5e6fb11583303c9d858,16,36),(0x80e5d0c046ec37b11e,16,43),(0x171747fb552ee242cd4,17,43),(0x6fdd81c985c985d670,18,35),(0x2337f01fb53ca8914ec,18,52),(0x329b34523f87dc56a34,18,53),(0xc8f9287e5d2428a5434,20,35),(0x77c6317a33bb5f610c0,20,36),(0x50314ecd7e9cd38f70,20,49),(0x99daf6f78f51bc32e,21,39),(0x7c1c72896a57778ea,22,38),(0x23368d52d3c2793d64,22,39),(0x347973a99a70afb2540,22,47),(0x1a70d68de75a9e71140,22,49),(0x856f1a1e92383dcbad6,22,54),(0x25ae0f7d314f269770,23,52),(0xf4094e552b59407dbc,24,35),(0x197474a8e88278b46f2,24,52),(0x9c60c631e2b1eb614c,25,25),(0x5ba9cc79d9bcf4dcd08,25,43),(0xae69719dd1be0a7b4a,25,46),(0xbafa31db46eb679e64,25,47),(0x17e525749feaea30406,26,47),(0x3a02e7deb6327e2488c,29,35),(0x29e4880431d35d6970,29,39),(0x6ee666a6e958acd362,29,53),(0xab104031477ac90060,31,31),(0x14e1952dbf582972d0e,31,46),(0x95ec7b59c42527c9e10,31,52),(0x4598196592873b383ae,31,53),(0x14f0415688c3c97f028,32,34),(0x4ae8c4511fd2f716354,34,35),(0x9a4646be1a67f1ce,34,38),(0x29f9eab3b6736953eb2,34,50),(0x5a2c8d08a13591fc272,34,51),(0x53b5679e173dd1ff174,35,43),(0x9d9ad30477cc00b6b58,35,50),(0x5ad64804a6fc6dd9010,35,51),(0x1137b880e12b3471c718,35,55),(0x6ab847e4ba95fc1a08,36,39),(0x26f41daf41f1764a150,36,44),(0x77bc532aebda8e5653e,36,53),(0x18c3393f7704c25234,39,45),(0x4958eecb9f4e1c30c8,39,50),(0x2fac09cc199a236b07,39,51),(0x4481f1f3c07f910c8,39,52),(0x37079d476a9d5d63fa,39,54),(0x601b4ba389344d064d,39,55),(0x3ffe042cf4a3f9775a,42,52),(0x267bd4989aeb374aed,42,53),(0x5b213cfb53b3e7c1aef,43,43),(0x3fc052ac8aa97d918e7,43,47),(0x4c231c1f98b78a4e2c,43,50),(0x8443a8d7337165f7d44,44,49),(0xb54cbb2c2059e8d59bb,45,45),(0x7a5cedc3d571471f59c,45,48),(0x1b163edfe4ee186aa0,45,52),(0x4a63572a32f13dc3c22,46,55),(0x2d5b346545f6e469da0,47,47),(0x45a77e8bf0246e796b5,48,51),(0xc03ad21e936fed923ab,49,55),(0x2fa1cded4ab311bda1a,50,54),(0x7a0525177da44f8163c,50,55),(0x28f0835e67d8e5044c7,51,51),(0x68d768f1baf921cd21f,51,53),(0x177396943aa0bee1876,52,55),(0x14012786f351183c431,53,54),(0x89357a1f6f61985d135,53,55),(0x18b9ba576a6481c1f906,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6434

namespace W113Vega13.C00.N6436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xaa77865b181fb10,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x4614868f0ac6ea2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x145ca47a2e71f8be,0x120101010001,[.raw 2 0x37dddfd 8 0x136020137020904]⟩,⟨2,0x2462b09ebe3810,0x110101020001,[.raw 2 0x35ddffd 27 0x1360201af3702933501af3401af2f0b27042602841a461805d511]⟩,⟨2,0x38530c9e065c9ea,0x110210001111,[.raw 2 0x35f7f55 8 0x138020004013302]⟩,⟨2,0x4381264eb5794c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x479b4bde6a3a596,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380130012d06013102]⟩,⟨2,0x2089f09df755f3c,0x110101021110,[.raw 2 0x35ddf57 21 0x53805370a350534053006210211020e1411012d02]⟩,⟨2,0x472a8be7d55c8b2,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d02053805370a350534053006210211020e1411]⟩,⟨2,0x63128c0ab35ea76,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x48d591bf5e126dc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3997087baaa7902,0x1101001020011,[.raw 2 0x177dff5 21 0x12f021e373c365534193201293c240a1f0c145511]⟩,⟨2,0x3043a5c7162b508,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013602]⟩,⟨2,0x4987ca9cf5e4aaa,0x1001010121100,[.raw 2 0x1f7775f 27 0x134020c0405370a360535052f0a240a220221021f041d02191915]⟩,⟨2,0x123e3f80310c678,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x63f0397d317b132,0x1010010201111,[.raw 2 0x1df7f55 12 0x1370200040133012c012b06]⟩,⟨2,0xd2912bb3b7db7a,0x10110121100,[.raw 2 0x3dd775f 21 0x1e373c365534193201293c240a1f0c145511012f02]⟩,⟨2,0x5482916e4cc38e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x7550f4f1f1f3d4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x679341930cd1afa,0x110121000110,[.raw 2 0x35ddfd7 12 0x1380133013106012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6436.length) := [(0xa87e8a50631277e8,0,45),(0x8d792cd17ab83f88,0,55),(0x6805b65cfc044de,2,39),(0x246d3b6bc8695d6a,2,56),(0x9f3f5b1a7af9820,3,24),(0x1ec67b78e10bbf2,3,40),(0xa2c61f082bdd7e6a,3,54),(0x363ad5062b20dc,14,22),(0x43f4c8ac4af6e78,14,29),(0x3415ab4586f804,14,39),(0x2405824d1e03be4,14,44),(0xaa2b6158a1422bc,14,56),(0x34fdc545315f1b8,16,43),(0x131cd18ba458414e,17,43),(0x48de93efbe4db70,18,47),(0xfee200abd708ee8,18,48),(0x10044b83664f256a,18,52),(0xe71f828c2d138e2,18,53),(0x108b7151cb693096,18,54),(0x298900a3a73eb018,18,55),(0xafe74caa72b238a,19,43),(0xab80d19e9269292,19,47),(0x1109eb1937ef246,20,39),(0xa9140089489156,22,39),(0x1ac86be177299a12,22,47),(0x2ebcf1a607b7a496,22,55),(0xbe7ab66b17cefc8,23,54),(0x3198d56cb364d718,24,35),(0xa8a4c066e2a0918,24,36),(0x2f52dfab3a77bacc,24,45),(0xac816f19d78f2e4,24,53),(0x2504c82b9752aee,25,47),(0x84f04bdf40c090a,25,54),(0x769a7e509f63162,26,54),(0xfaedb81b42992ec,27,35),(0x4ee5d9daa155d90,27,44),(0x1131dceb83546152,27,49),(0xc2bb27ce8a70afe,27,53),(0x323aa566d66b4960,29,35),(0x6bd02a8dcb7a58e,29,45),(0x9bc10a898aaddb0,29,51),(0x1cc1cde83baa58b4,29,54),(0xcc911e2dd72aa18,29,55),(0x145ca8e0b9e17522,31,52),(0x18d6627f8a5e8e4e,31,56),(0xb76c296be43f2d0,33,47),(0x1ed586932b775b80,33,54),(0x186b9a0d8ca5981e,33,56),(0x1410d32ce29cc474,34,51),(0x33334aa93306b2a,36,46),(0x1b7aa05f99ef00a4,36,47),(0x1c51273cabf8472a,36,48),(0x2a9e84e95f703c4e,36,50),(0x3ee1f7fd9456cd72,36,52),(0x9cd5810dee437746,36,53),(0x3b88f86e35b90fcc,36,55),(0xfc93632085f74a,39,43),(0x4befcbe7e93a015,39,51),(0x157ec9f036cddd3,42,43),(0x135b3aeba3db4579,43,43),(0x25fd302ba2952f88,43,50),(0x2288acdaa5a2d6cc,43,51),(0xff182d447d64c6f,43,53),(0xe2dfd13437859ad,45,54),(0x3fc5b67288971524,47,47),(0xc278214d2a6b16f,47,55),(0x4cbda1f302c46c5,48,48),(0xc225a937332d07c,48,51),(0x9c1f4f7a7702fe2,48,54),(0xc21a754c9a6755f,49,56),(0x227b3d42e9d73c8a,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6436

namespace W113Vega13.C00.N6437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfcb4f19b47a2298,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0xa2b1c3b52bd4b18,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x7c884243342120,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x317add8392e07f0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x11b4db22130c0428,0x120101010001,[.raw 2 0x37dddfd 8 0x136020137020904]⟩,⟨2,0x3d0e7045967b4e8,0x110101020001,[.raw 2 0x35ddffd 27 0x1360201af3702933501af3401af2f0b27042602841a461805d511]⟩,⟨2,0x4ef8219b430d768,0x1101001020011,[.raw 2 0x177dff5 21 0x12f021e373c365534193201293c240a1f0c145511]⟩,⟨2,0x18441dd00881a04,0x1001010121110,[.raw 2 0x1f77757 27 0x1af3702933501af3401af2f0b27042602841a461805d511013602]⟩,⟨2,0x27775746893724c,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013602]⟩,⟨2,0x1ae8f33d5b223f0,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x58897313bde1250,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xf32c13a6340088,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x4a758818feece0,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x456b76be510a6b8,0x110110201110,[.raw 2 0x35d7f57 17 0x5340a22021f021e021d04100f0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6437.length) := [(0x49a8d2d5a042d4f8,0,45),(0x78cae40a160ca470,3,3),(0x57c1a8a42e707d50,3,12),(0xdfda4a9207fd090,3,16),(0x34feaccfceb60e80,3,18),(0x624dd59699e62610,3,24),(0x63b2fe25b6d19e8,3,40),(0x49a8d2d5a042d4f8,3,45),(0x29f588d9904f7bc8,3,47),(0x55f77c659242aa6a,3,54),(0x299939f33682c000,12,22),(0x5dbee65e2d65c0,13,54),(0xf3b2d6c46ed3210,14,43),(0x377e71930520548,14,44),(0x8cacc04222b528,14,49),(0x34b033ca6d940c0,16,22),(0x15b1951b79534198,16,43),(0x67667af32660f88,16,47),(0x2dcafe5d0fe51358,18,43),(0x4ee8aa469c7e260,18,45),(0x32a2c105e503378,18,52),(0x342851037bbed8f0,18,53),(0x30424a8c77fa2a38,18,55),(0x4693bdd39b39b21c,18,56),(0x229561ff8ab85f8,20,39),(0xe07f9d784957250,20,43),(0x12e4449b054fe1d4,20,56),(0x96dac651277258,22,39),(0x72c1dda3e90cd8,22,40),(0x6a7c84107198458,22,44),(0xfe95dd07a97edd8,22,55),(0x3664d0c83722f90,24,35),(0x31ef81ac3d1da100,24,36),(0x33bda45bbbe344d0,24,43),(0x1cef72baa95f2fe8,24,45),(0x1aecd0baf80660e0,24,53),(0xf23acd5faf77330,24,55),(0x394c82fad06d562c,24,56),(0x2ab0946205dc3c10,26,36),(0x8091b76306ae4b0,26,47),(0x83de038efeb6b0,27,39),(0xa00ad20a34f0f80,27,44),(0x9ae9032512fbea0,27,49),(0xc93d941a4a3e238,27,52),(0x86dcc003cf6489c,27,56),(0x3f986338d0af48,29,39),(0x1cedabb4ed780980,29,43),(0x1249ef91e3f49c8,29,47),(0xc2d49c35c87c060,29,53),(0x6b41b616e0628e0,29,55),(0xd10abb726de3374,29,56),(0x92555301c9ff270,31,31),(0xe1d788e21e763e8,31,43),(0x42dee6173bba900,31,47),(0x15f74b9a17829bc8,33,43),(0x1195c5c66af5ec2,33,54),(0xa822b90508c080,36,40),(0x10e0a7f319959598,36,46),(0x33119eca31723ab0,36,48),(0x833350cc7f64ec10,36,50),(0xc66c195830ed9c28,36,52),(0x1180805cc12b57728,36,53),(0xd2c0cf29b65030,39,43),(0xa570c4b83d67f4,40,43),(0x16604ba0a2441dd,40,54),(0x90613985f71f38,41,43),(0x1196f46622abdf4,42,43),(0x3c050ad51aaf2a54,44,56),(0x4bf74a290de9dcc,45,47),(0x2613f18eb150fd28,47,47),(0xeb2bdabe545d868,47,53),(0x249d2d06942278cc,47,55),(0xc39f4ab5967bb70,50,54),(0x11e0d8fe5fc1a1a0,53,54),(0x16ff3835af49bc35,54,54),(0x19ad61278299e554,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6437

namespace W113Vega13.C00.N6439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xc2784904a054834,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1370136012d063c31012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x28dfdaf8fceb194,0x1001010121000,[.raw 2 0x1f7777f 31 0x1370136012d0623322831052f1e2e232b012a14240c21121d021514025017]⟩,⟨2,0x6dcaf95bb551408,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x11b99f930eaf9860,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x39a0856c8779178,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf370f360f2d052c1424021d0418021402121413013102]⟩,⟨2,0x37e9d8afa19c2c,0x110101021001,[.raw 2 0x35ddf7d 14 0x13702000401360135012d020208]⟩,⟨2,0x13be2b640e4b16c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2bbc6f2d1137c5e,0x110101012000,[.raw 2 0x35dddff 8 0x137020136020004]⟩,⟨2,0x131859fc141ce28e,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004013602]⟩,⟨2,0xdfbafe46917acb2,0x110101012001,[.raw 2 0x35dddfd 8 0x137020004013602]⟩,⟨2,0xb47eca0b10cce2,0x1001010102110,[.raw 2 0x1f777d7 8 0x136020137020004]⟩,⟨2,0xbf6c24e25b0d636,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020135020004]⟩,⟨2,0x57cff4631df870e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x377f88c1bb469da,0x110101021110,[.raw 2 0x35ddf57 21 0x5372336233501261a2102200218020e4611012d02]⟩,⟨2,0x41b3fe05063e20c,0x110101020111,[.raw 2 0x35ddfd5 31 0x23322831052f1e2e232b012a14240c21121d02151402501701370136012d06]⟩,⟨2,0x12b1d72110b2c6,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0xdbfbeb2b3d8472,0x110121001110,[.raw 2 0x35ddf57 22 0x19377d367d35193101270426641f0a18029311012d02]⟩,⟨2,0x37954ec3b4bedaa,0x110021000111,[.raw 2 0x35fdfd5 23 0x131020f370f360f2d052c1424021d0418021402121413]⟩,⟨2,0x32e7f450fe3a2e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x477b46704477944,0x110010201110,[.raw 2 0x35f7f57 14 0x137013601310222080133020004]⟩,⟨2,0x2a5865729f3338e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x90d8bc0af0ae3d2,0x10110121100,[.raw 2 0x3dd775f 27 0xa3705350f34053205310a2d1e240220021b041602141417012f02]⟩,⟨2,0x1c818a78cc79f3c,0x110010201111,[.raw 2 0x35f7f55 25 0xa3705360a31052f052d052b0a231e22061f04161415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6439.length) := [(0x5d31ea1f9b923fb8,3,45),(0x24b4d2c566e993dc,14,22),(0x3e6773fa543f38c,14,29),(0x1b21ce9cb19dfee,14,39),(0xf5441b850af76,14,42),(0xc34976f0150c33a,14,43),(0x2bd212e45a45320c,14,55),(0x1685d496bd4cc59c,16,22),(0x1f3f0148d54b7a80,16,43),(0x3012afb61e4dd50c,16,54),(0x61629134b138ac8,16,55),(0x7cc1b475e2e5b00,17,36),(0x12ffac1745000184,17,43),(0x474758c18b01f84,18,25),(0xae27fef4e6dcc624,18,35),(0x1e6a9a7d1a85e214,18,36),(0x30193e2e0d7ed160,18,45),(0x1a080810265bcf92,18,47),(0x28d966ad20622dbc,18,50),(0xf3b80ace763665e,18,51),(0x506dea7e6a5a39d0,18,55),(0xad930cf2ea9b3e,20,39),(0x3a4efde83b03dcac,20,43),(0x47b320b24b194c90,20,51),(0x31aed8e8c65d69d0,20,55),(0xbe19451718133e8,22,22),(0x13acd6ab90e46d80,22,31),(0xa36fb46a93e7d22,22,44),(0x91a4c7066638ba2,22,45),(0xe6f2b58f031e0d8,22,54),(0x25902fbecb34a2c8,23,36),(0x1a5239eb6c14386,23,55),(0x100be626a850688,24,25),(0x7522e7d7b7f6471c,24,35),(0x369f00a594ce3f00,24,36),(0x36f1556aab0d71c,24,43),(0x43765108aa888142,24,45),(0xfce838da927f3d8,24,47),(0x31bba2d35613b94c,24,55),(0xa8cecfce9eb6e18,26,43),(0x10c237271c5ecde,26,47),(0x1307ec135edff20,27,42),(0x2b0dab06fa3dd8a0,27,43),(0x531879c73ecdfb5a,27,49),(0x1f623ba1065ed4fe,27,51),(0x138286442f7a604,29,42),(0xfedc6dead9bfcda,29,45),(0x20e7f9f07c87d42,29,47),(0x19c33165baa244f4,29,49),(0xc7025b055eddc4c,29,51),(0x77b34880fa96548,29,53),(0x301b7c832fccf752,31,45),(0x575763fad29fbd68,31,55),(0x9436652843436944,33,36),(0x2ce202287842f3a4,33,43),(0x2998cb914f9d830c,33,55),(0x6e189051b287936,36,38),(0x2f5698f39889a3a,36,39),(0x2d40234e66e92cd6,36,55),(0xb10451b55fff89,42,43),(0x2c06bde4fe4c67a,42,55),(0x2f9a08a091f2ca2f,43,47),(0x19e6cac5a3674164,43,54),(0x1dd56610d3ac90e9,45,48),(0x7e9f245dccc76075,47,47),(0x4890e213f77efb0,47,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6439

namespace W113Vega13.C00.N6441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x409100e354b1875c0ffd06c3917a,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x1c722b51725351b34451984fa8fe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x11741a6e2520dd16e6d2ec20777a,0x201101111000,[.raw 2 0x3f5d57f 10 0x130012c012b06013802]⟩,⟨2,0x620109d4c9bd2158b4cf0136ee4,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013802]⟩,⟨2,0x1db1ec47e0cd3a936cf3cb9d00b6,0x2110010001111,[.raw 2 0x35f7f55 8 0x138020304013302]⟩,⟨2,0x1bc3b4cd2d44f5143c3d7f9e1b20,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x4905bcc91dc8e00e1fe1b5e3e6de,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380130012c06]⟩,⟨2,0x16816289b6b8e8283207b2f71152,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380130012b06012c02]⟩,⟨2,0xf1a8e60656a7d19435fc904ad04,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x19a689f61e7089a1107f16d0c25e,0x1001010121100,[.raw 2 0x1f7775f 12 0x13801340130060135020004]⟩,⟨2,0x3a0cae45bce3650b26b93f81c88c,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360a35042102200218020e0a030f0f]⟩,⟨2,0x721f2bc0d9ffb4aefa44ab22d094,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020135020004]⟩,⟨2,0x9cd9fd15f3a22a3268ea8ea0074,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x9cd3ebf0f1a9c86ee5fcb4107ae,0x110010201111,[.raw 2 0x35f7f55 25 0x5380535052d052c0a2b14230a22061f04160a031415013302]⟩,⟨2,0x3b5cc27604810b4e7a6206bc4494,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x13f3bebc970dedde10f7c59447ee,0x110101021110,[.raw 2 0x35ddf57 19 0x5360a35042102200218020e0a030f0f012d02]⟩,⟨2,0x4426fe1734c0b2c9b6c37305269a,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004013602]⟩,⟨2,0xa2da782cc8c47d9738eb75a402,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801340130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6441.length) := [(0x196ade86e4a03673810ef0fa2a2e,0,40),(0x7da24cdb1ac4d07e2862e6bcfa8ee,0,53),(0x1d51c781df69708b40d353770920,2,39),(0x3aebe13175fd1377a68b056c8748,14,44),(0x3acddd3c562c899814f24c66a228,14,53),(0x972c1266e013e613519cedbcd92c,17,36),(0xb6a3a0b31403fed5a16dce18a574,18,45),(0x20d78a4234647c733ec35d6a71c2,18,52),(0x23bf82af3f2a6e6b4be11b6a401e,18,53),(0x29f9caa707ba0b15b9d36f2f00ac,20,32),(0x5e9a635c3b3cf29b0a78d0ef0ff8,20,35),(0x22841b6919d3bc76c56ff48f7ee,20,47),(0xd27a0911a57065d4b804f9051e,20,49),(0xb1c3308098d6e1f2e7da0cd827e4,22,35),(0x4c668c4713181ed2d98efdda0,22,39),(0xa839bad6e61fc3237cbed4a9ad4,22,40),(0x43ffdc141ebe8b6b8e699fbded32,22,43),(0x4d19b2f87ca7b8db814c561bd3ae,22,45),(0x470982f2f8b08f9b90db173fb646,22,52),(0x2c73791c1caf041f748779653bb6,22,53),(0x9c1a037f52f67064b324199f6e72,22,54),(0x4a92fa46bb135a1181ca00d9ef898,24,35),(0x1ee79d61e7bd7cdfed779cc1c8aa8,24,36),(0x8346ce420907db19dc62eb33c2e,24,40),(0xc12ee0f86d94e23d4b23f258a366,24,45),(0xe2a36c6d896e61118965e73204,24,50),(0x434a021106357bc3e04e28f2a3f6,24,53),(0x4f9102e8d7b0d507405e3dc1276e,24,56),(0x2e69db3c5caa367bf4dcf4e6c272,25,51),(0x1fff7bdfc56ac9db0a03150edbe4,26,36),(0x648cb1bcce489b450c1ce3cfdac4,26,56),(0x4eaf6eb3aebf342978974b1a0260,27,53),(0x2bd650d581d399d90e0cacb817f0,27,56),(0x1bf88f5d2dfe3ea4c6fccf77af44,29,32),(0x4607ccb9749e52f6ea5e1b30d60,29,38),(0xe3a157e5c2c89bd27a3a74fe52c8,29,45),(0x3312c8a41e34fc5c13bb78eb1e1e,29,47),(0x782c2dd6316dd9fab5bfab2820c,29,51),(0x14f79461ecf811c98c46e2cf83e44,29,53),(0x13ff9374c9a1c9bafc78d699b3290,29,56),(0x31da6fe0d452f9d438ffd42476f6,31,52),(0x9f2964d14b574c0f72d5a4088b46,31,56),(0x318db8aaa976e8746263491f26c0,32,43),(0x10252abc738d1a5d9856302e0e10,33,36),(0x329899fdde5e1db6b7343b73a56,33,39),(0x4eb0e8fa745ac985c3f172f9550a,33,43),(0x6c507cdcf9f236df0e22b00a2ebe,34,47),(0x14adc78bf3f84ac1db116d5e9580,35,54),(0xa415f28da68fe21529af3a39023a,36,47),(0x68d7033bff3a95176223c0a252fbe,36,50),(0x25460ab144ed8ce632fb2c41170e4,36,52),(0xc90df5f8adda583e91ffd4d85fe,39,43),(0x15097673e005fea9e65731a0f3a6,39,50),(0x7ae996fed78ec36aebd6437916e,39,54),(0x37add1e2c3448ee06279e59184d0,43,43),(0x56cebc5fda9adb1901628bb9ecaf,43,50),(0x4fb422065d01fa6d004fc9e768d,45,47),(0x6eb8a503351b02d23133d4ca829d,46,51),(0xd539aa79cf97216ef3d6e58d263a,47,50),(0x8763d915a7293b644674ef0e0660,47,51),(0x1c014d290751c622c31e6431185,48,50),(0x45950dc8decb6be44b7075eec28f,48,51),(0x1292b530e9257e4a89ba43441b39,50,53),(0x20f6e5c5b6bf1a90c245f72c86fa,50,54),(0x7240d4943ec744f6fb3557fb8615,51,51),(0x8d4ab51f2f89eceffb5b1ec7141c,51,53),(0x2693e710323eb89e40eaded6ebda2,51,54),(0x587be29cf2554b26d938450e2e5,53,55),(0xc8d2c6657c5f8f3b58872a0d1074,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x191ab0bb932cbc6d6bae98c3dc,![2,-12,-30,-12,15,40,-7,-13,26,4,-38,-27,-3]),(0x7f9cf363bc080ffcd36ea9f9bc,![24,-9,-16,31,29,-29,8,9,-9,-15,-13,-4,40]),(0x75bd625fa6632bbdb83271cf6478,![1,0,-1,-1,-1,-2,1,4,3,1,0,-3,-2]),(0x1126dbc2fa27b0b86f7bf9118b4,![17,22,29,-5,-34,-16,-27,32,-40,-8,32,9,21])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6441

namespace W113Vega13.C00.N6443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x586f6ad0610a36cd32700e,0x1102111000,[.raw 2 0x3f5f57f 8 0x138020131020c04]⟩,⟨2,0x166d6fcc6bf2c61e6a4354,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x36cf061829a4404ec3df04,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x73dcb01e8bfa208b1bb056,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x98376e1abb1968351ad22,0x1001010121100,[.raw 2 0x1f7775f 12 0x134020c0401390135013106]⟩,⟨2,0x3d1bbc088f0e426e9f92bc,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x5d3e298b60e48933f75362,0x110101010021,[.raw 2 0x35dddfd 10 0x1390135013106013602]⟩,⟨2,0x638724799c47cc0778925a,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360a35042102200218020e0a030f0f]⟩,⟨2,0x5f6c088c9b3a117741eed4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0x9034c09b3149f05d5abcea,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201390135013106]⟩,⟨2,0x24e90239473576eae6fd9e,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,0x15a876040fc5d1822cb4a4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013802]⟩,⟨2,0x258b53fb7125d9796509de,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020c06]⟩,⟨2,0x7a2a75e314bc44af87f38,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x1c5eb9d66c1f72a8276788,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6443.length) := [(0x4fa60cd1dfc67b19515462c,3,3),(0x982a87ae07f3c245e7c40c,3,47),(0x49045623da029f95eda0714,3,57),(0x443dbfd7a1bbb8c887e504,12,22),(0x3b6f97d24108f27cc4b9f4a,12,50),(0x9928a9d5bda184c8947a08,13,45),(0x62366c39110f5d0929b958,14,44),(0xa60d6865c468d1e00ef36,14,53),(0x39275171ccc17cdaccf9bc,15,36),(0x6a5ad9d4bcfc3be4b8c278,15,57),(0x69e7bf2198bd860e18e756,16,50),(0xb7075e418f201068e2206c,18,50),(0x445c81afd2bc38f5f17540,18,52),(0x1dfcc8ac370cda60db97d1c,20,35),(0x8cfbf9b2e2aa97356650c8,20,45),(0x449600416a076f863d5576,20,51),(0x527c64d0fbfd78bfdd80,22,38),(0x3e02e8335351873277570,22,39),(0x25181a8fb8acbf68e30b9c,22,43),(0x289b888fc8aabe4a3f07ca,22,51),(0x3fc7664ccea51692aa33410,24,35),(0x7a895426b4b5db9e29fdcf0,24,36),(0x154f56559b4334fa95d260,24,45),(0x1f1fb6dda39f720989be4e,27,49),(0x177574da294ee7165c8108,29,32),(0x2fd78531a2cbdffa31446dc,29,36),(0x2f7b82127d8e943dc47cd8,29,45),(0x5fb9566c221fd43300fb7a,29,49),(0xc8d613d961ec160fdefe36,29,53),(0x5a7ba36e057a21225ed6c,31,40),(0xa701f30f54f731a8d17686,32,43),(0x2d0cc4659659439e107cd40,33,36),(0x23a89ee572ebe9d396d25c,33,43),(0x3bb3471b1569d76f56cd0d8,34,51),(0x18f9805d1fbe98d6ede742,35,39),(0x1800f3c89db4f1d649e9244,35,43),(0x102c61c74f117da0124ec3c,35,54),(0x22d39815ce6b18985448f98,35,56),(0x37d0a8ee051138daf9c77f0,35,57),(0x24c6768b9664b4df6e6e1b4,36,36),(0x6cd4c7341aa8612bb2f872,36,50),(0x21c0510de1a42e96b855e8,36,57),(0x154d81f2300d1be94fc22,39,49),(0xc1d11fcea9455008ad1b,39,50),(0xb2befa3b7b42d0b496493,39,52),(0x3b2708c12c658195c075e,39,55),(0x7fc616e1a981d3a72b261,39,56),(0xebec910e073ba70ef1c4b,40,45),(0xd8d0e70539a140f5dbbbc,40,46),(0x107bda68945ddebc5e6dfa,40,52),(0xd7131d7b0927433c41914,40,53),(0x5b0a4900e1e7ec77ec7c,42,43),(0x3e695638f850db9b8da58,42,51),(0x24f7919b46b04c0ec5301,42,53),(0x7ba77adc81f4469012c4b6,43,43),(0xf2d8dea2d6e5a1f9c0c06,43,50),(0xa8afbb0357e22863df775d,43,51),(0x100f63bfecde50a3f1bfc9a,43,55),(0x5b54615d1c340659b669c1,44,52),(0x3a23346b49cea273e77e8c,45,45),(0x12db6d1c44a39106e50c4c7,45,46),(0x251511d18bf229dec91aab9,45,57),(0x10e50c450a9f9d65ba98ea,46,57),(0x28dd54048396413da0b1697,47,47),(0x7c4d457bd18e9ebc629cbf,47,50),(0xe717dffa115a829310077e,47,53),(0x7483497e3667462cb72670,48,50),(0x7bdf265df57bba76ff1c8,50,50),(0x9544a732f213e0be66a0b3,50,53),(0x1e1a23f28aedad4d0d50f5e,51,51),(0x73d3ce22ecb3b1bcba41fd,51,53),(0xeca2310aea620831481ba,51,55),(0x24ab3025d48ff17eb6db636,52,57),(0x21cdb33c2e7c23dd78afc69,53,57),(0x106e11791dcfb1333564bf3,54,54),(0x359809a9747f77aff7ff3a,54,57),(0x18ba04ccf19eae1b39a99d9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6443

namespace W113Vega13.C00.N6446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x59b13a7228109939977dd964f7dc4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x4199f329ebe3a9d3e6f0b9e30ffa0,0x1102111000,[.raw 2 0x3f5f57f 8 0x138020131020c04]⟩,⟨2,0x3940c495986aafac1ceb33dbbc700,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x205ddabfc440cf771f78055e9ed6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2f51c10dbc8bde874d8bd3f442fd6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x809925be58aab356c887c0c0b7ffa,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020135020004]⟩,⟨2,0x24eb4527884e94a2cfcd374a08c4e,0x1001010201110,[.raw 2 0x1f77f57 10 0x13602013b0224022306]⟩,⟨2,0x3318a4dc75a8bab315796df9760e8,0x1001010121100,[.raw 2 0x1f7775f 10 0x134020c040135020004]⟩,⟨2,0x1366d168c402d2a11250a104f16c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020c06012c02]⟩,⟨2,0xbcd91238c5d39c89beb7c1fa483a,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x13302000401390222020306]⟩,⟨2,0x4eb3e0abc9a2f0110d9d9cd2ea418,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004013602]⟩,⟨2,0x257c5f200c26108812c3afbad483c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x83c37203f22a3edc03d9a63117ba,0x1101001020011,[.raw 2 0x177dff5 12 0x12f0201340132012c022408]⟩,⟨2,0xb8597ec887b8a24de3065461dfda,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1eb6dd493cc32a6523f27c785283c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013802]⟩,⟨2,0xa28c53d59bfaee5401b7c24cb938,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340224020c06]⟩,⟨2,0x370db48b4c07938814ba85be2b7b2,0x112101010001,[.raw 2 0x35dddfd 6 0x13b02013602]⟩,⟨2,0x195900851fdcfd1928b5b63cd376a,0x10110121100,[.raw 2 0x3dd775f 12 0x1340132012c022408012f02]⟩,⟨2,0x30116be28c0ce039fde0f62d22d4,0x110010201110,[.raw 2 0x35f7f57 12 0x13902220203060133020004]⟩,⟨2,0xdafdbb1cfcb5f1b2c3cd7ace8694,0x110121000110,[.raw 2 0x35ddfd7 25 0x1af397d35042a01276424281f141b321802c511012d020304]⟩,⟨2,0x1742a9ea585bcea492329a3ad2f1e,0x110101021110,[.raw 2 0x35ddf57 32 0xa3a193901873601a53505340f32052f0526782106180411460302cf19012d02]⟩,⟨2,0x25205d464647827e040ce4e64fea,0x110121001110,[.raw 2 0x35ddf57 22 0x193964367d3501270426641f0a183203029311012d02]⟩,⟨2,0x443603ee68b1612c216d7f146a88,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6446.length) := [(0xa894c8ed80ffd14bb1dc06e8c6a2,0,40),(0x3f7781ac7f838651ff72db835e060,0,57),(0x69d53ca4f451aae35a49c42b78662,3,43),(0xdf3e22488ff063d2e5f3ce2c4baa0,12,22),(0x28f49a4967f1e3918770020ff5a54,13,36),(0x200b5695d20c4ee2ab0ae0a23d034,14,29),(0x781e8afada9f67695bdcf4f66538e,14,45),(0x1b085e6e8060dccf155026f8720f68,15,36),(0x243f0bc59d1863e2ef5253e18f578,16,50),(0x3d9bb2f3ddb3e482863fe3107b62e,17,45),(0xd3411a8428e24186c4bdb168db614,18,35),(0x4a04a23bdae3b7d0d6246c76d3350,18,43),(0xc5134ecf0e0a0532a17a2b1f62b63,18,45),(0x15f2b8aa011d5c1ff304699a553c04,18,50),(0x2794750ae67e7a56366dd67d0c4b8,18,52),(0x8900105e95f203eac33f8abc19bfa,18,53),(0x12942457a2ea0665a5185b05427ec4,18,56),(0x1bc258015b747c09e2baa61069fce5,20,45),(0x38e4f6303ca86c27fedfc5854e610,20,50),(0x367fb013d499d1500b0d899fcc2fe,20,51),(0x2e659c63af9239a59bcb2c064dc2,22,39),(0x5af8303a6bf1dc76b4beaaa91a258,22,43),(0x2bcc95c7ce9b81863709463caba74,22,50),(0x5765c8dd2353ba4f7b892ae6ab1e,22,51),(0x17829c186541a20c8cd1bda28afc2,22,54),(0xc719321e1b1aa164f626a98e0a0e8,22,57),(0x12bad581890b0c63e47cca62df6e0,23,45),(0x52b6249f2fe97746e7f6c9e245f8d8,24,35),(0x455664d0c06361ae9a56821ed86d8c,24,36),(0x598445633ee1cb782f29e29ebe9a,24,40),(0xa0dfcdceb42bb354e3fdbb4f005bd,24,45),(0x18cdb43302bbae3047b97c63a54362,24,57),(0x39e032f85ced617758b9dc7a6365b,27,45),(0xf23e00bcdccebd85b70638cb025e6,27,57),(0xaa0d106a7040b1184d41dd9f6d0c0,29,36),(0x3b339a149670cd56bada585d92fa,29,40),(0x40c80a295adc04c4630f00b0cd0f0,29,43),(0xf44ca06e7fc3a146ea6a3282c0663,29,45),(0x1656020b59eeebcc0c48d675a0eb12,29,57),(0x65128d4d32c83dfea056591ba029a,29,59),(0x607dca84a37a2352f927287e911b2,31,57),(0x2a8240c87f1171c0b65c50ec968e80,33,36),(0x27c1a5e3d07eadf5a7f9d5bc1494e,33,43),(0x8792787f58db54a3575634d6665c0,34,47),(0x35d4dc913c87a0a02eaf250be26400,34,56),(0x1545c31b55c9a306fcff5adf9c30d6,35,54),(0x127473faeffc8ae5a363b3765eff1e,35,58),(0x489fb779ff250a12c9daa419019c,36,38),(0x2523904288dc707e1926d6096981c2,36,52),(0x86611b912fdc4a73dadcd34d7dffb4,36,59),(0xaeda2c9c694448b965ad9a58fa8e,42,47),(0x42cd3165ac5aac97ddb66ee848bf6,43,43),(0x5436f406e253578b2160d1f3e2244,43,47),(0x1bcb6c4e0394a72970004dc123022e,44,59),(0x3804a1207711ea2622baefce1b1182,45,47),(0x27fe5817fa8e63bf6c7aecd3cf7cf6,47,47),(0xe6465f754849d51486a7f7acb3321,51,58),(0x111a51c38679e14339c40e2b891a2e,53,58),(0x1721e66ae0db779a931b2235c3237e,53,59),(0x28792f3f8d35903e8de2b4b059e35,54,56),(0x9851240b98852047fb090ca22bb59,57,58),(0x10275ef6bd1f088639e379aacb4f33,57,59),(0x111f9ccb425180994e0b7457a24764,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd7b4b794902237e4b4f79fec63c,![17,1,-2,-40,0,-7,2,-4,7,8,15,-5,-27]),(0xeba1e9d218271a66e6501d8ef18,![33,-37,-22,9,10,19,-14,34,-35,40,-5,-23,0]),(0xeda2ad55f6814c6266ae4cad874,![6,10,5,3,22,-40,5,19,1,-4,-8,-15,-1]),(0x2f57e4846ca2c8267b4ae2d4081e0,![3,-3,4,-1,1,-1,-2,1,-2,-3,2,4,1]),(0x790cc9151fc1a2d8e1764e2d390,![16,-8,-18,-22,7,-5,13,-4,2,9,0,16,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6446

namespace W113Vega13.C00.N6447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x33f0cf13e99386534,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x44c7c027af9b50fec,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2c7fd90746a1ba342,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53b0a390a32052e0a2d0a2b1424021f061802170a0c0a031e19012c02]⟩,⟨2,0xb9ca0e77408253aa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x568929b78236317e,0x1102111000,[.raw 2 0x3f5f57f 8 0x138020131020c04]⟩,⟨2,0x4cc6a71353d598776,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020135020004]⟩,⟨2,0x42a79acaaf5d456aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8a4ea49d65318e0c2,0x1001010121100,[.raw 2 0x1f7775f 10 0x134020c040135020004]⟩,⟨2,0xc3ddddabf5b1b4dc,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13802000401390222020c06]⟩,⟨2,0x53bee3932eb82456,0x101101210001,[.raw 2 0x375ddfd 16 0x133012c012b020008013b0132012c06]⟩,⟨2,0x8a54c287a467b8be,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x13302000401390222020306]⟩,⟨2,0x4c2f2ab272658869a,0x1010010201110,[.raw 2 0x1df7f57 16 0x13b0132012c060133012c012b020008]⟩,⟨2,0x5383daafec861292,0x1001010120001,[.raw 2 0x1f777fd 30 0x12d020a3b0a3a05394136553505340532052f0326402102181e0301af19]⟩,⟨2,0x132315aa0832d2e48,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004013602]⟩,⟨2,0x1d9dc0c635ab4ba2c,0x111021000011,[.raw 2 0x357dff5 29 0x12c02053b0a390a32052e0a2d0a2b1424021f061802170a0c0a031e19]⟩,⟨2,0xabca8f7d7eabe730,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xa5226bcf80515372,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13b01330132022c02000a012b02]⟩,⟨2,0x531f341f90540da20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013802]⟩,⟨2,0xb74728bc53147fc8,0x110101021110,[.raw 2 0x35ddf57 30 0xa3b0a3a05394136553505340532052f0326402102181e0301af19012d02]⟩,⟨2,0x69935c81b85aac9a0,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x84a5dae468b1ddfe,0x1000010101120,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6447.length) := [(0x50d7cf3b755317c72,0,40),(0x1c1d6b36d35e991918,3,33),(0x216267f3a1b2047d0,3,40),(0x1b233acc05b630cc5c,12,33),(0xa452720f0d5b6799aa,12,47),(0x9cebc8e986df92cf8,14,14),(0x9689da6305c4fe308,14,31),(0x14d08744951f3abcda,14,43),(0x14ab9dfa6ae1d3be6e,14,45),(0x18cc440e96be001d92,14,59),(0x164f2cca51b976d7f4,15,36),(0xdd564e5937be3b16,16,47),(0xd67c66adf2adabb00,16,50),(0x7e30bc79ae4d06212,16,59),(0x6b73d45c194de56f2,17,45),(0xe658a9e972463be6c,18,43),(0x1cdaff586b06648050,18,45),(0x2a6180d7f0baa520a,18,47),(0x138ee371959fe0edf0,18,50),(0x28e2637f9cc55a924,18,51),(0x1c490c3aa5097478d6,18,56),(0x9ccc65d6c02cd7554,18,57),(0x18c0aecb5e7ab7009e,18,59),(0xc6fae4c492a092af6,20,50),(0x15ff147080511b7e0,20,51),(0xa351631e2fcd808a4,20,56),(0x998763eb9f9c48f9c,20,57),(0x452e99ad2832a5d24,20,59),(0x2f0dec781bacbeaa,22,40),(0x1a0d9bd774c94ed04e,22,45),(0x6d18207089dd077ba,22,50),(0xfb05bcf7939e01904,22,57),(0x2005ea8c6ced5a66b6,22,59),(0x1e4fba2ba002fff44,24,32),(0x1cb33ed23aad5c48d8,24,36),(0xab5f713ed4b8f95e,24,40),(0x302af8792ab5b90882,24,45),(0x14651ea6d31846be80,24,49),(0xa09a2da3236f0feb2,24,50),(0x274012ac91d0cf6e2,24,53),(0x13c5fa773ce263ddc2,24,57),(0x22b2e91282d5ad9dea,24,59),(0x1c731d909aaeb34a8,27,57),(0x1357bfbb90cd989d8,29,29),(0x157272383c718484e4,29,36),(0x1c98b6a69b09723826,29,45),(0x2f7984ed59d50a29a,29,46),(0x4dd2232f96235ddbe,29,47),(0xb5883f806942d7362,29,53),(0x328e578e6f9e460,29,59),(0x3c7a5a5ec30b7078,31,40),(0x665097f22bd159f4a,31,50),(0x17fc621db8bbfe198,31,57),(0x1b18cea6c2b619ce8c,33,36),(0xadeb7860c8a032358,34,51),(0xb00bc4f2f1783132,35,58),(0x55db148013a4daca,36,38),(0xb61c4aa68d09b50a4,36,52),(0x950e2fb420efc7c8,39,45),(0x9062f592990d8aa8,42,43),(0x71d8a1e9f0a48abe,42,58),(0x1dd102d92d0f37fec2,43,43),(0xba27ad44ba3be4a9c,43,59),(0xba27ad44ba3be4a9c,45,47),(0x13ed154fdfc3a94c29,45,48),(0x31f8e28a33d297b83,45,56),(0x100d119841ca7a196c,51,58),(0x11de49664dc05bd198,56,58)]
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
theorem conclusion : AffineWireTree.Solves t6447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6447

namespace W113Vega13.C00.N6448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4ecbac65ddb6724,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1db391e5f7272f0,0x1102111000,[.raw 2 0x3f5f57f 8 0x138020131020c04]⟩,⟨2,0x3eff134bdccc0aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3d57a693dc50a9a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xaf6ff2df276fae,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xad7d1df9f56693a,0x1001010101120,[.raw 2 0x1f7775f 27 0x136020a3a0f3505320f31052f28240a2302210e1d021602123217]⟩,⟨2,0x11516c7c5a7b7014,0x1001010121100,[.raw 2 0x1f7775f 29 0x134020c040a3a0f3505320f31052f28240a2302210e1d021602123217]⟩,⟨2,0xd852d7c9fe2afa,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13802000401390222020c06]⟩,⟨2,0x147fa25648ff2ec,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x13302000401390222020306]⟩,⟨2,0xa72a842d3d2db7a,0x101101210000,[.raw 2 0x375ddff 23 0x133012c012b06053a053914240a23022108160a0c140f]⟩,⟨2,0xf77b00c8295d484,0x110101010021,[.raw 2 0x35dddfd 27 0xa3a0f3505320f31052f28240a2302210e1d021602123217013602]⟩,⟨2,0x54ea679e3ef0c3e,0x1000120111100,[.raw 2 0x1fdf55f 32 0x1e13a01aa391e375532012a0390242c21161901b4182211161004b517012c02]⟩,⟨2,0x717e9f521936c40,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1c93c6f510d3dde,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x42bf2a9897e78a4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013802]⟩,⟨2,0x530e4a54ff34008,0x111021000011,[.raw 2 0x357dff5 32 0x12c0201e13a01aa391e375532012a0390242c21161901b4182211161004b517]⟩,⟨2,0x3069e31e98077e,0x1111001020011,[.raw 2 0x157dff5 12 0x132012f012c060134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6448.length) := [(0x3f698f59e7003d8,0,40),(0xac3db69e266d4ba,3,58),(0x51bce8c5bce8a70,9,42),(0xdb68399f6c5226ee,9,51),(0x27410b202b0cf378,12,33),(0x99a976eede420630,12,47),(0xb1ad0a1c9274334,14,14),(0x111d31de003dde0,14,16),(0x4265a014d0e35e4,14,22),(0x917209620d871f0,14,34),(0x2ba01ac3c6a3d52,14,47),(0xe125d345f4139e2,14,58),(0x29c7cfdcdd6d1368,15,36),(0x1d7804ddff5676c,16,33),(0x88cbafb7abd63be,16,43),(0x57e26d29659e396,16,47),(0x837a9c2bb1e9f58,16,50),(0x18e09c022d090c4e,17,43),(0x5efa99a5aedf04c,18,32),(0x18852ddca2e9dfb4,18,35),(0xb9e996a35d4f854,18,47),(0x23380e03a495d4c,18,50),(0x14331c10bc1f61cc,18,51),(0x261a648641f98b4a,18,53),(0x151c46852f757b88,18,56),(0xec1d778bba9a4f3,18,57),(0x27aeb5084659f3f6,18,58),(0x126a60b941a2f4e,19,43),(0x1237b670dd74baa0,20,50),(0x926510dc051bb86,20,51),(0x1372ca9fd4735a90,20,56),(0x757bb649f56ea91,20,57),(0x359b04817772c04,20,58),(0x6d8f3e67ed72584,22,22),(0x1fddf692240cf12,22,39),(0x15bb6f2ac3656110,22,43),(0x8111156a357e4fe,22,45),(0x11b7fb9a13d09a4,22,50),(0x3c6766c3a44ecb0,22,54),(0xe6c83295a63746a,22,55),(0x3e6c2452409d4af2,22,58),(0x11639aea6ab142d4,24,36),(0x2e6352036532bc,24,40),(0x1ec57dfe4985e28,24,42),(0x45b2b4e9a07e892,24,45),(0x5302f5890a323e6,24,50),(0x3923550467922017,24,57),(0x6a34f1915b328552,24,58),(0x1c5a163a3e03713b,27,57),(0x12d3b87bb3f0b810,29,29),(0x23e288ad6e196324,29,36),(0x3785bd1dc04a26,29,40),(0x804b5b548856a50,29,45),(0xf973f5769dcf9aa,29,51),(0x978f76283ec570c,29,53),(0x117989acf7efe2b,29,57),(0x2bfd6709ef234018,29,58),(0x15edfe5be4edf5c,31,31),(0x378acee141ca36,31,40),(0xe9a86b3d5e9dd2,31,57),(0x2bb69c7d22599d4,31,58),(0x2a30db7327f7a6cc,33,36),(0x457b1b68f836438,33,43),(0x1284a7416edfcc74,33,58),(0x7db8fbe3cdd99f2,34,50),(0x80eca5389a1cbf5c,36,50),(0x770ff56cf78139,42,43),(0x533eee81316fc60,43,43),(0x7dcf01a88192c1b,43,55),(0x9a19ba2e0211136,45,50),(0x145f2ada5a7bb394,47,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t6448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6448

namespace W113Vega13.C00.N6454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,53452,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013102]⟩,⟨2,0x3aa0f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,63450,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,1296,0x1001010121100,[.raw 2 0x1f7775f 19 0x1390202040a370534052c0a230621041d140d]⟩,⟨2,0x2f3a5,0x1001010121101,[.raw 2 0x1f7775d 12 0x13901380131020208013502]⟩,⟨2,92862,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020537053405300a2c02200219041602150f11]⟩,⟨2,88192,0x110121000111,[.raw 2 0x35ddfd5 22 0x37373731032a1e211e1f1e1b0819080f01cd11013902]⟩,⟨2,45335,0x110101020011,[.raw 2 0x35ddff5 19 0xa370534052c0a230621041d140d0139020204]⟩,⟨2,38447,0x110101020111,[.raw 2 0x35ddfd5 17 0x537052b0421021d0215020e0a0d013902]⟩,⟨2,0x1903f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,31456,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206012c02]⟩,⟨2,45065,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,4394,0x1011011200011,[.raw 2 0x1d75ff5 21 0x537053405300a2c02200219041602150f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6454.length) := [(6750,0,0),(13746,0,1),(13559,0,2),(12801,0,3),(13444,0,4),(13850,0,5),(13640,0,6),(13011,0,7),(13492,0,8),(14194,0,9),(13186,0,10),(13397,0,11),(13858,0,12),(0x2bc0b3,0,57),(6683,1,1),(13095,1,2),(14073,1,3),(13398,1,4),(13578,1,5),(13560,1,6),(14219,1,7),(14098,1,8),(13064,1,9),(13720,1,10),(13097,1,11),(12824,1,12),(6904,2,2),(13558,2,3),(13606,2,4),(13122,2,5),(13254,2,6),(13664,2,7),(13286,2,8),(13422,2,9),(13689,2,10),(14005,2,11),(13687,2,12),(0x4fce3,2,43),(0x171fbb,3,3),(13194,3,4),(14468,3,5),(13724,3,6),(13560,3,7),(13672,3,8),(14404,3,9),(13249,3,10),(13145,3,11),(12749,3,12),(0x1822b8,3,36),(0xff293,3,43),(0xd5b5d,3,50),(0xc1b77,3,53),(0x1e30b,3,56),(0x368ff1,3,57),(6704,4,4),(13643,4,5),(13405,4,6),(13758,4,7),(13603,4,8),(13796,4,9),(13518,4,10),(13484,4,11),(13331,4,12),(6613,5,5),(13593,5,6),(13584,5,7),(13691,5,8),(12762,5,9),(13674,5,10),(13286,5,11),(13481,5,12),(6810,6,6),(13692,6,7),(13824,6,8),(13366,6,9),(13562,6,10),(13269,6,11),(13285,6,12),(6444,7,7),(12913,7,8),(13305,7,9),(13389,7,10),(13591,7,11),(13665,7,12),(6753,8,8),(13411,8,9),(13277,8,10),(13161,8,11),(13778,8,12),(6439,9,9),(13681,9,10),(13771,9,11),(14188,9,12),(0x4c6e75,9,35),(6720,10,10),(13619,10,11),(13488,10,12),(7053,11,11),(13764,11,12),(6838,12,12),(0x13de52,12,43),(84499,14,51),(26433,16,43),(0x45e5f,17,43),(0x2f38a,20,32),(0x84fe0,20,35),(78024,20,36),(29926,20,55),(92452,22,22),(0x65f7b,22,24),(79350,22,43),(97076,22,51),(0xf9fb7,22,52),(0x759bb,22,54),(13831,22,55),(43296,23,57),(2960,24,39),(362,24,52),(0x4b8d4,25,57),(0x38baf,26,57),(0x24203,29,29),(0xb28bb,29,35),(0x202f4,29,52),(0x2428d,29,53),(0x1ff7a,31,50),(0xcbc3b,32,36),(0x28ab5,32,48),(37390,32,51),(0x31e9b,32,53),(0x38b7c,32,54),(78909,32,55),(0x77328,32,56),(0xee610,33,52),(0x21ac0,35,43),(0x2fb6ad,35,50),(0x6469a,35,51),(0xf2a4d,35,54),(0x69684,35,56),(0x129a50,36,43),(15523,36,56),(0x812a2,36,57),(29006,39,43),(9528,39,46),(24333,39,50),(21953,39,51),(24963,39,55),(0x4f897,43,43),(92769,43,50),(0xd3311,43,54),(0x1a261f,47,57),(0xdbf3f,48,57),(0x298f3,50,55),(0x3f582,50,56),(0xfa44c,50,57),(0x2f25f,51,51),(0x166cfb,51,52),(0x63469,51,54),(0x144c61,52,54),(4600,52,56),(0x8bdea,52,57),(0x137e60,53,56),(0x1c7430,55,56),(0x23e64,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(531,![9,-37,29,-23,3,-24,-19,-5,-20,20,3,40,34]),(626,![14,-32,-4,-9,-13,1,-10,40,28,9,10,-2,-26]),(3627,![2,1,-4,-1,3,0,-2,-2,-2,2,4,1,-2]),(666,![19,-12,-7,40,8,-23,-4,5,1,-30,9,3,10]),(676,![40,-6,-20,-7,-3,2,8,-24,28,19,-14,-21,29])]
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
theorem conclusion : AffineWireTree.Solves t6454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6454

namespace W113Vega13.C00.N6457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe1ae54db32184463ea0be8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013102]⟩,⟨2,0x12bd6a492b0b25f3ff962bc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xf52aee338fdb2f4edf4334,0x110201000111,[.raw 2 0x35fdfd5 21 0x1390205380f3705360a2c021c0618021414031911]⟩,⟨2,0x4bbd26a22d0b5c87b65f06,0x110201001111,[.raw 2 0x35fdf55 10 0x1390203040137020904]⟩,⟨2,0x157d364529a936140e485b0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x140121a2f814b77ddc58744,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0x1333e13c42e7870df6a0e96,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b024b3701af36029334642e642d03c22c0b2804274616281001b40e280d08cc19]⟩,⟨2,0xac76f43c40b2f37761ae4c,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02233a73372d355f3401823001c32c012864230c1e061c1e1952165215039a1b]⟩,⟨2,0x446502fc3d31c0ebead5fd0,0x110101020001,[.raw 2 0x35ddffd 19 0x13b020536053505310a23041a041802140f0f]⟩,⟨2,0x13fb830310fac674365a516,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x9835e6f717f90ef7d6f1dc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xc8da70657d47d7bfb09b2e,0x110021000111,[.raw 2 0x35fdfd5 21 0x1310205380f3705360a2c021c0618021414031911]⟩,⟨2,0xccc64d0efe9deebb533bc2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203020206012c02]⟩,⟨2,0x1392a4f4be512e7ffc1910,0x1001010121110,[.raw 2 0x1f77757 19 0x536053505310a23041a041802140f0f013b02]⟩,⟨2,0xbcb273a942eb84ed3bce5a,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x399d614fba9e980e171330,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6457.length) := [(0x1920659e729ade82ce4fa54,14,14),(0x5c6da20bb901faed8e5178,14,22),(0x4a2c6171aceaf462afd7252,14,44),(0x19f08724c5fbb7686d97ea,14,49),(0xd61bb2305c62d6be034124,16,54),(0x2a2cd35d9dd7f1ffa939dd0,18,22),(0x16249f4bb055cd32e32a3a0,18,53),(0x62c42ab7351a6f64af26558,18,54),(0x10ceeb4311f03731ef40462,19,53),(0xaf810c3247c799467f68aa,19,54),(0xe4836015bf711dc6524bd8,20,51),(0x1eb9875b814d3eb33c95d46,20,57),(0x13d6cd4dcee5267158fdb34,21,22),(0x24f5bf4b7d5d7c496ca4a9c,21,34),(0x42c727ecc2c4700c3aad97e,21,44),(0x2884d2e639861b1aca67c84,22,23),(0x9a3c1fb6df5863c94b464,22,40),(0x691395a5b349d3bb2f9a97a,22,52),(0x2a0b9bf70fe0bca689d29d8,23,44),(0x467e759702daf0e312630d4,23,55),(0x3b558ab925641a767a2ba98,24,35),(0xb0b6cf799bfeceaae932a0,24,39),(0x96d99a138009051806dca8,24,43),(0x1ccc79161fef281b0ad916e,24,55),(0xfbbc1eb74271faaaa4b54,25,25),(0x11272d518a24a514ee5c414,25,45),(0x45eab5abc8c08d475a3d078,25,51),(0x3449c95b0faaccd74a77402,25,54),(0x158b7df4e47b02ad1056210,25,55),(0xd222e8c4fc6d56efa16f29e,26,43),(0x4c36c0a63d309912eb9d546,26,54),(0xd00941212e9835eaf91a46,27,44),(0x8fcf3ec1b856de7f4c18d8,28,32),(0x240916e7dbb70c32e10baa2,28,51),(0x145006dbd5df3f3938e208e,28,53),(0x1d35976af64febc8a1bd7cc,28,55),(0x167b7dd53dd1ff4df2c73c4,29,32),(0x11383c2cd74ed2584611de,31,39),(0x14cc6ed025055178e76eb44,31,54),(0x6a179efd0cafa7fb24e8aa,32,39),(0xf9be85590812aec2d1ad12,32,43),(0x1c006988892055d9e350080,32,52),(0x5fdb20f7802a312a9fe9f4,32,53),(0x52136f3f0125a1b49f4ef4a,32,56),(0x15e7e43fab78cc858c5ddda,32,58),(0x410e762a86de02379558,33,39),(0x152674fed467b2e4f9a719e,33,43),(0x2af883cd2b886ce0de3e6bc,33,52),(0x117b70deb3f0df9aa3f782,33,53),(0x1b5824bcc0880c5a2c22cba,33,54),(0x1e7fa60f77aa04d7ef3c0a,33,57),(0xdccc2ebd522edb6d48b87c,35,41),(0xbaeaa48fcde94f6392a6d2,38,43),(0x178662ad4e903f57e0a858,38,44),(0xa2404d04f1a2426c07e5fa,38,52),(0x864a633e190ee67848de2b,38,56),(0x365df47ac25ce81183155a,38,59),(0xa8447b439164a58d8ff69,39,49),(0x359aa4b55ed37ba4da29c,39,50),(0x6d40b70462d0c0240cd27c,39,53),(0x88bc0e96d8301e403efe3,39,59),(0x8a1def4e800e046ef2b1b,40,44),(0x20453b8ee94851da7ce45c,40,58),(0x69a8a94c8cab000ba4a3cb,40,59),(0x95a4018bd87d61cb30cca4,42,43),(0x11fde847a5e205277b0f40,42,44),(0x3c0bff853626873be01a4b,42,49),(0x5122ec0b9f9b5d15caea9f,42,54),(0x57212a42303eefac7f791c,45,45),(0x9e7ba0454d0b5a0ff3d37b,48,55),(0x2884885e38800508dd6d9cf,50,52),(0x4d221414d2f310e9c5ca85f,51,55),(0x54f37ea63521d126c93f58b,52,53),(0x39cc52ceb99225e58f34f13,52,54),(0xfc8bc7a898b2594f45ca9f4,53,57),(0x67ff28cb8c3517f334eabc6,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6457

namespace W113Vega13.C00.N6458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x309a75dbaa910e66d158e50,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2ae8d9abb25e002126d7de8,0x1001120111000,[.raw 2 0x1f5f57f 21 0x5380f3705360a2c021c0618021414031911013102]⟩,⟨2,0xf12d9ebf10443b3e2403b0,0x1001010201110,[.raw 2 0x1f77f57 27 0x13b021e3a4139283705340531232d012946230e20021d101c6917]⟩,⟨2,0xee222d3c19969a2dcd810a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13b02013a02]⟩,⟨2,0x2da423c87c206a813c28df2,0x1001010101120,[.raw 2 0x1f7775f 23 0x13b02053a05370535053405310a220421041d02191913]⟩,⟨2,0x248eb1201b899cf685b88de,0x1001010120110,[.raw 2 0x1f777d7 12 0x13b0135012d020208013a02]⟩,⟨2,0x65ef910a067d9f1e94bb2bc,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02143b0537053619341e2c012802160c0e080d5013]⟩,⟨2,0x7aa7768d5b0415ad89d27e,0x1001210111000,[.raw 2 0x1f7757f 21 0x5380f3705360a2c021c0618021414031911013902]⟩,⟨2,0x155da2251562575cecab318,0x110201011001,[.raw 2 0x35fdd7d 12 0x13a02013b01390137020908]⟩,⟨2,0x4374fb1946133e2391639c,0x110101021001,[.raw 2 0x35ddf7d 12 0x13a02013b0135012d020208]⟩,⟨2,0x1269035c7646fe0a31a6cb2,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a02013b0139012d06]⟩,⟨2,0x247df8c1fdd5ba409af5ecc,0x110101210001,[.raw 2 0x35dddfd 27 0x1e3a4139283705340531232d012946230e20021d101c6917013b02]⟩,⟨2,0x3689ffa55bb332ee78a6dc0,0x110101010021,[.raw 2 0x35dddfd 23 0x53a05370535053405310a220421041d02191913013b02]⟩,⟨2,0x24410866faf702941397e94,0x110201000111,[.raw 2 0x35fdfd5 21 0x1390205380f3705360a2c021c0618021414031911]⟩,⟨2,0x3e0da5368f15ba6f8c06112,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0xfe7e97ce3ed8bc6f1dde6e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0xca6595f5bb91708331a810,0x110021000111,[.raw 2 0x35fdfd5 21 0x1310205380f3705360a2c021c0618021414031911]⟩,⟨2,0x2a75eada3781a52c86fb4c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x2738ab6fa34ffe850c09c1a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203020206012c02]⟩,⟨2,0x2860459c61ad1539ad12fdc,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x2f89aeb7df7d59dd63e666,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x6b12141c061a3c42ff4104,0x101011020011,[.raw 2 0x3775ff5 10 0x12e012c012b06013202]⟩,⟨2,0x17f20c74927ca92971c8e50,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370203020206]⟩,⟨2,0x20d3c784f50d4b1dbd52f8,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6458.length) := [(0x54b1cf5d947da2db18cdcc2,13,52),(0x229044dc5f9fbcb5056512c,13,54),(0x2afba73d894514cb70454a0,14,14),(0x701fd299ae8e5fbc6b284ea,14,44),(0x11a321e01cf12fce1300b24,16,24),(0x33442c7c7487cca4855f15a,16,50),(0x192ff788bb748ecf4117f8c,17,35),(0x8a19c199f0a88dde39d564,18,32),(0x10aac7257ed8e51250574c9c,18,45),(0xbf7d58623eecfb4fcf444c4,18,50),(0x68c05d466ae4f098098a508,18,53),(0x5c4a44606efdd85d3ca3e4c,18,54),(0x62872016d15026161526ad2,19,54),(0x2b806bc72b3d7514107b65c,20,51),(0x45f40e837ae0e88b6a7dcc,21,22),(0x5cfd44a6bd1444a3ff7e438,21,55),(0x2d651ea84448aae62f72f0,22,25),(0x4baa8eee01bd21f7a9a1b22,22,52),(0x430172d78b9f22e61ee3c84,22,59),(0x70e27ed2fd361227c4642a4,23,45),(0x345df950e1725bdcb449fe4,24,30),(0x52435e8256ddeb20b631ac0,24,34),(0xd21bf2450e73de74bfc02f0,24,35),(0x19109ea77ca1463ef7d03360,24,55),(0x7ea29ca0a4d2b9deaefd832,26,43),(0x68e2a8ac9e2c4c3795e429e,26,45),(0x7fc4f25dba94630bb1696dc,26,54),(0x39d5f04f261ae309e9ed68c,27,43),(0x977cd434ec5bfed171c45ca,27,44),(0x2ae97cf3637a31b13d52efe,28,51),(0x13c6e95f2e6d1fde02595a6,28,55),(0x8c662b075524c29265f13c,29,31),(0xdc179e6f3618d1759a945e8,29,51),(0x734c58e0eba92121d75125e,29,53),(0xb6fa17523276ab97f4ca17e,29,55),(0x214414d2fc5db904cda05a,29,57),(0x3d7e69bd060c748924ec8a8,30,32),(0xaa103b3dd9d064a95398be,30,50),(0x10d3f22c3e273ddeafb840a,30,51),(0x118f1158238cffb5a478280,31,50),(0x138fdc6af072784f7b5b28,32,32),(0x5c776c048be2650cf73e6,32,39),(0x7b3e4ebba9109cc121927e,32,42),(0x7e2c1c15107901e8e9322a6,32,43),(0x4cb0db4efb6bb9d24750e76,32,51),(0xee8c7cf1e1ac5ee1f310dae,32,56),(0x9dfbdcdee1bc1718db32b14,33,43),(0x14d56be295de58566d5f3426,33,52),(0x184e78589f0e2194f1cb052,33,58),(0xd8bc52c0a13052acd6c594,35,38),(0x7965071dbcad29f0508b83,38,43),(0x6cd2154f423eb0c4033056,38,44),(0x167514373ae0e1e10b84b05,38,52),(0xb120bf2c14adff957d0383,38,56),(0x44c09935653df957acc246,38,59),(0xfade89a3fb250a2ee3c271,39,50),(0xb47a06e291b9c6018fed8e,39,51),(0x1918abf3bd5c0f818a7174f,39,59),(0xb50c034f1ed6bcf153e8c,40,46),(0x2706ace3e27a0007f1f325f,40,58),(0xbd79c5936cd521b76ec5a7,41,59),(0xce77b2cc0990ebcdf7b9b2,42,43),(0x11372eea07bac5658ea01f4,42,44),(0x10c44dcb2b01294d9a11497,42,45),(0xe03d375ea0cff9f8091b5b,42,49),(0x37782837f661740f0a759,42,53),(0xbe52b45602f6e5340c8fcf6,53,57)]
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
theorem conclusion : AffineWireTree.Solves t6458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6458

namespace W113Vega13.C00.N6459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x821aeb09aa3e69142e9da,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b024b3701af36029334642e642d03c22c0b2804274616281001b40e280d08cc19]⟩,⟨2,0x2e1c9e39e011fecfd1956,0x1001210111000,[.raw 2 0x1f7757f 21 0x5380f3705360a2c021c0618021414031911013902]⟩,⟨2,0x50d24c8cf4508059d4e8e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0xa8741de3b39f1455884ca,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13a0205370534052d0a2302210220021f041c0a030f13]⟩,⟨2,0x3ea7838c607588831a4c8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x117db7a8341706e02c15c,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x733ae7f737c9d7c8024b6,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0x6803749ba78f041c1c714,0x110101010021,[.raw 2 0x35dddfd 23 0x53705350534052d0a230421021f041d1411013a020304]⟩,⟨2,0x3a4d664d132415756f89a,0x110101011021,[.raw 2 0x35ddd7d 23 0xa38143505340a2d052c0a230621041f28031e13013a02]⟩,⟨2,0x889edebc4f57b8099ba2,0x1001210110000,[.raw 2 0x1f775ff 10 0x1370209040139020304]⟩,⟨2,0x1ec6107e5c8aef08a6a2,0x110101211001,[.raw 2 0x35ddd7d 23 0x5370534052d0a2302210220021f041c0a030f13013a02]⟩,⟨2,0x138b96769d40d16189668,0x110021001111,[.raw 2 0x35fdf55 10 0x1310203040137020904]⟩,⟨2,0x3eb2cb36867ee45f35f7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x6136ecdccff70ef681294,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203020206012c02]⟩,⟨2,0x29f66898d1a5f45d18a84,0x110201000111,[.raw 2 0x35fdfd5 21 0x1390205380f3705360a2c021c0618021414031911]⟩,⟨2,0x23f68415134d3424f4c92,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x4457cae18a496cbfd2d78,0x1211011000011,[.raw 2 0x1d75ff5 34 0x4b3701af36029334642e642d03c22c0b2804274616281001b40e280d08cc19012b02]⟩,⟨2,0x14bb9d000bced0e037d4a,0x101011020011,[.raw 2 0x3775ff5 10 0x12e012c012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6459.length) := [(0x49c399641bfd515b727ce,3,38),(0xa995596cbfe38022ca01c,3,40),(0x6b08d7eb5e81ff3705f48,13,52),(0x119e7aa489065d4adc61f2,13,56),(0x162bbf8964bbbe38351dc,14,15),(0x2649585f0ba77e1e25dc,14,16),(0x812666d193bb21886b5c,14,43),(0xd4fa65aa849e1dae0615c,14,44),(0x10614ad73956b9652fae08,14,49),(0x251dd8b9a4799c601e308,16,22),(0x579b152d4ca059642790e,16,50),(0x4a31c4d67595bf893ce4,17,35),(0x2d2da324938040de15216,17,43),(0x56a2d408320f723a9610e,17,55),(0xc2557665c47674a782c44,18,45),(0xc56ceff570cb027af4206,18,50),(0x2f9bc349f9321974a0474,18,53),(0x3fa035f5aef5f82221370,18,54),(0xb61c28eaeea9e010d7856,19,54),(0x10da8f582b8496b98b38a,20,48),(0xc763e7e42aa87fe77f08,22,22),(0x120506ceb5ff12a9cb824,22,23),(0x314eb1357dc5778d07c20,22,25),(0x687c7aa07e5d099849d4,22,39),(0x1293db1d5e7beab6b7f9fc,22,54),(0xfcdeb3e3e5437ac7367c,23,50),(0x120befdbd4f0d6ea555d0,24,28),(0x1dcfcc1781580045aafc4,24,30),(0x14870b0c83d58581f4de8c,24,35),(0xfc205f7f36e201f5e8e8,24,40),(0x96455a6aafabcc12a2e24,24,52),(0x15d9c020ecc879f3568428,24,55),(0x38aa2755c6571f9233426,25,45),(0x41c1b6c816f40878b0e24,25,54),(0x3339164b8ad85a1d18684,25,56),(0x69914ec5b1c6915158ec0,26,43),(0x2c73240eeb5d06e8b32ae,26,45),(0x2f687f5416e5a024ffc7c,26,50),(0x4ee841f897d2ab44e4cde,26,54),(0x2b23fae17730e16cfa962,26,56),(0xca201019c5947e0f3dcd8,27,44),(0x9244c141f7924bf901140,28,32),(0xdda5f03b81684fbce6640,28,55),(0xc9001e869b4ec8223294,29,29),(0x509dd021e125b45c33d54,29,31),(0x17593dd78e02d126881338,29,51),(0x637d39d09910d6fbd6e18,29,52),(0x2307b96ca2e322ebffee4,29,53),(0x5774c7ab96ee64c9bc37a,31,50),(0x284c1e76b81bc6357c2e4,32,32),(0xb958be06cfbf1d1f20f4,32,39),(0x5e6dfe78963e4181da,32,42),(0xfe43e941896e71b814dc2,32,43),(0xfa8a64f6317f40d70453e,32,51),(0xcec63ec9fb504a17d48fa,32,56),(0x197f2646c3f80d5cc0e632,33,43),(0x2274db35acd2c11320714,33,50),(0x207cbd5a81a3303a4ddb74,33,52),(0x13473dd9362bd2dba4ed0,35,38),(0x882855fd4cd310858a8e,38,44),(0x3979ef03f24e6070497fc,38,52),(0x114afe051c444c4088f62,38,56),(0x5a885dd7a57b5e7af57,39,44),(0x32f82b3bf51b24fa27d23,39,58),(0x1c37ab6f459f1b45fc78e,40,44),(0x1ac0dc245b9730c8e6bcd,40,45),(0x3924f061457476002dd9,40,46),(0x242e3750c00e901e5b84,40,49),(0x1f2257fa0d12692f78050,42,45),(0xb947543b2cad24713c686,47,54),(0x987b225aa14f1a98ee8a7,51,53),(0xf637349f1530fdadd4ae7,54,54),(0xb636ffa23176bf55b9ea0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6459

namespace W113Vega13.C00.N6461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4e42a384a1614476da4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xb8036df0a394cdd7094,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1370209020306013102]⟩,⟨2,0x62faf7439f7cb110fa70,0x1001010101120,[.raw 2 0x1f7775f 17 0x139020a370534052c0a230621041d140d]⟩,⟨2,0x39166350a394b62aa2b4,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b0214390537053619341e2c012802160c0e080d5013]⟩,⟨2,0x17803bdd2fdb32111cda,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x1c12fc1115c7e7a90122,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020538053705340530052c021c0219041602150f13]⟩,⟨2,0x47753f1e57dcb35a85dc,0x1001010120001,[.raw 2 0x1f777fd 26 0x12d02233823363c35012701263e210e200a1a0e180e1401be15]⟩,⟨2,0x34e60f223a08c306413e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203020206012c02]⟩,⟨2,0x1015985ed03c4eb2a904,0x110021000111,[.raw 2 0x35fdfd5 10 0x1310201370209020306]⟩,⟨2,0x18229819f75e040d52aa,0x110021001111,[.raw 2 0x35fdf55 10 0x1310203040137020904]⟩,⟨2,0x37990cfc32e88071d9bc,0x110101010021,[.raw 2 0x35dddfd 17 0xa370534052c0a230621041d140d013902]⟩,⟨2,0x1f0af22631d5cdaff304,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x13dfbd378e16a8c3651a,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0xd4b6a265b8556cdcaba,0x110101021010,[.raw 2 0x35ddf77 10 0x135020304012d020204]⟩,⟨2,0x19ee4761c0c07656a42,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩,⟨2,0x1e4ef27a44f719d18b0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370203020206]⟩,⟨2,0x28b07639cdabc0505ce,0x1011011200011,[.raw 2 0x1d75ff5 23 0x538053705340530052c021c0219041602150f13012b02]⟩,⟨2,0x163761744c295df17d36,0x1211011000011,[.raw 2 0x1d75ff5 23 0x14390537053619341e2c012802160c0e080d5013012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6461.length) := [(0x1e73afb59a14a727be9a,0,40),(0x265b4db54e149424fc54,3,38),(0x109222014f7771b58ac6,3,40),(0x3fad117c1905782787a4,13,52),(0x1bd93ceb2c3d90b8d28,14,43),(0xd56d7033418a905e01ee,14,44),(0xb4fd3024b606016f0c56,14,52),(0x22fe26be97783881f85a,16,43),(0x9d8869b1122dc6c5c0a,16,50),(0x1b88db5be948096a444,17,22),(0xf28c3b13d2bf61521f36,17,43),(0x26760187f9db5cb8dd6c,18,22),(0x2db824a36918d9de44ce,18,45),(0x1c0ec8b98eb328cc8802,18,50),(0x3895d6eb1cab5cc6b52e,18,54),(0x76a03de09b464420e08a,18,56),(0x32db9ecf5b16fe07d018,19,50),(0x3fe064e1d8e7a7805fd8,20,32),(0x45e3ba9a246793ae23c,22,38),(0x8db11ef90b1c8194770,22,39),(0x267a4757a145a76489da,22,48),(0x5fe59c6176e174f2548,22,54),(0x3e9c4aaf8c2032983876,22,55),(0xba03ae9e89514495b12,22,56),(0xcd2a2786610588d7a714,22,57),(0x29cebf13358ffd90ae2e,23,45),(0x3d0e6bd3e061cbbd680,24,28),(0x48db67c8f1f4821912bc,24,31),(0xad2468089035b82bcddc,24,34),(0x690dc58eb42b85d40bb8,24,35),(0x54ca8f4a7209c1fd2e0c,24,44),(0x11ddef9a4d07b8b4cf590,24,45),(0xebbbf18c9b9a3fcf5c38,24,52),(0xd162b00ccfabaf09b0e8,24,55),(0x6a5203b8c70d922ee926,26,45),(0x418f310bd66da25e37d0,26,52),(0xb8a781d7f04a2504032,26,54),(0x54916b281ec7c7708420,28,51),(0x73a42bd4eb3edc56bfc,28,55),(0x48c4afb69535692631ec,29,29),(0xa7e0d86f336870d726c,29,31),(0xe85f8f524545d3f46e,29,40),(0xd43d0d3367dc725ecbe,29,50),(0x1a20e9e516c7d288a7f6,29,51),(0x3f5883ac35e463e36418,29,52),(0xe980a244d2f01155b09c,29,55),(0x1db96cff185f86fef16e,31,50),(0x4ab8e48d0da4eb042816,32,43),(0x15d4a3400f1bfa098fb0,32,52),(0x2740edb7c09e65ef282,33,40),(0x4e9a3947fe3bf99d029a,33,43),(0x38e25bb2b8fa316ca800,33,50),(0xd0bb658be0548ea032c8,33,52),(0xc170bf1b8185476f62,33,54),(0x5dbe0c58c77ec0a5316,35,39),(0x75083da821d78f324bc8,35,51),(0x1076fcb3c1071e6da8ce2,35,57),(0x5e019207d88a2f461e6,38,52),(0x42490819624ce4952e1,39,43),(0x105c0b972e79134192d0,39,51),(0xc981cedaa31b3995618,40,45),(0x2322fab5511b27560f7,42,43),(0xcd74a5e47dcbf1f3919,42,56),(0x9298ed6b62cfa527ca1b,45,52),(0x3daf80c8fd88c125ca2d,45,54),(0xdb2b8e69ed295c928354,47,54),(0x4c1df7bd63a4138bca7e,48,48),(0x56eef85f3e9c592ed60b,50,52),(0x78e0adad46fb77479b95,50,54),(0xe3007cabd50e17ee9d6c,50,55),(0xef5ffa5d3936b9a24f92,51,51),(0x6200c554ed4d3d89ac4d,51,53),(0x37aaba06c4d6648da6e7,51,55),(0x20963766049532fefd8d,52,54)]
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
theorem conclusion : AffineWireTree.Solves t6461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6461

namespace W113Vega13.C00.N6462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x43108f548353fd6faa9f08,0x120101010001,[.raw 2 0x37dddfd 17 0x1390205380536052d0220041604140f0d]⟩,⟨2,0x2b91d88db20dd2ca573a66,0x110101020001,[.raw 2 0x35ddffd 24 0x13902233823363c35012701264623481a1c180e1401be13]⟩,⟨2,0xc55b2d98f675862528ec0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xe6a3fa1425ee66b6ee000,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2ec79be21dd09c2d228b30,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x12d020196387d367d350128012703260a2001c81f281e3c18321404f117]⟩,⟨2,0xce2b2f19b81e3f9d11daa,0x1001010120001,[.raw 2 0x1f777fd 26 0x12d02233823363c35012701263e210e200a1a0e180e1401be15]⟩,⟨2,0x1cb2aa451c946e90fac95e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xb69fb296f32fb9fb3c708,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x1604e34968792b887cd864,0x110101021110,[.raw 2 0x35ddf57 26 0x233823363c35012701263e210e200a1a0e180e1401be15012d02]⟩,⟨2,0x14e0ef84f648e7c044d544,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b024b3701af36029334642e642d03c22c0b2804274616281001b40e280d08cc19]⟩,⟨2,0x6dbf46b4310b545431ab2,0x100100211100,[.raw 2 0x37dfd5f 36 0x12b024639053801823737357d3401c33001ff2c0228018223181e30197e16601504ab1b]⟩,⟨2,0x3afc0cc1cb124db92535c,0x110021000111,[.raw 2 0x35fdfd5 10 0x1310201370209020306]⟩,⟨2,0x1663bfdeba99f5509733a0,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1370209020306013102]⟩,⟨2,0x10741e35ec4ad275018838,0x1021010101110,[.raw 2 0x1f77757 17 0x5380536052d0220041604140f0d013902]⟩,⟨2,0xed3b11d97151e6911c12a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370203020206012c02]⟩,⟨2,0x293c98a62640fad31b0d8,0x1001010121110,[.raw 2 0x1f77757 24 0x233823363c35012701264623481a1c180e1401be13013902]⟩,⟨2,0xcc336be4ee6e36cf57fea,0x1001010120110,[.raw 2 0x1f777d7 25 0xa3805370533052f052b021d021a021804160a130139020304]⟩,⟨2,0x1650e0f10964b4c71f16c0,0x110121001110,[.raw 2 0x35ddf57 30 0x196387d367d350128012703260a2001c81f281e3c18321404f117012d02]⟩,⟨2,0x19bf020aaed4548f39bec,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370203020206]⟩,⟨2,0x66d1d8c1b3621168c06ae,0x110010200110,[.raw 2 0x35f7fd7 10 0x1380222040130020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6462.length) := [(0x15e562066d7c28144b06c,0,38),(0xed2f5cfcda68dc0519faa,3,38),(0x82ce447d8f5be6f28ccb2,3,40),(0x541aa7fa0e5863823d9f5c,13,47),(0x47819eee862d55e253a394,14,22),(0x2b2b5ccfde431fa6af2566,14,44),(0x1928dc8481a50cdc57d048,14,45),(0x122fdb58e4c36642a4fc60,14,47),(0xffb690c0fcb0c2f00d5fc,14,54),(0x187a675cbcc6ec1e644b8e,15,43),(0x2c500044441682977b372c,17,34),(0x43fb52aede627bb333aa8,17,43),(0xbd510a32d446104d6ba08,17,55),(0x1f5a6fa2a510f881bb9e44,18,22),(0x55b16b8c783919f1dca6c,18,32),(0x3501d86328ae5ed1b1322,18,38),(0xcf1c9d0334887733913fe,18,50),(0x268cce3488114985c5d4c4,18,54),(0x3b5c9dba099f04caccb5f2,18,56),(0x4f0e16a0db2f6e00a3e566,19,43),(0x3c3052e8a088a1b07a5594,19,54),(0xae84703e1353b6313a360,20,30),(0x31fa605f8e00e92e16b6a,20,39),(0x2a8aafceefae835815214,20,42),(0x3d58a71a0940ae7159fc3e,20,43),(0x11dd9670281ac36a3f100e,21,52),(0x276f5c034bdb6b98f71522,21,55),(0x554acf5ddbe10cb7d75e8,22,31),(0x3fa07d42b149973a82fce,22,39),(0x5c986e3c79933bbcae576,22,40),(0x7cfc4259f11287dd16f0e,22,42),(0x5cfe114d9aeefea197f020,23,45),(0xea0ee498fd96d178b304c,24,25),(0x2fa93701df8eda26c4562,24,42),(0x244a0c278d5c2927c6292a,24,45),(0x245fa072d3f534ef4c4c56,24,55),(0x3b2508d8dcf8c4406f4f2,25,52),(0x7e3f9d894e07accc93c32c,26,43),(0x12705ccfc510f432bb01c4,26,45),(0x4645a5ee0b7a0eeeae8628,26,47),(0x16c6b123e410cdd9708412,27,44),(0x10636bf7224160a6646f90,27,55),(0x62c54b6b02480f04669234,27,56),(0x2c908c479ba129959ada30,28,51),(0x2294f4dacef19c9d193954,29,32),(0x38855f773dc74b188a944,29,42),(0x663452cc1cf6d330c1482,29,55),(0x3dd9636bdd089ea61dcfca,29,57),(0x38cccc5b211926e47a2be,31,38),(0x471cf83e79372e4aff1d8,31,39),(0x199a2c7eabcb31116f0b22,31,44),(0x1ee445d671eaf6cdf2bc7e,31,56),(0xa800a5642194a2e76930,32,39),(0x179c212d71012370f765e,32,51),(0x12ce9ff66a51fbc3ab9e5e,32,52),(0x591d3951b8568833915d86,33,43),(0x9472d2eb8a998afec9f50e,33,52),(0x17c15efd0fadeabce4e41f,38,43),(0xe1fb747560d41b5ff6cee,38,52),(0x10ca3b21e84d46ff877f,39,39),(0x1f42625d8a53cdc9906a,39,48),(0x4fc91c7ef40cbfb59c8a4,39,50),(0xe69299c20989a437735ed,39,51),(0x1119c45dfc42ce3beb92a,40,48),(0xfea7d041afcf33a37e3b5,40,57),(0x10d6b76f7c7672d23328d6,41,51),(0x2dac565637b9ce3eda0,41,57),(0xde14d34d48329353e5c52,42,43),(0xcca772afbc0fb2ff3e426,42,54),(0x1d5fdd97618a50ee13a9c6,42,56),(0xc5172f8891b2f6ad0d971,47,47),(0x68df5e2c4284292fa2644d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6462

namespace W113Vega13.C00.N6466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf7f3ec8815b5944b3927de,0x110101020001,[.raw 2 0x35ddffd 19 0x13a020536053505310a23041a041802140f0f]⟩,⟨2,0x694c43c588065ec843944a,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0xa364f94b8e35cf294403ae,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137022404]⟩,⟨2,0x5b80366a57c55d910e8296,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x97744c3e7827e214f27eb6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x39a0178420f68bb76daa54,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xb5afb1a6585cea537415c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xce8681583971a2b3339fc,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x87744286af819e1c90dea8,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0xd7cef7370356d855456084,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcbda592e53823cb98a60ac,0x101001020011,[.raw 2 0x377dff5 8 0x139020132020704]⟩,⟨2,0x11a13b1f74cb87b6f4ffa2,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x609eb53f87b6d092635020,0x1001010121110,[.raw 2 0x1f77757 19 0x536053505310a23041a041802140f0f013a02]⟩,⟨2,0xda490c5eec94b8dbb36ba,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x109aafd4eeac10ec6aab68,0x110101021010,[.raw 2 0x35ddf77 10 0x135020304012d020204]⟩,⟨2,0x25a9e06fe5e9d771300f74,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6466.length) := [(0x81acb493bce5fd8d7011c,2,39),(0x619b66e1a6ce198771aba0,3,40),(0xc3f56402470e685fbcbc44,14,22),(0xde0f2685780a786088ba54,14,31),(0xed5679e187298a441ed54c,14,56),(0x152fca96606db473fb8fc9a,16,43),(0x4fe5b5b48ba6f04df6b994,17,22),(0xbba7a90110def7cffd49e4,17,43),(0x1b576cb06636b7413ede004,18,50),(0xb80bb63a194d0d7d1c7bd6,18,54),(0x75a15f47c7016d51d4397a,19,54),(0x5eb79022c4a0ef750e01d0,20,21),(0x3d63e5457e92f56ebd8508,20,25),(0x8d2cb593f6805764f23e48,20,31),(0xbe963d2e3964b4afe7b950,20,49),(0xe3d87877c6aed6e59cee90,21,34),(0x6d90372bb907b36f5eaa6c,21,44),(0x55f96b85adc60a18fe720,22,38),(0x153c3837376e703df4b2aa,22,40),(0x89ca07a913413f26ec27d2,22,52),(0x6af0cc1f7aed725d1c5e7e,22,56),(0x38df85bf1bc4587441cd6,23,39),(0xc5b1996de0440062c3d9a2,23,45),(0x31c14c21eaf500556fb92c,24,25),(0x285019aac30d7fc669dc1d8,24,35),(0x3b213d4fd08ace563b50d0,24,39),(0xdad747ae04e2226dad722,25,39),(0x76eb10904fab22ab22d2b2,25,43),(0x2fad062f54f9c1bbf62c04a,25,45),(0x28d52c28e1d434c63ada640,25,57),(0x22d776aacea4b875ed1928a,26,43),(0x12780ebf2eeffcc3ccb5a14,26,54),(0x5eadb19a74db7678bb17d6,26,56),(0x1441ba1aa8e4d8c97db39c,28,32),(0x3e5129e907fb9859cbdb0c,29,51),(0x2486853ad47ef207a4f9c2,29,55),(0x8b3c7d0ab82b2c6773d43c,30,51),(0x8f9bf0a51abe0d06342b70,31,31),(0xbb0a3c5a2f46073a4291e6,31,44),(0x15bf3c0989c4c5ed2a5fe6,31,54),(0x7d1ee067b6ab86509e09cc,31,56),(0x12efacfe7eca7fa9564b5c,32,34),(0x15647fbec2d79547812aa,32,39),(0x1109d9ef5a59a8c72a7e66c,32,43),(0x2b78e5ed628f48170bec44,33,52),(0x7ca6acd4013e087a8ad5ac,33,55),(0x8d99bfe152a89c91c47e2,35,40),(0x7f75bda3f31dd6225d722,35,41),(0x3b5f3eaf0acc0e3c761070,35,42),(0x3529d3367039afb320d18e,38,52),(0x28f8c51046b38ef9d560a0,38,58),(0x165c3975e7b33c4d168af0,39,43),(0x1c009e270366dfb556ce9f,39,45),(0x26c905b86f63db2c182486,39,48),(0x25e2645cb896c8335a3aed,39,49),(0x123b562d379348d2beee82,39,51),(0x7063709762a293e44f54d,39,55),(0x18f2a4b15f99fddd949d51,39,57),(0x12c9c351b0e8a0c778f9a9,40,45),(0x1546ce326eefd158371c27,40,50),(0x4b33994e38b64e12a7bb46,40,58),(0x4a4d5d10e5a76beb8d4d9,41,51),(0xc729db4e61dd364de50ff,42,50),(0x3b5725812c97907871ea93,42,53),(0x22df654fe488faae885e177,49,56),(0x15a1cdb582e973957d454c,50,52),(0xc9ebbbbdd72862f2effbf8,51,53),(0x2f5cdc049ce70c95f5a7183,52,53),(0x42b0462bad372b6af8f5dca,52,54),(0x4fc4071457eeae32fe45fc9,53,55),(0x1301124aea3e66b55c3987f,53,57),(0x133c8769e6c5931fb89ba89,54,55),(0x3c00dd797875111586139b,54,57),(0x1cff28015ee1c66898fb4d,55,55),(0xcd6e0df6284d363265829a,56,56),(0x7c3251cc883c52ccfa162a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6466

namespace W113Vega13.C00.N6467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdca96b5d7b5b831b67a,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x112f37948365d10f0930,0x1001010120001,[.raw 2 0x1f777fd 27 0x12d021e3a05370536283505320531012618210220021f04184b17]⟩,⟨2,0x25b8861491042928204a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137022404]⟩,⟨2,0x79607a29f5c1c93b3d6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2084c08ceef5e9662dc0,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a020a3505340a2d0a240a230421021f041d1911]⟩,⟨2,0x2e4f858a69cb86532a5a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24955aa620ad94d68e04,0x110101010021,[.raw 2 0x35dddfd 21 0xa3505340a2d0a240a230421021f041d1911013a02]⟩,⟨2,0x12d8d6d0e122ceb47544,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b1d26b6bc3e8f443c1e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x9db94eb3235b6071d8a,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x168c98196843936837bc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1cae31b261b339eb86a0,0x101001020011,[.raw 2 0x377dff5 8 0x139020132020704]⟩,⟨2,0x85accd51bc8ecf48fc,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x38d0760507995d082be,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0xbb5d1a865ef45caf276,0x110101021110,[.raw 2 0x35ddf57 27 0x1e3a05370536283505320531012618210220021f04184b17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6467.length) := [(0x7bb3469a96a9edad51e,3,40),(0xc0947ee2336804df6668,10,31),(0x3edbe1ae9908c607342,10,40),(0x60c9cabe44b58a83051c,13,52),(0x13aef48a073c00673ea8,13,55),(0x140035894648ce7649e4,14,22),(0x8725db42a41e3c3455c,14,31),(0x1fa6a2d3541ec60be102,14,52),(0x5d24a0b0fb1ab3e50b4,15,52),(0x2c81e6e5c3ce4e1c92fa,16,43),(0x1fe6befe330d69c1cfba,16,50),(0x13ef2c1cc9cdac7a99c0,16,55),(0x4790539ade57f15392e,17,43),(0x598e40330f8f806881d2,18,50),(0x3f495dcf8e760eae340e,18,54),(0xa88bedc918bb1c778ae,18,58),(0xc141dcbc5e6c60a5286,20,45),(0x34758d09b2a6e6a3c1d8,20,49),(0x17a1adbbd3cbc17462dc,20,51),(0x174228fa8f28d81a5506,21,43),(0xf29a4398ef678588fb8,22,35),(0x550c06b714ae40b612a,22,38),(0x14df7c8a8d87eeac1c9c,22,54),(0x6b3ddf56b0ae9d1b6012,22,58),(0x843e1c7da0dc8376f94,24,28),(0x11eead52b3551af5b2b4,24,31),(0x1d2e881d261f16d80fe,24,40),(0x7eb624636b956afecfd6,24,44),(0xa526da5c765924635dfc,24,52),(0x5e51a6e5cfdb79f76eba,25,43),(0x652aee07c0dd344a75ec,25,45),(0xccd224999fd9d859808,25,55),(0xc6f3ea428bcee33a8c,27,27),(0x55f364c97012f7f31d0,27,31),(0x25d6751615eb2834304,28,32),(0x20362dfb3dfeeb880b90,29,29),(0x511b68f47505d1a8400,29,31),(0xc0cff2ba93c6216d740,29,36),(0x5f3bbabcec0f231f0f00,29,45),(0x559b9ebd5155f4f6750a,29,49),(0x74205d5c3691c24d19fc,29,51),(0x2303940351795f6da62c,29,53),(0x1dace8afa06870082ac,31,31),(0x2dd6f9dbd3b22b744e0,31,40),(0x64ec2e78c4f720df745e,31,44),(0x204fd12fca18661d6352,31,55),(0x1aa45a32c01442a780f2,31,56),(0x9a0723907b26b9fcd24,32,32),(0x3b24ee9786290913a27e,32,43),(0x74c80ed981e9ddc86e6e,33,52),(0xc19014d39544fa5317cc,34,51),(0x2f409d88a53c0ed66de,35,39),(0xe60eb9a028f18b24bb08,35,51),(0xf9e6df4c4df9f5cc802c,35,58),(0x84c80166e351ffc4fba,36,38),(0xf58930a832948edbcb,39,45),(0xb832adb1f0ae512c1e7,39,51),(0xef8a1ec4e5c04212a03,40,45),(0x301717d7f6659baebf9,40,46),(0x3fe17327b94389b4a86,40,50),(0x1ccf579b629b950a442,41,45),(0xaa151fc56651edb4314d,43,43),(0x92872a8fff5e3281e2fa,43,50),(0x3329407fbf26582d4e61,45,54),(0x3e7efc694d2ef8bcf3da,49,52),(0x2c47041d32726e8e8747,49,55),(0x8e6ec232046641e62f33,49,56),(0x4dc59e13bd762aa46456,51,51),(0x62f7b7de20d2bfe9cb29,51,53),(0x455b31763769dfedb06b,52,53),(0x5cd8d27198c6f3bab270,52,54),(0x164f773db99e150ffba4,52,56),(0xdae35167495abeb1cc20,53,55),(0x2a64dcc8d9b044710996,54,55),(0x7430ae83439b9ec3a155,54,57),(0x1f9a13032ae16eb5f032,56,56),(0x3dfc25113e0eab8c7fd1,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6467

namespace W113Vega13.C00.N6469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8a2e430bff082a3a5440f66,0x110101020001,[.raw 2 0x35ddffd 19 0x13a020536053505310a23041a041802140f0f]⟩,⟨2,0x54c03b1bebbc9b26f6d86f4,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0x407385529adb94776c6edf0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137022404]⟩,⟨2,0xcbd0ad7bfda7acd866ceac,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x2ae56cd51c62394bc881a6a,0x1001010121110,[.raw 2 0x1f77757 19 0x536053505310a23041a041802140f0f013a02]⟩,⟨2,0x21426068d7faddecb9b4d6a,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x1401d4ec1920a1f48c199c8,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b020f3928364134192e282d692c022801270a160a10240e0a0d01f519]⟩,⟨2,0x54cfb35f8d2a9c421f0971c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020f3905350a3405330530142c0a23021c0819061604152817]⟩,⟨2,0x5b8739f202d126186c7c69a,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0x2084908a7ffd6470dca8040,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x38c71a4228112bea5c5438c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x218e241685c6bba6c476270,0x121001010011,[.raw 2 0x377ddf5 10 0x1370135012d06013902]⟩,⟨2,0x47893905000e4c3a1081872,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x10bfe3ea61be40c68238dfe,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,0x61cdec90da6fb4ee6440520,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x17fd11f6f9ca2e1295f9c56,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390201370135012d06]⟩,⟨2,0x5ae50548fd2ea911595f82,0x110010201111,[.raw 2 0x35f7f55 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6469.length) := [(0x3483e5eb8d1b0b8893f984,2,39),(0x1b9c53653a53ea0ba30f31a,3,40),(0x714945eec6df301390dcf8c,13,55),(0x18765bee0a0b5e3c10c4a70,14,44),(0x1c14a237cb35d452dd07d7c,15,55),(0xf68e447ebd1d027846a9ef0,16,43),(0x33b331e41a9c0edf64e9f10,17,22),(0xe639160cde5754a6764bb74,17,43),(0x465954a882ed9ed3430470,18,24),(0x679e175ddcee249aedf6b10,18,50),(0x592663ec11110aff8a08b0c,18,53),(0x1171de8f14cbf22c6b4855f2,18,54),(0x8f7974b112f575e62ccc0f0,19,35),(0x7db54b63b27389576774810,19,54),(0x2e632717f9c6d2bbf4e6280,20,31),(0xb37981972ee9f8d34407af2,20,51),(0x8dc937abe4547676284174,21,39),(0xd2bd04ddd80ef73ca84adfe,21,44),(0x14380f3b10fcbc302ae68f6,21,53),(0x4170873021a53c5a035fbe,22,38),(0x44632ae9ef2430c1e565c4,22,40),(0x7c520f1ad15926229c449c8,22,52),(0x11aa9dbf34f6cf8de6fabb84,22,57),(0x30bd260fa98bbbf66ed72c,23,24),(0x40e47e12284422f35912e08,23,57),(0x20bfe38b8d5ff0bfff911710,24,35),(0xa5e0893332b507e5433b92,24,39),(0x37e1739f5da803befabd96,24,42),(0x162e674a5f6d918abdc0b4c,24,44),(0xaa7acdc3e8b0d2ba69c728,25,25),(0xbd8d24b403147d709a0b0a4,25,35),(0x5aaf43eeacbe1ce894564a,25,39),(0x19229ce766fba877c1723798,25,45),(0x6ff67940e067ec67a2d0aac,25,51),(0x7a4a1b61d1e7cf61de8772,25,54),(0x4be0158bc77adfa639e09b0,26,35),(0x3d6a95a50c84bd342008aa,26,39),(0x48d6d32c276388c71d6b5a0,26,43),(0xccb54921d06c89a3a9bb5f2,26,56),(0x2b37013a08724849eb68b88,28,51),(0x40c3efc3530f5036e63b15a,28,58),(0x5096e78fae21ed73760da9c,29,32),(0xb798bf0f4a66e345638be5a,29,49),(0x75eba73cf304dcab8493978,29,51),(0x75b5b34dd979c8c3f8767b4,29,55),(0x3e164bbc4ecdd02a791f134,31,31),(0x3942b80efb8b3f6a459b46,31,39),(0x35f8152b8585cf2a701512e,31,56),(0x1266f69bdde72c39ce128a4,32,43),(0x3b6be13a331a79e53f5d634,32,52),(0x1cd271bfac32b6380cad9ae,33,43),(0x549a2df88b147633e974f5c,33,54),(0x863f0c0b1743a1600b8b544,33,55),(0x297b7519260075732f82a2,35,42),(0xee9389d02f000c880b67b0,36,38),(0x21113fb626b7746c71350a4,38,43),(0x2b4dd0acdd13566bcebaa,38,51),(0x180e818be87b9394d6af744,38,52),(0x6a332692c257673789b2a5,38,55),(0x3eb847fcecb90bd5b81d99,39,46),(0x837585a535d31dc50432eb,39,51),(0x18a7a3afa50b646533be62,39,55),(0x1e8661c75ac02c5ec98bccb,40,45),(0x25e727c0a081a89899fe249,40,58),(0x6e3e01b5b5ab7d6cd13626,41,51),(0x8bca88b173d3cd35501cc7,41,55),(0x39de0c9861c8df0b398222,42,43),(0x21ada7ae82ba75ae53829e,42,49),(0x1c6c03698097234aae29af3,42,53),(0x49f801c469d0f4a0de485d3,47,54),(0x29c774af4806130635274f5f,49,56),(0x1ef3978f196e9867225e271f,50,52),(0xbb7abb2f63a1af0b776f28b,52,53),(0x6e67d2c2cb97882d1b6e862,52,54),(0xa8435b8bd9afadcf78c45f7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6469

namespace W113Vega13.C00.N6470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3524ae3211f7707eb413b04,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137022404]⟩,⟨2,0x3639ba8d13c93986cc343d4,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d02013a0139023701350133012c012b042402230213]⟩,⟨2,0x5c3c748473b56270430255a,0x1001010101120,[.raw 2 0x1f7775f 21 0x13a020a3505340a2d0a240a230421021f041d1911]⟩,⟨2,0x343c9ec93996f32d1ac716e,0x1001010120001,[.raw 2 0x1f777fd 27 0x12d021e3a05370536283505320531012618210220021f04184b17]⟩,⟨2,0x88dad370b96d961ec632a0,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x3fa02d818aa9cfc15b12f2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x57d8342686b4129c46683d8,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02193a053905361e34052d232c01280c0e0a0d5a13]⟩,⟨2,0x1d017620dcc81c9be19ffb2,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020f3905350a3405330530142c0a23021c0819061604152817]⟩,⟨2,0x1b0525b7eeaeffe11d79d5c,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0x1ad0ffbf17f7f1081b9ff66,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x3c1a6bff8ca4792c4d009d4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,0x3dbbd3e9b43064c0c6fb708,0x110101010021,[.raw 2 0x35dddfd 21 0xa3505340a2d0a240a230421021f041d1911013a02]⟩,⟨2,0x603454697e075dfcf1638e,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390201370135012d06]⟩,⟨2,0xcf317e8f1e7fd28625d182,0x110101021010,[.raw 2 0x35ddf77 10 0x135020304012d020204]⟩,⟨2,0x528ab55a090907fa9d53aac,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1c1bfd06d74373f1f48db12,0x121001010011,[.raw 2 0x377ddf5 10 0x1370135012d06013902]⟩,⟨2,0x312cbb9c6d1206010ef5f6,0x111001020011,[.raw 2 0x357dff5 14 0x1370135012d060139012e012b06]⟩,⟨2,0x12d2c15c0d5394295830b7a,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6470.length) := [(0xbfa042b44797e9f17248ec,3,40),(0x1117126831fd64a3ded3f74e,13,52),(0xdd241c5baa269dba239b79c,13,55),(0x1d498032cd76bab76b9faf2,14,44),(0x378f1c4a17274bcd86d02ae,14,52),(0x537b8af8e0d5040a11574ea,15,43),(0x6f6ff9d74c4508f9b6c99a0,17,35),(0xd73659034b2855f43f30c3e,17,43),(0x2f2edc024ad44f41e4245ce,17,53),(0x48668a97af7cc495cdb3d88,18,50),(0xb2b94911af5971d734eed20,18,54),(0x31ca83f85db7b3a334ff230,19,50),(0x78a9f595db3aeabab09a596,21,58),(0xf3a8c5663526fdcc149428,22,32),(0x27c9898e9575473738cb0,22,35),(0x423ad0589592a985479638,22,38),(0x70d14ebb152354a870ae384,22,54),(0xd2eef3f80fcf50e10f21c7c,22,57),(0x4b5db105854f60e2a6f24ea,23,45),(0x49c2e9d3a0909d0ad65f77c,24,28),(0x13cc0ccc4af533699c27b78,24,31),(0xa17c50c81eabf8352c914a0,24,34),(0x193983c8eb31da9590ce3652,24,52),(0x804f6d4c738da4e9595d26a,25,45),(0x8ece66a11e56bec8b3a0a4,25,51),(0xb85f2af9fe1189f7657494,26,43),(0x6a32780fd56021f6edcc2a8,26,45),(0x394a74cc15b1405c3b0250,27,27),(0x16967125d66cc6fd26c99f8,27,31),(0x4877f2625ca317536f35aea,27,44),(0xdff97b6ba5cf7b4ab8c328,28,46),(0x23ad15f391784fe2ca4f02c,29,29),(0xe4772ca3c2e8a4c78c767c,29,33),(0x3b29424d8c054460ccf519e,29,49),(0x10ade543131c7ee90432f6cc,29,51),(0x35a4538859849b6f3ea90ec,30,51),(0x6c1fdba724872fe791c1ddc,30,55),(0x46513f7244c3bdbc4c9398c,30,57),(0x39e694f78ffffe22030988,31,31),(0x6ccc098f15b7632dc25356,31,44),(0x692f9614b487250cb1e3064,31,55),(0x36352939bd28bf985d9acd6,31,56),(0xea80e5be9272e2a16af0d62,31,57),(0x8d1ba2bdf8c33270c99d594,32,34),(0x4b457d62519ab0c3adc732a,32,51),(0x194177c8b97b8510e54bdf2,32,53),(0x155918b00e41b8fb53a0ba2,32,58),(0x14ed3dddff262be8733bf2,33,40),(0x45246e68d90ae2fd72f435e,33,43),(0x147594eab81c02da92755bdc,33,52),(0x3046d15bcf755369d966146,33,54),(0x1162bcee2d3255b182fb4a,35,38),(0x1d8678003bd8922bacc97c8,35,39),(0x12f06cf63c8b8164b78caf52,35,58),(0x2a41ec3d85f3df720a47b2e,36,38),(0x15710b3e483d3667f282d8,38,52),(0xf7127e0c45a1aff809,39,49),(0x142a172c94a6f2ed0536cbb,39,51),(0x823ee672e5e95362b3c14f,39,58),(0x191f308c4af60d4bcc83d4b,40,45),(0x9bc44d8a400da97775d3c9,40,46),(0x56132b85dd1c5b00cfccc6,40,50),(0x8976e138c56e2224f1024a,40,55),(0x709096dbfc648112a76918,41,45),(0x82ff839cebcef21f7153b7,42,57),(0x3168120909c07525ec1c7a9,43,50),(0x1486b294df938a7cd9247f6c,49,56),(0x4c579e29857ebf8a8e5d6c2,50,54),(0x52fcf716628e8602cb9e9c4,51,53),(0x9aa55fe6a60679f38c531ba,52,53),(0x29d2b987c52100781e55b3,54,54),(0x4a2edb8a859a8c74b30f047,54,55),(0x838d292368f34db3fce464e,56,56),(0x107ea11825aaa6738756cc7d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6470

namespace W113Vega13.C00.N6472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a0851bf472784b0a5dff66,0x110101020001,[.raw 2 0x35ddffd 19 0x139020536053505310a23041a041802140f0f]⟩,⟨2,0xf9fb0ccd58626b3b2066e8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xae3f63d5299e69ef4fa3ec,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205360535053104210220021802140f0f]⟩,⟨2,0xa280eeeedf1130e125f5b8,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d024b384b3719341931642b012a0427642432230a1501960101af17]⟩,⟨2,0x14442dbe25c03982e8f725a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2100b0707de4fe0c5fb766,0x100100121100,[.raw 2 0x37df75f 21 0x12b020539053805350a2e02180416020e020d0f11]⟩,⟨2,0xbb90dc24be4c3deb638fe,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053805360a340a2d0f2c02180210060e0a031913]⟩,⟨2,0x6f051ecdb8e6856819e374,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0201af3801af344b2d01af2c0429042807276e196e166e1505d515]⟩,⟨2,0xfc3ca81a7f230f027834a8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x61f27f4bbf1cd505f8e3f2,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x1411ed4707307cc410b4cf2,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0x68e49479cf9b652ce34402,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6472.length) := [(0xac97dbb6d9472010b1cd8,0,39),(0x6300db66f77e961bc3391c,3,40),(0xfef2f6d7cd6a4b82dfe2d0,14,22),(0x3cdc74b4d2a4b74d90ca72,14,44),(0x36b863c2017fce8cc7f858,14,55),(0xf527af3e18b54c28d21840,15,52),(0x4ac978237b0ecc07d198d8,16,22),(0x1f5ee10339730dd5d7156c,16,36),(0x90ec74871701b3292cf86c,16,43),(0x4187c18d106e60c053ac7a0,17,34),(0x4ac4647052740dfd047a94,17,43),(0xb4aa23ee07a02eaf5a85d8,18,22),(0x2faf7fb4250919f8ee57ff2,18,50),(0x2d7eb83e91ac9e39da05c6a,18,54),(0x52ac6f3038162195a0de0,18,56),(0x13d8867801b4cf4c1ca2d68,19,35),(0x595ed777b57726ae96114a,19,53),(0x1d4c1da78642fdbd56e0d04,19,54),(0x210d5935ba6d26c82bb424,20,21),(0x2f03d05632ccf79a34a9c8,20,25),(0x465febbcf808611d8cd160,20,31),(0x2946f9371816463ce8986fe,20,43),(0x27e5d7b96bc10c066518bd0,20,49),(0x35a3d0269f6597227506e4c,20,56),(0x2c0fe470f2e4e70d0b9f16,21,45),(0x255afd4bc722cadb11d60,22,22),(0x9c054fc38bbbf5acb7926,22,39),(0xaf09b53119603223528a8,22,40),(0x415664f1ddc83f6c833bc7c,22,52),(0x1524a8ebff139d5a745b368,23,45),(0xa7646a1580624c314ea728,24,31),(0x281802e722c26132520e1ec,24,35),(0x507d58d21f7fd7e245e05c,24,39),(0xe6ea3bf3dd4b677b135d2,24,42),(0x1603fb3eb3eb0ff071de15c,24,43),(0x128d87baf1f16d1038083ba,24,44),(0x93662039dcc326a914d714,25,25),(0x3e3d70c7d26704a9dfe448c,25,34),(0x6a436e45db78d2d2de5ab6,25,51),(0x128ad272e65a708d685c59c,25,54),(0x608524124c38b25f4cb96,26,39),(0x415d2d67694474f9e7ac008,26,43),(0x217274fe9159ebb45ed7d16,26,54),(0x41ff1ae577917f89b48a068,27,44),(0x301f4d8205ac9d1fe4a8706,27,49),(0xae27bdafb8d3a9f613a66c,29,32),(0x98889fdfff335e74c4ba2,29,39),(0x8b7b401c97dbcaa51f5b02,29,49),(0xd780f284d0bad4caaa7d3c,29,53),(0x91fa433b3722ca0c0431c6,29,55),(0x9131ce4be3c6603ca13ee2,29,56),(0x1a1ff8d00c61478887e3c7a,31,53),(0x9715d1be45d4bbc80055ba,31,54),(0x2ce44f6f7a91706f81443c6,32,43),(0x557b9724768ccd6ca3a822e,32,52),(0x2d9c267f45580873405f7c6,33,43),(0x2f3f89e65290091a227347c,35,51),(0x5a205efee6b32a2ff1e9da,36,39),(0x50fd4c5fbef277227e81f6,38,43),(0x4f6cf086e8f1dcdbb8f9c7,38,52),(0x37a6e07056f09fcef70988,38,55),(0x43a3a0fe496e9e83e8ec8d,39,43),(0x4ebe34f3d978b4652f9c60,39,51),(0x2fb36dc09e46490a035211,39,55),(0x17b09598a4f838d7fbc83d,40,45),(0x42b985d40a1cd5ac8b2c8f,40,56),(0x3c35a9a81c8b9bb8c0cf50,40,57),(0x46566a8b158c0525e4ecbb,42,53),(0x587b8e7543a2ce1524b306d,44,57),(0x6d596ea3e8933a266e23365,45,45),(0x30b03b4ab75bcb6c093b393,50,52),(0x1e38734a2905862a6b26d41,51,51),(0x3d9041859bb37cfe5b31109,51,53),(0x38da4975f2d041321ccb0a,51,56),(0x1e5e5ca50aa47fd71b44a6c,52,53),(0x50d73449ab735ab00f68b80,52,54),(0x423c367c1572cf7ec4cf91,52,56),(0x7e537831a23cfc9537589c,53,55),(0x21ef55225722f3c6b13a87c,56,56),(0x20578d2d90bd39934a22fb4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6472

namespace W113Vega13.C00.N6473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb37b71699542fae656dba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x75b9e48e1ed1fc8cc1bee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x6874b71f19fb1d7ac4238,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137022404]⟩,⟨2,0x11febb22b2f15646ed9f70,0x1001010120001,[.raw 2 0x1f777fd 27 0x12d021e3905370536283505320531012618210220021f04184b17]⟩,⟨2,0x86a5d9c6a29fd1491800e,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053805360a340a2d0f2c02180210060e0a031913]⟩,⟨2,0x835222f61746c2543e4b4,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0201af3801af344b2d01af2c0429042807276e196e166e1505d515]⟩,⟨2,0x7fae61018474faf24d6d0,0x1001010201110,[.raw 2 0x1f77f57 33 0x1390203c23803c23403c23105d52d03c22b0b2a042928216e20461d6e1c07e817]⟩,⟨2,0x968573867a205f4fcb8e0,0x1001010101120,[.raw 2 0x1f7775f 27 0x13902053814350f340531142d052b0a220821041f061d02193217]⟩,⟨2,0xcf469e61f3ec141f77acc,0x110101010021,[.raw 2 0x35dddfd 27 0x53814350f340531142d052b0a220821041f061d02193217013902]⟩,⟨2,0x229c9c5aeb905c40ae168,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0xb0135941256b8ce09b558,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1d71f20ac33946105ec16,0x110101001112,[.raw 2 0x35ddf57 8 0x137022404012d02]⟩,⟨2,0xecedcade83eb36aa2434,0x110101210001,[.raw 2 0x35dddfd 33 0x3c23803c23403c23105d52d03c22b0b2a042928216e20461d6e1c07e817013902]⟩,⟨2,0x28894e7f5fa040456000e,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53805360a340a2d0f2c02180210060e0a031913012b02]⟩,⟨2,0x132aff9ae96c8ae22de6,0x111001010021,[.raw 2 0x357ddfd 12 0x1370135012d060139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6473.length) := [(0x1511c81a3eadc7151a3066,3,54),(0x32a723552477576402ebcc,12,22),(0x12cc953c9f02b9d620f20a,13,52),(0x112bd0452c33d1111d968,14,27),(0x862ae14fae53ab8a3ef0c,15,43),(0x147a3553ad5590dc5c3348,16,50),(0x22ed98a810aa39cb6dbbca,17,43),(0x29ebfc89ef72ab033179d0,18,50),(0xfe139c2c86d457254481a,18,53),(0x2764c2d271d10bd171f4b2,18,54),(0xb67765b5d81f235b2850e,20,43),(0xa8f3b17b26d78c60aad98,20,45),(0xc657d3a0cac88ce1fb88a,20,49),(0x98f504fb429b242fcf48a,20,51),(0x356c2174bc568fa212b20,20,56),(0x12a770668b42493860444,22,38),(0x64f922d9e9717ad1c1f4,22,39),(0xc05c740e00711775264ce,22,54),(0xc62bb360bc55618d630e0,22,56),(0x23fff2352aaa19490389a,22,57),(0x257414f09a234a74442292,23,45),(0x4de78ada2c2db2d7ac570,24,28),(0xaf291016e94a59b03c284,24,31),(0x1cc4fd4f3a3caa47434e14,24,34),(0xa09d990f1d6f8dfbf2a4,24,40),(0x15f461de8529c6818c656,24,41),(0x20d1d8c25748058b234fe8,24,43),(0x2276cf5ae6880974d0c1cc,24,44),(0x1968e86ddb21cafa17d636,24,45),(0x25f8e894dfbe9c8f17e272,24,49),(0x334d728baebe0cd0d1f402,24,52),(0x1b0a000329847bb422f41a,24,56),(0x8b3aa776dd978efd26404,25,50),(0x30f7653d60e17e267c144,26,45),(0x6c48ceb6e107f29dbc044,26,52),(0xb8164b20e904d3e1d146,26,54),(0x26db370cb4b8c63add1df6,27,44),(0x2bf7fb79755bd24d47e44,28,56),(0x1dc8e734c4539c0ad9060,29,29),(0x1e1f550f23e51612802b4,29,31),(0x5061d2c9977a8fa16f23e,29,43),(0x14a686fd7fe59cafbebaf4,29,45),(0x2eb6cf13fff479cac8db0,29,46),(0x2c6e58245bbc51f7eff4a2,29,53),(0x274bb547b484e8be9e50c,30,50),(0x5221bf80fa570a6e55554,31,31),(0x11edb9f12be6ecb398a5a,31,40),(0xc041cd874b48d8b498e40,31,55),(0x1315e18218c4851f128d3e,32,43),(0x3323adee1a2065a4a23a,33,40),(0x3c0b40c7cc2ccfb9829cb4,33,52),(0x4ef67ff3bff160528009e,33,54),(0xca745ae944fc4f25753e4,34,51),(0x1491dcee77096e234af8ca,35,51),(0x13cbe040730b638623a79,38,43),(0x489c0f27a72b85b4e03c1,38,52),(0xd22397ef2b0ab8162531,38,55),(0x401dd4eddb63ddd82ac2c,39,51),(0x4a18f410096858aa7255c,40,45),(0x1a1c2400f579258983338,40,55),(0x138ad37ab24e2b5707b01,40,56),(0x17d5e9a0e8f165f850c5c,41,45),(0x1b43a8130fa54f94fd54,42,50),(0x47678c0ccfb67598d6bb1e,45,54),(0x36f55da003261c47064751,48,56),(0x79f1358468586a75dd4ad,49,52),(0x136836431981b5113d5da5,50,56),(0x45b7477260dd8ef061072d,50,57),(0x16019ec4a757b7c30079c3,51,51),(0x1b1ebb43756bc58269c25e,51,53),(0x4b52a35a7306de6d1ed19,51,56),(0xdd686d5f3e5dbb4b82063,52,54),(0x13bf98a715382eaa5835de,52,55),(0x116d9df43da3f3142ea41f,53,55),(0xf28742030a7e634f7d62c,54,54),(0x648f458c76bd58c89d0f1,56,56),(0x7abcc99b6b9d2408077435,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6473

namespace W113Vega13.C00.N6477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2ce64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39745,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b027d363235643419331932643001af2e7d2c0128042702ac233c1602ac19]⟩,⟨2,0x2dede,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x1eb9a,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x4180e,0x101001020011,[.raw 2 0x377dff5 8 0x139020132020704]⟩,⟨2,0x26cee,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,7303,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,27809,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6477.length) := [(1586,0,0),(3067,0,1),(3387,0,2),(2868,0,3),(3024,0,4),(2734,0,5),(2923,0,6),(3037,0,7),(2898,0,8),(3036,0,9),(3097,0,10),(3028,0,11),(2888,0,12),(1545,1,1),(3056,1,2),(3013,1,3),(3001,1,4),(2921,1,5),(2990,1,6),(2944,1,7),(2939,1,8),(3027,1,9),(2992,1,10),(3007,1,11),(2963,1,12),(0x20af5,1,52),(2138,2,2),(2803,2,3),(2904,2,4),(2361,2,5),(2673,2,6),(3090,2,7),(2886,2,8),(3071,2,9),(3474,2,10),(3038,2,11),(2715,2,12),(75173,2,22),(0x3052a,2,52),(1797,3,3),(2832,3,4),(3218,3,5),(2941,3,6),(3167,3,7),(3010,3,8),(3030,3,9),(3091,3,10),(2734,3,11),(3346,3,12),(77876,3,40),(0x52f1f7,3,43),(0x4d9754,3,45),(0x2c650,3,51),(0x2b541f,3,55),(1501,4,4),(2989,4,5),(3083,4,6),(2970,4,7),(3010,4,8),(2995,4,9),(2951,4,10),(3122,4,11),(2913,4,12),(1691,5,5),(3164,5,6),(3023,5,7),(3088,5,8),(2991,5,9),(2803,5,10),(2927,5,11),(3208,5,12),(1560,6,6),(2897,6,7),(3058,6,8),(2953,6,9),(2846,6,10),(3035,6,11),(3008,6,12),(1548,7,7),(2970,7,8),(3035,7,9),(3066,7,10),(2868,7,11),(3127,7,12),(1539,8,8),(3013,8,9),(2977,8,10),(3034,8,11),(3049,8,12),(1503,9,9),(3025,9,10),(2907,9,11),(2996,9,12),(1628,10,10),(2923,10,11),(2991,10,12),(0x40500,10,50),(1573,11,11),(2865,11,12),(1617,12,12),(55312,14,50),(54555,14,54),(0x19ab4,15,54),(0x4dbda,20,35),(8387,20,46),(0x307da,20,49),(0x1dce6,20,51),(27329,22,22),(41929,22,33),(4096,22,39),(33683,22,46),(93609,22,49),(55036,22,50),(0x601e4,22,57),(0xd627c,24,35),(37686,24,45),(42366,24,52),(0x64b71,24,54),(24167,25,52),(0x36df19,34,36),(1170,34,46),(40496,34,48),(0x298113,34,51),(0x1b8eee,34,56),(0x1298ba,35,43),(0x587af,35,50),(53631,35,52),(0x19de34,35,53),(12756,36,39),(0x104936,36,55),(700,38,54),(5503,39,49),(64639,39,50),(63075,39,56),(3412,39,57),(2800,40,46),(68663,40,50),(0x7402b,43,43),(0xb2957,43,52),(0x61560,43,54),(0xfb5f0,44,46),(0x22850,44,49),(0xe514d,44,54),(0x10683c,45,45),(0x46280,45,48),(0x37a66,45,53),(0x1b5ad,45,56),(0x683e8,46,52),(0x1270e7,46,55),(0x105859,48,51),(60706,48,52),(0x13b2a9,49,55),(0xd42b5,50,50),(0x4ff1e,50,52),(0x86d4d,50,55),(0x1a5119,50,57),(0x2f802,51,53),(0x31cec,51,56),(0x9f7c0,52,53),(0x62ef0,52,56),(9662,52,57),(0xd4ece,53,54),(0xa43ac,53,55),(0xcd059,53,56),(0x454d8,53,57),(0x607fa,54,54),(0x2e068,54,55),(0x18cde,56,57),(0xea548,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52293,![1,-4,-1,0,2,-3,-1,3,-1,-3,1,3,4]),(19012,![1,-4,-1,0,1,0,2,1,0,2,3,-2,-3]),(22,![12,3,40,-10,-1,-21,-10,2,-4,1,14,2,-11]),(2675,![1,0,-1,-1,-2,-1,0,4,2,1,-2,-1,-1]),(3639,![2,-2,-9,-40,12,-3,11,-14,3,-3,-14,18,-18])]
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
theorem conclusion : AffineWireTree.Solves t6477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6477

namespace W113Vega13.C00.N6479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9f8f5f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35dfac0,0x100100211100,[.raw 2 0x37dfd5f 42 0x12b0202c53901af3602de3503a9344b3303a93005ee2c0b28042703f42302b61902b61601d2150e881b]⟩,⟨2,0x348520f,0x110012001111,[.raw 2 0x35f7f55 10 0x1390138013106013302]⟩,⟨2,0x1120e2b,0x110101021110,[.raw 2 0x35ddf57 12 0x13901380135020208012d02]⟩,⟨2,0x50b9f10,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013901380135020208]⟩,⟨2,0x50cd235,0x1001010121001,[.raw 2 0x1f7777d 12 0x1390138012d060135020204]⟩,⟨2,0x53d205f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x2f3c350,0x2110010001111,[.raw 2 0x35f7f55 10 0x13a0139013806013302]⟩,⟨2,0x3cd144b,0x1210010001111,[.raw 2 0x1df7f55 14 0x13a01390138060133012c012b06]⟩,⟨2,0xc4d0adc,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,0x1fad0a4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,0x39fd0ce,0x110101020010,[.raw 2 0x35ddff7 12 0x1350201390138012d020208]⟩,⟨2,0x18bb263,0x1001010121101,[.raw 2 0x1f7775d 12 0x1390138012d020208013502]⟩,⟨2,0x5fb123,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6479.length) := [(0x2f997,0,0),(0x5f4bb,0,1),(0x5f677,0,2),(0x5f0b5,0,3),(0x5f0ac,0,4),(0x5f29c,0,5),(0x5f1c4,0,6),(0x5f467,0,7),(0x5f18c,0,8),(0x5f72c,0,9),(0x5f2cf,0,10),(0x5f2be,0,11),(0x5f31f,0,12),(0x2f7f5,1,1),(0x5f18e,1,2),(0x5f0b4,1,3),(0x5f52d,1,4),(0x5f2c1,1,5),(0x5f289,1,6),(0x5f2cc,1,7),(0x5f233,1,8),(0x5f08b,1,9),(0x5f2aa,1,10),(0x5f2b3,1,11),(0x5f65e,1,12),(0x2f8e6,2,2),(0x5f0e2,2,3),(0x5f1b6,2,4),(0x5f253,2,5),(0x5f116,2,6),(0x5f7c0,2,7),(0x5f104,2,8),(0x5f3fd,2,9),(0x5f15c,2,10),(0x5f196,2,11),(0x5f5f0,2,12),(0x50dc8ebc,2,52),(0x2f8ee,3,3),(0x5f68e,3,4),(0x5f477,3,5),(0x5f4d8,3,6),(0x5f100,3,7),(0x5f3f8,3,8),(0x5f5af,3,9),(0x5f418,3,10),(0x5eed4,3,11),(0x5f3cc,3,12),(0xb0daf02,3,45),(0x2fa00,4,4),(0x5f3b7,4,5),(0x5f4da,4,6),(0x5f049,4,7),(0x5f426,4,8),(0x5f478,4,9),(0x5f0fe,4,10),(0x5f3ec,4,11),(0x5ef65,4,12),(0x2f837,5,5),(0x5f4c1,5,6),(0x5f049,5,7),(0x5f401,5,8),(0x5ee28,5,9),(0x5f2e3,5,10),(0x5f747,5,11),(0x5f413,5,12),(0x2f9c2,6,6),(0x5f0c7,6,7),(0x5f3d6,6,8),(0x5f016,6,9),(0x5f368,6,10),(0x5f256,6,11),(0x5f229,6,12),(0x2fa8c,7,7),(0x5f2af,7,8),(0x5f3b7,7,9),(0x5f6b8,7,10),(0x5f415,7,11),(0x5f22c,7,12),(0x2f9c4,8,8),(0x5f23b,8,9),(0x5f3b4,8,10),(0x5f108,8,11),(0x5f37b,8,12),(0x2f757,9,9),(0x5f271,9,10),(0x5f8d4,9,11),(0x5f447,9,12),(0x2438368f,9,36),(0x4f8de80,9,54),(0x2fa4e,10,10),(0x5f0be,10,11),(0x5f178,10,12),(0x2f650,11,11),(0x5f61f,11,12),(0x2f677,12,12),(0x4d28c7c,14,52),(0xe8b7ff,22,32),(0x159fdf86,22,36),(0x3abc584,22,46),(0x7ce8121,22,49),(0xc8af52c,22,51),(0x2baecfb,22,53),(0xbdc53c5,22,57),(0x41be357e,24,35),(0xb9f1bf0,24,52),(0x3497d51a,24,57),(0x6fdaaa,29,32),(0x44747f9,29,51),(0x3f51748,34,36),(0x1795d3d0,34,49),(0x400d81be,34,50),(0x9c6fea8,34,54),(0x2b89812c,35,43),(0x6f9b8b03,35,53),(0xa151c5c,35,56),(0x16989829,35,58),(0x19c99ea,36,39),(0x26d68d5e,36,45),(0xc40746c,36,55),(0x4633be9,38,56),(0x22075a2,39,46),(0x2fb8bed,39,50),(0x24347e9,39,54),(0xa0dcf8,39,56),(0x9b5ee6,40,50),(0x132d4ec2,43,51),(0x2407a033,43,54),(0x37608855,43,55),(0x195c436a,43,56),(0x57e738f,44,46),(0x22f40de7,44,50),(0x11e84d90,44,54),(0xa6fdd783,44,56),(0x3b11a2af,45,46),(0x6a44878,45,50),(0x2f3a0fae,45,54),(0x294e747d,45,57),(0x118361cb,46,52),(0x691cc6e6,46,55),(0x9f2ad00,49,52),(0x7183f64,50,52),(0x1661b9ab,50,53),(0x26c4ad54,50,55),(0x231d5847,50,57),(0x102d13b5,51,51),(0x12fe1cca,51,53),(0x2612f50c,51,54),(0x7995cd4f,51,56),(0x4c77d007,52,53),(0xd453114,52,58),(0x3df9b0fb,53,54),(0x2212167b,53,55),(0x1cea4ece,53,57),(0x3e752bb3,54,55),(0xc93ed15,55,58),(0x42fd8cd2,56,57),(0x44467d8c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6a5c3,![31,-40,-9,3,27,-36,-14,14,-7,-27,2,20,34]),(0x44d63,![11,-18,-20,-40,11,21,6,13,-18,37,-32,-29,21]),(0x4d1f0d,![10,1,19,-21,-36,-6,-12,40,-5,-3,28,-14,2]),(0xca2da,![33,-17,-40,33,23,2,-24,17,1,-32,7,-19,12]),(0x219b5,![40,-2,14,-18,-13,-26,-25,35,-29,23,-37,25,35]),(0x4dceb,![22,-40,-7,24,30,-38,-18,25,4,0,26,-2,4]),(0x21471,![12,-9,-15,11,-1,30,-14,14,3,-5,-12,-14,-40]),(0x76521,![21,14,-9,9,-23,-17,-5,36,-17,6,-40,20,15]),(0x1b814,![18,-10,-25,-33,3,-27,40,-9,28,25,-15,7,-29]),(0x224367,![0,10,14,24,-7,-15,1,-16,10,-25,4,40,-29]),(0x9f973,![5,13,13,-12,-40,-11,7,29,1,-1,39,-16,-15])]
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
theorem conclusion : AffineWireTree.Solves t6479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6479

namespace W113Vega13.C00.N6480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,10079,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,83062,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x38076,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,44262,0x100100211100,[.raw 2 0x37dfd5f 42 0x12b0203a93a04a639643604f13506d23401e13307cf2c21280c27058a2304ce1904ce1603cc1519cb1b]⟩,⟨2,65375,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139012e012b06012c02]⟩,⟨2,40434,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013901380135020208]⟩,⟨2,0x21c88,0x1001010121001,[.raw 2 0x1f7777d 12 0x1390138012d060135020204]⟩,⟨2,0x2f82e,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013902]⟩,⟨2,53272,0x110012001111,[.raw 2 0x35f7f55 10 0x1390138013106013302]⟩,⟨2,7408,0x110101021110,[.raw 2 0x35ddf57 12 0x13901380135020208012d02]⟩,⟨2,43616,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,17878,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013a02]⟩,⟨2,72139,0x110101020010,[.raw 2 0x35ddff7 12 0x1350201390138012d020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6480.length) := [(4920,0,0),(10987,0,1),(10037,0,2),(10327,0,3),(10387,0,4),(10550,0,5),(10383,0,6),(9913,0,7),(9865,0,8),(10008,0,9),(9874,0,10),(10390,0,11),(10658,0,12),(4434,1,1),(8912,1,2),(10150,1,3),(11570,1,4),(9193,1,5),(9964,1,6),(10966,1,7),(10402,1,8),(10109,1,9),(10283,1,10),(10719,1,11),(10159,1,12),(4235,2,2),(10538,2,3),(12626,2,4),(9901,2,5),(9358,2,6),(10910,2,7),(9440,2,8),(9339,2,9),(11427,2,10),(9829,2,11),(11073,2,12),(0x45db3,2,52),(4847,3,3),(10326,3,4),(10255,3,5),(10478,3,6),(10176,3,7),(10264,3,8),(11197,3,9),(8451,3,10),(10493,3,11),(10923,3,12),(0x9adef,3,43),(0x7bd8f,3,45),(3760,4,4),(10473,4,5),(11136,4,6),(9236,4,7),(10934,4,8),(11539,4,9),(9717,4,10),(10643,4,11),(8965,4,12),(4692,5,5),(9899,5,6),(10697,5,7),(11063,5,8),(9536,5,9),(11750,5,10),(10378,5,11),(9922,5,12),(5049,6,6),(10286,6,7),(9892,6,8),(9825,6,9),(10903,6,10),(10401,6,11),(10081,6,12),(5323,7,7),(10614,7,8),(10431,7,9),(8873,7,10),(10067,7,11),(10847,7,12),(4798,8,8),(9669,8,9),(9885,8,10),(9675,8,11),(10939,8,12),(4699,9,9),(11560,9,10),(10234,9,11),(10492,9,12),(4694,10,10),(9780,10,11),(10456,10,12),(5146,11,11),(10080,11,12),(4704,12,12),(0x4ee57,14,56),(0x25762,21,58),(0x9fccc,22,36),(0x1ff74,22,49),(5551,22,51),(0x2fe0b,22,53),(0x24c17,22,58),(0x17cd34,24,35),(0x488a3,24,52),(0xfe324,24,57),(0x3cc6a,26,58),(0x24bcd,32,43),(25748,32,45),(0x194292,34,46),(0x173975,34,50),(0x2af52,34,51),(0x59bf0,34,58),(0x123f7e,35,53),(0x13d77b,35,56),(0x582f6,35,58),(0x1a278,36,39),(0xfc3f4,36,43),(0x10b54f,36,45),(38813,38,56),(5841,39,46),(17356,39,50),(22697,39,54),(41448,39,56),(0xf6163,43,43),(0x7da77,43,45),(0xda983,43,50),(0xebcef,43,52),(0xaf24c,43,54),(0x51785,43,55),(0x856d4,43,56),(0xa657c,43,58),(0xf5a20,44,50),(0x51a68,44,54),(87641,45,45),(0xcf5b3,45,46),(0x7e0fe,45,50),(0x8d986,45,55),(0x36884,45,57),(11583,45,58),(0xae20d,46,52),(0x236542,46,55),(0x6c157,46,57),(60198,47,52),(0x1a30f,47,58),(0x11a05f,49,52),(52501,49,55),(0x1fe5f2,50,52),(0xafb27,50,55),(0x18e46f,50,57),(0xb7b11,50,58),(77755,51,52),(0xf7684,51,56),(0x8e806,51,58),(0xfda0c,52,53),(0xec54b,53,55),(0x1863a4,53,58),(0x5fe6d,54,55),(0x3546d,54,57),(0x514aa,54,58),(0x55512,55,55),(0x2826a,55,56),(0x3c00f3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(104,![0,31,35,-17,-39,24,20,-16,8,15,-40,-6,-5]),(117,![21,3,-20,13,-13,-2,-7,40,19,-22,-31,-4,-11]),(492,![0,18,22,23,-31,-25,3,-2,22,-16,40,11,-21]),(4870,![24,25,-23,12,21,-27,25,-28,-17,9,-23,40,-27]),(1237,![7,-9,-40,14,35,-8,-12,23,-5,-37,12,-9,4]),(330,![2,-39,-1,-40,29,-33,8,-13,20,14,0,24,26]),(822,![38,-25,-1,5,-25,-18,-2,32,32,4,-11,3,-40]),(373,![7,-4,-9,-40,-8,27,12,-24,10,-27,38,-6,-28])]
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
theorem conclusion : AffineWireTree.Solves t6480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6480

namespace W113Vega13.C00.N6484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe75d366,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,0x4ce35e8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x6d62e2a,0x200100111100,[.raw 2 0x3fdf55f 40 0x12b0201963b01c83901e134322f01c82e01af2d02932c04280b2701962314163c0e01c80305ee1b]⟩,⟨2,0x62decbd,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b027d3a01af384b3601963501c83401fa3002f72c0428062701fa2301be1901be165a1507b61b]⟩,⟨2,0x330990,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a3b053a05380a3505320531192e052d06160215020d1e17]⟩,⟨2,0x3b74ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x50220e0,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x12e62dc,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013302]⟩,⟨2,0x299813b,0x110101021110,[.raw 2 0x35ddf57 10 0x1350203020206012d02]⟩,⟨2,0x53f42db,0x101201011001,[.raw 2 0x377dd7d 8 0x137020138020104]⟩,⟨2,0x30ea00e,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f020138020304]⟩,⟨2,0x27793c5,0x101201011011,[.raw 2 0x377dd75 8 0x137020104013802]⟩,⟨2,0xeb78d3,0x1000120111100,[.raw 2 0x1fdf55f 12 0x138012e012b020308012c02]⟩,⟨2,0x313b9,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0x1d84706,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x48dd854,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6484.length) := [(10385,0,0),(22189,0,1),(22830,0,2),(22148,0,3),(22636,0,4),(23766,0,5),(22699,0,6),(21729,0,7),(23161,0,8),(22364,0,9),(22113,0,10),(21987,0,11),(21761,0,12),(10429,1,1),(21661,1,2),(22493,1,3),(22871,1,4),(23007,1,5),(21886,1,6),(23506,1,7),(23084,1,8),(22661,1,9),(22318,1,10),(20908,1,11),(22970,1,12),(10684,2,2),(20804,2,3),(22368,2,4),(21503,2,5),(23670,2,6),(23659,2,7),(23519,2,8),(23280,2,9),(22525,2,10),(21643,2,11),(20537,2,12),(0xf8e44fe,2,52),(11488,3,3),(22850,3,4),(22705,3,5),(22958,3,6),(22271,3,7),(22867,3,8),(22808,3,9),(22649,3,10),(20693,3,11),(23615,3,12),(0x614e9c2b,3,43),(0x388dd9aa,3,45),(0x26df0f0b,3,56),(0xd87c18b,3,57),(11513,4,4),(22669,4,5),(22108,4,6),(21487,4,7),(21623,4,8),(21918,4,9),(22563,4,10),(22891,4,11),(23045,4,12),(10482,5,5),(22717,5,6),(22135,5,7),(21714,5,8),(22416,5,9),(23304,5,10),(23212,5,11),(22711,5,12),(10477,6,6),(23264,6,7),(21835,6,8),(22017,6,9),(21785,6,10),(22957,6,11),(23032,6,12),(10741,7,7),(22738,7,8),(22781,7,9),(22396,7,10),(23298,7,11),(21810,7,12),(10930,8,8),(21907,8,9),(22476,8,10),(23488,8,11),(22390,8,12),(11370,9,9),(21789,9,10),(22947,9,11),(22797,9,12),(11086,10,10),(21908,10,11),(23056,10,12),(10567,11,11),(21030,11,12),(11926,12,12),(0xa13ad3,20,50),(0x2dbcdd8,20,58),(0x78a13b1,22,46),(0x1455a0a5,22,53),(0x32c859d,22,57),(0x3c157ee,22,59),(0x46c965f2,24,35),(0xf6aa6b,24,45),(0x96dfda,24,50),(0x2ad71b0,24,51),(0x11818ff,24,54),(0x3c86ee4,24,58),(0xec32179,26,59),(0x283f602,29,32),(0xdc50da1,29,49),(0x8bd7891,29,51),(0x1782d669,32,34),(0x3dfb0a,33,39),(0x14de716d,33,59),(0x6f605a8,34,43),(0x41a799ec,34,46),(0x4bcca7d,35,47),(0x54957792,35,53),(0xe11ffae,35,57),(0x1dafb337,36,43),(0x16c08765,36,59),(0x88f01a,39,46),(0x2b499f7,39,50),(0x1c21fc8a,43,43),(0x24a4a960,43,45),(0x1b3bf3f4,43,48),(0x37c0e4c,43,50),(0x3dcc0b78,43,52),(0x12761298,43,53),(0xa165c55,43,55),(0x37d4d429,45,46),(0x2d15c766,45,48),(0x12efee10,45,55),(0xcb5d354,45,58),(0x584a0f09,46,52),(0xb0cc445,47,49),(0x1fc4105,47,51),(0x19354e2,47,54),(0x2f64d4f5,47,55),(0xbeddc5e,47,58),(0x11ce74f6,49,52),(0x2788464d,50,52),(0x1939d1c7,50,55),(0x2825833e,51,53),(0x2b6396a5,52,53),(0x143706b5,52,59),(0x397dbbb,53,54),(0x4518790,53,55),(0x55fca55,54,59),(0xf56194c,55,57),(0x1e2281fa,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd81e8,![13,-12,-20,9,12,-2,12,1,-16,40,-22,-13,20]),(72551,![25,0,-6,-37,14,-19,10,-8,-13,-5,3,36,-40]),(0x355ef,![14,-5,38,-37,-36,-21,17,32,16,27,-25,9,-40]),(0x1aec6a,![14,-26,-4,2,5,3,-34,40,-1,-18,-7,-6,4]),(0x6c495,![28,26,14,6,-4,-20,-13,-4,-30,-18,0,40,3]),(0xf66382,![2,-4,-2,3,2,-2,-3,2,-1,0,3,0,2]),(11099,![24,-40,-18,27,18,-20,-28,20,-7,-4,27,-2,21]),(0x38335,![31,0,40,-5,-25,-14,-9,13,-13,16,-21,12,16]),(0x1e1763,![4,17,10,12,1,-19,-3,-26,-8,-19,23,40,-11]),(0xc963e,![39,5,-37,-34,6,-40,37,16,-9,25,7,3,-37]),(0x579a486,![1,-4,-2,2,1,0,-2,2,2,0,1,-3,2]),(0xac015,![40,2,37,4,-32,-34,-16,40,-7,4,-9,13,2]),(0x3befb,![27,-10,-23,-40,11,-32,23,-7,21,7,7,10,-20]),(0x814c2,![3,5,-11,-10,1,4,18,11,-20,40,-26,-21,18])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6484

namespace W113Vega13.C00.N6485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd46165abd194163c90,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x749137ec9c71afeba70,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x418fc5a179560e48e94,0x101201010011,[.raw 2 0x377ddf5 14 0x13b013701350209080138020304]⟩,⟨2,0x8a65b840d0b7270b856,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f020138020304]⟩,⟨2,0x8e1ad43b064286780e6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x138012e012b020308012c02]⟩,⟨2,0x2a3698acfba11c73004,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b027d3a01af384b3601963501c83401fa3002f72c0428062701fa2301be1901be165a1507b61b]⟩,⟨2,0x131b3da7b1f6bccbb464,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a02013b020904]⟩,⟨2,0xf05025a63eb15d79956,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe7cb5ec70eddb3b6978,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,0x1c2126f6c28cf4c825c,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x32b5571ae6993ab2250,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x2fd3bc07746fe394850,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f020138012c012b020308]⟩,⟨2,0x2df60748e290d3df562,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0xe2cd93a9569461fdf2,0x1210010001111,[.raw 2 0x1df7f55 12 0x1390203040133012c012b06]⟩,⟨2,0x93a2800edd05d83363a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x14d1411a9c6094fee00,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x654943a4a418775c4e4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13b020904013a013801350130012c012b022302030211]⟩,⟨2,0x3336f3f924945be9c3c,0x1001010201111,[.raw 2 0x1f77f55 23 0x13b0209020306013a013801350133012c012b0223020f]⟩,⟨2,0x1878e16e1dda8ccc00,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x28438233cf61ad0720,0x1011011200011,[.raw 2 0x1d75ff5 40 0x7d3a01af384b3601963501c83401fa3002f72c0428062701fa2301be1901be165a1507b61b012b02]⟩,⟨2,0x6b8d05db959c68ffde8,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x1e9cb623cc9e2cc138,0x100201010011,[.raw 2 0x37fddf5 14 0x13b013701350601380209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6485.length) := [(0x119b00918380e8e645ee,2,39),(0x4b442531c87ce9360b40,3,16),(0x19612896e87af1efad74,3,20),(0x4a3aee029e9b75c5b64,3,40),(0x1cf741357d7ad5850e78,6,29),(0x1b1182ab707e73ebc28a,13,55),(0x7b5e2c4b832921bfe72,13,59),(0x199c430fcda2be3cd94e,14,44),(0x258a04c6a1f7f311f0c8,14,59),(0x1059ef07e689e04d1dc,16,50),(0x8b3aefc2bb4cdbc8a58,17,47),(0x553a3143a1b22488712,18,46),(0x2958b7c490ee134f46e8,18,53),(0x149f8e49830f9815e80,20,46),(0x6cf367c39f5ed43e5c2,21,44),(0x1a7d14f3b5c88649b8,22,39),(0x1a07a833cb931c5b0fea,22,53),(0x1a810a56c699e4f75832,22,55),(0xfe7ec4247f71e5dc7fc,22,57),(0x53c7de07c5cdaf3eb40,23,24),(0x20f61ca1e64cce218e56,23,45),(0x13ec9dd0ac3637fbd38e,24,45),(0x614e0df28dd618f25cc,24,48),(0x14175d4f8de8e4f1673c,24,56),(0x5162dbc87a7fb26a2e4e,24,58),(0x24facc3e3965dadfaaea,24,59),(0x5eee31d575245da7864,26,43),(0xdfe8d091369d7cfb63c,26,47),(0x11a35ac19b529e2ce978,26,55),(0x12edb859752c6472f4f8,26,59),(0x4d8d736e1a5a7a90be4,29,32),(0x171e892902bccd5123e,29,39),(0x6133443facefbe23dac,29,48),(0xa9e887e95544e4e4584,31,45),(0x17691cad3589947f4de,31,53),(0xe6a31691a431b75dfa,32,39),(0x30d010797477de25bc28,32,43),(0x146c574a202796ebb5d6,32,51),(0x5179bccdd4436c6322a,32,52),(0x2bbd0fa23c455882c49e,32,59),(0xc8e85d5b9750c4881c,33,39),(0x1a3bf3601dcc1b1609e6,33,52),(0x160146847dc8600a0e14,33,53),(0xc2f890880cabc3cc934,33,55),(0x28158ab2d73158ee40e,33,57),(0x1518da643c9c5da6b88,35,39),(0x11e31fc053e501c806e,35,51),(0x17829f32a0ba0784706,39,46),(0x3886426aad2326fc27b,39,50),(0x1b36cdf35d6212259a1,42,53),(0x2770eac6cd4c86abec87,43,43),(0x2b6c162dc28bf5e9ef7f,43,47),(0x7973bd3e02e79c5e0a0,43,59),(0x2ab801b4df3e80a8c80c,44,49),(0x12830c575cd217884174,44,54),(0x5f55150a99d326ced67,45,56),(0x3cae9ede3e650336509c,45,59),(0x20778434f826088b5e8f,46,51),(0x11378fd6060e73df0a4e,46,52),(0x136d45055959ac0ace3e,46,59),(0x472d47655b6d1334f9e3,47,47),(0xe790025655bcfbd929,49,54),(0x10122301f0b9c4b93df8,49,59),(0x217b5d2a21616dad1c4f,53,54),(0x2188871de73c63f5de2d,55,55),(0x2442a090be431dc5035d,55,58),(0x4e607832837024dd8c01,57,57),(0x37c3584cb966bd86d9ae,57,58),(0x6c4a91f2b77f00c79aee,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6485

namespace W113Vega13.C00.N6486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x56d9c75befee0807d0a70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd90e7dad8e4fb5536ec4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0137013206012c02]⟩,⟨2,0x38c4008a71b513f13df0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0137013206013102]⟩,⟨2,0x139b92a98bb2dfe461088,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370132013106013a02]⟩,⟨2,0x1ae3bdf40cc87f43c1ad2,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13a020f370a360a350534053202285a2478231221101c14036917]⟩,⟨2,0x29f3cd38311d59c1b2e8,0x1001010201110,[.raw 2 0x1f77f57 25 0x13a020304053605350a3405310a2d052b0420041c02191413]⟩,⟨2,0x568a1d823f7ad3af51aa,0x1001010101120,[.raw 2 0x1f7775f 29 0x13a020304053705361e350f34142d0a230a220a21041f041d02193717]⟩,⟨2,0x685694ae557d32cc9bb8,0x1001010100210,[.raw 2 0x1f777f7 10 0x13a0201370132013106]⟩,⟨2,0x241f79343ccf079765a9a,0x110101010021,[.raw 2 0x35dddfd 29 0x53705361e350f34142d0a230a220a21041f041d02193717013a020304]⟩,⟨2,0x24021c987fa1646be2e48,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xcb6036ccb39d2084d546,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0x270121eb82088ea0b3a8,0x2110010001111,[.raw 2 0x35f7f55 8 0x139020304013302]⟩,⟨2,0xc3c88c5e9596e4fb07ce,0x1210010000111,[.raw 2 0x1df7fd5 10 0x139020130012c012b06]⟩,⟨2,0x27223566624b5826239cc,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x12d02013a013801370135013104030c]⟩,⟨2,0x95cd677c4da510ac101c,0x1001010211001,[.raw 2 0x1f77d7d 25 0x12d020304143a0a3705360a350a340a230620021f02160f13]⟩,⟨2,0x553caed720d5c5f607b0,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d02053a0a35042102200218020e14030f0f]⟩,⟨2,0x14fd944cf9c2a39e746b6,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x9813ef910cec1d544cc6,0x1001010201111,[.raw 2 0x1f77f55 16 0x13a0203020006013801370135022308]⟩,⟨2,0xa261eb9ab337637d672e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0xeef19674b2512710e7f0,0x101201010011,[.raw 2 0x377ddf5 23 0xa3a0a370534052e0a2b021f061d021914110138020304]⟩,⟨2,0x2268a2b467fdb2d1f4616,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f020138020304]⟩,⟨2,0xbcc43836323664202e18,0x1001210100100,[.raw 2 0x1f777df 33 0x13a0138013706053705361e350f34142d0a230a220a21041f041d02196e033719]⟩,⟨2,0x2a4b483b25dd4639430a,0x1001020101110,[.raw 2 0x1f7f757 18 0x13a0203040138013701350131012d02030c]⟩,⟨2,0x588d6f80d8c79e7d27aa,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0xe4607214e2ad53c456da,0x110101021110,[.raw 2 0x35ddf57 19 0x53a0a35042102200218020e14030f0f012d02]⟩,⟨2,0x1c62004538da89f89ef8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe158ff64fa780becbaea,0x1001010120010,[.raw 2 0x1f777f7 16 0x13a0135012d02030801370132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6486.length) := [(0xde4bcd4498397a8eb678,3,39),(0x3233b3bf351b0425387b4,13,52),(0x1449b357c27da15665ca2,13,54),(0x33b265f390cbb0a72a8fc,13,55),(0xd33005f508602402e9d8,14,22),(0x2a71db6c8d1963cef73ac,14,31),(0x2de9b5708236c4e55771a,14,44),(0x549e3f1055d97c09b33ca,14,52),(0x115816f2e9ca2286b9904,16,24),(0x10ef36dcd54404e31ef40,16,50),(0xcacbf240483fad602148,17,35),(0x2403345f5e4762d2128e6,17,43),(0xd79c315fad958fdc5f00,17,58),(0x4ff6b0fdeadcc08ba600,18,24),(0x2cb0e16e852cc3f967ec0,18,32),(0x4f85a70863cfb7eafc76,18,46),(0xf1d220e88a0a993d1e58,18,50),(0x16d54225ac4a9c431ef94,18,53),(0x12eadf7111444150f84e6,21,44),(0x1947374093bef4bdf9a10,21,53),(0x1241ea9b326fe41e91216,21,58),(0x3dc6d666971906478d74,22,24),(0x2decd2add706f5c7f83c,22,38),(0x1c07ea39b4d90c230fbc,22,39),(0x11a4bc22b884d24f8ab1c,22,57),(0x22296d736a549966a1af0,24,25),(0x55051c54a26e638cc578,24,34),(0x38ec675b924c7ead8e510,24,35),(0x4ab958b4cbf48ceba39e,24,45),(0xbada303a73b4fea2c341e,24,52),(0x5fa5d5bcc52f19dd4f17c,24,54),(0x3fb4370d1b7f37ba8a452,26,43),(0x1a118c60255ce246c82d6,26,45),(0x18ff92b7fab38bc9dbb94,26,47),(0x2496a7f83f4dc9b6c6a12,27,44),(0x512adbdaef91914fd935c,28,53),(0x85a6cdbbc02265dbdfb4,29,44),(0x495fd487a0aa7c86f1f92,29,51),(0x1c64dc02d2de7ac5608d2,30,55),(0x1d28de6742e758ae44edc,31,44),(0x414c93a4ed08f2a102274,31,57),(0x1bb173e5b2cb244edaa2c,32,32),(0x168736ef58f77e0958e8,32,42),(0x8ed248b9e480f2d26ff52,32,43),(0x5d55682d5e88fb176b6ce,32,52),(0x2c5617fe1902daec75d8e,32,54),(0xe258fb0a8a79227dd40,33,40),(0x794d269962b7985023a58,33,52),(0x8b8f8473ed2e60e32792,39,50),(0x159503e5367bac433be27,39,58),(0xd7e76a6464f4ecfc50f6,40,45),(0xda91079190b39486003c,40,46),(0x992111e6f298d97e8dfe,40,49),(0x12e21f51b28f933088890,40,50),(0x119e9dc027a80a64bf526,40,55),(0x6fb3128f93778c9ea212,41,55),(0xd6dab78a0524df54862d,42,53),(0x37fbf5eea100078c030a,42,58),(0x46b5f54e32e0bd718967,43,43),(0x15ddbbfe1b9cec2ae9cb,44,54),(0xa845d24858c64b5aa6450,45,45),(0x3fce77b8bd853402bb55,46,52),(0x1757164b01a94604db4849,47,47),(0xb8f0adfb06bb64fe3a638,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6486

namespace W113Vega13.C00.N6489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc2b97536e9ad04e7ba8b4a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x40e25c52ac3aaf33202d080,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x15c0f5a76de30505dc12ede,0x100100121100,[.raw 2 0x37df75f 25 0x12b020f3b053605350532192e021d021806160415060d2315]⟩,⟨2,0x9952a794cf977a9f67d5dc,0x100100211100,[.raw 2 0x37dfd5f 42 0x12b0206d23b03f43902c53801af36079d3405ee2c18291128182703f42305c61905c61603fe151bde1b]⟩,⟨2,0x25ce9e297c2ac421dd0f746,0x1102111000,[.raw 2 0x3f5f57f 8 0x139020131020c04]⟩,⟨2,0x13f923230eb3e9c7d4f429a,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x91e1d9843140da8d43a564c,0x120101011000,[.raw 2 0x37ddd7f 19 0x13b0205380a22021d021a02160215020e0f0f]⟩,⟨2,0x174cdd9e08f6eb6f69f08fe,0x110101021000,[.raw 2 0x35ddf7f 17 0x13b020538052b021d041a0219020e0a0d]⟩,⟨2,0x3d4b174057f0d3f7d8effca,0x110101020010,[.raw 2 0x35ddff7 10 0x13502012d0203020206]⟩,⟨2,0x709909944d73974aa1d8a5e,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d02013b0202020106]⟩,⟨2,0x2d01d417dd995afc5634dde,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1e63f7e563ed5bed2c6efc0,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x2361a1166549294ec10c0c,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013802]⟩,⟨2,0x1d8975e84a06145254b06c,0x1000120110100,[.raw 2 0x1fdf5df 12 0x138012e012b06012c020304]⟩,⟨2,0xdfcdd9efbc22d01bc59076,0x1000120111100,[.raw 2 0x1fdf55f 12 0x138012e012b020308012c02]⟩,⟨2,0xc90bd3891d7a3e206866cc,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f020138012c012b020308]⟩,⟨2,0x354096cd8656b7d3c4c90de,0x1101001010012,[.raw 2 0x177ddf7 8 0x12f020136020304]⟩,⟨2,0xcf9da9af3804ecb1c71d56,0x1001010120111,[.raw 2 0x1f777d5 17 0x538052b021d041a0219020e0a0d013b02]⟩,⟨2,0xa4744b7b24fd31efbfac02,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013902]⟩,⟨2,0x55ebbccd491e065d029ce8,0x1021010100111,[.raw 2 0x1f777d5 19 0x5380a22021d021a02160215020e0f0f013b02]⟩,⟨2,0x4e3989f82f060b090f7474,0x1110010200111,[.raw 2 0x15f7fd5 33 0x23383c34193201af315a2f552d3c2b012a3c237822241622100c0f01eb1b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6489.length) := [(0x7bc726fe18932919f339e,1,39),(0x34d32801c63f2a889cffb8c,2,39),(0x106379ac8a58c6cd200fe570,3,16),(0x1d4bd3a04c6ed045ed18952,13,52),(0x905ddbe263084c184d444c,14,27),(0x6ea87c1ed1dc210a3c60c8,14,29),(0x513bca8da6021ab5745a358,14,47),(0xc085b2af8e496a27c33630,15,52),(0x125cbe4a4c607591392574c,16,22),(0x55694b3bdc238b31166a73a,16,43),(0xb33afb541bf4076df5baec4,17,43),(0x2e1f53e023f2c05e743e96,17,47),(0x20a16c8ef311160bd270340,18,24),(0x5c510451c556fdd2299bcd0,18,53),(0x2955a533ac7a14121ffc850,20,22),(0xbcc34cac53a599a1b5068c,20,31),(0xea3f06c9e3a97e7eaa44fc8,20,35),(0x81f29b4da65e1dc82f44eae,20,52),(0xfa6e95c860234eb6b16110,20,59),(0x37da595cd34a15b530782c,21,39),(0x2f98496cca741cdd1dc5228,22,24),(0x19079dc8947141f482eaf06,22,39),(0x4e2291c292f11003ade5394,22,52),(0x109b18b8a387bf422e24976c,22,55),(0x7ae8c2193767c0105c62128,23,43),(0x198f701e31775f4c86e381a6,23,45),(0x9e1824718ff1b69d600d390,24,31),(0xa8e1801b53e0c3dc36ac18,24,35),(0x631a99d60442e145e8cb34,24,40),(0x6c4703a604402068e81532,24,54),(0x8a3440c44cc9613462ac3f6,26,43),(0x29363b5774e2fd9f07b260e,26,52),(0x8fa64725f0d81fbdb051c4e,26,55),(0x6583e587aa7157d3f0b233e,26,59),(0x12b7f98dabfcca340068f274,27,49),(0x17f67bfe1fea43b901a4110,27,54),(0x49d79906421f522c0bae46a,29,49),(0x765e39cb6f1bb3c508bb91e,29,55),(0xf2b3800ea38685a20243524,29,57),(0xaa1e8a6a79082e5df04ba08,29,59),(0x1c733633c0d23f37648f608,30,57),(0x10a7c30406d686366ac4051c,31,44),(0x73ea8484835c7ab7d76c6b4,31,45),(0x507a0abfb403e12b0a5b366,31,54),(0x2f22d9b4c92316ada809658,32,43),(0x3bda0d7a97de0a45310be48,32,53),(0x4dec9dbdd9972511cdada88,32,57),(0x1033397072d0f4ba5eec4594,33,43),(0x1e324626346c8789e09c1c8e,33,52),(0xa8a4017855cfc030881a81e,33,59),(0x1a23f20137d4fec3d88627f6,35,53),(0x81bbbc79056b180e0b2de,36,40),(0x10e633ae22ec8b28da6e737,38,43),(0xb288dda9b8aa4ee6f57ed5,38,52),(0x10c61b4245f342b86067cd2,39,43),(0x1e8ef00b818434ed768f1eb,39,47),(0xeb4be43a119b83d34ff786,39,51),(0x237dde2d82b80ff088a0b34,39,53),(0x1e472d68de15843dd9d5ce3,39,54),(0x11f8ced30c3014789b58bfe,39,57),(0x38355e4a106d74cc784563,40,55),(0x185e44326aea5f52d7da068,40,59),(0xd5dba46ff026880ac14804,41,52),(0x55133f90d3c54f11a7aa08,41,57),(0x64c268e7ecc0d9e89a98c6,42,46),(0x30c01c86256e0d1562f7cf,42,51),(0x69f78cf5f61db733327ef8,42,56),(0x620913af0d0a64565540d0d,47,47),(0x6c7287500f254ea8df393c,50,52),(0x112a42fdf8b159499cc1d1bb,51,51),(0xf1c3c93c43a1e330b56ae18,53,57)]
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
theorem conclusion : AffineWireTree.Solves t6489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6489

namespace W113Vega13.C00.N6490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd6bfe3171922b2596780,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3cbdb96e45b5de47e6ee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28546c4b369411dd7e46,0x1102111000,[.raw 2 0x3f5f57f 8 0x139020131020c04]⟩,⟨2,0x254c91184ab36922534a,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0255393c384b356e3419310a2e552c052802274623461954163215038b1b]⟩,⟨2,0x7a74610ed0b136d1cea,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0x15e6fc1d2dd845d19324c,0x110101010002,[.raw 2 0x35dddff 8 0x13a02013b020304]⟩,⟨2,0x67539f6136e1f8e762e0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x58d6cabf0a501ec6950a,0x110101211000,[.raw 2 0x35ddd7f 30 0x7d3a643919387d35192b0428012701fa231e201e1002ac0302c517013b02]⟩,⟨2,0xe609930780c237ba4464,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,0x5afd879f29eb4fd28de0,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02053b233905380f3519341931232b02270a2428230c210c164119]⟩,⟨2,0x6dd0678465cf4073a6d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x363724488cb0e64fbc2a,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x679e5db8ab18e175f948,0x101201010011,[.raw 2 0x377ddf5 12 0x13b01370135060138020304]⟩,⟨2,0x45bff21c1c6db5ead022,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f020138020304]⟩,⟨2,0x28ff760ea1fae0e3b57a,0x2101001011011,[.raw 2 0x377dd75 8 0x12f020304013802]⟩,⟨2,0xbdeceb5f3343922a954,0x1000120110100,[.raw 2 0x1fdf5df 12 0x138012e012b06012c020304]⟩,⟨2,0x34c46f2546363148c432,0x1101002010011,[.raw 2 0x177fdf5 12 0x12f02013901380131020308]⟩,⟨2,0x21c3fe17ba0d42a58b74,0x110101210000,[.raw 2 0x35dddff 33 0x7d3a1939193819367d351933322d322b0128042701c8230a2001e119013b020304]⟩,⟨2,0x1528c2e58f85878a484a,0x1001010101112,[.raw 2 0x1f77757 8 0x13b020304013a02]⟩,⟨2,0x290b435ceee5597622ce,0x1001010200111,[.raw 2 0x1f77fd5 30 0x13b027d3a643919387d35192b0428012701fa231e201e1002ac0302c517]⟩,⟨2,0x18305d60d411b04a12a8,0x1011011200011,[.raw 2 0x1d75ff5 32 0x55393c384b356e3419310a2e552c052802274623461954163215038b1b012b02]⟩,⟨2,0x6420b461995aae99bfd8,0x1110010200111,[.raw 2 0x15f7fd5 29 0x53b05380a3414310a2f052d052b0a23142204160210040f1e19013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6490.length) := [(0x4fec8d02f1d60ad219c0,2,39),(0x3abb371e476394575168,3,40),(0x748c725ff04543f06720,13,31),(0x26284472ff208adf18882,13,52),(0x213645586904adf88df00,13,55),(0x1979e81651b96b74572c,14,14),(0x41b8b497c17f85f59f08,14,22),(0xf9ee59cf994705a10390,14,44),(0x15297d13ae0cb6b837a2,14,52),(0x18ab1cc4b219e8bff2a8,14,55),(0x7be338e7e2487c16ede8,14,59),(0x127dcbcd25685d306e5de,15,43),(0x114f3a54bdfd14481a2be,16,43),(0x2c02703f95991b71869e,16,49),(0xa15e9f1fdf233f63dbc4,17,43),(0x1b01487c00b16bec3e068,17,47),(0x1aa74cdf38340eaf7aef0,18,53),(0x1da85263b5496031e752,19,43),(0xf74508a7ca5629ec0ae,19,47),(0x12a29fea8967e9cb98cb6,20,49),(0x32f2c2fcccb2dd6d029c,22,22),(0xaee631fb198e0cf46d0,22,39),(0x70cd4e9a7d4cdc1b04a0,23,24),(0x22db78c2cd5a79e978df6,23,45),(0x2febe15aa835cf2072f0,24,25),(0x1588425ea74b59088048,24,31),(0x1eb7955cc36229ab19268,24,35),(0xc460c4138d33f7fb536,24,40),(0x173d74db4ce1ccbb8e5c0,24,52),(0x27534e6c8fdbdc8ab4016,24,54),(0xd7d08ad6eb141b17ee66,25,43),(0x39457da413531268f4f2,25,45),(0x2eacd673a3842e7fdcfa,25,46),(0x100cc66a445961f170830,26,35),(0x18c9e105d5c69439f284,26,43),(0x3649c2c1bf0fa2f93f60a,26,47),(0x155452937eaf28d86bffc,27,49),(0xb9da43acea8220edcd0a,29,49),(0x120dc82105bbf15a97336,29,57),(0x195901ae0e014445f57d4,31,44),(0x4414dea1950c82b23bb0,31,49),(0x1c4483e55ae6ec483f9e,31,55),(0x6bba5878a23d658bc6da,31,58),(0x165cdf0d81d6841c17fb8,32,43),(0x68cf08e053bd122325fa,32,52),(0x10fa98cf700919c0674be,32,57),(0x136bcf384893a84c5def6,33,43),(0x14a94d4244f171c2a8a5e,33,52),(0x15fac38727980401a3438,33,55),(0xd6acfa02f9130cea195,38,57),(0x2207e486ebdb4f8c3722,39,47),(0x25537df96c0ba2ea1dfc,39,49),(0x6826bd95801dc8a06c5a,39,50),(0xa1093ac64df0a5d132a,39,53),(0x4a77fe6a54b290519978,39,57),(0x717984f3da87c9df513,40,46),(0x14c63cde82aaa2c2e221,40,58),(0x6492e53259b6fd38a7a1,42,53),(0x539129ec69043ac305b2,43,43),(0xc68db7496ab70a4fcdfc,45,45),(0x9a8c55e49df315c73000,47,47),(0x3047187f99a3452c7c115,50,52),(0x156636e0c7d85a219cf19,51,53),(0x16f8b4329fd10ca5a972c,51,57),(0x786197b580ebb7821a04,52,53),(0x29365f3d685e7e01430ed,52,58),(0xcb0c4f16387c57208129,53,57),(0x22fe65444428653d61187,57,57),(0x2056374671576f12e2d9f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6490

namespace W113Vega13.C00.N6491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x282ea4e867e2a94bf8d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x869c154d9f574167458,0x1102111000,[.raw 2 0x3f5f57f 8 0x139020131020c04]⟩,⟨2,0x5d70de44063cd986346,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0255393c384b356e3419310a2e552c052802274623461954163215038b1b]⟩,⟨2,0x26ba6cb5b2ab9c924f2,0x1001120111000,[.raw 2 0x1f5f57f 16 0x13a013801370135012d02030c013102]⟩,⟨2,0x5386c2ff8c9ece1cf18,0x1001010201110,[.raw 2 0x1f77f57 23 0x13a02053605350a3405310a2d052b0420041c02191413]⟩,⟨2,0xf6e6885c3173e084fde,0x1001010101120,[.raw 2 0x1f7775f 27 0x13a02053705361e350f34142d0a230a220a21041f041d02193717]⟩,⟨2,0x169cf9905b4d405dc5c,0x110101211000,[.raw 2 0x35ddd7f 18 0x13801370135022302030a013a0136012f06]⟩,⟨2,0xd4222dfcc517aaa89fa,0x110101010021,[.raw 2 0x35dddfd 27 0x53705361e350f34142d0a230a220a21041f041d02193717013a02]⟩,⟨2,0xc56d4c1f1ae4f0a86a8,0x110101210001,[.raw 2 0x35dddfd 23 0x53605350a3405310a2d052b0420041c02191413013a02]⟩,⟨2,0x1418a2605d622495c49c,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d020a3a05390a340531052b0420021e021d02160f13]⟩,⟨2,0x4b2fd764ff98c85d634,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x12d02013a013801370135013102030c]⟩,⟨2,0x9463038d13b604f48e8,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d02053a0a35042102200218020e0a030f0f]⟩,⟨2,0x87c477238a227d127dc,0x1001010200111,[.raw 2 0x1f77fd5 18 0x13a0136012f06013801370135022302030a]⟩,⟨2,0x639d2f6b494968c3a74,0x110101021110,[.raw 2 0x35ddf57 19 0x53a0a35042102200218020e0a030f0f012d02]⟩,⟨2,0x8355edf82f701652220,0x101201010011,[.raw 2 0x377ddf5 16 0x13a013701360135012f0a0138020304]⟩,⟨2,0xc593177c634c1bb4f10,0x2101001010011,[.raw 2 0x377ddf5 8 0x12f020138020304]⟩,⟨2,0x838456da1dc8f65d9c2,0x110201010011,[.raw 2 0x35fddf5 31 0x53705361e350f34142d0a230a220a21041f041d02193717013a0138013706]⟩,⟨2,0xb2f842bc0789b20250c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x138012e012b020308012c02]⟩,⟨2,0x29175f8a0a32223ae34,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x12f020138012c012b020308]⟩,⟨2,0xd0b83fa71d36ca0923a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x5c579fa9e831df841ce,0x110021001111,[.raw 2 0x35fdf55 16 0x131020304013a013801370135012d0a]⟩,⟨2,0x27f53db045fc2c30eb8,0x1011011200011,[.raw 2 0x1d75ff5 32 0x55393c384b356e3419310a2e552c052802274623461954163215038b1b012b02]⟩,⟨2,0xab15eff0b7ee48d012,0x1001011200011,[.raw 2 0x1f75ff5 18 0x13a013901340131012d0a0132012c012b06]⟩,⟨2,0x582751ae43738038cce,0x1001010120010,[.raw 2 0x1f777f7 14 0x13a0135012d0601370132013106]⟩,⟨2,0x5d131dd032aef692f1c,0x1110010200111,[.raw 2 0x15f7fd5 33 0x23383c34193201af315a2f552d3c2b012a3c237822241622100c0f01eb1b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6491.length) := [(0x4dedf7c0f6882b63ece8,13,52),(0x670e08a63e04c0c509d2,13,55),(0xfc888802b84c557524,14,14),(0x81b8a408f375d8bbd04,14,22),(0x11e2f6b97f122188ed4,14,31),(0x7aef4bd0967ffc1b62,14,39),(0x12b31fd8759ccb62a93a,14,44),(0x2c363eddf753ff6c5be6,14,49),(0x46cc497c5782bb2b848c,14,52),(0x13c7e1d83c359a8d2d14,16,24),(0x46cb6787356b9f6672e,16,50),(0x2a79b49643822fe79a62,17,43),(0x3f15faf96a6c088d964,17,58),(0xc8975b12505154725d8,18,43),(0x115b5c235fa6e70e89ac,18,53),(0x110c942f8316e71c88d0,22,46),(0x25291d1235f5639a8fce,23,45),(0xa5763cd10133f2612ec,24,25),(0xa41aad0040eae3ea198,24,35),(0x1ecece4bd0c0c274f4,24,40),(0x595f2e4c50cb6215a5c,24,45),(0x64497a562454e1e5edbc,24,52),(0x2320f28c2c4ea150a4a4,24,54),(0x21109ce65f3bfb5ded0,24,56),(0x30349c99262dc5c091e,25,43),(0xb06d1e70d5e95c7b7e6,25,45),(0xb82bad1525085e2a97c,25,47),(0x7ecb25ea8a6b4820a60,25,50),(0xcefe5387ae65855b486,25,55),(0xfccea34bb5fae48c92e,26,43),(0x1a0feb581cb4c09be3f4,26,45),(0x160bbdabb2d9541fc8f2,26,47),(0xb0778046ba9b88b2cc8,26,58),(0xdb063bbeec008ec07fe,27,44),(0x198f8a1de19083b52476,27,49),(0x232c37833e5c2cc0fb5e,29,51),(0x4037e013ac7d416d4da,29,53),(0x46cb6787356b9f6672e,29,56),(0x127472ba81c61e2f188,30,43),(0x6b609f6a261f9f3dd14,31,43),(0x8093e9134d58399080e,31,44),(0x1e913516d87c28dfca0,31,55),(0x7bbc34b0bdf7ba6f630,32,32),(0x29eb568e8035224b697e,32,43),(0x60fc3727bef1dabc650,32,50),(0x218d7be71cd4f466f7a4,32,52),(0xdbf9a288c7bf663baa,33,40),(0x192ae7cd8f1c871f9f60,33,43),(0xcacbae7eb886b86f8cc,33,47),(0x5aa03ecd3d090ea2ec4c,33,52),(0x271809c6406c86a2614,38,57),(0x50b5a29b9f8318d7f18,39,49),(0x6f153b28266ddcfd76c,39,50),(0x4dffa4b0ea33b3f17c0,39,57),(0x90cbdd1334eb61fc98a,39,58),(0x54eaeade13befc98ed6,40,45),(0x7969bbead3c94d02885,40,49),(0xba3843cd44225153e0f,40,50),(0x85baf815ff3cb9197d2,40,55),(0x79c22f132828f777521,42,53),(0x2c17812aa9e30523ea84,43,43),(0x4cf34552d9ead003a21a,47,47),(0x27aacda355b42a82209,51,53),(0x5057d611f80506481c58,51,57),(0x1d4afe0a00269f099657,52,53),(0x44622894102f7b221695,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6491

namespace W113Vega13.C00.N6493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4c540b65fbc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xfe24abc2b4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x4cff3a1adc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xe9d8fa0c90a,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201370209020306]⟩,⟨2,0xf10e667d26,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380203040137020904]⟩,⟨2,0x3113ad913ec,0x101101210000,[.raw 2 0x375ddff 14 0x133012c012b0601370203020006]⟩,⟨2,0x74f37893c70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x33a94958ea0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x5f5305c6608,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x260d3c0e384,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x847577120a4,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201350203020206]⟩,⟨2,0x383d545a68,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0x324d275ba08,0x1001010120110,[.raw 2 0x1f777d7 14 0x137012e012b0209080138020304]⟩,⟨2,0xce4653f9c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6493.length) := [(0x3eb7eb4fec,2,39),(0x3d20582acdc,3,25),(0x377c49c18980,3,33),(0x6151127fafc,3,40),(0x8c463c92fe,3,41),(0x19324b16d80c,3,45),(0xba6d704246a2,3,56),(0x62cd4243b1c,9,39),(0x9fac49b12c,13,43),(0x70b65969e8,14,14),(0x5425e866370,14,31),(0xc2b4b88dd8,14,33),(0x452c2d033e2,14,43),(0x5bfbef0a798,14,49),(0x12b1419c52c,16,46),(0x209023af04a,16,47),(0x68420f55ed8,18,24),(0x40caf51c40,22,38),(0xf35b3f7d28,22,39),(0x1e5b9aa98c6,22,47),(0x82fba7c0f64,22,49),(0x133a939dcb74,22,55),(0x5fcd4bb61e8,24,25),(0xd883626b08,24,31),(0xb60cac6c2e0,24,35),(0x236c54042958,24,36),(0xef9ef9156c,24,39),(0x5f18acf22dc,24,43),(0x59be291ab80,24,45),(0x14de53f32960,24,49),(0x58fe9883f28,24,51),(0x1c6023e7d660,24,52),(0x46852a96668,24,54),(0x237b7e00dcc4,26,43),(0x43d1b61ecc,29,38),(0x5a1bcf950,29,39),(0x9c82d423d04,29,53),(0x2616e3b4300,29,56),(0x3422108ba68,31,44),(0x17902e39ba7c,31,53),(0x1ddd5562f8cc,31,55),(0x24b135ff8e8e,32,43),(0x6981014b780,32,51),(0x2ff663621e78,32,52),(0x17fee7c23320,33,44),(0x97114c53f80,33,47),(0x2a5310db3e8,35,36),(0x1376f803a796,35,43),(0xe29300ad40,35,48),(0x86e82d279358,35,51),(0x12b1419c52c,38,43),(0x27f04a4e6d0,43,43),(0x1e159172089d,43,44),(0x1d294d084614,43,49),(0x3c2958a6933f,43,53),(0x15a373a38c21,43,55),(0x39a6734d262a,44,46),(0x230df966ef66,44,49),(0x194f65b3bb54,44,56),(0x1d110e50850c,45,45),(0x2d9401616da0,45,46),(0x4c58d046418a,45,56),(0x16b7f64a3be7,47,47),(0x146313dd08c1,47,50),(0x5c839c5cb300,47,52),(0x28f019ce5cb1,47,53),(0x8981022d750,49,49),(0x2a4bf2f23f6,50,51),(0xc7bef4d112,50,52),(0x77c9bde71b6c,51,53),(0x810ca603596,51,55),(0x10e203580462,52,53),(0x34b0372c14da,52,55),(0x3576f76896c6,53,54),(0xb661daf6660,54,55),(0x15aefa738606,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b2b66e1878,![0,4,0,0,2,-1,-2,2,-1,-3,-2,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t6493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6493

namespace W113Vega13.C00.N6494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb5853965d275d4997e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2728cd9020714002d8,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0228370a3605351e342d30372c0128021f021e061c141912160e1501821b]⟩,⟨2,0xfa0ac800821a0f066c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x336358eeda5c86a06e,0x1001010201110,[.raw 2 0x1f77f57 23 0x13802053605350a3405310a2d052b0420041c02191413]⟩,⟨2,0xa250c4e06311e123fc,0x1001010101120,[.raw 2 0x1f7775f 27 0x13802053619350f34142d052b0a230821041f061d02190a033217]⟩,⟨2,0x356ae566655c83c2ac,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x1c637489a2221008a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0x86f5dd3a31f4ab4c20,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x12339ecf9c3a5467ca8,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d0205380a35042102200218020e0a030f0f]⟩,⟨2,0xc05ff5a6f2459a4148,0x110101010021,[.raw 2 0x35dddfd 27 0x53619350f34142d052b0a230821041f061d02190a033217013802]⟩,⟨2,0x27810579728da9f76e,0x110101210001,[.raw 2 0x35dddfd 23 0x53605350a3405310a2d052b0420041c02191413013802]⟩,⟨2,0x7e8e74929edef12ca,0x110101021110,[.raw 2 0x35ddf57 19 0x5380a35042102200218020e0a030f0f012d02]⟩,⟨2,0x5786fdea7bf47abc,0x101101210001,[.raw 2 0x375ddfd 16 0x1360130012f012c012b0a0137020304]⟩,⟨2,0x2972fbb44bd119c5f8,0x1101001010021,[.raw 2 0x177ddfd 12 0x12f02013801360135020308]⟩,⟨2,0x61cd07ee80a55b76ce,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6494.length) := [(0x1945e5047a3ba11ae60,3,14),(0x6c9805ef53457f69e8,3,23),(0x6187db129002f3e02d8,3,26),(0xbdeb0aa29dcf4adbe8,3,33),(0x41ac78e51773af647e,3,38),(0x2622916983769c8cda,3,40),(0xbdce51efd4191bf8bc,14,31),(0x150283665c3225b568,14,44),(0x57750586d695e36678,14,54),(0x8e8245c7659ef2996a,17,43),(0x2fa276ca1c441a7fe8,18,24),(0xccc89e34317af7c2ae,18,53),(0x4af5761634accf30c,22,38),(0x1314bf8cbf667899f36,22,49),(0x2c7a0fe69587039bb6,22,55),(0x32c0be97106651e702,23,45),(0x2adcb203f007225ad8,24,25),(0x609dde0d61c1f121da0,24,35),(0x274e5ac9658b65b9948,24,36),(0x36e87436bb5b1c9d6,24,40),(0x138063ec15950258080,24,43),(0x2e99ba6b9da9a44c6d8,24,44),(0x2f761ad3150322b327c,24,45),(0x40cc7135ded8490c8e6,24,52),(0x22d3abd3a57c4088a9a,24,54),(0x8270474cb5dacd2b22,25,43),(0x195f025b8a0a820bc60,26,43),(0x8cf88b49ed155040c6,26,52),(0xdc1dbaddf6f63814a,29,38),(0x898bc913aa10cbb1e,29,40),(0x14b3b9cb228af4e9450,29,46),(0xeb2c838c1c305e93d0,29,51),(0xc880eb0ffdaf40cb84,29,52),(0x1a2b0bbde5f53c0f052,29,53),(0x228336ebbf213b92c0,31,45),(0x26839e61d40b768e1c0,32,43),(0x2b74e8204fe4be6fae0,32,48),(0x102d7e8c9457037bdb8,32,51),(0x39201a414e1ad153752,32,52),(0xdde01ec3e527b3e73e,32,54),(0xade4344725c79e7aa,33,40),(0x8803cc721ac315f330,33,43),(0x133b78b483810ea182c,33,44),(0x1a82fd6fc2e6b6f1846,33,52),(0x25c9f7a2d06b2394dac,35,48),(0x19de653a71fc4c8821e,35,50),(0x7b016b627b52a7327c,36,45),(0x785779975902bc2f528,36,50),(0xf56855451db995f86,38,45),(0xd1dc0b2cc840ca5f5,39,50),(0x252d527aa0fbd1c1e7,40,45),(0x613f9af636645bfbe,40,50),(0x1f0ba7a6cf962883a25,43,43),(0x2959802aae3808308d8,43,50),(0xa1e17b73ffd853a24b,43,53),(0x23486218eea72d23ef2,43,55),(0x3270e89b20a485f3040,44,54),(0x40f513a97b7603a5d0b,45,46),(0x2183b7361f87b6bdf61,45,52),(0x12362907ef2355a1744,45,53),(0x249ee351ded1bffc775,46,52),(0x1c78da9e5d87a9e5a23,47,47),(0x286c340c7b6dc6dbeb4,47,52),(0x438c57dc2e88eacad55,47,53),(0x40980d127c63d358600,48,50),(0x452e5a3f37ac6eb7354,48,56),(0x169f0eb42a5aa66df26,49,54),(0x3f6b17bdcb9b4f0d9d6,50,52),(0x337fad1b1a6ea7ab819,50,56),(0x68246c5971f73c130bd,51,56),(0x43201ca33b3aa15022d,53,54),(0x10173224a1a941dc91f,54,55),(0x292eb9b9983f490d764,55,56),(0x25dbd67df35c8a9ba57,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ae417281eab34ea0,![0,2,24,0,-12,18,-8,-15,-31,-21,8,7,40]),(0xa8125ff356f632ce94,![2,-3,-3,0,4,1,0,0,-1,0,-1,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t6494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6494

namespace W113Vega13.C00.N6497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,87624,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b266,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,37950,0x110101010021,[.raw 2 0x35dddfd 14 0x1360132012c0224080137020304]⟩,⟨2,18536,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360132012c022402030a013702]⟩,⟨2,89717,0x1001011020011,[.raw 2 0x1f75ff5 10 0x12e020132012c012b06]⟩,⟨2,70238,0x101001020011,[.raw 2 0x377dff5 8 0x136020132020704]⟩,⟨2,90674,0x101001010021,[.raw 2 0x377ddfd 14 0x1360201370132012c022402030a]⟩,⟨2,0x2b1b1,0x1001010100120,[.raw 2 0x1f777df 14 0x1370201360132012c022402030a]⟩,⟨2,62938,0x1001010101120,[.raw 2 0x1f7775f 14 0x13702030401360132012c022408]⟩,⟨2,93759,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,95261,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6497.length) := [(19266,0,0),(37800,0,1),(38076,0,2),(38310,0,3),(38685,0,4),(38121,0,5),(38346,0,6),(38735,0,7),(38518,0,8),(38471,0,9),(38559,0,10),(38283,0,11),(38106,0,12),(19505,1,1),(38712,1,2),(38320,1,3),(38077,1,4),(38907,1,5),(38280,1,6),(37149,1,7),(38201,1,8),(37972,1,9),(37741,1,10),(38533,1,11),(38728,1,12),(19291,2,2),(38446,2,3),(38169,2,4),(38695,2,5),(38216,2,6),(37715,2,7),(38153,2,8),(38224,2,9),(37991,2,10),(38367,2,11),(38588,2,12),(19422,3,3),(38289,3,4),(38381,3,5),(38256,3,6),(38365,3,7),(38160,3,8),(38469,3,9),(38363,3,10),(38279,3,11),(38370,3,12),(0x275ac8,3,24),(0x22c554,3,36),(0xe3f4f,3,45),(0x20e7b6,3,46),(0xac1e6,3,50),(0x42b14e,3,52),(0x2d65cf,3,54),(19115,4,4),(38002,4,5),(38361,4,6),(39248,4,7),(38374,4,8),(38529,4,9),(38796,4,10),(38166,4,11),(38187,4,12),(19256,5,5),(38315,5,6),(37914,5,7),(38183,5,8),(38142,5,9),(38110,5,10),(38352,5,11),(38535,5,12),(19192,6,6),(38341,6,7),(38391,6,8),(38364,6,9),(38335,6,10),(38381,6,11),(38320,6,12),(0x34644,6,43),(19519,7,7),(38653,7,8),(38724,7,9),(38712,7,10),(38256,7,11),(37799,7,12),(0x866d6,7,52),(0x6a8e3,7,54),(19220,8,8),(38393,8,9),(38469,8,10),(38312,8,11),(38203,8,12),(19233,9,9),(38546,9,10),(38265,9,11),(38176,9,12),(19263,10,10),(38302,10,11),(38067,10,12),(19196,11,11),(38405,11,12),(19256,12,12),(63953,15,52),(54119,17,36),(0x25033,20,45),(0x4257a,20,51),(0x4ae70,22,36),(2424,22,38),(8066,22,39),(2671,22,40),(0x11ea54,24,35),(0x1486e8,24,36),(0x405f6,24,44),(0x6b56d,24,45),(83741,28,36),(0x616cf,29,36),(3599,29,40),(52738,29,46),(0x309d3,31,44),(55233,31,45),(83367,31,49),(1817,32,32),(715,32,51),(96420,32,53),(0x8f5f0,33,36),(0x772d8,34,46),(0x7bb88,34,53),(0x1b9498,35,43),(0x12ee64,35,50),(0x113b58,35,51),(0x2bbeca,35,53),(0x877cd,35,54),(59400,36,38),(34316,36,39),(0x1d2c9c,36,43),(0x2664f,36,50),(0x2e6951,36,53),(0xd6e6b,36,54),(6656,38,50),(17636,39,50),(8278,39,54),(56547,40,50),(35378,40,54),(32828,43,46),(0x696cd,43,49),(4465,43,50),(0x74db2,43,51),(0x581ce,43,52),(0x61804,43,53),(0x85458,44,46),(0xd36fc,44,53),(0xf863a,44,54),(0xc88ad,45,46),(0x6ff30,45,52),(61586,45,53),(89790,45,55),(0xd58ec,46,52),(0x109860,46,54),(0x29558,48,51),(24203,49,49),(0x311d6,49,52),(0xc96f6,50,52),(0xf1922,50,53),(0xe19a2,50,54),(0x25269,51,51),(0x20faa,51,55),(5958,52,55),(0xc1aae,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62030,![1,-1,1,0,2,-3,-2,0,-2,-2,0,3,4]),(1148,![18,-37,-19,0,21,-19,1,40,10,13,20,-6,-17]),(2557,![8,28,24,-4,-39,-18,4,40,-7,-10,19,-10,3]),(6367,![3,6,-5,-40,5,-7,6,-3,12,-10,-3,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t6497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6497

namespace W113Vega13.C00.N6499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5a20374026e97214c0514,0x1001010121000,[.raw 2 0x1f7777f 25 0x138020a361e321e31142e142b012a0a240a210a1d02183715]⟩,⟨2,0x12752b89c1ed5ac2b7f362,0x2001010111000,[.raw 2 0x3f7757f 8 0x138020134020204]⟩,⟨2,0x578836b7026c46afbe156,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a3805370a340f33142c14240a23021e0419081606150a0a2819]⟩,⟨2,0x8020cb751be410e935740,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053819351e341e2c0127020e140d550f]⟩,⟨2,0x4dccc4db2f44cd7a37f80,0x101001020011,[.raw 2 0x377dff5 31 0x1360202ac3804a63202ac31192d092901266424641f0a1d64180a1404bf17]⟩,⟨2,0x114295331aef3aca52b9aa,0x101001010012,[.raw 2 0x377ddf7 10 0x1360201350224020a06]⟩,⟨2,0x46d0aced0d35c50053d50,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206012c02]⟩,⟨2,0x618dcc484557eb1ecdc56,0x110101020011,[.raw 2 0x35ddff5 25 0xa380536053405320a311e240a230221081d19130138020204]⟩,⟨2,0x709dfeb062521ac2c1342,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x3087e938e219043843cee,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x611f15f547454310195ac,0x1001010101102,[.raw 2 0x1f7775f 23 0x135020a380536053405320a311e240a230221081d1913]⟩,⟨2,0x1f5741089280632c21092,0x1211011000011,[.raw 2 0x1d75ff5 19 0x53819351e341e2c0127020e140d550f012b02]⟩,⟨2,0x3a8aee0c7af69783ecbb6,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa3805370a340f33142c14240a23021e0419081606150a0a2819012b02]⟩,⟨2,0x4a309ff31a921d71cdeae,0x110101020111,[.raw 2 0x35ddfd5 25 0xa361e321e31142e142b012a0a240a210a1d02183715013802]⟩,⟨2,0x11d4907bd652efbd9d66,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x279113178424408c07638,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x54ee004e6971a5fb7144,0x110010201111,[.raw 2 0x35f7f55 25 0x538053705360a31052b0a231422041f041602101415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6499.length) := [(0x2aaa87ed9b7e7e32fc085e,13,52),(0x7b6535cb4f727aafbe582,13,55),(0x1915037afeb9092975dc0,14,14),(0x14d79c70326506d458c9e,14,49),(0xaeb822e8dc4bbcce7a65e,15,43),(0x70df8f9b8d710b8b049dc,15,52),(0x21a9a61eedbcd6d09c5716,15,53),(0x1564e643df3b489ee1acee,16,43),(0xd53924e3ffe7c3ebd3e6a,16,52),(0x9d9a3d9c5aab665cd2e08,17,35),(0x5780d0d07394031da429e,17,43),(0x1589ad51d2fc3a9bd7670,18,32),(0x319e9064e50047e82a384,18,50),(0x661f9f7863a14b81d7e04,19,32),(0x2894d1162726c9635f59a,19,43),(0xdc22d08977e10171ec24,20,20),(0x7af380178aa55594ce850,20,21),(0x106ac2b00991196ea6a38c,20,51),(0x7c0dc8995cbe21b177d5c,21,22),(0x16dada7ed6af3b6519e5f0,21,29),(0x902758f3f3b9e414cd4c4,21,53),(0x4a3c273ab5009622c4590,22,25),(0x767460b8a5ce4b9760450,22,30),(0x72faf5abe8f7bee4a7b68,22,31),(0x20802edc20dc9d2e52c8,22,38),(0x45102e0264a1fa2cf4094,22,46),(0xe65d493ca55d4729911da,22,49),(0x224939d8a801b932530b8,24,32),(0x3d77e033cab08efa3e83c,24,53),(0x345e3a1cd873c182e9a38,25,28),(0x9858c58fdcabea9d6eb8,25,39),(0xefe390c323e1942454444,25,48),(0x1bee3346e483ab4107ec74,25,53),(0x13f32aa3a898c17d6e5942,25,54),(0x2d596669b13c0b33bd664,25,55),(0x11958daf8a82fbfdd94262,25,56),(0x1dcf9e30f0b7ecce1f3a4,26,32),(0x515d190351ee79d8f7ff0,26,35),(0x386b67a59714e1a023496e,26,52),(0x30e448ab67cf0e4601f506,26,53),(0x46e49d696314adddedaf0,27,44),(0x14cae2c2e14cb75483b58,28,32),(0x1fd7d4c6d238f54224d314,28,36),(0xcb329c8707561248d6842,28,49),(0x120f73ce316b88c2c2682a,28,50),(0xbb17a15673ad23a3901a2,28,51),(0x3ab03a137cd449f69c5cc,29,29),(0xb643dd9678ad10292908,29,40),(0xc297edf74d3041a1e17ee,29,45),(0x4359b57501d55fe552506,29,51),(0x1c5cc879664b0d45cb46c,30,48),(0xe1004c9d8d6934eb213a8,30,53),(0x736b2cbc709ab1224ee10,31,31),(0x181cb70e237fd101f1a530,31,44),(0x7156b862d28f3a5022ef0,31,55),(0xd078ba27544fba16cc5e0,32,33),(0x573565abb60af7ae6c412,32,48),(0x16371417f680ff0b7ed880,33,35),(0x2312fb160dd828c6842d50,33,52),(0x20f8ce1b6ef464ff5338e,33,55),(0xbd27948a420ad55ca415a,33,56),(0x7bf1b50e29381e4d1dde6,36,39),(0x42a05b3e0d66985de807c,36,40),(0x1822a5b8b7ad4cec4f19b,38,50),(0x298ba9c491cb32aa2f0be,38,53),(0xc32defa5f674c969cf3,39,39),(0x106e3b0b3c8fad33eeba8,39,46),(0x40d483577afe135d6c7b3,39,49),(0x1a03e5efd42c2d5f99378,40,49),(0x17a049b358c736de3160a,40,50),(0x4ba1e65d95c4df3e1c33c,40,56),(0x41b0b62f86d6758d140e,42,43),(0xde5c67e607ac39c37f66,42,50),(0x36e9ca92c10e24fed6c70,42,51),(0x104bad5718c0374b7cbeef,49,53)]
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
theorem conclusion : AffineWireTree.Solves t6499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6499

namespace W113Vega13.C00.N6500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4e9e75995e90c66,0x101001020011,[.raw 2 0x377dff5 8 0x136020132020704]⟩,⟨2,0xc18bd7d227c2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x12d8321ddf4da4c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x44635210083586e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x74c61bbd67db6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3721c84c14ac562,0x101001010012,[.raw 2 0x377ddf7 10 0x1360201350224020a06]⟩,⟨2,0x6381ed6c691fd1e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0xb99db38c48680,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0xc6bdcc4daca6e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xd3435dc24adfea,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x6ba15bd3781eb8,0x100101010012,[.raw 2 0x37dddf7 10 0x1360224040135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6500.length) := [(0x47782534a8f4d8c,3,17),(0x2f4db9549cd2880,3,39),(0x7eef4b238d70336,13,55),(0x246b9055720dd8,14,31),(0x1a16826c770082a,14,49),(0xcb29fc9ae0b4a24,14,50),(0x21f99270b0617a,14,55),(0x99459abdec2bf9c,15,53),(0x68532116d2ea78e,16,52),(0x1a860c1d20ac270,20,22),(0x14ea0ca2ec83a906,20,51),(0x6d1a63dde729e18,20,53),(0x1cce3b9a6c37442,21,55),(0xbdd98a6eeab750,22,22),(0x39038a8e99aeef8,22,24),(0x27fe35401fa0938,22,29),(0x3cbf9a589589d1c,22,44),(0x17b36b987396e78,22,50),(0x22fa9a542a0ac7c,22,54),(0x11d34e11e719024,22,55),(0x57a7cc8df0622c,24,31),(0x257b866de9f4c8c,24,32),(0x96d84cb87d71c90,24,35),(0x14653167fdcee43c,24,36),(0x6bbacf951df5cdc,24,44),(0x32fa277a0a7ea62,24,51),(0x997e6c2eb49a95e,24,53),(0x4e2f7a23d30f034,24,55),(0x80a99071ed375e,25,43),(0x1e10d116983355a,25,54),(0x282b153c0df9234,28,50),(0x31086015d88f84c,29,31),(0xdd541fc654daf4,29,36),(0x97f6dc29575a5aa,29,46),(0xcdd7177223fd28,29,48),(0x152a54184d12a36,29,50),(0x650e7988b278c08,29,51),(0x264b7af257dfb16,30,53),(0xcf791e16be32492,31,44),(0xbfa152d89028510,31,53),(0x464b1e4f97ddd06,31,54),(0x2e40f88e9121d7c,31,55),(0x65abdd9f9a47bc,32,32),(0xa1fad1ff766ed7c,32,51),(0xdd58f0e957b032,33,52),(0x5a5aa228c537498,33,53),(0x52a971a74bfcfac,33,54),(0x23ba9a569d79257c,35,35),(0x114e96854b6222,35,38),(0x29af6aaad31d0594,35,43),(0x4af3c1d393625a86,35,45),(0xeef56499334e5aa,35,48),(0x69f70d2f8bd344,36,38),(0xfc1682084e3210,36,39),(0x17e5f863452144a,36,40),(0x2d478d97510d6c1e,36,43),(0x2161982982f908,36,52),(0x116c8d1fe1efe8c,39,46),(0x1669a5644eca5d0,39,49),(0x11e422ec1eff9eb,39,50),(0x10e906eea4cd76,40,45),(0x54967403c22e53,40,50),(0x293a72d011a836,40,55),(0xd3259bb37b92ced,43,50),(0x19c2025743763752,43,52),(0x281c49f69473415,44,46),(0x4706187c6627856,45,45),(0x202370d54ab91acb,45,51),(0x5e9db101ccebc96,45,55),(0x287d738fdb918cb2,46,52),(0x2edb8c7c57580673,46,53),(0xead49a076efae4,46,54),(0x5340b29aa0583af,46,55),(0x67058cfb7dd6f7f,47,52),(0x202e355961c4fdf9,48,54),(0xe643283db3e0969,49,52),(0x2d497aaba674b97,49,53),(0xd24e483bb1dedb3,50,53),(0x2faf7d9104ea59a6,50,55),(0x141a7e91cd10a6b,51,51),(0x700375506d6cc3b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6500

namespace W113Vega13.C00.N6504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,98758,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,17649,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380134012b06012c02]⟩,⟨2,0x1e854,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,6096,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020536053405330a2c0220041904160f0f]⟩,⟨2,0x2392c,0x110101010002,[.raw 2 0x35dddff 8 0x139020135020104]⟩,⟨2,66418,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,62840,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020136012c012b06]⟩,⟨2,0x1939d,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x22efe,0x1001010101112,[.raw 2 0x1f77757 8 0x135020104013902]⟩,⟨2,72282,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104013902]⟩,⟨2,40418,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020136012c012b06]⟩,⟨2,51260,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,49360,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,17772,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6504.length) := [(2061,0,0),(2318,0,1),(2951,0,2),(2548,0,3),(3029,0,4),(1917,0,5),(1905,0,6),(3488,0,7),(2251,0,8),(1569,0,9),(1804,0,10),(2473,0,11),(2033,0,12),(1377,1,1),(2707,1,2),(2460,1,3),(2417,1,4),(2467,1,5),(2545,1,6),(2372,1,7),(2145,1,8),(2479,1,9),(2444,1,10),(2725,1,11),(2501,1,12),(0x2ee5f3,1,53),(0x133a89,1,55),(1453,2,2),(2443,2,3),(2630,2,4),(2330,2,5),(2414,2,6),(2833,2,7),(2014,2,8),(2206,2,9),(2147,2,10),(2614,2,11),(2186,2,12),(0xc2d17,2,55),(0x69f73,3,3),(2515,3,4),(2455,3,5),(2459,3,6),(2490,3,7),(2437,3,8),(2501,3,9),(2462,3,10),(2425,3,11),(2495,3,12),(0x81ace,3,32),(0x3de92,3,33),(0xa14b0,3,35),(0x14ed94,3,46),(0x10899d,3,47),(0x17cc2a,3,53),(0x4dee78,3,56),(0x64e98d,3,57),(1350,4,4),(2240,4,5),(2278,4,6),(2725,4,7),(2478,4,8),(2130,4,9),(2299,4,10),(2458,4,11),(2380,4,12),(1447,5,5),(2980,5,6),(2396,5,7),(2643,5,8),(2873,5,9),(2623,5,10),(2192,5,11),(2131,5,12),(1568,6,6),(2415,6,7),(2478,6,8),(2854,6,9),(2531,6,10),(2158,6,11),(1880,6,12),(1718,7,7),(2286,7,8),(2071,7,9),(1942,7,10),(2155,7,11),(1705,7,12),(1462,8,8),(2745,8,9),(2671,8,10),(2132,8,11),(2603,8,12),(1463,9,9),(2827,9,10),(2382,9,11),(2540,9,12),(1413,10,10),(2551,10,11),(2927,10,12),(51007,10,53),(1497,11,11),(3078,11,12),(1876,12,12),(47782,16,53),(42680,18,43),(77499,20,53),(90703,20,55),(32424,22,36),(18928,22,39),(0x188a5,22,53),(1472,22,57),(58070,23,43),(0x59ce6,24,35),(0x3153a,24,45),(37943,25,43),(0x2253e,25,51),(0x273c1,25,56),(0x40631,26,57),(0x45380,29,35),(0x27542,29,36),(15974,29,39),(0x265b5,29,46),(0x3b0ae,29,51),(0x62447,29,57),(0x1ea92,31,35),(32662,31,43),(83951,32,45),(24373,32,55),(0x191b3,33,35),(25409,33,39),(0x34868,33,45),(0x2989b,33,52),(0x9cad4,33,55),(0xabeb7,35,48),(0x29e435,35,53),(0x65141,36,43),(30473,39,55),(3105,42,43),(0x4403c,43,43),(0xa884a,43,49),(0xb8434,43,51),(2333,43,53),(0x72458,43,57),(0x14da5d,44,46),(0x3f1ab,44,49),(0x544c0,44,56),(0x639a5,45,46),(0xce648,45,50),(0x3be93,45,51),(97816,46,47),(0xaa2b0,46,52),(0xa8db6,47,47),(0xc0696,47,56),(0x73ece,47,57),(0x20b36,49,49),(0xa8c31,49,53),(29762,49,55),(36556,50,52),(26830,50,53),(0x35d39,50,57),(0x7a284,51,51),(19831,52,56),(0x719f3,53,56),(0x219444,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(535,![11,3,1,0,5,-23,-30,-13,-6,-12,4,25,40]),(1465,![15,-35,-32,0,9,-1,-17,7,40,2,7,-27,10]),(477,![40,-2,14,0,12,-10,-9,29,-10,-19,-19,-3,-18])]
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
theorem conclusion : AffineWireTree.Solves t6504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6504

namespace W113Vega13.C00.N6506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb09b5e85611b4283768,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,0x730981f6c489f54950,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380134012b06012c02]⟩,⟨2,0x194606d9a650334f5d8,0x110101210001,[.raw 2 0x35dddfd 21 0x53505340a2d052c14240a230620041d0f11013902]⟩,⟨2,0x104473577f9238c0f6c0,0x1001010201110,[.raw 2 0x1f77f57 21 0x13902053505340a2d052c14240a230620041d0f11]⟩,⟨2,0xe8a835c77f6c83c938,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12d02013a0137012c06]⟩,⟨2,0x149a405237fa10b2fab0,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x11e65311dbb0f64a1a70,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,0x927c81e9f038790b14,0x1011011020011,[.raw 2 0x1d75ff5 10 0x132012e012c06012b02]⟩,⟨2,0x810f5c7cdf9202cfbb0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x2846936a3aebb35528,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020136012c012b06]⟩,⟨2,0x852ef3015c9c006c13c,0x2110101010001,[.raw 2 0x35dddfd 10 0x13a0134012d06013902]⟩,⟨2,0xc3d8e82b05c6f39ba8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020136012c012b06]⟩,⟨2,0xed99b87a08bcac1dd4,0x1011011200011,[.raw 2 0x1d75ff5 19 0x536053405330a2c0220041904160f0f012b02]⟩,⟨2,0x4bf51a78f31c1727038,0x110121001110,[.raw 2 0x35ddf57 10 0x13a0137012c06012d02]⟩,⟨2,0x8c9015f3d2736e4030,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1071e16eaf65d70dca0,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x8a2430c352c80dc59c,0x110121010001,[.raw 2 0x35dddfd 12 0x13a012d012c022408013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6506.length) := [(0x13d22b0dd1d3c4d8e540,3,13),(0x16bde3f29a1d140ed050,3,15),(0x261cf0353db008650,3,21),(0x2c1c9d4db80bea1c3e0,3,26),(0x8ccd110dc13c87e738,3,40),(0x12dc5caac620d9ce1718,3,45),(0xd0d6f855d3e5b0dfb00,13,47),(0x16662c5d6a5623178510,13,52),(0x13d2c3e97ea6646c0b20,13,53),(0x4626f829a0e7e3c7880,15,43),(0x339592cfa825a82548,15,52),(0x1943b564031f2bc60570,18,58),(0xe6034c2a723d45dd9f0,19,43),(0xd40e01680e50b2fd9c8,20,51),(0x31caff78324895b7ff0,20,52),(0x62b2aa10ba3e5a058c0,22,24),(0x1442295383a50faeb3b0,22,54),(0x130e781a9ed804328,23,43),(0x10aeb4b2c1ac8797fe20,23,45),(0x33586e751e194833740,24,25),(0x33586e751e194833740,24,29),(0x2258797eff5a21a08f00,24,34),(0xec88ddef5c12f8608b0,24,36),(0x17c963f40450fba55530,24,55),(0xa07c3deef46c9cc3f04,25,43),(0xe1dc267102acb2ea918,25,48),(0x5dc2c4a036a1165caf8,27,36),(0xebbf3ef1b89eb239860,27,44),(0x8fc64012c6feb717734,27,52),(0x307336cc83f9a743348,28,36),(0x3a3803efc6d8892a1a00,28,58),(0xbe09eed740ca12e61a8,29,36),(0x8f4f8fd2a6ed3e3eb0,29,39),(0x9e29db20de271315b0,29,40),(0x28247fa96ae732212c40,29,51),(0xb4515125d5b08f61a20,29,54),(0x78cf51ac99375a24e98,29,55),(0x6291c106183547c3eec,30,43),(0x1265a28287b16d696890,30,51),(0xd94c60cf3d790ce5f88,30,53),(0x1fee604565e28106568,31,44),(0x10dede8f3ecb9469c070,31,52),(0x1ce69be038318e59a778,31,53),(0x91f4f33c86b21cb3dd8,31,58),(0x19a34a7b6a73e35bfd44,32,43),(0x1395a607589c27640b78,32,51),(0x2be1091ff90ffe301a0,32,58),(0x50889ce77d22c2f040,33,40),(0x9a12c5460091bf0adfc,33,43),(0x437c91347d480fb2ac6e,33,52),(0x30d350fc143be9c27d8,35,39),(0x34fd7bb19a8bc737cd8,35,48),(0x8a41cd3d339de25cbe0,36,38),(0x1da68a935e3dea2c5930,36,53),(0x3c4b7aed65690c1b4e3,38,52),(0x478c04c25e3986d79c,39,49),(0xafdcdc3d226b5c72fc,39,51),(0x2d7c8dc36273940acc,39,52),(0x89d05385eccb8806670,40,45),(0x4415a5b7d2f89ea3be4,40,58),(0x5492bf4081ef3e7bc,42,58),(0x134a53c726702c9b1280,43,55),(0x3fc030d4e0ab7bdfe1f4,44,44),(0x20ffb4368ff132c8f00,45,48),(0x18974f9973cb718234f0,46,47),(0xe9756266ca8c35348f0,46,53),(0x20ff2ae4055bd063675c,47,47),(0x1a52aecd2ccc9cf43002,47,57),(0xa4d5ae0633b9790e3e,49,52),(0x239ba45bddf35257aca0,49,58),(0xf8f2a857ab3df83edc8,50,57),(0x3e4712d6e4cefef852c,51,57),(0x61452a9b1b6fd68f822,52,57),(0x895c04f54fc5357b34d,52,58),(0x17a089355f8100796830,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6506

namespace W113Vega13.C00.N6507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,24940,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380134012b06012c02]⟩,⟨2,0x1a19c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,51045,0x1011011200011,[.raw 2 0x1d75ff5 19 0x536053405330a2c0220041904160f0f012b02]⟩,⟨2,0x39aa2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,11104,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13802012c022404]⟩,⟨2,56545,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,88854,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380134012c06012b02]⟩,⟨2,0x3a57f,0x1001010201110,[.raw 2 0x1f77f57 17 0x13902053a05340a2d0620021f021d0a0d]⟩,⟨2,0x24e53,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12d02053a0a3905340620021f021d0a0d]⟩,⟨2,5353,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,28958,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6507.length) := [(15557,0,0),(31332,0,1),(32429,0,2),(32537,0,3),(33703,0,4),(33290,0,5),(32498,0,6),(31734,0,7),(32727,0,8),(32645,0,9),(31603,0,10),(32051,0,11),(31705,0,12),(15916,1,1),(32327,1,2),(31559,1,3),(33679,1,4),(33066,1,5),(32784,1,6),(31484,1,7),(32183,1,8),(33019,1,9),(31017,1,10),(32739,1,11),(31323,1,12),(16191,2,2),(32536,2,3),(32256,2,4),(32332,2,5),(32209,2,6),(32481,2,7),(32409,2,8),(32258,2,9),(32562,2,10),(32172,2,11),(32584,2,12),(0x35ae0,2,57),(16319,3,3),(31770,3,4),(33253,3,5),(31037,3,6),(33220,3,7),(32677,3,8),(31765,3,9),(33330,3,10),(30486,3,11),(34357,3,12),(0x93f81,3,33),(88202,3,38),(0x417e9a,3,45),(0x1187f0,3,46),(0xb3aa2,3,47),(15495,4,4),(31150,4,5),(32525,4,6),(32807,4,7),(31796,4,8),(32233,4,9),(32816,4,10),(33128,4,11),(32556,4,12),(15673,5,5),(32252,5,6),(33033,5,7),(32465,5,8),(31808,5,9),(33553,5,10),(32429,5,11),(32882,5,12),(16371,6,6),(31972,6,7),(31743,6,8),(32863,6,9),(31443,6,10),(33131,6,11),(31791,6,12),(16209,7,7),(32922,7,8),(32083,7,9),(32659,7,10),(31479,7,11),(32731,7,12),(16243,8,8),(31949,8,9),(33110,8,10),(31576,8,11),(33399,8,12),(16310,9,9),(31918,9,10),(33314,9,11),(31658,9,12),(0x279f8,9,36),(16460,10,10),(30646,10,11),(33470,10,12),(16787,11,11),(31052,11,12),(16516,12,12),(12518,12,33),(0x20e58,13,53),(0x64559,14,58),(22420,15,51),(61714,20,51),(0x18bdf,22,52),(0x66317,22,54),(0x330ef,24,35),(0x10d865,24,36),(6771,24,51),(0xd251b,24,58),(0x23fd8,29,35),(0xb9605,29,36),(62462,29,45),(0x6da74,29,46),(59479,29,48),(0x5b936,29,51),(0x26735,29,54),(0x3d87e,29,58),(55224,31,54),(12856,31,57),(0x40f43,32,48),(0x405c1,32,51),(0x5b8c0,32,53),(0x1cb38,32,54),(0x18ed8,33,43),(0x2a093,33,52),(0x66029,33,54),(0x20ad1,33,57),(0x4abf1,35,52),(30078,36,39),(0xee3f5,36,43),(0x19ba87,36,50),(0x1df801,36,53),(4486,40,50),(184,40,53),(0x93225,43,43),(0x82786,43,48),(0x12d380,43,50),(0x5731f,43,51),(0x2c1e5,43,53),(0x4a3c0,44,51),(0x5384e,44,53),(0xcfcc7,45,45),(0x81c75,45,48),(0xd8476,45,50),(0x6fbd3,45,53),(0x4cdb9,46,47),(0x7397b,46,48),(0xd55e1,46,50),(0xa9c77,46,52),(0xf7bd1,46,53),(0x6480d,46,57),(0x1c941,47,47),(0x6e693,47,52),(0x4e981,47,53),(0xb4a40,48,50),(57744,49,51),(0x80879,49,52),(0x4a941,49,53),(0x31e93,49,57),(62576,51,56),(0x8f73e,51,57),(0x1124cc,52,56),(0x49145,52,57),(0x1e822,55,57),(0x155745,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46006,![2,-3,-2,1,3,0,-2,-1,-3,-1,1,4,2]),(0x19fec,![4,-4,0,0,-2,1,1,0,1,1,-1,0,-2]),(41269,![2,2,-1,1,2,-1,-2,-1,3,-3,-4,0,1]),(71,![38,33,-3,-2,-40,-33,0,17,-10,-9,23,14,13]),(455,![8,-3,0,-40,-6,18,-16,5,-14,5,-11,-15,24]),(375,![2,21,-5,-38,9,-13,24,-19,-20,20,-34,40,-36])]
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
theorem conclusion : AffineWireTree.Solves t6507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6507

namespace W113Vega13.C00.N6509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4b5406dd7723583a4,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013602]⟩,⟨2,0x75341344959279a42,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x3ba4c8a3793d0e44c,0x111001020011,[.raw 2 0x357dff5 10 0x139020136012e012b06]⟩,⟨2,0x8686e0ab6aff16a6a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c533472bae3ca46e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,0x589d7c7fcd17378a0,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x15381c1441d583db6,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020136012c012b06]⟩,⟨2,0xde93dc089cda48ca,0x1001010110102,[.raw 2 0x1f775df 10 0x12d0202040138020304]⟩,⟨2,0x960ae1fbdb9c37e4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020136012c012b06]⟩,⟨2,0x1a55ce9b4571ce222,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8cecb825ca6a5d709,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020206]⟩,⟨2,0x14b3996e54bac6b53,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020204]⟩,⟨2,0x28d4367f507bb25c0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020206012d02]⟩,⟨2,0x1adb4485ce927a75a,0x110101001012,[.raw 2 0x35ddf77 10 0x138020304012d020204]⟩,⟨2,0x2de912e3a4f8fa3a0,0x100201010011,[.raw 2 0x37fddf5 12 0x138012e012b060136020904]⟩,⟨2,0x16a993f18173a0fa7,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x3b60d042b96d90745,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x2f9e463daed9ebf26,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6509.length) := [(0x1eec2bccec70b8c22e,3,13),(0x1cbfb691f3d1103d46,3,15),(0x27e23a09ec8b6b1118,3,33),(0x3d0a17406df851b3c,3,38),(0x3f290bf2cff266e60,3,40),(0xddf713d79934317c,13,45),(0xf372176e52112aae0,13,47),(0x120d8ca5d7dd44701c,13,53),(0xa92cf74c3f90e5e18,13,56),(0x6f81dcff55d1c7066,14,49),(0x2bcb3bfe1ea242490,15,47),(0x76166a5a5bb115b22,15,50),(0x777cfb493d9a553fa,16,50),(0xa8db45f9cdd1744d8,17,43),(0x73723c44311720996,18,43),(0x1013fbbc2d78bbd98,20,22),(0x4a73c6c50e94d6730,20,35),(0x10fccf9447087912d6,20,51),(0x3386742d530a9a5e8,21,57),(0x6bc2d49e1389d914,22,39),(0x8e3cfe6d7132aaa6,24,39),(0x1794238d354c6a911c,24,48),(0x2034132da41771a534,24,53),(0x21bce7cb5e1b47f0a8,24,56),(0x176360eba0d2f03dd8,25,34),(0xba320107bf3ea2c18,25,35),(0xd170005e1f4381116,25,43),(0x5e3d7236c5233994,25,45),(0xacef97b7f74e74d60,25,48),(0x4978fffb304b1b0b0,25,51),(0x126e14bfa2393bee78,25,56),(0xc446bdc61409a06ac,25,57),(0x2e0e47b7e564c3084,26,35),(0x69df852b84f10ee00,26,53),(0x6c84bb2c120f60348,28,35),(0x39880af55dde14ec6,28,57),(0x6fbe3a42b0a9cc4e8,29,35),(0x7f8bab23bff0faa48,29,51),(0x9a24fc10057cac060,29,56),(0xb4ad024d5157fc3fa,30,53),(0x108e01e751aed39ce4,31,56),(0x1bca63a37f826dcff6,32,43),(0x172ebe13b2887a68d4,32,45),(0x22952d474bf776f74,32,51),(0xf1ab9cbbbe8af22b2,32,56),(0x673a45cdfc5f5aa8,32,57),(0x708ed60bfe4b148b8,33,47),(0xc84fa9a057045beba,33,53),(0x1ea69d60761c267212,33,56),(0x1647ca1a7101a2b34,35,41),(0x81b8605de1083b466,35,50),(0xc7b521e38afee4e60,35,51),(0x26dbba84db3a037e2,39,46),(0x35fa38e7e12133bb1,39,49),(0xbf1b46b0369a51b1,39,55),(0x26f653bde018da99c,40,46),(0xaa443fd946ea678,40,49),(0x1b57848255708b6bb,40,50),(0x2392a1e8f2e1c502fa,43,52),(0x1a9380e08d543171fd,43,55),(0x3bc3cf09ee38694e44,45,45),(0x17e35cbbd15c8b6e15,46,47),(0x20d936762b639229f5,46,53),(0xd7cbe6c82ea5bf6b3,46,56),(0x25f158aac1ca469ded,47,47),(0xc84c13f32c603950f,47,49),(0x16e65e0522612281eb,47,50),(0x3d3cc58bd3abbcbbd3,48,57),(0xb2d46873a5f23932c,49,52),(0x24a716bff9d9e0ffdb,49,53),(0x37c23ef07397ea2c5,50,50),(0x94137d6173ba25008,50,52),(0x1ec8e98a0bf35ab77f,51,51),(0x323270950ed7bbde9c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6509

namespace W113Vega13.C00.N6510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x16b06693d6b43e1a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x44cf6c838a2320e,0x111021000011,[.raw 2 0x357dff5 15 0x12c0201390132012e012b0207020b]⟩,⟨2,0x2e7d9859bc90e90,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x4f11a3f2cb2523a,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x5a179907cec363a,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1390132012e012b0207020b012c02]⟩,⟨2,0x1352013c5569d9cc,0x110201010011,[.raw 2 0x35fddf5 10 0x1380204040139020904]⟩,⟨2,0x89b92484839635c,0x2000110101100,[.raw 2 0x3fd775f 10 0x139020132012f012c06]⟩,⟨2,0xf0249e262f66e34,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380203020206]⟩,⟨2,0x2bc6fc791da1aca,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4f1ef36f60d318,0x1011011200011,[.raw 2 0x1d75ff5 31 0x2d3814360a3319320a302d2c0128012714231c1912160e15040d7d1b012b02]⟩,⟨2,0x455d3960365674e,0x1001010110102,[.raw 2 0x1f775df 10 0x12d0202040138020304]⟩,⟨2,0x36aa09d299650fe,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138020204]⟩,⟨2,0x8376a729a92994,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x9fc76479a8dd7ba,0x1001210101100,[.raw 2 0x1f7775f 10 0x1390209040138020404]⟩,⟨2,0x5d8636ef21ff71a,0x1001010101102,[.raw 2 0x1f7775f 8 0x135020138020404]⟩,⟨2,0x1112da121270ad2,0x110101001012,[.raw 2 0x35ddf77 10 0x138020304012d020204]⟩,⟨2,0x56735be47a9aff8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x1ae4076efea74a,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x13a470cd4eebc08,0x1001011200011,[.raw 2 0x1f75ff5 23 0x138013701350133012e012c0223020f0132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6510.length) := [(0x73163ff49b8888e0,3,13),(0xd01304b64ed0128,3,18),(0x51597b9e8015938,3,26),(0x8309af2f9b39103c,3,33),(0x1a89022a4524b52,3,39),(0x4b75750c3c3f9aa,3,40),(0x19857ec4cc4da56,3,41),(0x77229640eab05328,4,53),(0x55968b670218b74,9,39),(0xd3cc883b8243d0,13,45),(0x1c3b69f2d1ccb548,13,47),(0x3a0dbe8f655cf922,13,53),(0x75f72d11142ccd0,13,56),(0xee0fb0f18acdc78,13,57),(0x1318a3f70ab8b5c,14,39),(0x2906e92367b3de88,14,49),(0xb189701f381f024,14,57),(0x7a8fe9ed91241bc,15,43),(0xbedd661e047d1e8,15,50),(0xbc63ab3066d35c4,18,46),(0x49ea9b4b3b34868,18,50),(0x29d1ac672d755c88,19,35),(0x179fc9002bc68f94,20,35),(0x27887fbc0fd5ab0,22,22),(0xe577524de5c88d8,22,32),(0x22e9d403cff151fe,22,57),(0x319593b54f5b87a4,23,35),(0xf8009ce67c7622,24,39),(0x115b7ff59cae5aa,24,44),(0x2e099df9310dccf8,24,48),(0x13fb638153fff824,24,51),(0x4b0d964471f51294,24,53),(0x4a646eda15420b46,24,56),(0x357a33da27181944,24,57),(0x9da73f8ab5122e0,25,29),(0x3041eaedd81166c4,25,35),(0x12f8eba503d42caa,25,43),(0x2c6e1496014d080,25,50),(0x2fda982d0fa64ecc,26,35),(0x7ce17dac1f6b330,26,43),(0x8311392ad4953cc,26,50),(0x7408ed9506fb8aa,26,53),(0xfca4296972ff07c,26,57),(0x119f2d637bc8d888,28,35),(0x9e7eddeba2003fa,28,46),(0x4c2566e6d05d414,29,44),(0x32d586f1efcd8942,29,45),(0x1977f4cef904d10e,29,51),(0xa5a26a1a459de6a,29,56),(0x944a1c6436bdc,32,39),(0x3b2991534bf1e052,32,43),(0x1dad50e6c96df364,32,51),(0x82842a5ad054126,32,53),(0x1942990379c0b478,32,57),(0x1add268151fea376,33,47),(0x67f0a8108d3b7b32,33,56),(0x1055735e54cdc2a2,35,50),(0x12606ab39f7b8b,39,46),(0xac09ea861ce7ac,40,50),(0x2f7d4b92c0c74863,43,43),(0x3c3834745dde87fb,43,45),(0xd35f755b5362113,44,51),(0x1fde944983cbb32b,45,50),(0x6a7c95365a49e2d,46,47),(0x7d0397387108833,46,53),(0x2febc851a0bff5d8,47,47),(0x21aaf28d77872d82,47,50),(0xc1823cc9bea935e,49,50),(0x3c3834745dde87fb,49,53),(0x104fa26e2d19ecc,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6510

namespace W113Vega13.C00.N6512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x188b9c08ae630d0e1e,0x121001010011,[.raw 2 0x377ddf5 8 0x137020104013602]⟩,⟨2,0x757935d9eb76d2164,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x28c340bc2369d92cdc,0x110101010002,[.raw 2 0x35dddff 10 0x1370224040135020104]⟩,⟨2,0x4c26383cc2300d982,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020136012c012b06]⟩,⟨2,0x1907efcce9078f1dfa,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020136012f012c06]⟩,⟨2,0xd3e3382032fe98e2e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,0x439649b7d40513b6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013102]⟩,⟨2,0xcfe4c197fd7da4e18,0x1001010101112,[.raw 2 0x1f77757 10 0x1350201040137022404]⟩,⟨2,0xa36e5fa029db351b2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0x69d4b414eb595c0c0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020136012c012b06]⟩,⟨2,0x818b467eb496f2b40,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x540f76ee0fd372af4,0x110012001111,[.raw 2 0x35f7f55 10 0x1380136013106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6512.length) := [(0xa000724de1a5f4974,1,39),(0x63fcd5d379df20e226,1,53),(0x6f912d2b1492cf5756,4,53),(0xf8ac72676da0b7984,13,47),(0x105838d05ddf997af6,13,52),(0x236a0c5c9bdec86d72,13,53),(0x101fdf8c8583f7f27a,13,56),(0xa41970cfc7d44f19c,14,46),(0x10a25c7f671cd96298,14,49),(0x8b6151103956973cf8,15,36),(0x101df781e6840e60a2,15,43),(0x27d3f87d506b17c82,15,45),(0x97e9e503f720307e6,15,46),(0xf817c2de143a5bfe0,15,52),(0x9fd598b47b42d2002,16,55),(0xdf00f31ff966b603c,17,43),(0x1ef1dcc73ecd01c3fc,19,56),(0x147bdcb81dc76a5cac,20,49),(0x3ba6c39319ec92f2a4,20,51),(0x471e3f4156261e728,20,52),(0xe5681160e5f4a87d8,20,53),(0xd0fea0590824fe2ea,20,55),(0x2743976d49d4c6d51c,21,56),(0x3255f4a2f1f5b87390,22,35),(0x20cc0b6338ea16d78,22,39),(0x2f77ec5a6a2219da0,22,44),(0xcd6124ab8d083820e,22,49),(0x1dd3c172cc9f525012,24,45),(0x73362209a1b777d0c,24,49),(0x1294d5b7f4408cf60e,24,52),(0xa048cc96a3ddfa1d8,25,32),(0x2fafe74251a08ef4a4,25,43),(0x30942c4c9019cbed00,25,51),(0xdafe74be36071317e,25,53),(0x491eca1ed23b3227c,26,35),(0x24bb21906ead602658,26,36),(0x25e494bf2d5d66b5d2,26,49),(0x1384a659dd7bdf37fc,26,53),(0x44a5655c38f1e5a5a8,26,56),(0x7bec5b07b8247bcb2,28,56),(0x5e97b7b701f5953060,29,36),(0x2e89baf55c0940344,29,44),(0x7017731e2a27eeff6a,29,51),(0x20489c34fabbd6348c,29,55),(0x172bae61267c5e28e8,30,36),(0x12e8efc8e44b2b2346,30,51),(0x312d6697c3c7969fa0,30,53),(0x255263ebf51664b5fe,31,44),(0x4313b81d2539dfcca0,32,36),(0x4620269e604293d672,32,43),(0x2edc62390350842eee,32,51),(0x95559ba4b9d7fde14,32,53),(0xdd744fac099a20f48,33,35),(0x5eeb823d453d7af88c,33,36),(0x36cba2fc8e91b21a62,33,44),(0x4193d92e0fa721a64,33,45),(0x2481bdc6a3520c8d28,33,56),(0xf90f0220694f69af9e,35,53),(0x494dc11f4db08fb8c,36,40),(0x3f1f80804e5122326,36,41),(0x7f96f7d9caf3ae399,38,56),(0x62ec2dbc79ba1bf05,39,49),(0x7436433fa0d0937a5,39,50),(0x234d959c65fb31219,40,46),(0x12d2c49008551f2d6,40,50),(0x3659f3b8d30d44319,40,55),(0x1d408d29a658dc71e,40,56),(0x34a2a3bbfacd4140,41,56),(0x4e6410899f245642b,42,49),(0x341f75f389d028a147,43,47),(0x3b02b2ee053c71e9ac,43,50),(0x387c70e8c4ca9a3772,45,45),(0x2503f400ae7f026147,45,46),(0x115ce41991279d9c74,45,50),(0x3b3691a00eb7f83b80,46,46),(0x549e1baed7fc7da401,47,47),(0x8e2198b7f5b697863,49,52),(0x81b2ce3280b9762dc9,50,52),(0x1037d5d599ee83b1455,50,53),(0x4ae8f7a8b49a2e324,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6512

namespace W113Vega13.C00.N6514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x23a0a74dc520d52380326,0x1001010121000,[.raw 2 0x1f7777f 17 0x139020538052b0421021d0219020e0a0d]⟩,⟨2,0x1297af0cfd0cfc6aa32d8,0x1001020111000,[.raw 2 0x1f7f57f 25 0x1390219382331192e192b012a012914240a21141f0e1b7815]⟩,⟨2,0x237faed9388136b14c9b0,0x110101020011,[.raw 2 0x35ddff5 12 0x13702240201060139020204]⟩,⟨2,0x26726f7809ec46b771ec,0x110101020001,[.raw 2 0x35ddffd 12 0x13702240401390202020106]⟩,⟨2,0x263896ecb0a6f9b0e5b8a,0x110101010002,[.raw 2 0x35dddff 10 0x1370224040135020104]⟩,⟨2,0x3a7f8f13137c6877e67fa,0x1001010101112,[.raw 2 0x1f77757 10 0x1350201040137022404]⟩,⟨2,0x13d529efe942465846722,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,0x36be02497999d115bc68a,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053919351e341e2c0127020e140d550f]⟩,⟨2,0x135a6dff9072350aa17e4,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b020536053405330a2c0220041904160f0f]⟩,⟨2,0x1cb3b9ab7f593f6a9120a,0x1001010121010,[.raw 2 0x1f77777 12 0x13902010401370224020206]⟩,⟨2,0x21f02f3a862a2a1f9f75c,0x1001010101102,[.raw 2 0x1f7775f 10 0x1350201370224020106]⟩,⟨2,0x2f1ae0375fbd27584e1bc,0x2001010111000,[.raw 2 0x3f7757f 8 0x139020134020204]⟩,⟨2,0xce03c5219efbb1fa0c8a,0x110101020111,[.raw 2 0x35ddfd5 17 0x538052b0421021d0219020e0a0d013902]⟩,⟨2,0x13ced1275896a822390d2,0x110121000111,[.raw 2 0x35ddfd5 25 0x19382331192e192b012a012914240a21141f0e1b7815013902]⟩,⟨2,0x3bf7990eb4935e313e3de,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x9670665485a90d179e60,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x12e020136012c012b06]⟩,⟨2,0xc58be7ee56ad2230f40a,0x121001011011,[.raw 2 0x377dd75 10 0x1370203020106013802]⟩,⟨2,0x27056300f2d9963d95a62,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x133020131020304]⟩,⟨2,0x60766f5540786d13c722,0x2110101000111,[.raw 2 0x35ddfd5 8 0x134020204013902]⟩,⟨2,0x234bce3af76924a5f69d0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xd6844a79b2a2c133c2ba,0x1020110100100,[.raw 2 0x1fd77df 10 0x1380201370203020106]⟩,⟨2,0x99692c624d39421eefce,0x210110100100,[.raw 2 0x3dd77df 12 0x138012c012b06012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6514.length) := [(0x3b22b23ee099a56ca3c3e,1,39),(0x4b907c179e9557ba8ff6,1,42),(0x21256486f5b164e8a7942,13,47),(0x82b981c9386c1b2b4762c,13,52),(0x9295df269d848786bdd7c,14,47),(0x4842ea7e025394420161a,15,43),(0x9b90e55ab531754b96e74,15,53),(0x152da236a4cef86ce579c,16,33),(0x5b56a96fa5e192b31dc2,16,43),(0x11decec8b7c196b90f626,16,47),(0x32e1c268d24c617724e3c,16,53),(0x7ffbe8f293dca77650d3a,17,43),(0x19d0e17f8579269459150,18,25),(0x17a69ff4d340c6e9b47f0,18,32),(0xd7ab786dd8779efe1d72,18,49),(0x7f5f3fdb4c585b9567db0,18,50),(0x11080a45c2ed00a50c756,19,47),(0x158b5fd0024d58c64cf0f6,20,56),(0xdb2fac410bb9c803dac8,21,22),(0x132b05ce1d272da316ee,21,39),(0xc2febdc288c55a4b72fa2,21,53),(0x4bda9f0e51006d16f41a2,22,49),(0x4d6598ec6ebd680d2d94,23,35),(0xd74a1b793c47ba5036af2,23,57),(0x1150fb00cfc150982bed14,24,35),(0x2de57865358b331db4148,25,29),(0xe415edd97da69b80240,25,39),(0x324d5dca00ad020229ed8,25,48),(0x51353563764296d816ab6,25,53),(0x1055ea0fc19621712eb734,26,35),(0x3fd78a3901d5ad8780dc,26,39),(0x88f30a2ea28e74634e6ac,26,47),(0x97936d8f66d13e0e00c38,27,44),(0x1b1e25f2a07ff2390e0c2,27,49),(0xd4a69c842cde6bbeec,28,32),(0x125764afb2e0f53b920f8,28,49),(0x16a14b225b59b64f887e,28,56),(0x16e31e46775615f2c9c14,29,29),(0x23d7752f680dfaf4a3be,29,39),(0x56beb4c983ada10f194,29,42),(0x1c8226bd046619c0c1cfc,29,49),(0xd7ded3ac692e18856f858,29,51),(0x455720d3426d6bd300d46,29,52),(0x6ed0909b5837da9ea55f4,29,55),(0x78158494fe5451442c0c6,29,56),(0x25d4e316b42998212f54,30,31),(0x14322bd6cec7e7c69fdc0,30,33),(0x6549187813f59c93384c8,30,53),(0x706c759750aee5f60d3c,31,31),(0x18fd9fa8482ae04caec2e,31,44),(0x2def45515ad296ac4af3c,31,49),(0xb10e9ced7d9efbad6580,32,43),(0x44bf4353b9541b2e90c6c,32,48),(0x5275d8faead24bcce4e0,33,35),(0x63bc9a43826903bfe8c,33,39),(0xba6be7503384c69afbd2a,33,52),(0xb6dd514248421ecfbebe,35,42),(0xa46476db98bed4dc32b4,36,40),(0x9b58c65fc6c12ab068fb,38,52),(0x2e68c8f39028f844499a,39,43),(0x47b65183f5909c9f5db2,39,47),(0x1b89c881d13fb55e9c3c9,39,49),(0xbadb4339e496b77854ec,39,51),(0x37379eeaab43d3df0ab0,39,56),(0x4be20d63f9f738177ec9,40,52),(0x32b36d304ceac7d1c77f,40,57),(0xad1786fdb3ce68d4109b,41,55),(0x140fe797312ec4226f0fc,42,43),(0x163e839b92c5cf1e5cf8f,42,51),(0x26c3efbf1c92f2a8ed790,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6514

namespace W113Vega13.C00.N6515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x130dd29ecb3dc49b265c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020139020304]⟩,⟨2,0x25494222440bf630886,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,0xc362ac0d6a8c165fd42,0x110101010002,[.raw 2 0x35dddff 10 0x1370224040135020104]⟩,⟨2,0x126780dc179fd6398f0,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132012e012c06]⟩,⟨2,0xdf19714ce9275ce48d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xabf1a1ee34b23ece4de,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x12f020136012c012b06]⟩,⟨2,0xd52d0949bdecab387ba,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x17812c63bef8b8c536c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x136012e012b06012c02]⟩,⟨2,0x9d6bc596c42dc15b04a,0x121001010011,[.raw 2 0x377ddf5 8 0x137020104013602]⟩,⟨2,0xa91bf435559a55209ac,0x1001010101112,[.raw 2 0x1f77757 10 0x1350201040137022404]⟩,⟨2,0x752f9ee8103aac3c122,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304012d02]⟩,⟨2,0x7bcb63795da4e18bb5c,0x1000110121100,[.raw 2 0x1fd775f 12 0x136012e012b060137020104]⟩,⟨2,0xc50e2b4d160604c956,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020137020104]⟩,⟨2,0x34e51b2f82fbceffa12,0x110012001111,[.raw 2 0x35f7f55 8 0x131020304013302]⟩,⟨2,0x22bc10ee2830b390b52,0x1001010101102,[.raw 2 0x1f7775f 10 0x1350201370224020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6515.length) := [(0x18b443fe4046f1b62ed4,1,14),(0x33cef0a0bae2767c680,1,39),(0xb7b249e9b78887fc18a8,1,53),(0x70948368fa6cfc8bf18c,3,22),(0x105e0780c5f8ea0c35c4,3,38),(0x524e4bfcebefc1e0de,3,40),(0xf7ad01e8a499dc5da2,3,55),(0x2514fe09030471cfef4a,13,52),(0x1ad11bfdbd801ac1cd7c,13,53),(0xd7675604373aac20956,16,43),(0x2434a13b9af686fc178a,18,43),(0x37cbdef9ba7610a42140,18,46),(0x203b6bf490f4e88851ce,20,51),(0xf4331c105081fe9ef0,20,53),(0x2210b438a4ac97cce40a,20,57),(0x955427247c154787c,22,39),(0x2f375ab60c3bf640e7e,23,55),(0x7f70f872e43f1db691c,24,25),(0x2d5cbe08854ecafc2530,24,35),(0x1f7e2378a32ae66623f6,24,51),(0x12531b9e57087c34c59c,24,52),(0x1d4f7bbd4336da599fda,24,53),(0x957eab1c1fabe45fa42,24,57),(0x37ea160781cd8a63b17c,25,35),(0x1a68e5ec6ef66983e4,25,38),(0x1afed3701006e5fbf37a,25,43),(0x6091e948d8af9fe8480,25,45),(0xd885e0fcc933b39ea24,25,51),(0x28f80c6714ce59ca0b22,25,55),(0xe42fd95b1ddc59a20c,25,56),(0xf30ba2f724d3c8e1d6,26,39),(0x17bb5f1f65ee0c4d245a,26,53),(0x8edae0103bbfeb3fa20,29,36),(0xd1dffde4b9a2076cf5a,29,48),(0x2d9a7e5da29e2945154c,29,51),(0x32d1224e613557ca56e0,29,55),(0x6726ea6baf9b9e4b500,29,56),(0x1280cf9fd4f7ae5222cc,30,51),(0xe79d073015eb3343bfc,31,31),(0x74745d97eda2156e3a6,31,43),(0x14b9634c0b9d304d96ca,31,44),(0x404da4eb42a9ff69abb8,32,43),(0x646af7682083ef09d7c,32,44),(0x1045cde052a0af04ea92,32,53),(0x122228d769945cf026,33,39),(0x30a28bc1e9b270fb1170,33,47),(0x11277aba2c9bed40e23c,35,35),(0xd1cf32fa0e93f907ade,35,39),(0x13093f3704da61e32adee,35,45),(0x1e39c305d18c5eac053a,35,53),(0x4241e6ee0de520fb998,36,40),(0x2b37ae0d7d25cde71c54,36,56),(0x408963b1dbcf4ebe85b,39,46),(0xd6e050ec8c94300b77,39,49),(0x3ce5d013f2bf395ed93,39,57),(0x116f76f9b7f102ac318,40,43),(0x1bca722d4eb6c751511,40,55),(0x16ac1e9373669b27c42,42,46),(0x2d3704a75ef9059b8c6a,43,49),(0x19276b37a301a90a66d1,43,52),(0x3476ca18e146814b179d,44,46),(0x1657fc69d195e706d1be,44,51),(0x2f5002a35a5a6803588,45,45),(0x63f4a553d4fdbd78ff5,45,48),(0x548070a6e92104e7be4,46,53),(0x616b281bd2409ce8156,46,55),(0xeeab10ac3bf70e76811,46,57),(0x4c079c2c98f8944de5bc,47,47),(0x1f5bb34a28f3ff35ffa9,47,49),(0x244094e55ec71d28ef2,47,55),(0x1dc795502d7d4f6b999f,48,55),(0x63f4a553d4fdbd78ff5,49,49),(0x3a848dd510b5ec432fcc,49,53),(0x12dd1e9fae544786dfbf,49,57),(0x330dc4f40a93cbe5258c,50,52),(0x564271cb9dd79ab39cba,50,53),(0x27d1e0219739b4eadf6e,52,55)]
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
theorem conclusion : AffineWireTree.Solves t6515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6515

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6515 : AffineWireTree.Solves t6515 goal := N6515.conclusion
theorem solve6514 : AffineWireTree.Solves t6514 goal := N6514.conclusion
theorem solve6513 : AffineWireTree.Solves t6513 goal := AffineWireTree.combine t6513 l6513 goal solve6514 solve6515
theorem solve6512 : AffineWireTree.Solves t6512 goal := N6512.conclusion
theorem solve6511 : AffineWireTree.Solves t6511 goal := AffineWireTree.combine t6511 l6511 goal solve6512 solve6513
theorem solve6510 : AffineWireTree.Solves t6510 goal := N6510.conclusion
theorem solve6509 : AffineWireTree.Solves t6509 goal := N6509.conclusion
theorem solve6508 : AffineWireTree.Solves t6508 goal := AffineWireTree.combine t6508 l6508 goal solve6509 solve6510
theorem solve6507 : AffineWireTree.Solves t6507 goal := N6507.conclusion
theorem solve6506 : AffineWireTree.Solves t6506 goal := N6506.conclusion
theorem solve6505 : AffineWireTree.Solves t6505 goal := AffineWireTree.combine t6505 l6505 goal solve6506 solve6507
theorem solve6504 : AffineWireTree.Solves t6504 goal := N6504.conclusion
theorem solve6503 : AffineWireTree.Solves t6503 goal := AffineWireTree.combine t6503 l6503 goal solve6504 solve6505
theorem solve6502 : AffineWireTree.Solves t6502 goal := AffineWireTree.combine t6502 l6502 goal solve6503 solve6508
theorem solve6501 : AffineWireTree.Solves t6501 goal := AffineWireTree.combine t6501 l6501 goal solve6502 solve6511
theorem solve6500 : AffineWireTree.Solves t6500 goal := N6500.conclusion
theorem solve6499 : AffineWireTree.Solves t6499 goal := N6499.conclusion
theorem solve6498 : AffineWireTree.Solves t6498 goal := AffineWireTree.combine t6498 l6498 goal solve6499 solve6500
theorem solve6497 : AffineWireTree.Solves t6497 goal := N6497.conclusion
theorem solve6496 : AffineWireTree.Solves t6496 goal := AffineWireTree.combine t6496 l6496 goal solve6497 solve6498
theorem solve6495 : AffineWireTree.Solves t6495 goal := AffineWireTree.combine t6495 l6495 goal solve6496 solve6501
theorem solve6494 : AffineWireTree.Solves t6494 goal := N6494.conclusion
theorem solve6493 : AffineWireTree.Solves t6493 goal := N6493.conclusion
theorem solve6492 : AffineWireTree.Solves t6492 goal := AffineWireTree.combine t6492 l6492 goal solve6493 solve6494
theorem solve6491 : AffineWireTree.Solves t6491 goal := N6491.conclusion
theorem solve6490 : AffineWireTree.Solves t6490 goal := N6490.conclusion
theorem solve6489 : AffineWireTree.Solves t6489 goal := N6489.conclusion
theorem solve6488 : AffineWireTree.Solves t6488 goal := AffineWireTree.combine t6488 l6488 goal solve6489 solve6490
theorem solve6487 : AffineWireTree.Solves t6487 goal := AffineWireTree.combine t6487 l6487 goal solve6488 solve6491
theorem solve6486 : AffineWireTree.Solves t6486 goal := N6486.conclusion
theorem solve6485 : AffineWireTree.Solves t6485 goal := N6485.conclusion
theorem solve6484 : AffineWireTree.Solves t6484 goal := N6484.conclusion
theorem solve6483 : AffineWireTree.Solves t6483 goal := AffineWireTree.combine t6483 l6483 goal solve6484 solve6485
theorem solve6482 : AffineWireTree.Solves t6482 goal := AffineWireTree.combine t6482 l6482 goal solve6483 solve6486
theorem solve6481 : AffineWireTree.Solves t6481 goal := AffineWireTree.combine t6481 l6481 goal solve6482 solve6487
theorem solve6480 : AffineWireTree.Solves t6480 goal := N6480.conclusion
theorem solve6479 : AffineWireTree.Solves t6479 goal := N6479.conclusion
theorem solve6478 : AffineWireTree.Solves t6478 goal := AffineWireTree.combine t6478 l6478 goal solve6479 solve6480
theorem solve6477 : AffineWireTree.Solves t6477 goal := N6477.conclusion
theorem solve6476 : AffineWireTree.Solves t6476 goal := AffineWireTree.combine t6476 l6476 goal solve6477 solve6478
theorem solve6475 : AffineWireTree.Solves t6475 goal := AffineWireTree.combine t6475 l6475 goal solve6476 solve6481
theorem solve6474 : AffineWireTree.Solves t6474 goal := AffineWireTree.combine t6474 l6474 goal solve6475 solve6492
theorem solve6473 : AffineWireTree.Solves t6473 goal := N6473.conclusion
theorem solve6472 : AffineWireTree.Solves t6472 goal := N6472.conclusion
theorem solve6471 : AffineWireTree.Solves t6471 goal := AffineWireTree.combine t6471 l6471 goal solve6472 solve6473
theorem solve6470 : AffineWireTree.Solves t6470 goal := N6470.conclusion
theorem solve6469 : AffineWireTree.Solves t6469 goal := N6469.conclusion
theorem solve6468 : AffineWireTree.Solves t6468 goal := AffineWireTree.combine t6468 l6468 goal solve6469 solve6470
theorem solve6467 : AffineWireTree.Solves t6467 goal := N6467.conclusion
theorem solve6466 : AffineWireTree.Solves t6466 goal := N6466.conclusion
theorem solve6465 : AffineWireTree.Solves t6465 goal := AffineWireTree.combine t6465 l6465 goal solve6466 solve6467
theorem solve6464 : AffineWireTree.Solves t6464 goal := AffineWireTree.combine t6464 l6464 goal solve6465 solve6468
theorem solve6463 : AffineWireTree.Solves t6463 goal := AffineWireTree.combine t6463 l6463 goal solve6464 solve6471
theorem solve6462 : AffineWireTree.Solves t6462 goal := N6462.conclusion
theorem solve6461 : AffineWireTree.Solves t6461 goal := N6461.conclusion
theorem solve6460 : AffineWireTree.Solves t6460 goal := AffineWireTree.combine t6460 l6460 goal solve6461 solve6462
theorem solve6459 : AffineWireTree.Solves t6459 goal := N6459.conclusion
theorem solve6458 : AffineWireTree.Solves t6458 goal := N6458.conclusion
theorem solve6457 : AffineWireTree.Solves t6457 goal := N6457.conclusion
theorem solve6456 : AffineWireTree.Solves t6456 goal := AffineWireTree.combine t6456 l6456 goal solve6457 solve6458
theorem solve6455 : AffineWireTree.Solves t6455 goal := AffineWireTree.combine t6455 l6455 goal solve6456 solve6459
theorem solve6454 : AffineWireTree.Solves t6454 goal := N6454.conclusion
theorem solve6453 : AffineWireTree.Solves t6453 goal := AffineWireTree.combine t6453 l6453 goal solve6454 solve6455
theorem solve6452 : AffineWireTree.Solves t6452 goal := AffineWireTree.combine t6452 l6452 goal solve6453 solve6460
theorem solve6451 : AffineWireTree.Solves t6451 goal := AffineWireTree.combine t6451 l6451 goal solve6452 solve6463
theorem solve6450 : AffineWireTree.Solves t6450 goal := AffineWireTree.combine t6450 l6450 goal solve6451 solve6474
theorem solve6449 : AffineWireTree.Solves t6449 goal := AffineWireTree.combine t6449 l6449 goal solve6450 solve6495
theorem solve6448 : AffineWireTree.Solves t6448 goal := N6448.conclusion
theorem solve6447 : AffineWireTree.Solves t6447 goal := N6447.conclusion
theorem solve6446 : AffineWireTree.Solves t6446 goal := N6446.conclusion
theorem solve6445 : AffineWireTree.Solves t6445 goal := AffineWireTree.combine t6445 l6445 goal solve6446 solve6447
theorem solve6444 : AffineWireTree.Solves t6444 goal := AffineWireTree.combine t6444 l6444 goal solve6445 solve6448
theorem solve6443 : AffineWireTree.Solves t6443 goal := N6443.conclusion
theorem solve6442 : AffineWireTree.Solves t6442 goal := AffineWireTree.combine t6442 l6442 goal solve6443 solve6444
theorem solve6441 : AffineWireTree.Solves t6441 goal := N6441.conclusion
theorem solve6440 : AffineWireTree.Solves t6440 goal := AffineWireTree.combine t6440 l6440 goal solve6441 solve6442
theorem solve6439 : AffineWireTree.Solves t6439 goal := N6439.conclusion
theorem solve6438 : AffineWireTree.Solves t6438 goal := AffineWireTree.combine t6438 l6438 goal solve6439 solve6440
theorem solve6437 : AffineWireTree.Solves t6437 goal := N6437.conclusion
theorem solve6436 : AffineWireTree.Solves t6436 goal := N6436.conclusion
theorem solve6435 : AffineWireTree.Solves t6435 goal := AffineWireTree.combine t6435 l6435 goal solve6436 solve6437
theorem solve6434 : AffineWireTree.Solves t6434 goal := N6434.conclusion
theorem solve6433 : AffineWireTree.Solves t6433 goal := AffineWireTree.combine t6433 l6433 goal solve6434 solve6435
theorem solve6432 : AffineWireTree.Solves t6432 goal := AffineWireTree.combine t6432 l6432 goal solve6433 solve6438
theorem solve6431 : AffineWireTree.Solves t6431 goal := N6431.conclusion
theorem solve6430 : AffineWireTree.Solves t6430 goal := N6430.conclusion
theorem solve6429 : AffineWireTree.Solves t6429 goal := N6429.conclusion
theorem solve6428 : AffineWireTree.Solves t6428 goal := N6428.conclusion
theorem solve6427 : AffineWireTree.Solves t6427 goal := AffineWireTree.combine t6427 l6427 goal solve6428 solve6429
theorem solve6426 : AffineWireTree.Solves t6426 goal := N6426.conclusion
theorem solve6425 : AffineWireTree.Solves t6425 goal := N6425.conclusion
theorem solve6424 : AffineWireTree.Solves t6424 goal := AffineWireTree.combine t6424 l6424 goal solve6425 solve6426
theorem solve6423 : AffineWireTree.Solves t6423 goal := AffineWireTree.combine t6423 l6423 goal solve6424 solve6427
theorem solve6422 : AffineWireTree.Solves t6422 goal := N6422.conclusion
theorem solve6421 : AffineWireTree.Solves t6421 goal := N6421.conclusion
theorem solve6420 : AffineWireTree.Solves t6420 goal := AffineWireTree.combine t6420 l6420 goal solve6421 solve6422
theorem solve6419 : AffineWireTree.Solves t6419 goal := AffineWireTree.combine t6419 l6419 goal solve6420 solve6423
theorem solve6418 : AffineWireTree.Solves t6418 goal := N6418.conclusion
theorem solve6417 : AffineWireTree.Solves t6417 goal := AffineWireTree.combine t6417 l6417 goal solve6418 solve6419
theorem solve6416 : AffineWireTree.Solves t6416 goal := AffineWireTree.combine t6416 l6416 goal solve6417 solve6430
theorem solve6415 : AffineWireTree.Solves t6415 goal := AffineWireTree.combine t6415 l6415 goal solve6416 solve6431
theorem solve6414 : AffineWireTree.Solves t6414 goal := N6414.conclusion
theorem solve6413 : AffineWireTree.Solves t6413 goal := AffineWireTree.combine t6413 l6413 goal solve6414 solve6415
theorem solve6412 : AffineWireTree.Solves t6412 goal := N6412.conclusion
theorem solve6411 : AffineWireTree.Solves t6411 goal := N6411.conclusion
theorem solve6410 : AffineWireTree.Solves t6410 goal := AffineWireTree.combine t6410 l6410 goal solve6411 solve6412
theorem solve6409 : AffineWireTree.Solves t6409 goal := AffineWireTree.combine t6409 l6409 goal solve6410 solve6413
theorem solve6408 : AffineWireTree.Solves t6408 goal := N6408.conclusion
theorem solve6407 : AffineWireTree.Solves t6407 goal := N6407.conclusion
theorem solve6406 : AffineWireTree.Solves t6406 goal := N6406.conclusion
theorem solve6405 : AffineWireTree.Solves t6405 goal := AffineWireTree.combine t6405 l6405 goal solve6406 solve6407
theorem solve6404 : AffineWireTree.Solves t6404 goal := N6404.conclusion
theorem solve6403 : AffineWireTree.Solves t6403 goal := AffineWireTree.combine t6403 l6403 goal solve6404 solve6405
theorem solve6402 : AffineWireTree.Solves t6402 goal := AffineWireTree.combine t6402 l6402 goal solve6403 solve6408
theorem solve6401 : AffineWireTree.Solves t6401 goal := AffineWireTree.combine t6401 l6401 goal solve6402 solve6409
theorem solve6400 : AffineWireTree.Solves t6400 goal := AffineWireTree.combine t6400 l6400 goal solve6401 solve6432
theorem solve6399 : AffineWireTree.Solves t6399 goal := AffineWireTree.combine t6399 l6399 goal solve6400 solve6449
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
    have v6271 : Valid t6271 x := by
      refine push_valid 38 t5987 ⟨negLinear l5987, true⟩ x v5987 ?_
      change 0 < evalLinear (negLinear l5987) x
      rw [evalLinear_neg, e5987]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6271 : evalLinear l6271 x = signedMass w 3271 := eval_mask w 3271 l6271 (by decide +kernel)
    have v6272 : Valid t6272 x := by
      refine push_valid 38 t6271 ⟨l6271, false⟩ x v6271 ?_
      change 0 ≤ evalLinear l6271 x
      rw [e6271]
      exact hpos 3271 (by decide)
    have e6272 : evalLinear l6272 x = signedMass w 5436 := eval_mask w 5436 l6272 (by decide +kernel)
    have v6273 : Valid t6273 x := by
      refine push_valid 38 t6272 ⟨l6272, false⟩ x v6272 ?_
      change 0 ≤ evalLinear l6272 x
      rw [e6272]
      exact hpos 5436 (by decide)
    have e6273 : evalLinear l6273 x = signedMass w 3215 := eval_mask w 3215 l6273 (by decide +kernel)
    have v6399 : Valid t6399 x := by
      refine push_valid 38 t6273 ⟨negLinear l6273, true⟩ x v6273 ?_
      change 0 < evalLinear (negLinear l6273) x
      rw [evalLinear_neg, e6273]
      exact neg_pos.mpr (hneg 3215 (by decide))
    exact solve6399 x (fun j => hw.nonneg _) (weights_mass w hw) v6399
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
