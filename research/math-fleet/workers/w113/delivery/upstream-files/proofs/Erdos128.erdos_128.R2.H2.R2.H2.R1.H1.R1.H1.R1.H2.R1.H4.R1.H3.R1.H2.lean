import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1794 := AffineClosure.positive t1793 l1793
def l1794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2176 := AffineClosure.negative t1794 l1794
def l2176 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2177 := AffineClosure.positive t2176 l2176
def l2177 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t2178 := AffineClosure.positive t2177 l2177
def l2178 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2179 := AffineClosure.positive t2178 l2178
def l2179 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2180 := AffineClosure.positive t2179 l2179
def t2181 := AffineClosure.negative t2179 l2179
def l2181 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t2182 := AffineClosure.positive t2181 l2181
def t2183 := AffineClosure.negative t2181 l2181
def t2184 := AffineClosure.negative t2178 l2178
def l2184 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2185 := AffineClosure.positive t2184 l2184
def l2185 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2186 := AffineClosure.positive t2185 l2185
def t2187 := AffineClosure.negative t2185 l2185
def t2188 := AffineClosure.negative t2184 l2184
def l2188 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2189 := AffineClosure.positive t2188 l2188
def l2189 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2190 := AffineClosure.positive t2189 l2189
def t2191 := AffineClosure.negative t2189 l2189
def l2191 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2192 := AffineClosure.positive t2191 l2191
def t2193 := AffineClosure.negative t2191 l2191
def t2194 := AffineClosure.negative t2188 l2188
def t2195 := AffineClosure.negative t2177 l2177
def l2195 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2196 := AffineClosure.positive t2195 l2195
def l2196 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2197 := AffineClosure.positive t2196 l2196
def l2197 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2198 := AffineClosure.positive t2197 l2197
def t2199 := AffineClosure.negative t2197 l2197
def t2200 := AffineClosure.negative t2196 l2196
def l2200 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2201 := AffineClosure.positive t2200 l2200
def l2201 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2202 := AffineClosure.positive t2201 l2201
def l2202 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2203 := AffineClosure.positive t2202 l2202
def l2203 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2204 := AffineClosure.positive t2203 l2203
def t2205 := AffineClosure.negative t2203 l2203
def t2206 := AffineClosure.negative t2202 l2202
def t2207 := AffineClosure.negative t2201 l2201
def t2208 := AffineClosure.negative t2200 l2200
def t2209 := AffineClosure.negative t2195 l2195
def l2209 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2210 := AffineClosure.positive t2209 l2209
def t2211 := AffineClosure.negative t2209 l2209
def l2211 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2212 := AffineClosure.positive t2211 l2211
def t2213 := AffineClosure.negative t2211 l2211
def t2214 := AffineClosure.negative t2176 l2176
def l2214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2215 := AffineClosure.positive t2214 l2214
def l2215 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2216 := AffineClosure.positive t2215 l2215
def l2216 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2217 := AffineClosure.positive t2216 l2216
def l2217 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2218 := AffineClosure.positive t2217 l2217
def t2219 := AffineClosure.negative t2217 l2217
def t2220 := AffineClosure.negative t2216 l2216
def l2220 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2221 := AffineClosure.positive t2220 l2220
def t2222 := AffineClosure.negative t2220 l2220
def t2223 := AffineClosure.negative t2215 l2215
def l2223 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2224 := AffineClosure.positive t2223 l2223
def l2224 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2225 := AffineClosure.positive t2224 l2224
def l2225 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2226 := AffineClosure.positive t2225 l2225
def t2227 := AffineClosure.negative t2225 l2225
def t2228 := AffineClosure.negative t2224 l2224
def l2228 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2229 := AffineClosure.positive t2228 l2228
def t2230 := AffineClosure.negative t2228 l2228
def t2231 := AffineClosure.negative t2223 l2223
def t2232 := AffineClosure.negative t2214 l2214
def l2232 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2233 := AffineClosure.positive t2232 l2232
def l2233 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2234 := AffineClosure.positive t2233 l2233
def l2234 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2235 := AffineClosure.positive t2234 l2234
def t2236 := AffineClosure.negative t2234 l2234
def t2237 := AffineClosure.negative t2233 l2233
def l2237 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t2238 := AffineClosure.positive t2237 l2237
def l2238 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2239 := AffineClosure.positive t2238 l2238
def l2239 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2240 := AffineClosure.positive t2239 l2239
def t2241 := AffineClosure.negative t2239 l2239
def t2242 := AffineClosure.negative t2238 l2238
def l2242 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2243 := AffineClosure.positive t2242 l2242
def t2244 := AffineClosure.negative t2242 l2242
def t2245 := AffineClosure.negative t2237 l2237
def l2245 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2246 := AffineClosure.positive t2245 l2245
def t2247 := AffineClosure.negative t2245 l2245
def t2248 := AffineClosure.negative t2232 l2232
def l2248 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t2249 := AffineClosure.positive t2248 l2248
def l2249 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2250 := AffineClosure.positive t2249 l2249
def l2250 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2251 := AffineClosure.positive t2250 l2250
def t2252 := AffineClosure.negative t2250 l2250
def l2252 : Linear 13 := ![1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t2253 := AffineClosure.positive t2252 l2252
def t2254 := AffineClosure.negative t2252 l2252
def t2255 := AffineClosure.negative t2249 l2249
def l2255 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2256 := AffineClosure.positive t2255 l2255
def l2256 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2257 := AffineClosure.positive t2256 l2256
def l2257 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t2258 := AffineClosure.positive t2257 l2257
def t2259 := AffineClosure.negative t2257 l2257
def t2260 := AffineClosure.negative t2256 l2256
def t2261 := AffineClosure.negative t2255 l2255
def l2261 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2262 := AffineClosure.positive t2261 l2261
def l2262 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2263 := AffineClosure.positive t2262 l2262
def t2264 := AffineClosure.negative t2262 l2262
def t2265 := AffineClosure.negative t2261 l2261
def t2266 := AffineClosure.negative t2248 l2248
def l2266 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2267 := AffineClosure.positive t2266 l2266
def l2267 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t2268 := AffineClosure.positive t2267 l2267
def l2268 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2269 := AffineClosure.positive t2268 l2268
def l2269 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t2270 := AffineClosure.positive t2269 l2269
def t2271 := AffineClosure.negative t2269 l2269
def l2271 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2272 := AffineClosure.positive t2271 l2271
def t2273 := AffineClosure.negative t2271 l2271
def t2274 := AffineClosure.negative t2268 l2268
def t2275 := AffineClosure.negative t2267 l2267
def t2276 := AffineClosure.negative t2266 l2266
def l2276 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2277 := AffineClosure.positive t2276 l2276
def l2277 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2278 := AffineClosure.positive t2277 l2277
def t2279 := AffineClosure.negative t2277 l2277
def t2280 := AffineClosure.negative t2276 l2276
end W113Vega13.C04

namespace W113Vega13.C04.N2180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x418b486a4d38fe001910,0x11011000021,[.raw 2 0x3d75ffd 15 0x132021930012b012632243222190b]⟩,⟨2,0xb3289d0564adeac73f0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x480216afb332b5e29360,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x195758453c5bd9528c10,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x201e6fb37eaaa4ebdfa0,0x1100100111120,[.raw 2 0x17df55f 15 0x1930012b012632243222190b013202]⟩,⟨2,0xcd68c854551f059caa0,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x340ce5ad15ef812d43d0,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x1c22a2685c61b7f19f0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0x9ad0bfebcdcc0e24e40,0x1101001011021,[.raw 2 0x177dd7d 11 0x13002192f012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2180.length) := [(0x1278108858c5c75c450,4,38),(0x129d7394633545346300,7,38),(0xc5e69848b4ddd8671e40,11,18),(0x17e59d17196b5ab1b1c0,11,19),(0x17404adff090d01ab9b20,11,28),(0x172a0bb7bca45bee8b240,11,29),(0xb7c86d3e0041a22d0180,11,32),(0x1413f2d62fc3d65582e0,13,25),(0x74d2f24d616fe5a3c30,13,40),(0xab946b7978fc84959d8,13,43),(0xfb487ad05834d8f1320,13,45),(0xf59f868f127086726a0,13,50),(0x489bba82b936851d7220,13,51),(0x87ee790ca17c20e199e,14,43),(0xce0b972de3cc91dd1e0,14,51),(0x30327564698cdd58dbc0,15,24),(0x282774f16dfdd386d220,15,32),(0x4d39a485c55064080c20,15,45),(0xc09a87d49fe13d23c0,16,24),(0x69451738915216af436,16,43),(0x46e2af4fa1da10fed850,16,45),(0x530ee86f06fc307080e0,17,36),(0x692f3682b8f257d7da8,17,43),(0x2329420b474963126820,17,48),(0x602d6c35450f5d7ae0,18,18),(0x4acb6bd00e4a87f4b1e0,18,25),(0x197fb5b15d588dbd2c00,18,29),(0xe9de805c4e179c03fc8,18,43),(0x6093a6519f4a6284b740,18,48),(0x190b0c45bed26e4d4840,20,24),(0x1f7c4a853cbed095cae0,20,36),(0xcd40afc6427ec4daca0,22,24),(0x9d1317a2591667d589a0,22,36),(0x1503f1b7fa4b520fd6b00,23,48),(0xbd4db0b8af87b1dcb650,23,49),(0x36b85738458c72750e0,24,24),(0x6e4554ff02e7117a69a0,24,34),(0x6e1cf4d1972beef8f40,24,45),(0x29da846ae94774fb5d40,25,29),(0x8698a539ab44209f7280,25,34),(0xe9d2e3f9c4cd0cfb2a0,25,35),(0x40cf41e5011856afe50,25,43),(0x65e57264856e5682340,25,45),(0x3a37aec0ca67f1b095a0,25,46),(0x3e6a447aca8575e71df0,25,48),(0x228415f325789e406aa0,25,51),(0x4b51f2e80be266646a0,26,35),(0x55e505669e74a2d50820,26,48),(0x3b75f2c53442ddbace40,26,51),(0xb95ed765526901be90d0,28,48),(0x3dee7741190b4b50e020,29,31),(0x14fda4aca49f28756280,29,32),(0x88fb9335b3adbd650ce0,29,36),(0x9a53dd4e5009b6698a0,30,34),(0x55f319320828d76a9ae0,30,35),(0x13a5071776c90f921f0,30,48),(0xcdbc88048e3e814d2aa0,31,34),(0x17e678e9d043097ca600,31,35),(0xb269017b15b550fb00,31,43),(0x83730979f453db07b0a0,31,48),(0xc12ea007afd8c682af0,31,49),(0x3868b24551b468205f10,31,51),(0x11715a4ac04f855ea9e0,32,32),(0x2df5e91c87a248c3c170,32,48),(0x26d829abc25aa9caf9f0,32,51),(0x12ba95e62ce9bdb4ba0,33,43),(0x1cf60e7b1279bfc0f70,33,48),(0x5f6eaf5f8c31f474790,35,41),(0xcd6ec712d37eee64d0,36,38),(0x3736c4ff7bfd05c75a0,38,45),(0xc88ef765edc076feea0,38,50),(0x29da7cce0db05655718,39,40),(0xadeecf1774ebeb8fb5,39,43),(0xb57e6ebaaac0114f068,40,41),(0x16c6ec361fae83a3f4188,40,49),(0x3da1edee8ca3d0f0048,41,45),(0x823cb6113b664262e8,43,43),(0x38fa1991b5c3bffb6a0,43,48),(0x71cd1120b4be8a44601,43,51),(0x85d2e14837e7fe833b0,45,49),(0x5424846e9bf32e5c2fa0,46,50),(0x6183c9acdda9f1e436d8,49,50),(0xfe890567f3c2b46859b0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2180

namespace W113Vega13.C04.N2182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5dd79b3944b81919f5918,0x11021000011,[.raw 2 0x3d7dff5 10 0x132020134020c020b06]⟩,⟨2,0x5b9987b0d4cc58771c41e,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134020c04]⟩,⟨2,0x10d019e677438801151a6,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013402]⟩,⟨2,0x85b868b26e8849581801e,0x11011000021,[.raw 2 0x3d75ffd 27 0x132020f331930022b1e241e220413041204100e0f0a0c0a0b3217]⟩,⟨2,0x3a326ff0b647f7a10802,0x1100120111100,[.raw 2 0x17df55f 10 0x134020c020b06013202]⟩,⟨2,0x3c343a695883404b0a5c0,0x120111100,[.raw 2 0x3fdf55f 8 0x13402012c020c04]⟩,⟨2,0x7e4a5be20b1a868d117ca,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x73faa9a47e0ba55ea5ca4,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013202]⟩,⟨2,0xf47cfc4c4a7b00d058a6,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x10993b24487781d5466a20,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0xa0c6e34c6fa011684b16a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,0x20669db997d045b11f5da,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012e020b04]⟩,⟨2,0x658a24b6c3bbea2e42d70,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x25a34fc259739edac97f4,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013302]⟩,⟨2,0x2de6235f491bbb53cf7ba,0x102101111000,[.raw 2 0x37dd57f 8 0x133020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2182.length) := [(0x48fb97db60a6504a61fcac,11,16),(0x14faf065ca1cf272b0c74e,13,45),(0xf6805a1cf3ddbae7df6bc,14,35),(0x14ce9fee93fc8ea72bd1fc,14,44),(0x2b26795fc07b9d117b812,14,46),(0x3cee931832f3ddf09d6d6,14,50),(0x71f4805d374fd6f7ecc68,15,36),(0x1f76666c548320b18f9bcc,15,45),(0xa03f5f5ac24de59b68c42,15,47),(0xef2699b28bf17b0a6aa44,15,48),(0x8accce29665599e764ce4,16,34),(0x2a8abf611f0468418e2e,16,43),(0x25d7964097f6da0ea5d16,16,45),(0x61df3524eaef152538fea,16,52),(0x2999306c1c19cdd1b2c058,18,18),(0x1b9bc5eff8c67ef689aa5c,18,34),(0x426a8d1e6899c47207a94,18,43),(0x346a4d62c87e6df3705688,18,44),(0x189eea05dd3d10bfbfaa22,18,51),(0xf2fa9bc3afe7cdd70d1c6,18,52),(0x35aec2cbb452900b2138,20,43),(0x1d93fe3494f48b5e18d6aa,20,45),(0x13fc1cd50fa547f1ccaa52,21,48),(0x22c446bc0e5451ffa0498c,22,36),(0x13ce8a35ba05b54e03128,22,45),(0x106e6e5317e853234a702,23,43),(0x3b3a614daf67bd2506bda,23,45),(0xa673729df5bc88037b4ea,23,49),(0x207f9d09ac55b2ed4a284,24,24),(0x9463e641ec8647e781700,24,34),(0xdc94b8b3a8a74332eb98,24,43),(0xbfdd848ab004fbd5ec35a,24,47),(0x1498527ec11afff67be13e,24,51),(0x432d789f0b95811ce58a0,24,52),(0x20ee15ede490cb019a84,25,25),(0x28dfa360bc2c859e52f080,25,34),(0x10732fb18111dafeff96e8,25,49),(0x363d0d9f3a7b254736500,25,50),(0xd782aebb6167a8b597180,26,36),(0x47594a37dc52274c1b8b1c,26,48),(0x1499e9cc7fe520ffd3e5e8,26,49),(0x43b9c50e596f76225016bc,28,36),(0xb23a8b2787ed76e304834,29,35),(0x3b04652983b90100550d3c,29,36),(0xe405360ac7a8a3976830,29,43),(0x525336d2bb69fb84024a,29,47),(0x9991b4a4662260265f134,29,52),(0x4eda970b0394e72ba6f60,31,32),(0x1e04ebeb2ff3df2e55b6dc,31,34),(0x48cf63aeff9cf0fbc608,31,43),(0x13f4d8733a08982f2be734,31,46),(0x11928568c8aedd5ea2a374,31,48),(0x4a189fced2ae277163cfdc,32,36),(0xbc610305c8d562004ff2,32,43),(0xaa1adafd1b0aad82b7d70,32,48),(0x63845a6048efe722157fe,33,45),(0x1506206a49a7af4c14fa22,33,48),(0x142c081f85e6539386c4a0e,34,52),(0x1152a42c2036c6af556da,35,42),(0x64227d446438b32eb4c6c2,35,44),(0x6bfe71598859a9ddb77c64,35,46),(0x36b4e1f02e7a75077a52,36,41),(0x1dfeabd6bda4e5a7a7f33,38,47),(0x301de0fafcf49268590f,39,43),(0x49f52b17d779919d262c1,41,48),(0x376f571d2f77e935bd96,42,43),(0x194b739934701da9347a,43,43),(0x30c5325b5650f9d0fa254,43,45),(0x4534f17a667dd3f2394f,43,47),(0x7b8a0420fc3978d5df10c,45,45),(0x2b11497dc06352acb7342,45,46),(0x53701ebda98287b56be51e,45,49),(0x2d18e131bcade70410b7ac,46,49),(0xc3f366aa0bc67623d0550,47,48),(0x2a87a127a03b0212f4a07d,48,52),(0xcb1d957c75179e4b0f7b9,49,50),(0xfe59bdd8507a30e938c38,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2182

namespace W113Vega13.C04.N2183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23824,0x11011000021,[.raw 2 0x3d75ffd 31 0x132020a3423333c30052b502446220219021808130c120a10240f140b781b]⟩,⟨2,10079,0x1100100111120,[.raw 2 0x17df55f 31 0xa3423333c30052b502446220219021808130c120a10240f140b781b013202]⟩,⟨2,42913,0x1121001000011,[.raw 2 0x177dff5 8 0x13402012f020404]⟩,⟨2,43478,0x20110111100,[.raw 2 0x3fd755f 8 0x12f020404013402]⟩,⟨2,0x1b8d3,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013202]⟩,⟨2,0x1f613,0x1121001010011,[.raw 2 0x177ddf5 8 0x134020404012f02]⟩,⟨2,0x18b34,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,53115,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,84343,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,38503,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x2d341933192d012b14220620021d021a1819020f020d4617012f020b04]⟩,⟨2,7924,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x1af76,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013302]⟩,⟨2,44441,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,49929,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012e020b04]⟩,⟨2,26824,0x10111000120,[.raw 2 0x3dd5fdf 15 0x1932012b0126322419090130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2183.length) := [(3242,0,0),(4163,0,1),(4096,0,2),(4135,0,3),(3608,0,4),(2897,0,5),(2896,0,6),(6166,0,7),(2250,0,8),(2864,0,9),(5634,0,10),(3746,0,11),(5543,0,12),(0x1305fa,0,36),(0xceea9,0,48),(2035,1,1),(4017,1,2),(3806,1,3),(3903,1,4),(3708,1,5),(3381,1,6),(4485,1,7),(3457,1,8),(3569,1,9),(4193,1,10),(3747,1,11),(4544,1,12),(2137,2,2),(4277,2,3),(3540,2,4),(3854,2,5),(3340,2,6),(4356,2,7),(3357,2,8),(3596,2,9),(4280,2,10),(3715,2,11),(4171,2,12),(2472,3,3),(3715,3,4),(3297,3,5),(3577,3,6),(4377,3,7),(3218,3,8),(3473,3,9),(4643,3,10),(3904,3,11),(3694,3,12),(1854,4,4),(4009,4,5),(4003,4,6),(3642,4,7),(3995,4,8),(3830,4,9),(3462,4,10),(3691,4,11),(3615,4,12),(1898,5,5),(4136,5,6),(2877,5,7),(4374,5,8),(4136,5,9),(3187,5,10),(3842,5,11),(3220,5,12),(2266,6,6),(2575,6,7),(4618,6,8),(4385,6,9),(3016,6,10),(3997,6,11),(2876,6,12),(3288,7,7),(2097,7,8),(2572,7,9),(5636,7,10),(3525,7,11),(5743,7,12),(74734,7,15),(0x4120cd,7,34),(0x2ed0f6,7,52),(2443,8,8),(4570,8,9),(2494,8,10),(3918,8,11),(2592,8,12),(2166,9,9),(2970,9,10),(3917,9,11),(2937,9,12),(2631,10,10),(3693,10,11),(4841,10,12),(0xd2f12,10,45),(1934,11,11),(3524,11,12),(16496,11,15),(0x63d50,11,16),(84680,11,31),(0x54cc9,11,32),(0x128947,11,33),(0x30f168,11,34),(0x90fa3,11,35),(2656,12,12),(0x53d28,12,43),(0x21a30a,12,45),(0xda206,12,50),(0x36afa,13,48),(0x36900,14,34),(21732,14,48),(0x2b026,15,31),(116,15,43),(0x3a9f3,15,45),(13843,16,43),(0x96b8d,16,45),(8850,17,43),(2858,18,18),(0x29174,18,24),(8413,18,43),(0xe1968,18,48),(3580,19,43),(0x3f15b,19,45),(2097,20,43),(2635,22,43),(0x1afd8,24,24),(0x9e7b1,24,35),(0x6adda,24,36),(0x22dc7,24,48),(0x1c8d6,24,49),(8661,25,45),(0x5686f,25,48),(8364,26,43),(12698,27,43),(0x11fd58,28,36),(32228,29,35),(54001,29,45),(0x229e0,29,48),(0x4ff5b,31,34),(24635,31,43),(0x239860,34,35),(49962,34,36),(0xf3831,35,36),(0x87b0d,35,45),(0x84a87,35,46),(0xa6e76,35,47),(0x68fde,36,40),(0x18f261,36,47),(0xfa9b6,36,50),(7576,38,47),(2523,43,45),(9801,43,48),(0x4f716,44,48),(0x18c9f,45,45),(0x13676b,45,51),(0x86adc,46,48),(0x97ff8,48,49),(0x21874,49,50),(0x4af59,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![1,6,-7,7,-40,5,-3,-7,9,9,-1,-6,25]),(21,![21,-6,18,-14,7,-38,-17,22,-8,-8,34,3,40]),(0x3866b,![2,1,0,-2,0,-1,-2,4,-1,-1,1,-1,4]),(181,![22,13,-3,-16,5,-9,-17,38,-15,-15,12,-8,40]),(286,![36,3,12,7,28,-13,-7,40,-29,-25,23,0,-7]),(1076,![30,-5,7,-40,-17,-6,-5,-1,0,11,3,0,30]),(28104,![3,0,0,3,-4,-2,2,-3,2,-2,3,0,-1]),(991,![40,5,15,22,-12,-19,-20,38,-28,-16,39,0,28]),(893,![28,0,-4,-40,1,-1,-1,-7,2,-1,0,0,4])]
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
theorem conclusion : AffineWireTree.Solves t2183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2183

namespace W113Vega13.C04.N2186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x820a912ef21aa0231230,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0xe043267673808e077658,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x215c096b75c2dc4682b70,0x1100100111200,[.raw 2 0x17df57f 15 0x132021934192c012b19280126190b]⟩,⟨2,0x13103631a7f43a2eec290,0x1110010000112,[.raw 2 0x15f7fd7 15 0x2340233013201300125030b012802]⟩,⟨2,0x1bc21ec6b7341455377e0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x7068a37eefc1b97d9b8,0x11011000211,[.raw 2 0x3d75ff5 15 0x1934192c012b19280126190b013202]⟩,⟨2,0x1a7bdd6432c9fcbed5ea0,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x808031026edafde742f0,0x10110100102,[.raw 2 0x3dd77df 10 0x1330131012806013002]⟩,⟨2,0x5a355f0b1bf6940a8cf0,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x17af51a9d7009a6533fd8,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0xf65a6dc05e4b628fda00,0x1010010000112,[.raw 2 0x1df7fd7 10 0x134020132012c012806]⟩,⟨2,0x1fe2539068a9adcf7c400,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0xb73a2c3c817ab4d2df10,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13402692c042b2c20021e021d021b041a2a182a1204117315]⟩,⟨2,0xff9a57d8c59f1f634990,0x1101001011012,[.raw 2 0x177dd77 10 0x1300201330131012806]⟩,⟨2,0x73f0ccfc250b6bf03bf0,0x2101001011011,[.raw 2 0x377dd75 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2186.length) := [(0xf8b32282c38b4d0698,3,39),(0x590b186831d9cc576680,13,22),(0x4f3b1022541b13904838,13,38),(0x16949964275d625e698a0,14,25),(0x1ccce0261d7d767ce678,14,43),(0x624c75ce7f40c5588b1c0,14,44),(0x643a332f1a9a7a84d4da0,15,36),(0x559a2c63c9edc77b7c40,16,36),(0x164261c52a260f407ef30,16,52),(0x143faedc1132ecff76e8,17,43),(0x163af63c01dd2d88ce00,18,18),(0x1b9d53fa47dd195712380,18,25),(0xbd58f7f665cc1ec3ab90,18,29),(0x4a64c566165ed5dc36f4,18,43),(0x191147b2c1ab900d7ccc0,18,48),(0x83cb84c89eaa9e6d27a0,19,25),(0x191258df128025f952ef8,19,50),(0x60d47ab521798ae19620,20,24),(0x180b2b49fa2da29d88e50,20,52),(0x1c512bb3df82f80d1fa90,22,24),(0x34e52e29d0cc0e2f03100,22,36),(0x10b0d82157207546b6060,22,52),(0x57ee5c18932ddcc59650,23,34),(0x22b214b0056f9617daf00,23,35),(0x45d52f1da8822f428260,24,25),(0x163e88b6dbf59997cbc0,24,29),(0x14603940a78aa0301c0c0,24,32),(0x5fba104ba325828123810,24,35),(0x23270ee76e4236fb08cf0,24,49),(0x385c694388a4091360d30,24,52),(0xdbdf4a4549ada32838f0,25,25),(0x615a3e9ac21992d58b0,25,42),(0x24d7dd422c303e6f01d8,25,43),(0x1d696588943ae9f8a8298,25,50),(0x1111f46ee183a4888deb0,26,36),(0x4d3458df70b2dee614cd8,26,48),(0x345386d15d6e2cbf6adc8,26,52),(0x29d8d4427baff7aa9f1f0,27,29),(0x174a517adca761b651698,27,47),(0x3a8da35e626fca2ed130,28,29),(0x891beaf4e64d5c41720a0,28,36),(0xc917c53e62b77519be90,29,31),(0x658ef2ad5bb02463a78,29,39),(0x87691bc66effdd9913fc0,31,35),(0x317c6ccda7baaf0b26f70,31,44),(0x1fd4fa3de652c033134f8,31,51),(0x41667dd859cf68be4c88,31,52),(0xce138d131a8ac0ceff8,32,39),(0x7e7e45049302658ef58,32,43),(0x569520708c1357bf6ab48,32,50),(0x710fe65c7dc2a26bc7508,32,51),(0x4b9bb8a3afb4cb6a42d78,33,48),(0x56f60a2de0a83ad42b08,33,51),(0x33f4f2f953f732ded180,34,41),(0x42800f7ff013612f4c0,35,38),(0x6499d862a89f3cf8cc90,35,41),(0xed1a6ece77658009f18,36,41),(0x928215fb5e79aca26fe8,36,43),(0xee3e756e10ab68a5dd33,37,43),(0x6c1392d54184a43bac,38,38),(0x31411970aaee9c3f048,38,39),(0x25c8281db95d8c594558,38,44),(0xec3350a2eb2612970608,38,47),(0x120368ca76d42294e32d4,39,40),(0xd1baadf678bb7a6f160,39,43),(0x588dfeccf69007a5f844,39,48),(0x15e0d8db8f63cd676400,39,52),(0x13bec5ad5fdd9995ef504,40,41),(0x39fac602fbccfe39712,42,43),(0x45f60be7047306b500fc,42,47),(0x86b95ae85ac7792fccf8,42,52),(0x5a333b60571669c5bc6,43,43),(0x568597fb9c1af04d2c47,43,49),(0x3ac7a267b2b1dc26361,43,50),(0x1121935740cc201813f8f,43,51),(0x35055b3491441406c6d7c,44,44),(0x64642649e69b165cac4b8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2186

namespace W113Vega13.C04.N2187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35263d92ac6ba1b286,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x6480774139f170b07a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x136c7b50aae3ec857a2,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x1bce443146235fc24ac,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x188cfc0c6a79cf3df0c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2cb4c3ab29450734c4,0x210010000111,[.raw 2 0x3df7fd5 8 0x133020134020c04]⟩,⟨2,0xafdd88e31b5f7d162,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013402]⟩,⟨2,0x45e292c59b76a8aefc,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04013402]⟩,⟨2,0x15d0dde0329a61dc00,0x2010110100100,[.raw 2 0x3dd77df 6 0x13102013002]⟩,⟨2,0x5f7b00af210c429642,0x10110100102,[.raw 2 0x3dd77df 10 0x1330131012806013002]⟩,⟨2,0x2c8311275259cb1d88,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0x2cbfe14b7313a2e4b0,0x102101111000,[.raw 2 0x37dd57f 6 0x13402012e02]⟩,⟨2,0x14632ced13b4e894f6,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013302]⟩,⟨2,0x6c249793de4072c1fa,0x2101001011011,[.raw 2 0x377dd75 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2187.length) := [(0x7e5c39e4c26ebb73dd0,3,13),(0x469393c7e1a5db9d740,6,13),(0xb985c412de8ee46f00,6,24),(0x49eb6734f3730dccc,6,38),(0x99a967ec681df4be8e0,10,24),(0x25e1fc321e0495ea6d0,10,31),(0x41c63577a2635ea730,10,38),(0x2a8fc92e9919b03691a,10,51),(0x147f6ee960a00d1e10,13,14),(0x8e86c7aecac0fac46,13,46),(0x3f83f77b38eb29a81a,13,48),(0xa55efcef8f896a270,15,43),(0x34bda5391c2afec3c74,15,48),(0x6605a8419829feb700,16,35),(0x143f44a9dbc920904f0,16,40),(0x18b074751515deba4bc,16,45),(0x3750ec4aa023b52750,16,48),(0x5e1058c1da946e260,17,43),(0x1192c3e05ef1986c512,17,48),(0xcc1ca6c0976991f1f8,18,18),(0x3d427c8e3a14ce954,18,25),(0x279c5aa78283c0a8e8,18,29),(0x3edde019fe3e01c6d64,18,34),(0xde75ad249b68e8e2,18,39),(0x36a8a6ea2e041b29a0,18,43),(0x2dc99d6b24cc9bc0d6e,18,52),(0x16859c59d35fddb822,19,43),(0x22a11c6299536dff18,19,48),(0x44d4b6907c1c3711d2,21,51),(0x2c61bef2a46772241cc,22,36),(0xbac4c6a0adc9b39bac,22,48),(0x2d07820fe7c605156c,22,51),(0x188f3135a7c3d61e230,23,35),(0x7ea6d4362d8eff6273c,24,35),(0x2121534d863201fe5a,24,43),(0x30e2a657f75b21c7c56,24,47),(0x1d169b6201d3c70cc06,24,49),(0xc5e38d863e15eacca0,25,25),(0xb883407573c3f6c830,25,45),(0x507fe558c4387a390,27,43),(0x7fea175aa96348cc5c,27,47),(0x6820cbaf292748f9398,28,36),(0x11c7fe5aaebcce9bb9c,29,29),(0x9543fc3567d077324,29,32),(0xc9a35df336a2cd11c,29,38),(0x65489e1d17fa15a2cc,29,40),(0x16ebf10855424b0dffa,29,47),(0x102b94cab0272a4ec4,30,43),(0x1e64bfe2ca2ea0a959c,31,35),(0x6b9550cb30207bbb6,31,43),(0xaba83fb07ee3792a4c,31,47),(0x1454a85f43d3f1cddc4,32,36),(0x21611474bb5f4c3e18,32,39),(0x3ab4a5227aae3f6b2e6,32,51),(0x71f19531dacd7561664,35,36),(0x7f1f924c9725fca2314,35,50),(0x373f068bc909133939e,35,51),(0x4da72af01adc7905dd6,36,45),(0x4725cac3def04ab882,38,44),(0x1ca4ea4019e4c7fd0,38,49),(0x1d294c17f8c5895ac7,39,40),(0x685f2506de2d06aba,39,43),(0xea7bef503dcbcad28,39,45),(0xa9c054a373d21dba2,40,41),(0x3a562ac1a708a0a3a76,40,44),(0x414f94b7e18c9774ae9,40,52),(0x1d33c802d01f4eed4,41,43),(0x19c86e9488df5b4fda,41,45),(0x1a456ca4ff4bad9f0,42,43),(0x1c2fd2210f9b81ac6,43,50),(0x88bd30622e21078c17,43,51),(0x25648db04f6c10a73a8,44,44),(0x3e92bbccfbb7b19e471,44,46),(0x10fd3209e36d66e00af,44,47),(0x6f8ba2e16995c3107f6,44,51),(0x2c8ecf89b21b8a447ca,46,46),(0x28b2518b46405651010,49,49),(0x7103d5cbfd0d97db4d5,49,50)]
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
theorem conclusion : AffineWireTree.Solves t2187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2187

namespace W113Vega13.C04.N2190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x56d8f393de4dd403e0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x47b136c57c8af16980,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x21fb03d205df3e95b8,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x3e896b9f70a48a0100,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013302]⟩,⟨2,0x1e758d5e4fe2176b30,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013302]⟩,⟨2,0x6f34ebb4c343c91a8,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0xd08732a62cdddd50,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013502]⟩,⟨2,0x93e48f248baa4e298,0x2101001011011,[.raw 2 0x377dd75 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2190.length) := [(0xebdefd6cec7e69e88,3,38),(0x30b5d64b56d65c9240,10,13),(0x1e4c28959f40727358,10,15),(0x10d83b5d642b7fa0330,10,24),(0x192ce2e3328aadfb74,12,38),(0x2aace433696a0d92ac,13,45),(0x27f9a33d09a73e6644,13,46),(0x1bff2cfebf1c692a68,13,48),(0x1068b365053216894ac,13,53),(0x61f07590b942077c,14,43),(0x4e754d3c10c834488,15,46),(0x40a469d9be985c880,16,29),(0xa4b8b2c5e14dfa050,16,32),(0x3bb8c201b8195cd9e,16,43),(0xaf72933f2e70ae4c94,16,45),(0x4d3656b34eeb547870,17,44),(0x209134984bb325533c,17,48),(0x4a1ecfe6f60b98cd78,18,18),(0x3018478d213088180,18,29),(0xfa80649b3eff9cd7e0,18,34),(0xc4ec1386daa672a7a,18,43),(0x1bac4c708466ad3bac,18,44),(0x4741de9652cc97bfe0,18,50),(0x1d7bb393fd8bd97ce,19,43),(0x3605e4293311d9070,20,29),(0x2a507adc87dc7821f8,21,53),(0x12e0f3ccef5e579ae8,22,24),(0x2f88fb11cce92e92a0,22,36),(0x16b41ecdb2d45208e4,22,48),(0x6158dd6693ff2a4cc0,22,53),(0x196b4f9fddea37ca58,24,29),(0x1b95be8b68d8dc7af58,24,35),(0x64baa42389c09f0c0,24,43),(0x7dc3c7d9216e09b088,24,44),(0x4a72c409d610cbded4,24,47),(0x862d32d7b352b46b8,24,51),(0x1de1585a8c931c06e8,25,25),(0x4e3682e2194b9f74e8,25,35),(0x31bf601ccc10b9f38,25,36),(0x299f069f7c47505c8,25,40),(0x22d75c277155a91d4,25,43),(0x2e941bc59660c17ed4,25,48),(0x9b1ed5cbfa6bf63788,26,36),(0xc2275a35512ee2e98,26,48),(0x10fab4849bbbf9f10,28,29),(0x888c7e2b6f75486f18,28,36),(0x27ad81335fd88b94b4,28,50),(0x3da17ac9e0e8c34190,28,53),(0x3061705b14f35af1d0,29,29),(0x2e80eb349b53d847b8,29,31),(0x8dc8cc997360f4bec,29,45),(0x5172824777aee5d2d4,29,47),(0x56be0314d68563a258,30,53),(0x50a24770bc15240c30,31,35),(0x705a988c303f22b0,31,43),(0x3fe8716de727dcac4c,31,53),(0x6c430ddd1a7d6ec3a0,32,36),(0x75bedec7ca724cbe0,32,39),(0x57858400039e31aa1c,32,44),(0x3079826693d8f5455c,33,47),(0x4090a00f7d881cea9a0,35,36),(0x1a1b38f64efc8ae0f80,35,50),(0xda65e56a73d07ceb68,35,52),(0x4e1ca6c628f79ea35c,36,45),(0x338e3689776b8e94,38,46),(0x6b69e7a764506a4,38,47),(0x1ad7111883d82fbf94,38,51),(0x6214e324de966fcf,39,43),(0xa7717e98341f617c8,39,46),(0x14ad6550fe098a58c,39,48),(0x12dc7bae332487abe12,40,44),(0x4d9bbbd7be55d7b50,41,48),(0xa6399394d0dd0580,42,43),(0x6f596d9d7cde6fcb,43,43),(0x1aafb51699a9fac809,43,44),(0x15f362664e7c9e4886,43,50),(0x8990325bbaf84ad11,43,53),(0x13a69739ed393183954,44,44),(0x32a6e77f70e21342bc,44,53),(0x62e6cf0a4d477a8bc4,45,51),(0x101c8e75c646cf98190,46,47),(0x57dadec6ee83d697e2,47,47),(0xede1aa17a256e996e,49,51),(0x4d49741e692a92164a,50,51)]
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
theorem conclusion : AffineWireTree.Solves t2190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2190

namespace W113Vega13.C04.N2192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,33779,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,30354,0x10210101100,[.raw 2 0x3df775f 27 0x12f021e361e352330192c012b3c240c1d021b0c1802130a124117]⟩,⟨2,79013,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,74521,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,54584,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13602012b192801261907]⟩,⟨2,0x3d583,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,11075,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,20952,0x1101201010011,[.raw 2 0x177ddf5 27 0x1e361e352330192c012b3c240c1d021b0c1802130a124117012f02]⟩,⟨2,0x1da7c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013302]⟩,⟨2,0x1fd2a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013302]⟩,⟨2,45824,0x2010110100100,[.raw 2 0x3dd77df 6 0x13102013002]⟩,⟨2,33552,0x10112100100,[.raw 2 0x3dd77df 10 0x1350134012f06013002]⟩,⟨2,50046,0x10110100120,[.raw 2 0x3dd77df 11 0x192f012b01291907013002]⟩,⟨2,22639,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13302013402]⟩,⟨2,40578,0x2101001011011,[.raw 2 0x377dd75 6 0x13002013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2192.length) := [(13252,0,0),(27799,0,1),(28040,0,2),(27086,0,3),(27094,0,4),(26782,0,5),(26936,0,6),(27047,0,7),(26597,0,8),(26490,0,9),(26958,0,10),(26645,0,11),(26708,0,12),(14089,1,1),(27304,1,2),(25944,1,3),(26705,1,4),(26919,1,5),(26985,1,6),(27125,1,7),(26832,1,8),(26722,1,9),(26973,1,10),(26664,1,11),(27024,1,12),(13278,2,2),(26157,2,3),(26638,2,4),(27020,2,5),(27034,2,6),(26865,2,7),(27386,2,8),(27206,2,9),(27152,2,10),(27462,2,11),(27211,2,12),(13780,3,3),(27430,3,4),(27256,3,5),(27336,3,6),(27320,3,7),(27296,3,8),(27333,3,9),(27352,3,10),(27340,3,11),(27248,3,12),(45578,3,38),(0xd737e,3,44),(0x6a8fe,3,48),(14139,4,4),(26303,4,5),(27534,4,6),(27585,4,7),(27120,4,8),(26118,4,9),(27959,4,10),(26917,4,11),(26792,4,12),(0x28ad5a,4,44),(14144,5,5),(26602,5,6),(27043,5,7),(26647,5,8),(28478,5,9),(25630,5,10),(25894,5,11),(27519,5,12),(13466,6,6),(27003,6,7),(27471,6,8),(26834,6,9),(27250,6,10),(26779,6,11),(26980,6,12),(13768,7,7),(26953,7,8),(27127,7,9),(26769,7,10),(25797,7,11),(27202,7,12),(16718,7,43),(0x9df23,7,46),(13328,8,8),(26356,8,9),(27778,8,10),(28458,8,11),(26704,8,12),(14084,9,9),(25887,9,10),(26575,9,11),(27442,9,12),(14158,10,10),(28073,10,11),(26542,10,12),(0x112b1d,10,24),(14647,11,11),(26560,11,12),(0x358cf,11,29),(67507,11,43),(13565,12,12),(80196,13,46),(0x44c13,13,47),(0x3c242,13,54),(0x84c56,15,47),(10927,15,48),(11610,16,43),(0xc430b,16,45),(86469,18,29),(31186,18,32),(3014,18,43),(0x5e0ba,18,50),(0x6d7f9,23,35),(28071,23,48),(0x154491,24,35),(0x7ef94,24,36),(0x1f797,24,44),(0x21c3c,24,46),(0x44961,24,47),(0x3375e,24,51),(0x30d10,24,53),(62211,25,35),(46347,25,40),(0x430ab,25,48),(19430,27,43),(89061,27,47),(49769,28,36),(0xa01ec,28,44),(97286,29,29),(59308,29,31),(0x32d01,29,36),(0x6ba01,29,47),(0x5fca1,29,50),(5371,30,43),(0x7ed96,31,47),(0x18f46,32,34),(13400,32,39),(89355,32,44),(0x34b1a,32,54),(0x19a9c,33,48),(0xbf0cd,34,40),(17459,34,43),(0x9701e,34,52),(0x5dc8cc,35,36),(31531,35,43),(0x24f84b,35,50),(0x21a036,36,40),(0x1c7f4,36,45),(0x2f958,36,46),(0x120846,36,53),(1799,38,43),(1798,39,43),(0xc927f,40,53),(1228,41,43),(708,42,43),(8658,43,44),(0xfeae2,44,44),(0x1e42a,44,46),(0xee13b,44,47),(0x99adf,44,52),(0x36968,44,54),(0x95c90,48,48),(0x36bbf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42934,![1,1,-1,0,3,-1,1,3,-1,-2,1,-4,0]),(301,![10,10,-9,0,33,-13,10,26,-11,-20,8,-40,-1]),(7752,![4,2,-3,0,1,4,-4,0,0,-3,-1,2,-4]),(1142,![1,1,5,0,17,-40,6,-11,21,-34,39,40,-16]),(746,![9,4,-6,0,6,-16,-20,-16,40,14,-7,-20,3])]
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
theorem conclusion : AffineWireTree.Solves t2192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2192

namespace W113Vega13.C04.N2193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8763877a66c00aaf78,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x80146c7f87d6b18a30,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x1846bd86497ba46d90,0x1100100111200,[.raw 2 0x17df57f 10 0x1320201360134012e06]⟩,⟨2,0x9529f991ca181fdb78,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013302]⟩,⟨2,0x1f67a8745213c9e010,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013602]⟩,⟨2,0x15bcd5b9e098145f200,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x59d1d68c6ddb905da8,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201340131013006]⟩,⟨2,0xbfa68266ef1d243c48,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x23737d52265e47aed8,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13401310130022208013602]⟩,⟨2,0x12597b2a01b0ee6750,0x11011000211,[.raw 2 0x3d75ff5 10 0x1360134012e06013202]⟩,⟨2,0x28ab1e74ab822e3878,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201360132012e06]⟩,⟨2,0x40938aae939be6488,0x11011200011,[.raw 2 0x3d75ff5 14 0x136012e012c022402230a013202]⟩,⟨2,0xbbf06a5d80a60f2a8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201360134013206]⟩,⟨2,0xf81704d92eaf18e68,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020136020b04]⟩,⟨2,0x5feccfd510c6054dd0,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12e02240223060136020b04]⟩,⟨2,0x988c6516dd0fdf3d0,0x10112100100,[.raw 2 0x3dd77df 10 0x1350134012f06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2193.length) := [(0x4581f58627e7c09340,0,29),(0x4e09699e6381725d550,0,34),(0xa61a3c3f58d897dd838,0,44),(0xf784cb89543c5270760,4,36),(0x366a0960b5eebdee9a0,4,44),(0x7a5d1d550e8807d510,11,29),(0x5e42b3d8eb39c91df8,13,44),(0x3653f72061c4ac38aa8,13,46),(0x2ecac5cdcbf8c536148,13,47),(0xf5a98808a7c6516500,13,48),(0x9e5350934d1458f2c8,13,52),(0xdfffea7981865386c,14,43),(0x112d51e615f67c0b03c,15,48),(0x8f1d92d62429d53a,16,43),(0xc2b804edbb235b4e50,16,45),(0x9f5bfa7f72f5285e,17,43),(0x83770f45ceac365f90,18,18),(0x1f777ddc87455b6504,18,43),(0x25aa9a2b0a2c4612a68,18,54),(0x5a011a0518100d7a8,20,43),(0x1280d913d56b70d940,22,24),(0xac0db11bc6480a4d4,22,43),(0x28fdab5187cf594eee8,22,48),(0x3183f62a2863ff14d0,23,34),(0x1a678c5a960ce9b550,24,29),(0x9a175652b8b90b2800,24,34),(0x681648c12607fe8f520,24,35),(0x1373b6deb17955a71b0,24,36),(0x853fe721fa3c0a8368,24,46),(0x18966ae88786f1670,25,25),(0xb883f753373b29d930,25,34),(0x2097b716d31c3248600,25,35),(0x90e3e54e02aec0a400,25,46),(0x9a625f8a12f86363c4,25,48),(0x1c489e72ebd6b86b490,26,36),(0x36817e2d6d0499d020,26,44),(0xaf69b9e33ea154e584,26,48),(0x18de25ac0d947a9ee0,29,29),(0x39e9be7f71e8f708d0,29,31),(0x3b3d9f0887d5685b280,29,36),(0x29c1086824884e42dc8,29,44),(0x145da8793df796f82c8,29,47),(0x8cedabb05029c425c,31,43),(0xa6c29b48644cdd2b8,31,48),(0x1003151b824ee439690,32,47),(0x9f212d2f243ba9db8,32,49),(0x15b99588b35869f92d8,32,50),(0x163e1120b09c14aa0,33,43),(0x2f046a9c188aa44200,33,47),(0x13876b1011a8ad5bea0,33,48),(0x9d064c398f7592a4f40,34,45),(0x14f0f36077c630960060,35,36),(0x13e512ad48a1e8de3d8,35,49),(0x62f1dec9933d08a4ee0,35,50),(0xbc94fcd9ded9236d958,36,45),(0x2b99d6c643ed3823930,36,50),(0x1c0cbba6cdd759057,39,43),(0x375a2811446bd840c6,41,48),(0x3a1f27708f3c960b8,42,43),(0xad330c3e02b3cd52,43,43),(0xaee1345bb617b3608,43,45),(0x1c9000a35dab1208c3,43,50),(0x5ac9eaac49682553e98,44,45),(0x4ad96302f3694b541b4,44,50),(0x9343f5cab39838eb160,44,52),(0x19b85add5409ebfc7a8,45,46),(0xea332e3e2c0f202b8e6,45,48),(0xe4b3556215434fa0530,45,49),(0x5abeacd320b7797270,45,53),(0x1cc2843010865ebc0b0,46,46),(0xbdc5e19f116c5237b70,46,47),(0x49594889a2ce6e3ed88,46,54),(0xb24c729e0e049357020,47,47),(0x37b93664e841a2d36e6,48,52),(0x1e77ca9f0b648513e8,53,53),(0x3cf6cc2e32f41a7c6f4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2193

namespace W113Vega13.C04.N2194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5cd75,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293347d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x44fb1,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,94233,0x110211000111,[.raw 2 0x35f5fd5 31 0x5320531192c012b5a240a20041f0c1b0219080e020d28073200501b013402]⟩,⟨2,39500,0x112011000111,[.raw 2 0x35f5fd5 21 0x372c012b0c20021b021a0a180c0e32003c11013402]⟩,⟨2,77585,0x1001200111001,[.raw 2 0x1f7f57d 15 0x134020004192c012b012632241909]⟩,⟨2,21686,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x196ee,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293347d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2194.length) := [(580,0,0),(1255,0,1),(1197,0,2),(1162,0,3),(1190,0,4),(1184,0,5),(1170,0,6),(1194,0,7),(1151,0,8),(1138,0,9),(1190,0,10),(1181,0,11),(1161,0,12),(0x225ce3,0,36),(293,1,1),(1520,1,2),(1225,1,3),(665,1,4),(1250,1,5),(1617,1,6),(801,1,7),(1230,1,8),(1888,1,9),(1019,1,10),(1354,1,11),(1542,1,12),(207,2,2),(1255,2,3),(1953,2,4),(1253,2,5),(873,2,6),(1493,2,7),(1270,2,8),(693,2,9),(1108,2,10),(1061,2,11),(987,2,12),(0x55ef43,3,3),(1160,3,4),(1180,3,5),(1124,3,6),(1206,3,7),(1181,3,8),(1144,3,9),(1203,3,10),(1140,3,11),(1174,3,12),(0x3c504,3,31),(0x2455f0,3,32),(31677,3,43),(0x16b6c6,3,45),(0x1ffb18,3,49),(179,4,4),(1167,4,5),(1580,4,6),(805,4,7),(1166,4,8),(1836,4,9),(1177,4,10),(1324,4,11),(1487,4,12),(0x6ad49,4,33),(0x5faaa7,4,36),(0x2d1287,4,44),(574,5,5),(1151,5,6),(1189,5,7),(1176,5,8),(1129,5,9),(1218,5,10),(1170,5,11),(1146,5,12),(461,6,6),(1438,6,7),(1122,6,8),(768,6,9),(1198,6,10),(1080,6,11),(972,6,12),(0x121bf1,6,47),(484,7,7),(1199,7,8),(1541,7,9),(1207,7,10),(1309,7,11),(1361,7,12),(0x878cb3,7,35),(0x37865,7,44),(587,8,8),(1135,8,9),(1205,8,10),(1141,8,11),(1158,8,12),(235,9,9),(1237,9,10),(1015,9,11),(816,9,12),(616,10,10),(1198,10,11),(1241,10,12),(0x5ccd3,10,24),(66679,10,50),(571,11,11),(1109,11,12),(6393,11,32),(0x42f098,11,45),(494,12,12),(0x269f9,12,32),(0x398d41,12,45),(0x2080e3,12,48),(0x2831c,13,35),(0x1054d5,13,47),(0x5e160,13,48),(0x39eb8,14,35),(0x42725,15,47),(0x7c4dd,15,48),(1954,16,43),(73949,16,48),(165,17,35),(32688,17,43),(0x29dd1,18,18),(0x474c0,18,32),(0x1d262,18,35),(20582,18,43),(0x1f92b,18,45),(73093,18,50),(0x251b8,19,35),(0x21fbb,21,48),(0x19d31,23,35),(0xcdf82,23,45),(0x840ef,23,52),(0x72f9c,24,35),(0x7327c,24,36),(7008,24,43),(11968,24,47),(0xf6cbe,24,52),(0x61f76,25,48),(44941,27,35),(42194,30,43),(0x8783f,31,52),(32242,32,32),(0x12dc39,32,36),(1798,32,43),(30774,32,44),(0x83044,32,49),(0xab4a3,32,52),(17977,33,33),(0x6305f,33,47),(30454,34,40),(0xefa73,35,37),(0x2459c6,35,44),(0x7715b,35,48),(0x888eb,36,40),(21161,36,43),(0x440f5b,36,44),(23260,38,47),(0xae2bc,40,44),(0x1a145,40,46),(0xcb969,40,52),(0x2c6d8,43,45),(40619,43,47),(3711,43,50),(44832,43,52),(0x8d33d,44,45),(0x80b35,44,50),(0x6a05c,45,45),(0x1e6884,45,47),(0x8cd1e,45,52),(0x8c676,46,47),(0xcbd04,47,47),(0x165fe7,47,49),(0x3e04e,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(311,![1,-30,36,0,-40,0,22,-21,0,36,-2,8,17]),(0x20872,![1,0,1,0,0,-2,-2,3,-2,1,1,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t2194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2194

namespace W113Vega13.C04.N2198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4b978aeccac41a4a84a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x6934d64b4d4ffa6372,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x408d02bd5b7b9dceb92,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x423e5cb1088065f552e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0xdefa288d572b36468a,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x112a9b62ae6f6260fe,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0x4c49b3d829e7c28a16,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2198.length) := [(0x65cf0352f9b30fb03dc,10,15),(0xd1c778c982823b37bc4,10,24),(0x1b72d59754776403c70,10,31),(0x12a4fa6afe33b2d3a6ac,12,23),(0x251cffd90adbf2e1fc0,12,24),(0xe55bea957abe47ac5c,12,43),(0xae8b5ab705cdeebc6c,13,32),(0x476f5778638b2444324,13,48),(0xb1bdd33f257053e694,13,49),(0x141a4eb5db45f459ec8,14,44),(0x41de425583296243a28,14,46),(0x713200f47cd7427420,14,47),(0x30b9f702ec046890104,15,35),(0x1a2d299183c3eb025fa,15,50),(0xb5ea9a935191cb62c,16,32),(0xb234c64d1304508d4c,16,35),(0x269255d37cef2d0825c,16,40),(0xa3cfd33a3a07db48a,16,43),(0x1a44084c14744296bf4,18,18),(0xe437f44e91afaab374,18,19),(0x6d7bf6cbb016d12aa8c,18,34),(0x5c8fe06011b7d5ce24,18,43),(0x9e253601b78169319be,18,51),(0xb658e4036a322c306,19,43),(0x5d6cc22b0bb96f83194,21,36),(0x3db14fa231ce8e8e214,21,49),(0x2ae9d4045d950d41b26,22,49),(0xfc7ab2b7517a541b24,23,48),(0x4d2cce9549d8bf98674,23,50),(0xde28ceeb5e609eeb04,24,29),(0x7352e3c2ecb0fa231a4,24,35),(0x4a0a60ed6596d060a76,24,40),(0x7d99a2f330f5a36227e,24,50),(0xf6dbbee31f94536758,25,25),(0xc4cb297afc3b480ac8,25,35),(0x34a5c71487213296cf4,25,36),(0x201378d97e4899e0ca,25,43),(0x35510372ff5a64a6580,25,48),(0xcc1777e3b5d45847244,28,36),(0x607f9214a97c62887a2,28,49),(0xbb3684bd90072274ca,28,52),(0x286982c26ad39d5cfa0,29,29),(0x145f4f770d7792d024,29,31),(0x9d5e6fd7c284ca77650,29,47),(0xa163450e7e4bbe1ecb8,29,49),(0x3f8759745b43ac610,29,51),(0x452d5fa0e919410e68,29,52),(0x38fe6a15f1bc4caecc,30,35),(0x36aeb15951519850ea8,30,49),(0x2ae34c6af54cb5f6934,31,35),(0x320a552352273e040ee,31,46),(0x5bbb4a2b56fe46e746e,31,49),(0x5df1ea3758a0854c064,32,36),(0x6f4318a7cfeaa47c98,32,39),(0x8faa21b11cdea34dde,32,49),(0x9dd298404d4c9aca7a6,32,52),(0x33adc66455e7589ff0,33,50),(0x241069a9a87c3769fc,34,43),(0x54e294d2342bdbd7346,35,51),(0x59782c21080caa53c4a,36,45),(0xb3a75f7604de92a54be,36,50),(0x14273f055c2aa76fa,38,39),(0x86dc1067f115eda738,38,44),(0x449fd5d0233771054,38,47),(0x7677017bd5be1a343f,39,40),(0x142d89601c5a89254f,39,43),(0x3c1ea845814e613e57,39,45),(0x8acfaa6ab42bd1f421,39,46),(0x218525a7ba986b2553,39,47),(0x970c5ad55838cd9f15,40,41),(0x78ea158444673de48,41,43),(0x31b7a80660444508b2,41,45),(0xa821a43f30d211e8,42,43),(0x2c60ede980be6d5bbb,43,50),(0x110cd6dfd9df16fc9b5,43,51),(0x1bb65359a5ef28fd3f4,43,52),(0x2bae2225f5db951098b,44,44),(0x87b14e3078e69f91a8f,44,47),(0x28a6f828d3182c5377f,44,49),(0x83b7f229158e37b6710,45,50),(0x7ab70131e99746b1d6,46,46),(0xd5e584955c04493fb8b,46,52),(0x235d97dcfc2d2714933,48,50),(0x621241383c6044e1b71,49,50),(0x4ff1d12ba958ac0bf8,50,51)]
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
theorem conclusion : AffineWireTree.Solves t2198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2198

namespace W113Vega13.C04.N2199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x38b6b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x37f2e,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,38852,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,15283,0x1112010000111,[.raw 2 0x15f7fd5 10 0x133012e012c06013402]⟩,⟨2,68284,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201340133012c06]⟩,⟨2,80902,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,55027,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013302]⟩,⟨2,0x1e003,0x1110210000111,[.raw 2 0x15f7fd5 12 0x133012e012c022408013402]⟩,⟨2,38359,0x11011200011,[.raw 2 0x3d75ff5 14 0x134012e012c022402230a013302]⟩,⟨2,68950,0x2101111000,[.raw 2 0x3fdd57f 10 0x134020133012e012c06]⟩,⟨2,49997,0x102101111000,[.raw 2 0x37dd57f 10 0x1340133012c06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2199.length) := [(20215,0,0),(40020,0,1),(39038,0,2),(38749,0,3),(39225,0,4),(39447,0,5),(38513,0,6),(40081,0,7),(39397,0,8),(39465,0,9),(39535,0,10),(38473,0,11),(0x42f22b,0,12),(0x30f270,0,48),(19691,1,1),(38645,1,2),(39410,1,3),(40084,1,4),(39444,1,5),(38863,1,6),(39828,1,7),(38666,1,8),(38864,1,9),(39279,1,10),(39425,1,11),(39278,1,12),(19726,2,2),(39940,2,3),(40026,2,4),(38691,2,5),(39673,2,6),(38785,2,7),(39481,2,8),(39510,2,9),(39358,2,10),(39109,2,11),(39489,2,12),(20331,3,3),(39676,3,4),(39086,3,5),(39225,3,6),(39097,3,7),(39295,3,8),(39068,3,9),(39607,3,10),(38680,3,11),(39603,3,12),(19703,4,4),(39511,4,5),(38672,4,6),(39209,4,7),(39317,4,8),(39158,4,9),(38947,4,10),(38470,4,11),(39037,4,12),(20503,5,5),(38934,5,6),(39585,5,7),(39076,5,8),(38893,5,9),(38137,5,10),(39950,5,11),(39559,5,12),(20248,6,6),(39058,6,7),(39358,6,8),(39468,6,9),(40128,6,10),(41034,6,11),(40075,6,12),(3598,6,43),(20148,7,7),(38754,7,8),(38914,7,9),(39817,7,10),(39584,7,11),(39372,7,12),(0x2f3ff,7,35),(0x1a4cb7,7,48),(0x10a1ee,7,50),(20199,8,8),(40266,8,9),(39640,8,10),(39077,8,11),(38881,8,12),(20115,9,9),(39832,9,10),(39181,9,11),(38938,9,12),(20263,10,10),(38626,10,11),(39453,10,12),(20307,11,11),(40474,11,12),(0x3d1d3,11,49),(20072,12,12),(0xdb8d5,12,24),(86721,12,43),(0x58dab6,12,45),(0x43abb,13,36),(0x6a255,13,44),(0xb6457,13,46),(0x5b129,13,47),(0x42f5d,14,34),(6708,14,43),(0x3fbb5,14,44),(53420,15,49),(62248,16,45),(18216,16,49),(53871,18,24),(12691,18,43),(41259,18,45),(0x4beb9,18,52),(0x655f0,21,36),(6831,21,43),(183,23,43),(94524,24,29),(0x134901,24,35),(5651,24,48),(31163,24,52),(0x761bc,25,46),(0x38289,26,36),(0x33bb2,27,49),(0x148275,29,36),(397,29,39),(3666,29,43),(0xe7675,29,47),(0x7a174,29,49),(1899,29,52),(0x3334d,30,49),(0x26bbb,31,34),(1748,31,43),(0x85e66,32,36),(45581,32,44),(0x21cf9,32,46),(5578,32,47),(25271,32,49),(0x53a34,33,44),(0x1c254a,34,45),(0x175760,34,49),(0x3504cf,35,36),(0xa20bf,35,44),(0x6ab16,35,46),(24839,35,47),(0xc8a28,35,51),(9342,36,38),(16695,36,41),(0x10c205,36,45),(0x6b513,36,46),(0x21fc99,36,51),(2466,39,43),(23398,41,49),(828,42,43),(32561,43,45),(45771,43,46),(19818,43,48),(0x160a7c,44,45),(0x679d9,44,46),(0x8eda3,45,47),(0x28c9a8,46,47),(0x2c838e,47,47),(0xcb04b,50,51),(0x53c6d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19348,![2,2,-2,-1,0,4,-2,2,-2,-2,-3,1,0]),(718,![18,19,-23,-14,5,40,-22,23,-22,-23,-27,8,0]),(1361,![6,-8,0,-40,-10,11,0,-17,25,23,-19,11,-17]),(43,![5,-8,11,2,7,0,-33,-13,-6,-7,27,40,-13]),(230,![28,1,-6,5,14,-8,-31,5,13,11,10,-40,-26]),(953,![30,21,-14,-40,-29,-34,20,38,-13,2,40,11,-2])]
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
theorem conclusion : AffineWireTree.Solves t2199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2199

namespace W113Vega13.C04.N2204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xce0413d8ed9888b873473e8,0x21011000011,[.raw 2 0x3f75ff5 23 0x1330205370534052d0a220420021d0212020f140c0f13]⟩,⟨2,0xe7863d553974884c3c98700,0x12011000011,[.raw 2 0x3df5ff5 23 0x1330205370534052d0a22021d0218021204110a0b0f13]⟩,⟨2,0xbd72ca333439285b74bf5fc,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x120a313e3571694af4fc3a98,0x1110010002110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0xf71d06b9efa87d1f27f3df0,0x1012010000110,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0xa585808c37107520f3d1fac,0x1112010000110,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x7998e48cd2b7d600301f210,0x1102100111100,[.raw 2 0x17df55f 23 0x5370534052d0a22021d0218021204110a0b0f13013302]⟩,⟨2,0x174665794b64fde0612ed0ac,0x1120100111100,[.raw 2 0x17df55f 23 0x5370534052d0a220420021d0212020f140c0f13013302]⟩,⟨2,0x1baca684fb61550aa3b3e478,0x110010002110,[.raw 2 0x35f7fd7 27 0x1370214340a33053205300a2d0f2814240420021902170c122317]⟩,⟨2,0x5f66d3ca0a997b7f1c70c64,0x110010001120,[.raw 2 0x35f7f5f 33 0x137024b341933193201af2d012b3228062764240a20461d50191e13141202931b]⟩,⟨2,0x71725dc410769626aadc4f8,0x1010210000110,[.raw 2 0x1df7fd7 10 0x1340224040128020b04]⟩,⟨2,0x3cb4167bb54b5182e8bac30,0x10011000211,[.raw 2 0x3df5ff5 23 0x1360205370534052d0a22021d0218021204110a0b0f13]⟩,⟨2,0xf34be70896d727973e6a938,0x10110001120,[.raw 2 0x3dd7f5f 29 0x1340131012f0224080530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x346f06de0ba41c8e2e7a074,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x11cd05b0d404bba354c4fab0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0x15d4a8050e77943cc577318,0x1011011000021,[.raw 2 0x1d75ffd 27 0x133020c0414371931052f012b28242822082008180a13020f2d15]⟩,⟨2,0x87fa2b510fa4ea203f55e4,0x10211000011,[.raw 2 0x3df5ff5 25 0x13302240405370534052d0a22021d0218021204110a0b0f13]⟩,⟨2,0x15d12572b640cbb0358f328,0x1101110021,[.raw 2 0x3f5d5fd 13 0x12b0129192819070137020c04]⟩,⟨2,0x4c20bd871613f0abaec8ee4,0x1001111021,[.raw 2 0x3f7d57d 18 0x13401310128022402230a01340224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2204.length) := [(0x12f9611a794fa972509ad29e,12,43),(0xe9c76948a646fa2132aaae8,13,13),(0xf2b663e0ecb6db986a4a888,13,22),(0x908601f7347bfa8a1857ff0,13,25),(0xd83295653ea072536ccfed8,13,26),(0x5cca7a6034ae84fb53dc52,13,43),(0x768d7994eb62e6dde1f84c4,13,48),(0x55b59a5d8e4f6643943ffc2,14,43),(0x161f542eac4e4445beb6330c,14,48),(0xc81f514760cee843a4c567c,14,50),(0x1c8fef871d0742c5202de6e0,15,15),(0xe58c0b00947a25e2a063b20,15,33),(0x6375d0d1398c7069e5d1556,15,43),(0x2209b720c687e161f1e107b8,15,45),(0x352aa7fb9688cd60cd6055b8,15,50),(0x11586e296128087aef965ecc,16,45),(0x1695b5778e63b5dc1dc61ae0,17,18),(0x2e93b27b49e22445e9fa49d8,18,18),(0x1465b4607fe5f1913a55aee0,18,25),(0x23791db11c7d7d0039bca168,18,26),(0x1883593793054be54b3a2730,18,32),(0x32bffd5b6c9375306930690,18,42),(0x331c6b472a54978ef179534,18,43),(0x7c832635ee739b37cf611b0,19,43),(0x896b3134f53d446501630a0,20,24),(0x1489d615936e78132ed9bda0,21,45),(0x2549efccb323fa067382f46c,21,54),(0x18aada8630fc674bcf160430,22,24),(0x231838bb958b20f9beb5e68,22,25),(0x1e993cc5f440c979573da430,22,36),(0x1207ea2078502704d21f79b8,22,53),(0x34f7ea5a52d50ebf1a9392f8,22,54),(0x3e1e08fbc00600a64ae8a6f8,22,55),(0x2a9059332e0f8eda07e20e60,23,45),(0x6f900dacb80a199f549dd92c,23,52),(0x11a5c273552617095102f4d4,24,50),(0x185f9e3ebbd364ef49a09a0,25,38),(0x202095e75dac20c03fd0716c,25,45),(0x1019bde99a3ab9f20cd11420,27,29),(0xe60a42da58c27b486b25bb8,28,53),(0x263ca02e428be18f8aa531ec,28,55),(0x1bc0f8ddd2e3b8ebc65cb820,29,31),(0x176357bd7ddc72c12c1679c,29,38),(0x204a119197f4cf1ff6f95ac,29,41),(0xf4d00020569679b8613de8,29,42),(0x1b808273125e0e275f5e6988,29,55),(0x2102948f1ad835261a1e5780,31,45),(0xfeba10b6cc2f6768b40080,32,38),(0x95e9ddbbd23311a6fb928,32,41),(0x10a4039df277db0522d76e4,32,42),(0x1620d7e4ad248f0c331db7b0,33,53),(0x195adcec02658a20c94ec0c8,33,55),(0x37b95757cd2598c9a44d5b4,34,39),(0x2c28d93b36fc1291357b5a0,34,41),(0xe9af03363d62d8ca07a554c,35,41),(0x18940e0a873fc9c024ddb0,35,42),(0xd4407f82cfc7b32c81d6582,35,43),(0x32fb0a69c7a05f14a4d75d8,36,38),(0xc72254b7820190c48fb636,37,43),(0x33ce5caefcca7dc22c902f4,38,40),(0xbf066f0a9549bc389f9666,38,45),(0x36a85450d0e6d04a307d1c8,39,52),(0x693405662ab6265399ac04c,39,54),(0x820a832a75f039a450749ea,39,55),(0x1a9284c14dad17bea86ca4,41,45),(0x253eb2045a3657417ac26ce,42,45),(0x21c2d727c5880cea82dfef8,42,51),(0x6ee13363b2b6e84ec688d12,42,52),(0x4cd48fd8d05118c40cd885,43,43),(0x4e252d54d7d8be0eba30d40,43,52),(0xb4587495b604ca2ab10c2fb,43,55),(0x3428aabe60e61b921d45b8b6,48,53)]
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
theorem conclusion : AffineWireTree.Solves t2204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2204

namespace W113Vega13.C04.N2205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd57594401f3630,0x11011000021,[.raw 2 0x3d75ffd 15 0x133021930012b012632243222190b]⟩,⟨2,0x51cbecfb5710b0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x46308a6af9b80,0x1012010000110,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x173946da9aada0,0x1112010000110,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x8ab43dc69aa90,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x2ce2f719c5a970,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13701340131022402230a012f020b04]⟩,⟨2,0x10f2840ad1330,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x3531d9212e64c0,0x10210001110,[.raw 2 0x3df7f57 14 0x1340131012f0224080137020b04]⟩,⟨2,0x1745f1212e62f0,0x110210001110,[.raw 2 0x35f7f57 14 0x1340131012f0224020b0a013702]⟩,⟨2,0x228fbf3928ed30,0x1001201110001,[.raw 2 0x1f7d5fd 14 0x1370201340131012f0224020b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2205.length) := [(0x67dbe9c84caa40,10,35),(0x79b79ddbcc917e0,10,36),(0x227b0c3bdc7550,10,53),(0x1af50cb29294370,10,54),(0x1622058673d0ac0,11,13),(0x2f23408fb225600,11,15),(0x11cd9a8760a2920,11,26),(0x166f5bcb8ce040,11,41),(0x2a4c1219d170940,12,29),(0x147625bf00bb20,12,32),(0x89f1940feef6910,12,52),(0x14786b4cf8e514,13,45),(0x80701f2bf100,14,43),(0x88a29ec1cf62e2,14,45),(0x1aab95801c620,15,36),(0xf6fa0f04ce41a4,15,45),(0x17585dde6287b50,15,47),(0x1f341891851f8b0,15,49),(0x1a2af789fc421e,16,45),(0x9646ccfa71bc00,16,49),(0x248cceb7af77b0,16,54),(0x41fe17eeb536a0,17,18),(0x6fdb1b42c05a0,17,32),(0x101dd432c38f780,18,18),(0x2a2edd21fde150,18,43),(0x4126b8de7aace8,18,45),(0x3f3585f0c0e370,18,55),(0x4939d3ecf97520,22,35),(0x7d360d448a3de2,23,45),(0x1cc7661a60b2010,23,49),(0xaa84571f49200,24,29),(0x34dd864835ed920,24,34),(0x81db195a8f090,24,43),(0x9f672cef920fe0,24,51),(0x379a10308115c00,24,52),(0x1388b2392b3afae,25,45),(0x6b33ab50ddc6c0,25,49),(0x663c34eb5ad5d0,28,54),(0x39e8bdfd60ee0,29,35),(0x53f843d8fe890,29,43),(0x2469052548c120,29,48),(0xb0b2bb7fc23230,29,54),(0x8609db37e3b0b4,31,45),(0xa76857a72d3840,31,49),(0xaa84571f49200,32,32),(0x1ec72d7ae5c2420,32,36),(0x72b027a9f2010,32,38),(0xb2bdfc2cbdea0,32,43),(0x932b93b0c6d830,32,48),(0x3feafae9498cc0,32,54),(0xa361ec8155460,33,36),(0x2c17fa1c074b260,34,35),(0xb31d1e8eaaaf640,34,36),(0x3719406072fc630,34,48),(0x2ca9072d03edaa0,34,53),(0x3f3975649d5a10,35,46),(0x7aba815bb23830,35,47),(0x23d9d8f5ccf6610,35,50),(0x940e98cf54841c0,35,52),(0x3f13d9ad23f7560,36,36),(0x400c6941a306082,36,45),(0x1bab83b0ef02b80,36,47),(0x512004ea3c41040,36,50),(0xfdf4a82454716b0,36,52),(0x22185cb3bbf2f2,38,45),(0x288df9a3e2fd8,43,43),(0x3b349089236638,43,44),(0x13dce6e044b800,43,49),(0x2713bd1e26690,43,51),(0x67820767b0d80,43,52),(0x7d53aeab227d8,43,55),(0x12613a9ef35b212,45,45),(0xf0e638d9854e01,45,48),(0x21859f270239f9d,45,54),(0x3ac214303c02878,47,52),(0x24d8a49e2a5450,48,49),(0x62e97ebf7565220,48,52),(0x26caaac333c5ae8,48,54),(0x4d0dc71d89c670,49,49),(0xd33a6a7641ab60,50,53),(0x50308d08b026388,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2205

namespace W113Vega13.C04.N2206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2c7ac9c64b86acaf279ce,0x12011000011,[.raw 2 0x3df5ff5 25 0x1330246360f350f2d022b06200a1c10180412040f100e5015]⟩,⟨2,0x1e077e2246a99b60beb3e,0x1102100111100,[.raw 2 0x17df55f 25 0x46360f350f2d022b06200a1c10180412040f100e5015013302]⟩,⟨2,0x1010aac0caf88782aaaec,0x11011000021,[.raw 2 0x3d75ffd 31 0x1330232360f310f300f2d042b1e24082106200e19061308121410140f731b]⟩,⟨2,0x6e27f3145efd271d8b40,0x1100100111102,[.raw 2 0x17df55f 10 0x1360135012d06013302]⟩,⟨2,0xa4e21fc95d669a2a7c94,0x1100100111120,[.raw 2 0x17df55f 31 0x32360f310f300f2d042b1e24082106200e19061308121410140f731b013302]⟩,⟨2,0x211681c70e5d31b754cf2,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x3e53ef479f74a4067e482,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x2afd3d9f2f4a8cdd27a72,0x110011000211,[.raw 2 0x35f5ff5 36 0x13502029d3603b334053002ac2d062b0298283a20021d061c0219401804143e1105e91b]⟩,⟨2,0x27314d8e3fc5bbc332786,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b01263224190901360133012d06]⟩,⟨2,0x15c8e0a4e51a3edde83d0,0x1002100111100,[.raw 2 0x1fdf55f 36 0x29d3603b334053002ac2d062b0298283a20021d061c0219401804143e1105e91b012c02]⟩,⟨2,0x3d5ad3977e1d9fb17845c,0x1012010000110,[.raw 2 0x1df7fd7 10 0x1340201360135012806]⟩,⟨2,0x3b6217e00626e228e9a8,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1360135013406012802]⟩,⟨2,0x31c4ee92420c3a1cfd04,0x1011011000021,[.raw 2 0x1d75ffd 39 0x133020c0402de3601af3504d831322f1f2b062907842406d2227820321e0a196e183c0f07841b]⟩,⟨2,0x2d3bba957d38e888670ea,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x14c5bbcce0ec2d1df23c6,0x1101200111000,[.raw 2 0x177f57f 35 0x136027d3503a933192f192e01c82d0a2b0129092605bc241421321b14170a1503f41b]⟩,⟨2,0x2bf467a213ca634d415e2,0x100100111120,[.raw 2 0x37df55f 39 0x2de3601af3504d831322f1f2b062907842406d2227820321e0a196e183c0f07841b0133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2206.length) := [(0xa9bd04a31553830700bc,13,14),(0x1624883ccfb720fefef7e,13,44),(0x10d769d61be9f9aabccce,13,48),(0x2c5dac1d3210a5b4083dc,13,49),(0x28c7a9db5f1d3213f09f6,13,53),(0x1a1309be4137fdb588466,14,49),(0x71d73c36367bcae0d8216,14,53),(0x39e8f7bea6cfc2cb36370,15,15),(0x2523834a80e77e47d01bc,15,16),(0x2b619c8f4788c53acb9c0,15,31),(0x7a61f351295d238410c6,15,43),(0x98314db2dfe3c2a0ee020,15,45),(0x17d14e0563ba668d6a02fe,15,49),(0xcfadea00faade4a654ac,16,43),(0xd2a4b8f78e59ad8fa63ae,16,45),(0x5b126639d5382b1deb38,16,53),(0xd009a843da6a3a9cde33c,18,18),(0x1def99ad05d606120a2fc,18,43),(0x28666a3217b3c62a977e,19,43),(0x108540df9475a98fd99fce,19,49),(0x73a2b5ea40e7f934d9640,20,36),(0x8423c3235d826cc685ad8,21,52),(0x1a0b5ab4142b683d651f8,22,36),(0x2ec3070f773c58c98a6c8,22,52),(0x5011a05ec0e59697ef350,22,53),(0x1c6345ca2fce7831f1f180,23,35),(0x73c1d108e15a98f52d74,23,43),(0x9d4d9cb403fee414503de,23,45),(0x4777e6dcf0c949e71d114,23,52),(0x1d46adc7987766b1f2c0,24,29),(0x1b737f4ceefb06d92d2ccc,24,34),(0xfc86ce989ba773419c2,24,43),(0x127208cbdf94f9f32e8c8,24,45),(0xd7086347a302bf4be7e56,24,54),(0xdd6d2aa64ba899c06df0,25,34),(0x61a4404d7b86f50af204,25,35),(0x3dffac204db0ae5109d78,25,54),(0x186f49b7e072d6b63e800,26,49),(0x8fece73a194b38383384c,27,54),(0x21fcae2aaf65f26dda390c,28,36),(0x2cd4caf0b1068e9c0a024,28,49),(0xe1a4c3fee9af2827db5e2,30,49),(0x57cbac7985f89facc098,31,43),(0x4214a7ac271d575dc65fe,31,45),(0x3b30e13f01ffa6dc02920,31,54),(0x1d46adc7987766b1f2c0,32,32),(0x1a2eb6727fbec66f3468,32,38),(0x33c46bf54578381e7fa4,32,39),(0x5fd43cdf3e79a8cfc016,32,43),(0x4ffa950cdb7378d932ad6,32,47),(0x16688280b35717ae7830,34,41),(0x101ed51874b2c2d059322,35,38),(0xdb08bd9343521a486b3a,35,39),(0x1e45fb025ee2341c741f6,35,41),(0x9d3d3bca354491594b7e,35,42),(0x4a838b0b05dfc3f8d38aa,36,38),(0x3357246904af7762b91e0,36,41),(0x1df93108995239a8cfe36,36,42),(0x2867970abceb2731599c,36,43),(0xca3181755327560ebece,38,45),(0x9f714abaaf54f284fa05,38,47),(0x3a80355a25d00fb152c,38,50),(0x10967789f6003e8872168,38,51),(0x1583ce244bcefa59739e3,38,52),(0x2472f79a15305f43788b4,38,54),(0x4f3b4abc52cf2802a59a,39,52),(0x5ecf9759c34502f92002,41,53),(0xdc7809185be5e5ffd28,42,43),(0xf9ff0fdb690f31d31e2,42,49),(0x18533bf278fc6ac0b78d,43,43),(0x7838166441b17c520d8d,43,45),(0x7a51b1a8299c78c6d5388,48,48),(0x1338bf3042b3a2f729c9a,49,49),(0x1422f27e1d8223b06f9c6,50,52),(0x6b52eed8b7787ee8c6120,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2206

namespace W113Vega13.C04.N2207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xaedfe129a54133c17cd7e,0x12011000011,[.raw 2 0x3df5ff5 28 0x1330201af35642e4b2d072b0226281c281832110a0f05bc0b02f715]⟩,⟨2,0x9ff69b3fae895aac0c79696,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293357d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x5c295b3a6ff024b29d39ca2,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293357d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x2414f927b974f09a10dda4a,0x1102100111100,[.raw 2 0x17df55f 28 0x1af35642e4b2d072b0226281c281832110a0f05bc0b02f715013302]⟩,⟨2,0x269ebad4eeb3af0ff3bf4c4,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013302]⟩,⟨2,0xd3f758f57d76cdf8b97948,0x1100100111120,[.raw 2 0x17df55f 32 0x5a357d312d30232d0e2b6e2414230e200e19321324124010680f03811b013302]⟩,⟨2,0x31561e78d7e3707b7b7db4,0x1000100111120,[.raw 2 0x1fdf55f 32 0x298352d322d305f2d0d2b022601b4243a2112204c193a10120f03a419012c02]⟩,⟨2,0x48b0aa7693841a27ee4ada,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13502192d322c012b64240a20021f0c1b0219020f0a0e28075017]⟩,⟨2,0x6efa13a421272e1f44bbf44,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x299cd92eb2fb55dd0353a22,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x552d365ceae6b6d1308233a,0x1101200111000,[.raw 2 0x177f57f 33 0x135020b043c33052f192d012b64240a20021f061b021906180a0e020d0a07411b]⟩,⟨2,0x633dee21af88ec0c8ecc68,0x1012010000110,[.raw 2 0x1df7fd7 8 0x134020128020b04]⟩,⟨2,0x21c594d8d3b7f9e83f1cdb6,0x1112010000110,[.raw 2 0x15f7fd7 8 0x134020b04012802]⟩,⟨2,0x2718581ff8146ed0c713b80,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090135012d012c06]⟩,⟨2,0x1fb91cbcfbd1f48ccaa960c,0x110211000111,[.raw 2 0x35f5fd5 27 0x192d322c012b64240a20021f0c1b0219020f0a0e28075017013502]⟩,⟨2,0x32735343805d32959f05312,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩,⟨2,0x1883200b303593dcbf42a8e,0x1101001012011,[.raw 2 0x177ddf5 6 0x13002012f02]⟩,⟨2,0xcfd2c33c981fcd0b3329ac,0x100100111120,[.raw 2 0x37df55f 39 0x1af3504d831322f1f2b062907842406d2227820321e0a196e183c0f05bc0b07841b0133020c04]⟩,⟨2,0x106f8de9732d8d740b47db6,0x1011011000021,[.raw 2 0x1d75ffd 39 0x133020c0401af3504d831322f1f2b062907842406d2227820321e0a196e183c0f05bc0b07841b]⟩,⟨2,0x350ff992f92c36b30dcab0,0x1101001110021,[.raw 2 0x177d5fd 29 0x530022b78230220021a1c131412020e160d7d1301340131012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2207.length) := [(0x67e42348a65d06f353491c,13,14),(0x796ee6e1a632caf3418ff0,13,22),(0x629c60841e79d985b2865a0,13,31),(0x2314d77e89618246a159e3d0,13,35),(0x3e74435e594c92137e01aae,13,44),(0xaf70a5156cc6bd88c66e62,13,50),(0xecc2182e016801bc38779c,14,14),(0x4c9e1775134e594642fb3be,14,48),(0x4c8e336b6f0a31654e5bf2c,15,15),(0x7bd0ad73aaa7c2506b3e7b8,15,31),(0x44ddd2cab1abb8c0cbbfec0,15,33),(0x3601b91d1dd7c6754a1ab2e,15,50),(0x1950799d814cc14209c7e2e,16,43),(0xac8be67a3016633b741a3ea,16,45),(0x1b5805f32e6d2258ec8734c,16,49),(0x7eca7306485e588d844c58,17,32),(0xfd2df66425cc52b54eb1bd8,18,18),(0xbf38f7c244c06c357107344,18,32),(0x3cc8c1f57cee956e8459442,18,43),(0x5167834692391ed8f8500d0,18,49),(0x61d18bfd430561ebf72a158,20,36),(0x292f48750e4748f91f416b4,20,45),(0x1a6e9abec0e8547201eda14,22,25),(0x1f9439dd695e50700b9c2418,23,35),(0x17c1c02e8e8423dd6b7b718,23,43),(0x23b9121647f289afc501e094,23,45),(0x556c78a562778ee615be548,23,52),(0x251683fa8d964e7a34d7d66c,23,53),(0x46ce6a02770f0d42cee8528,24,34),(0x8a3351557db4a46294a190,24,43),(0x604099663ecced5ce93d56,24,45),(0x125fbaedb66ef835ada0918,25,29),(0x6ee33743684d114ef1bcb0,25,41),(0x290c131363d90e3d5530316,25,48),(0x9de145762c47190e4bfea12,25,51),(0x1482a6f18de1d32961cb12c,26,35),(0x10bae88c8ad10f0d9261ad50,26,45),(0x20c01e7d626c97d981b7d16,26,49),(0x3ad20959ca0e0a249a8340a8,28,36),(0x125fbaedb66ef835ada0918,29,32),(0x17ceec0de9aa15794b38dbc,29,36),(0x4eccb4d5f5a088b5c40c65e,30,49),(0xb8d788d46aa2683c66dae98,31,32),(0x4fc924f035545d7d73d0100,31,35),(0x2e02e2cb9374e355d903436,31,48),(0x4118c9992ff8a454e623e96,31,49),(0x300fd03989deeef3d62b988,31,50),(0x142e4f56afb822f3f82206,32,39),(0x20a0097b2e0b5a1dad505c,32,42),(0x14099ce0f970ac1d0a65620,32,43),(0x54e14f889748b77182e4afe,35,38),(0x15d287a79220799fcf2ee52,35,39),(0xd7cf9859d5277697addc44,35,41),(0x28f14f2dd60b607ce42b072,36,38),(0x22fd7328a02cd51b878d7ec,36,41),(0x85a18f24bd6f24cd5162c,36,43),(0x16bde7e12863b639f574b12,38,51),(0xc0004a3b58865eeb8cc9b7,38,52),(0x6eb4c81a95532bd1b31b41e,38,53),(0x39266f7231541d7877346,39,43),(0x1fe70d78e917f087a572cad,39,45),(0x17c4ab1929583142a107184,39,51),(0x3f7f35df7c0676ce1167a5,41,44),(0x2f010be73c2b68ef3bc701a,41,49),(0x5ebd46990f95d3f7ed8ecb,41,51),(0xdd8343f9645dd17394e32,42,43),(0x3db7d20ee539dd0bddbee0,43,43),(0x238c4b1a960a6994131f88,43,45),(0x176f260b9cbc0f09ddbc00,43,47),(0x1a92bceadd2a1a2b0415347,43,53),(0x21b61548b08aa2f2120f2fd1,48,48),(0xe5aca09b686b1e9efa571ac,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2207

namespace W113Vega13.C04.N2208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6090a273b84f8e260,0x11012000011,[.raw 2 0x3d77ff5 13 0x133021934012b0126320c1909]⟩,⟨2,0x2ed650cb2330791c0,0x11011000021,[.raw 2 0x3d75ffd 15 0x133021930012b012632243222190b]⟩,⟨2,0x89200c1d481521e00,0x1011012000011,[.raw 2 0x1d77ff5 13 0x133020c041934012b01261907]⟩,⟨2,0x718766e5ff047ae60,0x1100102111100,[.raw 2 0x17df55f 13 0x1934012b0126320c1909013302]⟩,⟨2,0x84c18be2e91b4c7c0,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x1f38ed5ae64d5b620,0x100102111100,[.raw 2 0x37df55f 13 0x1934012b012619070133020c04]⟩,⟨2,0x2fffd319c45cb72e0,0x1101001210011,[.raw 2 0x177ddf5 23 0x530022b78230220021a1c131412020e160d7d13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2208.length) := [(0x11f73c053fa79832680,7,34),(0x3e181ee5657379f3a0,7,46),(0x13a82b813c7b326fc0,11,14),(0x5a62378209e8b3c00,11,22),(0x135cb7b5b7d490a240,11,28),(0x5cc3b3c4e0e13ec0,11,32),(0xfc476dd399f199780,11,33),(0x254071bd06a0bb3a60,11,46),(0x2bb19a046195ba460,12,41),(0x8ab89a646c8a1c3c0,13,36),(0xda16de587757640e0,13,49),(0x6cc819dcf84774480,14,18),(0xa21aa7b277e297240,14,34),(0x3cf134c0dd7b9dcc0,14,45),(0x28d5bd1ebcf2a6de0,14,46),(0x2967e532e8459ffc0,14,49),(0xcf148dda44ca9a0,15,43),(0x2550fdf897645bbae0,15,47),(0x1e8f981a89daf4f780,15,48),(0xad1c32fa3f86b1d2,16,43),(0x3a49fc7bca3ad5740,16,45),(0x2b18a4d8a44f91aa0,16,47),(0x929d52780359545e0,16,48),(0x1022765ddb035708c0,17,18),(0x119ab929d386fb80e,17,43),(0x1697ec4241c2c3ec0,18,18),(0x34793ae7b28209ec0,18,23),(0x97e895527ee96b500,18,24),(0x4c2d23c29ec809800,18,35),(0x2a254dd4f1e3d04c0,18,43),(0xec408ee482bd6f8c0,18,45),(0x229f73ab0d1f62a040,18,47),(0x16433204124c1e2b00,18,52),(0x2a6de1c31daddee380,22,36),(0x1b7933390adee92980,23,34),(0xc54e8465b63b1820,23,48),(0xc3fb5ec8b06f0300,24,24),(0x2eb666a21fa4fa300,24,29),(0x20b52a9ec2de5d3c80,24,34),(0x471de689d3054300,24,39),(0x3e1d20afd0260d12,24,43),(0x149ff561c6396220e0,24,46),(0x1a7402f7dcf4918840,24,51),(0xed0f17b47227b6500,25,48),(0x4b650f2cc307b2d2,26,43),(0x278e339acb6862040,26,49),(0xbd7b3f952e75d7e40,27,49),(0x109697ecb410fb3f2,28,43),(0x97e43e1d007fdb0e0,28,52),(0x48aa3bd2ea4fc2c0,29,31),(0x294c3b0c55233a9780,29,36),(0x1fbe0b7fafb31b3c0,29,47),(0x2338f574701cf04fe0,29,52),(0xe30bf6ade60da640,30,49),(0xfe0639f718e9ea000,31,46),(0x15117c43dea9c5a80,31,49),(0x2276b0b5949e0a000,32,32),(0x142776017352ea2a40,32,36),(0x9c6a7718188a65f2,32,43),(0x80a20060b58ed8fa0,32,45),(0x26705ce37f3d4b3fa0,32,47),(0x53b0fbc2e0495a680,34,35),(0x19f867f4494d0f726,34,43),(0x2c03c4b8ec979aca0,34,47),(0x940454eddab60e260,34,50),(0x2e5dc8fe67f4813a80,34,52),(0xa304a02aeaa7a1c20,35,45),(0x212d6956750e6fa40,36,38),(0x3aa71636f9aa0960,36,39),(0x27f36d24a562b90780,36,46),(0xf33842de2c640cd40,36,50),(0x4f7f7b804dfeb443a0,36,51),(0x13c2ef72545cf23d0,38,49),(0x204db3d6727a50750,39,49),(0x153fa29dbc98d6b5,42,43),(0x26f6fae53ab08170,43,43),(0x17f0fc8dd96ccb853,43,47),(0x6490576a19ed0fb0,43,52),(0x1308ce260c95555580,44,51),(0x6a2f3082e5095ff10,45,45),(0x2c1954dc009900ecd0,45,48),(0x294c1ee9946110ed70,45,50),(0x155a831533065986c0,48,52),(0x2070dc5a8b8a8830a0,49,49),(0x225780074d96a373e0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2208

namespace W113Vega13.C04.N2210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6a8630671e13735582,0x10210101100,[.raw 2 0x3df775f 27 0x12f0232323230192e012b012764240a1d0a1814130a0d320c7d17]⟩,⟨2,0x1138cb54d50adc2b9c08,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x438c898881dc60ca0e4,0x1010210101100,[.raw 2 0x1df775f 30 0x12f020c040293320196310b2b06290a1f3c1d0a1832170a13321003c215]⟩,⟨2,0x3d9fe81d540cd6ffdc4,0x1010110102100,[.raw 2 0x1dd77df 8 0x12f020c04013102]⟩,⟨2,0x974baa20153356554e6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020c04012802]⟩,⟨2,0x8548cb73449010e03fc,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0x1e53aa2e6c16fc220dc,0x101201010011,[.raw 2 0x377ddf5 30 0x293320196310b2b06290a1f3c1d0a1832170a13321003c215012f020c04]⟩,⟨2,0x18fe36a3b891094a7ba,0x10110100102,[.raw 2 0x3dd77df 14 0x132012f012e022402230a013002]⟩,⟨2,0x1bf823e179fdbe6736e,0x11010001211,[.raw 2 0x3d77f75 21 0x131012f012e061932012b012632243223320c190d]⟩,⟨2,0x3377c437e9801c4ccfc,0x10210101110,[.raw 2 0x3df7757 25 0x5311430502f012b02210a1d0c1902140c103c130132020c04]⟩,⟨2,0x579c376c255afb5574,0x1010210101110,[.raw 2 0x1df7757 25 0x1930372f012b322402210c190c140c103c0c320a5515013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2210.length) := [(0x959022d68305d83c74ec,3,13),(0x209dcb8a84bfd4deee0,3,38),(0x2da24c3e84593f552d74,6,13),(0x1ac58de09702e4150d2,6,38),(0xf836895cfaa36f29e0,6,51),(0x5a9d13de7ca8e60fa64,12,27),(0x4ebcf0b3079fb41bfac,12,38),(0xd485af790a0395ed1e,12,39),(0x5a53fcee0833aa506de,12,42),(0x8689f364f502d3458d8,13,13),(0x76e6234162bf516aac4,13,32),(0x67e09658efa4450dc8,13,38),(0x27096cc1c9cc9de19d2,13,43),(0x322cfabeae117f45faea,13,46),(0x2f7fed6081702da16a5a,13,47),(0x88c64982524d872a5c,15,43),(0x531e85981472f59d04c,15,48),(0xba5bc6e4386f1b91c24,16,40),(0x1d9bb5eb66c0b0391f2,16,43),(0x6ba9b76f13141dee266,16,45),(0x16c4418bedc24f52f952,16,50),(0xed17632ff0e7ccca5c,17,43),(0x3f059d330eeb021b3e4,18,18),(0x19f959e04b60d658b964,18,35),(0x6dcb4dec0f07a74b38,18,39),(0x1c0d5d918d8534ef4c,19,43),(0x5f4a3b8a5b8ca956940,19,48),(0x65cc8ddb42cf173fe2,20,43),(0x29cfa04b77d9f8adf884,20,47),(0x159dc5c52c743e21afbc,21,47),(0x7449e0be83c3bde8e06,21,49),(0x7dc51b2fed26e9106f4,21,51),(0x3a766ece068e02f188ec,22,36),(0x3d67d9b06cf535b20d10,22,49),(0xd3f3dcc5d5bbd213b04,22,50),(0x9bfcb552ff50626dcec,24,32),(0x67460bfba5a1e3899e84,24,35),(0x2acca5a13dcd24f8a94,24,45),(0x24c2e54784ca095dc930,24,46),(0x7ff49e0f192b2972bfc,25,25),(0x262a1f037b24b503558,25,32),(0x3e4250c1fcfadfebdec0,25,35),(0xe5b79e6e93678fe30,25,38),(0x1a8c444c4a7078d8558,25,45),(0x656eb4dd5b1fd69252e,26,48),(0x8d62ca1b9275dbff8c,27,43),(0x79749ebdc197e52d828,28,36),(0xbc13b1095ee953bb00,28,39),(0x423236476149edfe648,29,29),(0x111ec6e367845564b2,29,39),(0x1cdf9d0e57f51290b8,29,43),(0x3d64af7df40ba8b5e66e,29,50),(0x69e2e98e325bf17e3b2,31,47),(0x2dc91cf6fc9ebc07c3b4,32,36),(0x1053efc93f236929926,32,38),(0x2bb646fa96c98d34d3c8,32,49),(0x36e88831df6d4f9565da,32,51),(0xa7fed11eb6ef268eb8,33,43),(0x59c8760ec02225e25a0,33,47),(0x1a103dc4f2d93e1fe0fa,34,50),(0xd8677f5015179bdb3260,35,36),(0x9e6313cb854a14b4e28,35,39),(0x9d8aa806acd6c93e16be,35,50),(0x131e8dbe192e139242116,35,51),(0x121152e2d404ab64d8d6,36,45),(0x51b042e246cda45f,38,38),(0x129cf9b359b6f2ff84d,38,47),(0x27f019f64aff243aed,39,40),(0x154d36041a2b7d8662,39,43),(0x447aa29b961507f442,39,45),(0x1251d127c79bc85999c,39,46),(0x1f0fcd88874ddc8ffd,39,50),(0xba4f26117819bfe63b,40,51),(0x2ba5819fa1e853794bc,41,48),(0x3bfc5e57aad9e30572,41,49),(0x18dc58f642249a3d9e,42,43),(0xbf0273e7e03010f5d,42,48),(0x6c7c55895886458d1,43,43),(0x38fdafdaedee9ccfc8a,45,51),(0x6b9fbf6937ba46d4730,46,46),(0x63279eafbc824cfd2b6d,46,51)]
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
theorem conclusion : AffineWireTree.Solves t2210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2210

namespace W113Vega13.C04.N2212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,43508,0x1010110201100,[.raw 2 0x1dd7f5f 34 0x12f020c0407b63205a331262b212913922301fa226e1e6e1c3c1a32196e130eec17]⟩,⟨2,0x1ea0c,0x10210101100,[.raw 2 0x3df775f 27 0x12f022d342832022b0a24141d021816121210020e020d500c5f17]⟩,⟨2,77999,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,0x52ea5,0x1010210101100,[.raw 2 0x1df775f 30 0x12f020c040293320196310b2b06290a1f3c1d0a1832170a13321003c215]⟩,⟨2,62677,0x101201010011,[.raw 2 0x377ddf5 30 0x293320196310b2b06290a1f3c1d0a1832170a13321003c215012f020c04]⟩,⟨2,29279,0x1101001010211,[.raw 2 0x177ddf5 27 0x28320f30282d042b1e230420041a08121011140e1e0d7317012f02]⟩,⟨2,34623,0x1101021010011,[.raw 2 0x177ddf5 8 0x134020b04012f02]⟩,⟨2,11852,0x1101201010011,[.raw 2 0x177ddf5 27 0x2d342832022b0a24141d021816121210020e020d500c5f17012f02]⟩,⟨2,28606,0x1010110100102,[.raw 2 0x1dd77df 16 0x132012f012e02240223020c0c013102]⟩,⟨2,24147,0x1011010000211,[.raw 2 0x1d77ff5 19 0x12e0219321930192f012b012632243223190f]⟩,⟨2,69600,0x100101111200,[.raw 2 0x37dd57f 19 0x19321930192f012b012632243223190f012e02]⟩,⟨2,5550,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13402012f020b04]⟩,⟨2,0x21949,0x1100101110200,[.raw 2 0x17dd5ff 21 0x1932012b012632243223320c190d0131012f012e06]⟩,⟨2,9539,0x100101110002,[.raw 2 0x37dd5ff 14 0x13202240223060130012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2212.length) := [(4964,0,0),(10035,0,1),(9763,0,2),(10052,0,3),(9932,0,4),(10081,0,5),(9805,0,6),(9743,0,7),(10182,0,8),(10099,0,9),(10022,0,10),(9857,0,11),(9967,0,12),(5055,1,1),(9742,1,2),(9936,1,3),(9639,1,4),(10336,1,5),(9988,1,6),(9790,1,7),(10189,1,8),(10126,1,9),(9915,1,10),(9906,1,11),(9906,1,12),(5115,2,2),(9885,2,3),(10355,2,4),(9732,2,5),(10365,2,6),(10108,2,7),(9805,2,8),(9704,2,9),(10293,2,10),(10136,2,11),(9876,2,12),(4989,3,3),(10017,3,4),(9937,3,5),(9937,3,6),(9983,3,7),(9943,3,8),(10003,3,9),(9916,3,10),(9957,3,11),(9993,3,12),(0x539cd,3,15),(0xbef09,3,16),(0x3706e1,3,34),(5136,4,4),(9737,4,5),(10226,4,6),(10285,4,7),(9660,4,8),(9671,4,9),(9984,4,10),(10259,4,11),(9967,4,12),(5010,5,5),(9621,5,6),(9699,5,7),(10133,5,8),(10214,5,9),(9967,5,10),(9675,5,11),(9973,5,12),(5012,6,6),(10129,6,7),(9696,6,8),(9764,6,9),(10118,6,10),(10035,6,11),(9975,6,12),(0x222f7,6,15),(0x4c39e,6,24),(5049,7,7),(9900,7,8),(9864,7,9),(10179,7,10),(10094,7,11),(10018,7,12),(5040,8,8),(10147,8,9),(9744,8,10),(9778,8,11),(10008,8,12),(5099,9,9),(9801,9,10),(9840,9,11),(10028,9,12),(4872,10,10),(10145,10,11),(9991,10,12),(5013,11,11),(10026,11,12),(0x394611,11,35),(0x538c9,11,51),(5027,12,12),(0x20531e,12,24),(14805,12,51),(2173,14,14),(0x33a13,14,49),(0x1cb36,15,47),(0x24a43,16,35),(0x4e582,16,45),(9403,17,43),(0x34b96,17,49),(0x87254,18,35),(0x32daf,18,45),(0xe8045,18,52),(44341,19,43),(0x35130,19,47),(67004,19,48),(0x7f9a4,19,50),(0x3d71f,20,47),(0x1954c,20,49),(0x3cb9c,20,50),(2399,21,43),(12703,22,43),(0x40103,22,49),(0x253cb,22,50),(0x4de29,23,35),(0x1e41b4,24,35),(0x35d27,24,45),(0x1cf31,24,46),(0xd1cec,24,47),(0xc52a6,25,35),(2435,25,43),(1033,26,43),(0x527dd,27,47),(0x32596,27,49),(6709,28,43),(0x5ce07,28,49),(19984,28,50),(21215,29,43),(0xd3e1c,29,47),(0x8263d,29,48),(39706,29,49),(0x10cc3f,29,50),(12590,29,52),(4574,30,43),(0x14ebb2,32,36),(3869,32,38),(7087,32,39),(737,32,43),(0x5c065,32,49),(0xe5770,32,50),(0x33197,32,52),(0x166030,34,35),(29891,34,43),(0x92cc3,34,48),(0x30e5d4,34,50),(0x767f28,35,36),(0x9f9a1,36,45),(0xd07d8,36,51),(0x62a66,37,47),(8765,39,45),(13965,40,43),(15684,44,52),(29870,45,48),(0xa3479,45,50),(0x3ac1c,46,46),(0x632da,48,51),(0x16131d,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62257,![2,3,-4,0,-4,3,-3,-3,3,3,-2,-3,0]),(236,![20,28,-37,0,-40,32,-32,-26,28,29,-18,-26,0]),(527,![22,-11,16,0,-25,26,14,21,-11,-9,-40,21,0]),(0x2c27c,![4,0,1,0,-2,-2,-2,1,0,0,2,1,0])]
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
theorem conclusion : AffineWireTree.Solves t2212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2212

namespace W113Vega13.C04.N2213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,33656,0x110100201100,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x4ab5e,0x1010210101100,[.raw 2 0x1df775f 30 0x12f020c040293320196310b2b06290a1f3c1d0a1832170a13321003c215]⟩,⟨2,44830,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f020530022b78230220021a1c131412020e160d7d13]⟩,⟨2,0x3ef9c,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013002]⟩,⟨2,5196,0x1010110100120,[.raw 2 0x1dd77df 13 0x192f012b0129320c1909013102]⟩,⟨2,96107,0x101201010011,[.raw 2 0x377ddf5 30 0x293320196310b2b06290a1f3c1d0a1832170a13321003c215012f020c04]⟩,⟨2,30712,0x1010110100102,[.raw 2 0x1dd77df 16 0x132012f012e02240223020c0c013102]⟩,⟨2,0x2ccd0,0x100101110200,[.raw 2 0x37dd5ff 19 0x1932012b012632243223190b0130012f012e06]⟩,⟨2,42032,0x1100101110200,[.raw 2 0x17dd5ff 21 0x1932012b012632243223320c190d0131012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2213.length) := [(8471,0,0),(19636,0,1),(18456,0,2),(19096,0,3),(20267,0,4),(17548,0,5),(19573,0,6),(19392,0,7),(19703,0,8),(18895,0,9),(20529,0,10),(19296,0,11),(19100,0,12),(9160,1,1),(19792,1,2),(19204,1,3),(19051,1,4),(19443,1,5),(19125,1,6),(19372,1,7),(18728,1,8),(19021,1,9),(18911,1,10),(20058,1,11),(19200,1,12),(9067,2,2),(19178,2,3),(19329,2,4),(19302,2,5),(19105,2,6),(18320,2,7),(19948,2,8),(19330,2,9),(19115,2,10),(17788,2,11),(19118,2,12),(9543,3,3),(19037,3,4),(19033,3,5),(19057,3,6),(19094,3,7),(19085,3,8),(19094,3,9),(19063,3,10),(19040,3,11),(19030,3,12),(58810,3,38),(8859,4,4),(19737,4,5),(18576,4,6),(18849,4,7),(18797,4,8),(20167,4,9),(18498,4,10),(18455,4,11),(19033,4,12),(8675,5,5),(19071,5,6),(19413,5,7),(19145,5,8),(19540,5,9),(20659,5,10),(19588,5,11),(19070,5,12),(9300,6,6),(18769,6,7),(18987,6,8),(19863,6,9),(19282,6,10),(18581,6,11),(19065,6,12),(53077,6,38),(9260,7,7),(19470,7,8),(19631,7,9),(19141,7,10),(17908,7,11),(19148,7,12),(0x6b893,7,35),(0x71db4,7,51),(9247,8,8),(19023,8,9),(18867,8,10),(19828,8,11),(19087,8,12),(8453,9,9),(18409,9,10),(20120,9,11),(19105,9,12),(8747,10,10),(18923,10,11),(19135,10,12),(0xcbe33,10,50),(8338,11,11),(19066,11,12),(90562,11,51),(9557,12,12),(0x1ffd5c,12,24),(0x1e11d,13,47),(0x3babb,13,48),(0x18e4a,13,52),(2290,15,43),(0x80e2a,15,47),(41681,15,49),(64228,15,51),(0x45605,16,45),(6085,17,43),(31868,17,48),(29698,19,43),(0x39cc7,19,48),(50328,19,49),(9616,20,43),(0x9fa10,20,47),(0x54dda,20,48),(0x68e41,20,50),(0x1da8c,21,49),(31435,22,48),(0xa68ab,23,35),(0x35b36a,24,35),(0x46c4b,24,45),(0x7a265,24,46),(0xac965,24,47),(0x2d73c,24,48),(0x8244b,24,50),(0x4e1fe,24,51),(73640,24,52),(0xab08b,25,35),(8292,25,45),(0x7ec3d,25,50),(9263,26,43),(0x3545a,26,48),(67973,26,49),(0x27ab1,26,50),(7477,28,43),(0x22724,28,48),(0x90d43,28,49),(18179,29,43),(0xd4fc6,29,47),(0x113289,29,50),(9386,30,43),(0x54c1d,32,36),(3803,32,43),(6069,32,49),(0xf7887,32,50),(5535,33,43),(53775,34,43),(0x178c20,34,50),(0x2471a2,35,35),(0x9afffc,35,36),(90052,36,38),(0x374e81,36,45),(0x318602,36,51),(3546,38,52),(9010,39,45),(43126,40,43),(1994,41,47),(23050,41,49),(13197,41,50),(0xb5e74,44,45),(0x1e8cc,45,49),(0x11b30b,45,50),(39478,46,46),(0x9d1f0,46,52),(0x40022,48,52),(0xb0d4c,49,52),(0x15a722,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41183,![2,3,-4,0,-4,3,-3,-3,3,3,-2,-3,0]),(5504,![2,-1,2,0,-2,3,1,2,-1,-1,-4,2,0]),(471,![22,-11,16,0,-25,26,14,21,-11,-9,-40,21,0]),(0x27c4f,![4,0,1,0,-2,-2,-2,1,0,0,2,1,0]),(1020,![29,5,-15,0,-27,26,-14,-21,5,24,-17,-40,0]),(261,![40,-21,27,0,-4,25,-3,6,-21,-23,-23,26,0]),(132,![8,-14,19,0,-20,-20,-15,6,-14,40,21,13,0])]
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
theorem conclusion : AffineWireTree.Solves t2213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2213

namespace W113Vega13.C04.N2218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c2752a0d453dfcb14,0x10120100100,[.raw 2 0x3ddf7df 10 0x130020133020b020306]⟩,⟨2,0x51f29e19f6480a0d7d8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020133020b04]⟩,⟨2,0x6e15e90239b8c848ec,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x153dbf889a1654b2f58,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04012f02]⟩,⟨2,0x44f2d80289d281c3b0,0x110120101100,[.raw 2 0x35df75f 8 0x12f020b04013302]⟩,⟨2,0x521462d983f72f99d48,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x144289672b58d7f63a4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13302012f020b04]⟩,⟨2,0xad06ce296a570f0d8,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x2233e840ada11993e54,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x1cca8fa7caf7b23d7c8,0x1101021011011,[.raw 2 0x177dd75 10 0x133020b020306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2218.length) := [(0x66563b13050f3d17e88,3,13),(0xb5d43ac4a8de67f834,3,14),(0x135fef0fcfc7c5b423b8,3,33),(0x37d6540d03ecb784406,3,38),(0x28a2c77ace55e38dc6a,3,41),(0x69caac2e5f784038e38,10,24),(0xe74827e3d8050bc6268,11,18),(0x1f907ea5fc0e15efcfd8,11,32),(0x13cd9bd295926ccd7f60,11,35),(0x36b6deabf0c6bd0f68,12,31),(0x160122a52cabc1ed1b74,12,49),(0x23bb3afb468d060dd60,13,13),(0xeed6ad742c9cac273f0,13,32),(0x1d001e569fd69a391884,13,50),(0x937c0077934a0574698,13,51),(0xa7273f9d9a9a7997fe,14,29),(0x5e065c19ae555cad54,14,43),(0x9f3c545210f378e110,14,49),(0x8e5291f12476ee10e8,15,32),(0xbb1be8d0b11091b55e8,15,50),(0x2766c6ee6696f2a9b90,16,18),(0x4c01daa50d5f83dab70,16,40),(0x3c4f09c7c36da9e966,16,43),(0x1871351782313ab84c,16,45),(0x4877e658b75dcebe02c,16,47),(0x106710657b9171f830c,17,35),(0xbf18749d5944fed9e0,17,43),(0x349ff4b31e6acf71078,18,25),(0x1ea9ea90b4223d7f448,18,34),(0x135749b393cc0ddc1674,18,35),(0xcfbff6637eb35e6c0,18,41),(0x26b4cebd35c92522fc,18,43),(0x538d4967f31217a90fc,18,44),(0x298c4c7320d880dcb10,20,47),(0x504fe32e92c6ef085e8,20,50),(0xf867a184a9b2b0a1fc,22,29),(0x189f6683bca178cb70,22,36),(0xa0940caf9be644509e4,22,49),(0x21174a31c92cfd828a,23,29),(0xfc50c88e185391fb58,24,24),(0x2f96362043792da0838,24,32),(0x3e722e46ec08aba65ac,24,35),(0x8a1555892cdc42664bc,24,45),(0x136e1abc5a8ba9bf5db4,24,52),(0x5d0f749a54d1771518,25,43),(0xddfa8f863dd5f4ca0c,25,51),(0xf809e86fdaa69b7a86,28,29),(0xe59c7827b48dc38d158,28,36),(0x189e9fbbe18dad48f92,29,29),(0xfa7344fb54af4ff530,29,31),(0x95f3ed0bda7c7450f2,29,33),(0x459b25441c48f29cc1,29,38),(0x962071799442069b9,29,41),(0x3656affd75e6d64a16,29,42),(0x20a3bd1a416ea9907,29,46),(0x49ea66e757031f5c2d7,29,52),(0x548782b5fad81081b94,31,35),(0x11bc13e320ccdc108e,31,43),(0x5dad20f399469fdd2f4,31,52),(0x204c5808c9bb5cf3d0,32,38),(0x88058b0007baff18c24,32,49),(0x10f0b85667cb39eb22c,34,39),(0x3f44ee3d4f15155a0e,35,39),(0xf6fdcf62bea80f7ba0,35,43),(0x20e38fd590aebe470c9a,35,44),(0x568f3af63812afc01af0,35,51),(0x2588e48fa8a9839230e,36,43),(0x1bce686c147537a44ce4,36,45),(0x28040f2c40bb4fa67234,36,52),(0x675778fbfcfadd142,38,43),(0x1102b4ed862f121a90,39,40),(0xd57872ef20cacbd0d,39,43),(0x58e1acfe7595f4ce14,39,45),(0x9e37f5a61cd55a2d7d,39,47),(0x2416a906b21c41cfdb,39,48),(0xaa5a010c5d7f663eda,39,52),(0x2180c96febfd4b6d631,43,49),(0xb7b373c10c0a3df2bf4,44,52),(0x5c529743baffe35b8ec,47,52),(0xe21d73a651243efb900,48,48),(0xa313226c62b69259272,49,49),(0x12b5fc80ede91c9f0ca2,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2218

namespace W113Vega13.C04.N2219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2a1589ffca0a6a9190d0,0x10210100100,[.raw 2 0x3df77df 28 0x13002193419331932012b01273224141d14120a0d320c0196034b17]⟩,⟨2,0x193cbf6048410fa2c9e4,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x173bdaa8499042e94674,0x1010110200100,[.raw 2 0x1dd7fdf 32 0x130020c045534552c042b0196231c1d081c241922120210040d02ca0301aa17]⟩,⟨2,0x29fe8640d5aa18fdda7c,0x100100121100,[.raw 2 0x37df75f 8 0x134020133020a04]⟩,⟨2,0x27f32908fb867596ef8,0x110100121100,[.raw 2 0x35df75f 8 0x134020a04013302]⟩,⟨2,0xd9404d7081b2c7cae08,0x100100111200,[.raw 2 0x37df57f 8 0x13402012e020604]⟩,⟨2,0x233d97be6b96f4500fac,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0xff24fd5d1155ead566c,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x4406d37ae842d0ad018,0x110010000211,[.raw 2 0x35f7ff5 13 0x13102012b19280126320c1909]⟩,⟨2,0x6b540411d2481d38a4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13402012c020c04]⟩,⟨2,0x1f379c43c0c5dd37bde8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0xbe38b0bb621a99a0cc,0x120110100,[.raw 2 0x3fdf5df 14 0x1340133013006012c020c020306]⟩,⟨2,0x1218fbcbbd6b76cea950,0x1101001010211,[.raw 2 0x177ddf5 31 0x5345a32052d042b02212420021d021a021926120411060e280d6e1b012f02]⟩,⟨2,0x6cee22c86498ad6f4c8,0x101021011011,[.raw 2 0x377dd75 14 0x1340133012c0203080130020c04]⟩,⟨2,0x4d2ab0c142d9afce1c0,0x1101021011011,[.raw 2 0x177dd75 10 0x133020b020306013002]⟩,⟨2,0xc74e7ab585509f6d450,0x1101201011011,[.raw 2 0x177dd75 28 0x193419331932012b01273224141d14120a0d320c0196034b17013002]⟩,⟨2,0x12bd6ff378471685e158,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12e020604013402]⟩,⟨2,0x4d6bf65cfc066dc9924,0x1001021011011,[.raw 2 0x1f7dd75 15 0x13302030401340131013001250209]⟩,⟨2,0xa8ece4d5b03dde22138,0x1001010001211,[.raw 2 0x1f77f75 31 0x13202030405342830052d012b1620021d0219041308120211040e0e0d3719]⟩,⟨2,0x34ddff53f1fb97b64b4,0x1101111200,[.raw 2 0x3f5d57f 13 0x12b1928012619070131020c04]⟩,⟨2,0x51dec41d371369642ec,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2219.length) := [(0x2c418bc2bb8dd2a68b0,3,22),(0x41e607e003eef5cb3250,3,26),(0x3184133c02490b8a2220,3,28),(0xda89f1610b2003f4930,3,30),(0x916afe1aef855abda8,3,33),(0xbdae8f922bd067a21ec,3,38),(0xb1d8f1e02670687392c,3,41),(0xd413cac359054986844,3,42),(0x2bcb3c74ad169dfb3110,10,24),(0x6e4902a9c0ed938ab4c,10,39),(0xbf42b9d7622d99d66138,12,24),(0x5abdd3673918c61b38a,12,43),(0x3ffbf080386ca64b4720,13,18),(0x4c849193917d8687e70,13,43),(0xe4ea0aea231db792380,14,29),(0x2ae53c266dc7e7f1bba,14,43),(0x8ec2ff094c6e155434ac,14,44),(0x488c2128182fd9943d8,16,32),(0x313ae31f78786f131d6,16,43),(0x4ba810839a1d1df067f0,16,45),(0x6239e1c956282943bc70,18,18),(0x6a683291c4cbcd66d38,18,25),(0x1a056d23a58ee8066490,18,43),(0x4bdee814cd7703e72c90,18,45),(0x714d3fabadf35098cb0,21,29),(0x40f78b0f2d7c2b175410,21,36),(0x1e3aa87f7284abd03504,21,50),(0x9bb7ac61781ff5b96970,22,36),(0x7ef8b2f9cb1905b20d28,22,50),(0x1d89aad6d9eee5ae9d3c,22,51),(0x162f1afc3b7ef3c19ee0,22,52),(0x25c754465b0335e41338,23,29),(0xd0482381fdb14c376838,23,35),(0xa83571afd66cb58aaed8,24,35),(0x1fbf9931d674ab68b500,25,25),(0x32676c81a37c2f8684b4,25,40),(0x2dfb78057dd03fbabe8,25,43),(0xd971105da6aef4535e0,28,31),(0x82c59e20eb634b4acee0,28,36),(0x2fd55f9cd2a68ae05d30,28,51),(0x26ea85bee7ace38704d8,29,29),(0x43d2c7ddd84b6e01448,29,31),(0x2ea007794898d2834,29,39),(0x410bdd4c97e040632070,29,40),(0x80eec244e3575558cd0,29,46),(0x178777d7cd0eaa21f10,31,32),(0x3b368ee95f23998744d8,31,35),(0x2df28953a07aff06e44,32,39),(0x20e38a7b7c1157324dc,32,43),(0x258feb4f96abd1f9e1fc,32,44),(0x46a1812a0bc592cc92cc,32,49),(0x4286fc705c815f5c6c14,32,52),(0x2123a0d63c0f4a55f540,33,49),(0xb0560a2d07593fa85d8,36,43),(0xbdcc88af8bdbb0ea8b4,37,43),(0xfe701dac08a2484afc,38,44),(0x792c2f884eab065b7e,38,50),(0x10c57149857ecb41cafc,39,40),(0xbc9b42b39e8be94e31,39,43),(0x10ff1012ed1015b4970,39,44),(0x3bf47049b963b899b46,39,46),(0x498272ccf9c07868e78,39,48),(0x66f965dfb7a2f022542,40,41),(0x358d9ccfdae4bc77456,42,50),(0x13ed3de845c430f0798,43,43),(0xfd4bb8fc5c002da2769,43,49),(0x4f2cd7086352f01e5a8,43,52),(0x1dcdf1cf999a3ae3aa88,45,52),(0xd51082c8f506336d9b0,47,47),(0xb381e2ce547bdcf49fb4,48,48),(0x4b8fbbd0d761b20cf35c,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2219

namespace W113Vega13.C04.N2221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1e6cac60cb00311beaccc,0x21011000011,[.raw 2 0x3f75ff5 10 0x134020133020c020406]⟩,⟨2,0x4efc3695daf218c7ff0c7,0x1120100111100,[.raw 2 0x17df55f 10 0x133020c020406013402]⟩,⟨2,0x68a42fca109744e65d947,0x120100101100,[.raw 2 0x37df75f 10 0x133020134020c020406]⟩,⟨2,0x3f6e9219d025cbac42924,0x1021011000011,[.raw 2 0x1f75ff5 10 0x134020c040133020404]⟩,⟨2,0x8d2a5821e016205152aa0,0x11011000012,[.raw 2 0x3d75ff7 26 0x1340203903103902d102b012a0a210a1a02ca1201aa0f06b911]⟩,⟨2,0x3f72db8133fd411352e6a,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩,⟨2,0x66cddfb362c29d1e51204,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x3add29df45cfe3d271600,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x387b4e9575c9e5c5b6b7a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x268039e9a6c590a9d8f39,0x1120100101100,[.raw 2 0x17df75f 10 0x133020c040134020404]⟩,⟨2,0x4cbe7806d8aa6d90d33ff,0x120100111100,[.raw 2 0x37df55f 10 0x1330204040134020c04]⟩,⟨2,0x565580c536db7bb6ac72,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020c04012b192801261907]⟩,⟨2,0x6271b7a84b2bbe4331a72,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x6c4ec85c94374150c3ef0,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0xa849fe5d25dbec25f1ae8,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x118fe607aa575b6fdf27c,0x1101001011211,[.raw 2 0x177dd75 25 0x2d32022b02211220021a14120211020e140d64033715013002]⟩,⟨2,0x123d177c209726a58f186,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013102]⟩,⟨2,0xe2e6e4167b2153b9ddcc,0x1101200111100,[.raw 2 0x177f55f 29 0x55330532032b041d041a2018201206110210020f200d5f170134022404]⟩,⟨2,0x276a6cdf13f701289256a,0x10211000011,[.raw 2 0x3df5ff5 29 0x13402240455330532032b041d041a2018201206110210020f200d5f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2221.length) := [(0x535f7785e23fdf05822b3c,3,26),(0x62c5ca64618d2bec28114,3,30),(0x213b3c0c5a3db2eddc4178,3,31),(0x41c7386ad2ea844586c4e,3,38),(0x34b66cf1d33e10ddc36ba,3,39),(0x619613668cf3b17242ad4,3,42),(0x1605bb51aaa86e7e4b664,12,39),(0xdcdbb246405842b026d8,13,14),(0xa7e59e173f69b559b40b4,13,17),(0x28e3726c76a129f4d90a0,13,23),(0x86464754dc0da9de366fc,13,31),(0xcb701748c1b24b71331e0,13,33),(0xf96d7b8142e39ff8966ea,13,50),(0xba4da1e26b8cd6d880aa,14,43),(0x5d762fe850a548331ed0e,14,49),(0x155de6e2330856946d7e5c,14,50),(0x3e502efb0aac30b85e2ec,15,15),(0x1268964c2ec5d7a053fc4,15,32),(0xa91d3466970b260da29e,15,43),(0xabfe507efbc6589c2031a,15,45),(0x54e9c3c3c78269b28db72,15,51),(0x2cfba0ce093aa7a98b2,16,43),(0x15738ed2e8fd181a9793ae,16,45),(0xd2d767fc15c62721818c,17,18),(0x1a506944c01c54c061026,17,43),(0x10de86599b2a779e6b99b4,18,18),(0x645f830bfcc99600b520c,18,19),(0x9d483750cfb31aac5a3a4,18,25),(0x7518f036a82b3254f7184,18,29),(0x4bf4e8896be688b8dd540,18,30),(0x6ebf20898d49d60a8a950,18,32),(0x12203c661e96e1efe9c18,18,33),(0x200b5d7501deb4a3fe3b8,18,43),(0x9554857afc438a97e3de,19,43),(0x4de1a0d6abe1bc0f60644,20,23),(0x14168269cdd162dbd1760,20,25),(0x18304801015144e16a108,22,23),(0x41e6ba56111ad60ad26f0,22,24),(0x3e9c9bc8e1f6ed9e31eb84,22,36),(0x12120f7dbe6f0e8d69ae72,22,50),(0xa9ccfcbf80050d1dc6d08,23,25),(0x2b5c48efae7efc9652690,23,29),(0x12b555d127584491958dc,24,24),(0x67d4471dcfa92ab0b8ca,24,38),(0xbf0667425185c751204e,24,41),(0xa29381f2dc511b9b5db8,25,29),(0x8e90a71f34a6114ff9efe,25,40),(0x11cfdab77dab353eec300,25,43),(0x1b6bf219bd53937a83a5c,27,29),(0x7bd13ead1c54de850dc10,28,31),(0x6d00cfea7265f31ed30e2,28,49),(0x5c4f9c7d4865264c2a11c,29,30),(0x9e1cf45fdfa0c0932b708,29,31),(0x37da09f8b2f1d0e91ab8,29,38),(0x3bf270660a4bc43e89be,29,41),(0x21d3e5e80dd15f7b407a4,30,43),(0xbba749dd4c40a42a65456,30,45),(0x13a18a04a074ed053a477e,30,51),(0x4304ee4b1f3099817328,31,33),(0x379b12adcf3283f5bce4,32,32),(0x73e032a80ccc556777924,32,51),(0x14cb8edd4b8d79415c1e0,33,33),(0x304789799c5b02a60990,34,38),(0x4d40736bae076ba36a073,38,51),(0x928ea272c6449eacb6d0,39,50),(0x3b2cdbd7eef2fa34f31f7,39,52),(0x405e583905430ef57bc6,41,50),(0x1c93d7a998ee0f71fff3,41,52),(0x21cf02fe2e43aecd5fb0,42,43),(0xc453a04d5f87e70cefb,43,43),(0x219f035e5f6a283acef1f,43,49),(0x18f0d178e64b0fdaffba12,48,48),(0x11ebc6d1b9a86c68144a9d,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2221

namespace W113Vega13.C04.N2222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfac45720d67ed598,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xfdfb4802cb8e7ffa,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xe5ee2a17fea10df0,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x3ecf9ac760391b76,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0xa12d11cc9acc8ca,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020c04012b192801261907]⟩,⟨2,0x25bf007c10c65e78,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩,⟨2,0x2853e2704d073232,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0x3b114c7cce375184,0x1101001011211,[.raw 2 0x177dd75 25 0x2d32022b02211220021a14120211020e140d64033715013002]⟩,⟨2,0xcece76105a6753c6,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x206dc4ac81e40f7c,0x10110100200,[.raw 2 0x3dd77ff 25 0x130022d32022b02211220021a14120211020e140d64033715]⟩,⟨2,0x47390f8b2cd58756,0x1001011000211,[.raw 2 0x1f75ff5 10 0x1320206040133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2222.length) := [(0x1ac27a495aa386274,3,14),(0x1aa96e6e048074d4,3,21),(0x76cb0767c49f54384,3,26),(0x52750a70ab96299e4,3,27),(0x17c82ae50ceab6648,3,30),(0x4a63b72c654058a2,3,38),(0x1cfe1dc322dc2a8,3,39),(0xb8812d746aa54ec,3,42),(0x19acb0ad47c3df280,10,24),(0x20e781d17208e634,10,38),(0x6143743ddf924f81c,12,15),(0xda5e3ce269ddbe38,12,24),(0x2b3e93b72ffedd4d6,12,52),(0x5ef686dd05ab6468,13,32),(0x16bb2d98ec9621c8,13,33),(0x82f8fad48293148a,13,40),(0x109c47f8bc88099d4,13,50),(0xd9e67c021934910,14,43),(0x2b3c3a333b8b67dae,15,51),(0x3a71261b91f534fc,16,29),(0xc080c2ac837bdd40,16,40),(0x6aa36aaf20b794c,16,43),(0x163fec19a54e9dcc0,18,18),(0x7d2a5d483330a0a4,18,25),(0x160cb3beda3bf1c2,18,43),(0x14a31adc09ab6d98,20,29),(0x164f548b496e0ada0,21,50),(0x665ff9d2ce16989b4,22,36),(0x16b4ea5dce180fac4,22,50),(0x17c5242f8e15e4984,23,25),(0x87749b4bfc7d958,23,43),(0x88cefc5fb75e24a8,24,25),(0x559229722c611ee4,24,29),(0x17b976672b16f3120,24,35),(0x12d9e59fb5bf8d784,25,36),(0x3bf1c3e7bd0da4d0,25,40),(0x2c350cf4a0d488f4,25,43),(0x3883d7570afce8e8,27,29),(0xda2c181b2f8a7e60,28,36),(0x957a3bb86aadf958,29,29),(0xb5ee519230359798,29,31),(0x103f400e639c3a28,29,44),(0x804a2ee579beaaac,29,47),(0x885677841101c20,29,49),(0x16cf03d2c4eb7ddea,29,50),(0xa75a4e86c71453fe,29,51),(0x181b4b16c83e2da,30,43),(0xc2e456ddf1f3c0,31,43),(0x57fd9471c2421a76,31,51),(0x4151f3472f0f604e4,32,36),(0x111ce5bb73b3c71a,32,39),(0xbd44d73f6a9948e,32,43),(0x4210fd1c2d3dbd3e0,32,44),(0xf40df371c7f83c32,32,49),(0x42de717fe947385c,32,50),(0xe8fc4a98b3a16054,33,44),(0x16b1533e87cbba02,35,43),(0x9c41f7fb7db80ac,36,38),(0x1effd7f48a64f2c86,36,45),(0xd00bfd4f17fb1e0,38,44),(0x2afbdc4427a4cdfb,38,46),(0xaeb1ca4ebb17cb6,38,47),(0x36355c1dbf20385d,38,51),(0x299c1eb67feaaf05,39,40),(0x155c99edf4c07b4,39,43),(0x39326b6eda84ec32,39,50),(0x1273365954215386,40,41),(0x5736d03cfe49a4,40,44),(0x3367afd3bdb169d,42,43),(0x5a801822859dd3d,43,45),(0x71e12022a7f9b559,43,52),(0x178cb74c2151fac93,44,44),(0x8b474786931a2b897,44,50),(0x2017dcd899b4d6f20,45,52),(0x1a0611313672b859b,46,47),(0x374f0b877c0a4d5e,46,48),(0xb178b58c78f1b78f,48,48),(0x595ec7dd356fb10e2,49,50),(0x2cdeb83e966138ea1,51,51),(0x2bf08aeb2e3c710f,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2222

namespace W113Vega13.C04.N2226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2447e,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x39b20,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x32cd5,0x10110200100,[.raw 2 0x3dd7fdf 32 0x130021e320f2c062b0182230a1d061a101906164c121010260d01d20301af19]⟩,⟨2,43644,0x10110201100,[.raw 2 0x3dd7f5f 28 0x12f021935102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,39512,0x110010000211,[.raw 2 0x35f7ff5 13 0x13102012b19280126320c1909]⟩,⟨2,78828,0x110210000110,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,22387,0x110010200110,[.raw 2 0x35f7fd7 10 0x1330223040128020c04]⟩,⟨2,77013,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330223020c06012802]⟩,⟨2,0x238c6,0x1101001010211,[.raw 2 0x177ddf5 31 0x5a350531052d042b0221021d021a0219241826120611040e280d6e1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2226.length) := [(3848,0,0),(7334,0,1),(6295,0,2),(6905,0,3),(6845,0,4),(7335,0,5),(7152,0,6),(6123,0,7),(6749,0,8),(6911,0,9),(5748,0,10),(6806,0,11),(6930,0,12),(3667,1,1),(6819,1,2),(6779,1,3),(6671,1,4),(6996,1,5),(6948,1,6),(6555,1,7),(6758,1,8),(6961,1,9),(6288,1,10),(6986,1,11),(6781,1,12),(3736,2,2),(6783,2,3),(6755,2,4),(6482,2,5),(6766,2,6),(7476,2,7),(6949,2,8),(6828,2,9),(7698,2,10),(6804,2,11),(6753,2,12),(3438,3,3),(6947,3,4),(6907,3,5),(6907,3,6),(6878,3,7),(6903,3,8),(6874,3,9),(6916,3,10),(6915,3,11),(6915,3,12),(0x32891,3,14),(0x49fc7,3,15),(0x23db1,3,18),(15332,3,19),(0x32b51,3,23),(0x7adf9,3,26),(0x30bca,3,27),(0x36946,3,31),(60277,3,37),(29201,3,42),(0x133542,3,44),(3485,4,4),(6929,4,5),(6943,4,6),(6981,4,7),(6968,4,8),(6880,4,9),(7015,4,10),(6765,4,11),(6935,4,12),(3559,5,5),(7023,5,6),(6470,5,7),(6817,5,8),(6892,5,9),(6325,5,10),(6974,5,11),(6912,5,12),(3396,6,6),(6579,6,7),(6805,6,8),(6905,6,9),(6458,6,10),(7092,6,11),(6899,6,12),(90945,6,29),(3754,7,7),(6954,7,8),(6835,7,9),(7853,7,10),(6841,7,11),(6881,7,12),(0x66f33a,7,35),(26454,7,43),(0x28534,7,50),(3449,8,8),(6857,8,9),(7061,8,10),(6924,8,11),(6895,8,12),(3432,9,9),(6829,9,10),(6833,9,11),(6899,9,12),(4157,10,10),(6868,10,11),(6875,10,12),(0x78a30,10,44),(0x91dd1,10,49),(0x5808f8,10,51),(3320,11,11),(0x2cdee3,11,12),(0x10a91b,11,29),(0x228dbf,11,35),(0x2c025,11,43),(0x7d339,11,50),(0x1fb07e,11,53),(3461,12,12),(14209,12,15),(0x48c0f,12,16),(73170,12,19),(0x24364,12,23),(0x7f1c9,12,24),(0xf07bf,12,26),(0x62eeb,12,27),(0x2d63f,12,49),(0x3a1bc,13,13),(18780,13,14),(0x57c24,13,23),(0x4f35c,13,24),(18587,13,26),(27031,13,33),(4359,13,38),(0x91729,13,40),(33161,13,43),(0x22b83,13,46),(0x61e53,13,52),(0x109c99,13,53),(18780,14,43),(2479,15,43),(86596,15,53),(33005,17,29),(0x4a8c7,17,35),(21130,17,43),(82583,18,18),(0x41bc6,18,29),(0x43121,18,35),(0x228c3,24,35),(15039,24,53),(30884,25,29),(0x1bf5a,25,52),(15815,26,43),(12633,27,43),(3586,29,39),(0x186c0,29,53),(18002,30,43),(0x1d19e,32,49),(0xc506d,34,53),(0x465b0,35,44),(37647,38,50),(14322,38,53),(10068,39,40),(2552,39,45),(92928,40,44),(61880,40,51),(32367,43,49),(30887,43,51),(27137,44,46),(0x93f10,46,48),(0x6b979,46,51),(0x94eb9,47,52),(0xa58e1,49,50),(0x8ece0,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87890,![1,-1,2,0,2,-1,-3,-1,-1,1,-1,4,0]),(150,![9,-13,15,0,15,-5,-33,-8,-7,5,-10,40,0]),(1749,![30,16,-21,0,-4,16,10,-28,-5,1,-40,2,0])]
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
theorem conclusion : AffineWireTree.Solves t2226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2226

namespace W113Vega13.C04.N2227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc8a17f5,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x40e23c8,0x110020000111,[.raw 2 0x35fffd5 8 0x131020135020604]⟩,⟨2,0xead5258,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x396a44e,0x110210000110,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,0xc9c25de,0x10110200100,[.raw 2 0x3dd7fdf 32 0x130021e320f2c062b0182230a1d061a101906164c121010260d01d20301af19]⟩,⟨2,0x400424e,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330223020c06012802]⟩,⟨2,0xbd97ea,0x1001101111200,[.raw 2 0x1f5d57f 13 0x12b19280126320c1909013102]⟩,⟨2,0x5166a00,0x21010000111,[.raw 2 0x3f77fd5 8 0x134020132020c04]⟩,⟨2,0x24e2d89,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2227.length) := [(0x58fae,0,0),(0xb1ccf,0,1),(0xb1d41,0,2),(0xb1df1,0,3),(0xb1cf2,0,4),(0xb1e1b,0,5),(0xb1c88,0,6),(0xb1d36,0,7),(0xb1e5e,0,8),(0xb1e0c,0,9),(0xb1d03,0,10),(0xb1e64,0,11),(0xb1e23,0,12),(0x59036,1,1),(0xb1fa2,1,2),(0xb1cf0,1,3),(0xb1cf5,1,4),(0xb1d32,1,5),(0xb1da1,1,6),(0xb1d65,1,7),(0xb1b77,1,8),(0xb1d59,1,9),(0xb1dc2,1,10),(0xb1daf,1,11),(0xb1d13,1,12),(0x5902a,2,2),(0xb1ce1,2,3),(0xb1cfd,2,4),(0xb1c46,2,5),(0xb1c6b,2,6),(0xb1c0d,2,7),(0xb1eab,2,8),(0xb1c51,2,9),(0xb1d04,2,10),(0xb1d4b,2,11),(0xb1cd9,2,12),(0x58eed,3,3),(0xb1e31,3,4),(0xb1e0e,3,5),(0xb1e1e,3,6),(0xb1e0d,3,7),(0xb1de3,3,8),(0xb1df1,3,9),(0xb1df4,3,10),(0xb1df9,3,11),(0xb1df4,3,12),(0xea2d2a4,3,13),(0x3f4f5ee4,3,15),(0xbe4b991,3,25),(0x370917,3,26),(0x28d6bcda,3,27),(0x2ccab446,3,31),(0x1a56946,3,41),(0x31b16937,3,46),(0x251ea692,3,51),(0x46ed4642,3,53),(0x58e60,4,4),(0xb1e90,4,5),(0xb1f46,4,6),(0xb1ef6,4,7),(0xb1c3b,4,8),(0xb2052,4,9),(0xb1e8d,4,10),(0xb1dcc,4,11),(0xb1e2a,4,12),(0x58f23,5,5),(0xb1ea3,5,6),(0xb1f10,5,7),(0xb1cb7,5,8),(0xb1e4e,5,9),(0xb1e00,5,10),(0xb1d51,5,11),(0xb1df8,5,12),(0x58fd0,6,6),(0xb1f4c,6,7),(0xb1bbc,6,8),(0xb1dac,6,9),(0xb1ed7,6,10),(0xb1dda,6,11),(0xb1e00,6,12),(0x9bc289f3,6,50),(0x58e8a,7,7),(0xb1ded,7,8),(0xb1f5a,7,9),(0xb1c31,7,10),(0xb1cf0,7,11),(0xb1e02,7,12),(0x640dd094,7,35),(0x6a57626,7,43),(0x59113,8,8),(0xb1d59,8,9),(0xb1e85,8,10),(0xb1bfa,8,11),(0xb1de3,8,12),(0x58d9c,9,9),(0xb1e51,9,10),(0xb1caa,9,11),(0xb1e08,9,12),(0x58e4e,10,10),(0xb1f1d,10,11),(0xb1dc2,10,12),(0x5918f,11,11),(0xb1de3,11,12),(0x58f04,12,12),(0x7830447,12,16),(0x13a2af1a,12,17),(0x3758ae1f,12,18),(0xbdb1dcf,12,19),(0x3a749b56,12,23),(0xebf50e7,12,24),(0xe6913ea,12,25),(0x1f5f558b,12,30),(0xe1687427,12,49),(0x87e2b0d9,12,51),(0x9beb6b2,13,14),(0x525cf72,13,18),(0xa7d4b44,13,23),(0x6b49df2,13,24),(0x23890cd,13,35),(0x83b5c8,13,43),(0x9aff5c,13,45),(0x13e9093,13,47),(0xa0ae6f0,13,49),(0x42b68e6,14,35),(0x2330141,14,43),(0x260266f,15,43),(0x63de78,16,43),(0x5f038e4,17,35),(0x1071776,17,43),(0x2490406,17,50),(0x3ceacfc6,23,35),(0xacaddc,23,50),(0x4cb0976,24,29),(0x23a3d623,24,35),(0x419300,25,43),(0x90fba6,26,43),(0x2f8890c,29,31),(0xfb3188a,29,36),(0x559154,29,38),(0x22e84d,29,39),(0x130abdd2,29,49),(0x24c1d58b,29,51),(0x2a9edd,30,43),(0x1f048434,31,35),(0x91faaa,31,43),(0xfe47873,32,44),(0x29ea003b,32,51),(0x14efe870,32,53),(0x3865a51,35,38),(0x138efc9,35,43),(0x9296fded,35,49),(0xabccdc41,35,51),(0x3ba3bd77,36,46),(0x174ec9,38,50),(0x1b3f61,39,45),(0x49b5d3,39,52),(0xc1f251e,40,53),(0x108a20,43,43),(0x1135cfb,43,49),(0xeed7c3f,44,45),(0x2bfdafb8,44,52),(0x49cedbbe,45,50),(0x7202c36,45,53),(0x533da305,46,51),(0x42c1cd9f,46,53),(0x21b15fda,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xcf800,![30,3,-6,0,-15,5,-15,-37,1,9,-29,40,0]),(0x16a49a,![4,-4,4,0,-1,7,-7,37,-40,-1,6,-4,0]),(0x666993,![11,16,-18,0,12,11,10,-25,-6,14,-40,6,0]),(0x114867,![12,10,-9,0,-5,-9,7,29,-8,25,-5,-40,0]),(0x5034d,![2,-4,5,0,-34,3,2,-19,2,40,-9,16,0]),(0x153cc4,![11,0,-5,0,-3,3,-6,7,15,12,-18,-40,0]),(0xc8176,![2,25,-22,0,19,16,24,-1,-40,15,-24,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t2227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2227

namespace W113Vega13.C04.N2229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa3c323fda0956919c8a,0x110010000112,[.raw 2 0x35f7fd7 10 0x131020134012e012806]⟩,⟨2,0x3f797c8e4db0d66e094,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x75bbd859585db9b8ad8,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020904]⟩,⟨2,0x107f8d537afde746b88,0x1011010000211,[.raw 2 0x1d77ff5 15 0x12e0219341931012b19280126190b]⟩,⟨2,0xc435c8cf5e470845282,0x110210000110,[.raw 2 0x35f7fd7 10 0x133020134012e012806]⟩,⟨2,0xcc98eda711d95d54f4,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013202]⟩,⟨2,0x5f5ce2979cfc72f9a78,0x1011010000112,[.raw 2 0x1d77fd7 10 0x12e0201340131012806]⟩,⟨2,0xfb524bf50708e0cfce0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4b7f777746001201826,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12e02013402]⟩,⟨2,0x47b6338a139ac3dab74,0x10210100100,[.raw 2 0x3df77df 36 0x1300206d235242b012714210a1f02de1d0a1a0a1802de170a1402fc120a101e0d079d1b]⟩,⟨2,0x17b7aca9cba3fdf65e4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x17fa852f7d2b44c091e,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x4139d57690f9e935c6,0x1101001211011,[.raw 2 0x177dd75 25 0x41350534032b021e1c1c021a1a1902161e12040d4b15013002]⟩,⟨2,0x4f901effd48417c3e6,0x1101201011011,[.raw 2 0x177dd75 36 0x6d235242b012714210a1f02de1d0a1a0a1802de170a1402fc120a101e0d079d1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2229.length) := [(0x31c9bc4f9f060e29bc0,13,13),(0x225e1ab30b8228d132c,13,31),(0x67ae25cee0c3ce23c58,13,32),(0xd43b5389a1ec30e36c4,13,33),(0x21bdeb28fa44afd1440,13,43),(0x26d7108132b26b1b05a,13,44),(0x570f4ceed981db2f8c2,14,53),(0x89847cab6b6adb1d1ea,15,50),(0x1530687d99948bd84ac,16,29),(0x189802689d3710bb224,16,45),(0x2a21c88e85238aebdd0,17,43),(0x92f7d45009ad1ceefc,17,53),(0x1ebb613ea43370136098,18,18),(0x3f0044769ed8699b64c,18,22),(0x1447f1a6989517b99144,18,29),(0x108173dede45cb3a512,18,43),(0x2be98f71ee566b3b79d4,18,52),(0x227380b68dd1049ad68,19,43),(0x3fcc18d008a409bbc9c,20,45),(0x8819ce889af78c3b48,21,24),(0x126cb7254707e809c08,22,24),(0x624c76d559f4b23bd0c,22,29),(0xc7441147b290bb4d31a,22,49),(0xdd0b92cbf76486addd4,23,25),(0x3e6112f44a26b1afec4,23,32),(0x20259f6c634b6cc40b28,23,46),(0x43b1a76fca4bcb80dde,23,48),(0x40b110564166de1ee4,24,25),(0x4799ebe83afff679608,24,32),(0x12086e191971f0ccaa84,24,35),(0xb4c39c019fdcfa39ce,24,43),(0x3f611dfe841fe1b5597c,24,46),(0x3ef99f4626cb8fea0246,24,50),(0x5030d503ac507fcbfe0,25,26),(0x13f116fc74bdec95308,25,38),(0x3648065c7eb8a8ce4,25,43),(0xa3212150d4abb2ab586,25,44),(0x1987c87fba65c17f9c,25,47),(0x2289ceefdea7b50b2a92,25,49),(0x5c4f87cb3d6438cc76c,26,35),(0xbf07535c40fcc3e6f0,26,43),(0x22d1e9f9f7df64e72b38,26,53),(0x1d9bc1dac78254e45b8,27,35),(0xf87b05059ad93f8e27e,27,50),(0xbb8863d3cd943c9497a,28,53),(0x68b4a2b9917b172b8fc,29,29),(0x58c02856a7cf5d2ad2,29,42),(0x431e38701399de5ffa6,29,45),(0x63737320b73fa14a774,29,49),(0x1025ed5cd8e4005b1584,30,35),(0xdcf68517498683a368,30,43),(0x1173248342f7b1fbd73c,31,35),(0x13a1c58c35dee8e98c4,31,43),(0x3fe962513134a3ad4ad6,31,46),(0x3d1e59db502116d8d6ba,31,50),(0x14d8939c19c55298c8,32,32),(0xb107d8b558ea609b240,32,47),(0xe87d7eabc58bd92380,32,48),(0x16ed46425850dafee43e,33,47),(0xf1c6d7d989188db3076,33,48),(0x13a555594d662714d25e,33,50),(0x1937c24034a8acb5ab80,33,53),(0x481ae721000574da680,35,41),(0x2b8d60cf8dbfdaf44,38,38),(0x214f63448789810910,38,47),(0x1010e8e9557f477e1da,38,48),(0x171b1888139be2deb89,38,53),(0x45f04b720dfad055dd,41,45),(0x45466bc2454b9a674f,41,48),(0x1c44d7c46339ba3bb1,42,52),(0x2a97de4e354febdaf4d,42,53),(0x39346901ad283865f1e,43,49),(0x2206afab1cd129c2a43,43,51),(0x31bed468e01b4b3c0bd,43,52),(0x517c9fe99adc0e6bb2,43,53),(0x352a14ad5c88b2c7282,45,45),(0x3d7e6d0d435bf99e434a,46,51),(0x1cb929c50ccaf35e6205,49,50)]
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
theorem conclusion : AffineWireTree.Solves t2229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2229

namespace W113Vega13.C04.N2230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7537,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340131012e06012802]⟩,⟨2,0x38409,0x110010000112,[.raw 2 0x35f7fd7 10 0x131020134012e012806]⟩,⟨2,26421,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020904]⟩,⟨2,3090,0x110010200110,[.raw 2 0x35f7fd7 12 0x1330223040134012e012806]⟩,⟨2,66025,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340133012e022308012802]⟩,⟨2,79928,0x1110010201110,[.raw 2 0x15f7f57 14 0x1340133012e022302030a013502]⟩,⟨2,0x4a50a,0x10110200100,[.raw 2 0x3dd7fdf 27 0x1300228340a32192c022b1e23061d0a1a0a1614120a0d1e034117]⟩,⟨2,0x1b092,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,4411,0x1011010000112,[.raw 2 0x1d77fd7 10 0x12e0201340131012806]⟩,⟨2,19561,0x1011010001112,[.raw 2 0x1d77f57 12 0x12e02030401350134013106]⟩,⟨2,30131,0x110210000110,[.raw 2 0x35f7fd7 10 0x133020134012e012806]⟩,⟨2,60660,0x11210000111,[.raw 2 0x3d77fd5 10 0x133012e012806013402]⟩,⟨2,16032,0x211010000111,[.raw 2 0x3d77fd5 8 0x131020904013402]⟩,⟨2,40663,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12e02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2230.length) := [(2905,0,0),(5893,0,1),(6237,0,2),(5979,0,3),(5639,0,4),(5908,0,5),(5839,0,6),(5738,0,7),(6228,0,8),(5730,0,9),(6276,0,10),(6133,0,11),(5888,0,12),(2794,1,1),(5631,1,2),(6085,1,3),(5894,1,4),(6082,1,5),(6078,1,6),(6416,1,7),(5771,1,8),(5873,1,9),(6209,1,10),(6048,1,11),(6100,1,12),(2786,2,2),(5981,2,3),(5932,2,4),(6010,2,5),(5857,2,6),(5925,2,7),(6081,2,8),(6372,2,9),(5963,2,10),(5919,2,11),(6118,2,12),(2952,3,3),(0x17224c,3,4),(5911,3,5),(5934,3,6),(5874,3,7),(5950,3,8),(5903,3,9),(5909,3,10),(5939,3,11),(5897,3,12),(0x87995,3,13),(0x137804,3,15),(0x4ce04,3,25),(0xd0387,3,27),(0xe5f91,3,31),(98023,3,38),(3009,4,4),(5854,4,5),(6161,4,6),(6331,4,7),(5755,4,8),(5539,4,9),(6341,4,10),(6222,4,11),(5955,4,12),(3183,4,43),(2985,5,5),(6001,5,6),(6016,5,7),(5835,5,8),(5740,5,9),(5924,5,10),(5978,5,11),(5887,5,12),(3063,6,6),(6295,6,7),(5591,6,8),(5783,6,9),(5765,6,10),(5860,6,11),(5924,6,12),(0x1f22f,6,13),(3271,7,7),(5062,7,8),(5596,7,9),(5430,7,10),(5758,7,11),(5871,7,12),(3577,8,8),(6202,8,9),(6312,8,10),(5581,8,11),(5933,8,12),(2959,9,9),(6424,9,10),(6529,9,11),(5904,9,12),(2688,10,10),(5195,10,11),(5876,10,12),(0x3b556,10,24),(0x356b00,10,49),(3035,11,11),(5900,11,12),(0x3279d,11,43),(0x106cbf,11,52),(2944,12,12),(0x277b0b,12,34),(1301,12,39),(0x43727,13,14),(0x2226d,13,24),(0x61870,13,35),(13578,13,38),(16011,13,43),(0x7b910,13,45),(29449,13,47),(0x50b6c,13,49),(29267,14,34),(87159,14,35),(36393,14,43),(19859,15,43),(20315,16,43),(6767,17,43),(14635,18,29),(0x2c3d3,18,52),(10345,19,43),(0x42ea0,19,52),(44004,20,32),(11034,20,45),(8737,20,52),(0x1a4fe,23,29),(0x7f27a,23,35),(95040,24,29),(0x204544,24,35),(62700,24,44),(0xdbb2b,24,46),(22720,24,49),(55571,25,29),(0x267ce,25,46),(17893,26,43),(0x4ef9e,28,52),(0x733c5,29,44),(0x34cf0,29,49),(0x6a7e6,29,51),(0xad5a7,31,35),(0xa9b23,32,48),(0x85645,32,51),(6716,33,34),(7213,33,43),(0x5f037,34,46),(26212,35,43),(0x34df51,35,44),(0x2d3636,35,49),(0x7c86b,35,51),(0x10cb88,35,52),(0x4be056,36,46),(25249,42,52),(982,43,43),(0x34f993,44,46),(0x26149,45,47),(0x209a96,46,47),(0x1e588,46,48),(0x1097c0,46,51),(0xb8998,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16,![0,11,-13,0,14,2,12,23,8,-40,14,-40,0]),(808,![21,-3,-1,0,-26,7,-16,-14,-13,9,-21,40,0]),(1191,![17,8,-12,0,17,10,-2,-5,-5,23,-40,-29,0]),(242,![10,-7,7,0,-13,0,-13,-30,40,10,10,-14,0]),(0x1872c,![4,1,-1,0,-1,0,-2,-4,0,4,-4,2,0]),(0x19c06,![1,1,-1,0,0,3,1,2,-3,0,-4,-3,0]),(471,![8,7,-14,0,1,26,12,25,-29,-2,-40,-27,0])]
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
theorem conclusion : AffineWireTree.Solves t2230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2230

namespace W113Vega13.C04.N2231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf36ee5c259396c88e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x41c2860fcf825b5c98,0x10110200100,[.raw 2 0x3dd7fdf 29 0x1300228332832282c052b1e231e220a1a0619321210101c0d5a037d19]⟩,⟨2,0x247b3c6ed7102db1c6,0x110010000112,[.raw 2 0x35f7fd7 29 0x1310201e133192f192e7d2d012b06276424461d0a183c17141202f717]⟩,⟨2,0x3e6e214bc61b46e6a,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x23bfbc14c21307cb44,0x111012000011,[.raw 2 0x3577ff5 13 0x12c021933012b012632241909]⟩,⟨2,0xffa91e4baee3f4254,0x1110010000211,[.raw 2 0x15f7ff5 13 0x131020c04012b192801261907]⟩,⟨2,0x2162ccb22017d25bc4,0x1000102111100,[.raw 2 0x1fdf55f 13 0x1933012b012632241909012c02]⟩,⟨2,0xaa6c00f49a7d99fb0,0x110112000110,[.raw 2 0x35d7fd7 13 0x192c012b012632241909013302]⟩,⟨2,0xaad29cd09287b1648,0x1101001211011,[.raw 2 0x177dd75 29 0x28332832282c052b1e231e220a1a0619321210101c0d5a037d19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2231.length) := [(0x3df63577961821ef64,3,21),(0x980653ab882fee5c50,3,23),(0x12cb9816c1ebcea54c,3,25),(0x70e3302345a84e5d3c,3,26),(0x1a5867a7c8ee036298,3,33),(0x834bba4465b68cc78,3,38),(0xcdb937c9a5f2dffb6c,7,51),(0x5aff10440ea60309cc,12,15),(0x5b7247fbf929df9d6c,12,33),(0x2f2c01d4df46b78c8c,12,38),(0x30f1bf83a06fc6dfd36,12,45),(0x2073a3093a440afdfc,13,23),(0x23a4730d47a3f5b904,13,24),(0x105d82ec0427403ba4,13,25),(0x36361d1d8b41d102c2,13,40),(0x5f34dea9c6149fc2d8,13,44),(0xd7f6d7d11bd38bd6e,13,47),(0x12084d992442ea67e6,13,49),(0x93e1447299e286dd2,15,43),(0x66f7f5d7c321c0fd8a,15,49),(0x4ace31fcfccb636fea,15,50),(0x6f236cfbc1dcd962c,16,18),(0x90a9b78f65020fc24,16,36),(0x36c73ddb2ab2a674,16,43),(0x1854b9338202db7a80,16,49),(0x40c142ccbf31031004,16,51),(0x43156845e52bf3176,17,43),(0x6789320e67d0de3f78,18,18),(0x8cdaa4a32998415930,18,34),(0xad76030aadcca45f0,18,43),(0x8fabaab0a5ae573876,18,50),(0x4fa8105df2a74d314,19,43),(0x1e7993b10532efb9ec,20,24),(0x1d0c877dbf8a9c5f4,21,49),(0x15fcf7cd18aec1c0494,22,36),(0x55fa12e10f1df8de12,22,49),(0xba5c44faaaa1bba970,23,34),(0x9c54c20c7e84b2a9e,23,50),(0x185e4d72e8cee8128,24,29),(0x5fe24ae076ec1a9b38,24,34),(0x1949620eb3bc530be,24,43),(0x244d9f5c7bec0c7bfc,24,44),(0x173752a4c7906b22e8,24,46),(0x1867df736e06c5a84a,24,48),(0x4c368f795530bcb14e,24,50),(0xddd16114400d4dc584,24,51),(0x2e8e184efe28034680,25,35),(0x179b7b6652a0bb1bba,25,44),(0x20737eb6ab55ee32a6,25,51),(0x5d448ef284d1d8e40,26,43),(0x11c2843a2d1ce4486,27,43),(0x239f99ffee06dd152,28,43),(0x141af23feb9b382f74,29,29),(0x193b11761542df5e5c,29,31),(0xb3f2cb51c741caf608,29,36),(0x3f8dc2446e7021888,29,38),(0xb8c9ac9edcb60198,29,39),(0x1a05c1da9156a62842,29,46),(0x55639642ca18faf1bc,29,47),(0x2f20dd4413bbeaf0de,29,48),(0x245e6d96b6b7053d0,30,43),(0x22550cda416cafb02,30,49),(0x17470c277f1401a340,31,34),(0x1e7092902eac77d1c,31,43),(0xb4e1a63e08a172c84,31,51),(0x77c50626db6bec210,32,36),(0x23f51592d4429d855a,32,49),(0x27873a1444754fa82e,32,50),(0x1a86d394cfbad9e69c,33,49),(0x4906244be03ca958e,36,39),(0x16db429e40a437fa570,36,50),(0x1a15b4369d0bf9b2f54,36,51),(0x18aa4f3e875ab25750,38,47),(0x9c362774adbf9618,39,43),(0x679a17951b1118896,39,51),(0x6b06a76ba8db40d9,41,49),(0x209a9a5881a2c17d,42,43),(0xc80f57c49db9cb28ed,44,51),(0x12c520c9036e9951a0,45,50),(0x5f15a4885d90768de4,46,47),(0x76f51746e45cd50132,46,48),(0xf59394f04b4336588d,47,47),(0x26eaf02ed40266728e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2231

namespace W113Vega13.C04.N2235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x22f645f2dccd16ea29912,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013102]⟩,⟨2,0x2512ef64f4479d1da1bda,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x14fdb32dfe9aa45524b0e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4d8a3e8950ccf357822,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0x7e53359eb0ffb336ba28,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x6bc195b2dc477c945a46,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x9487ab312bb4b2cc67ae,0x1000010201110,[.raw 2 0x1ff7f57 25 0x132022330012b0220021d0e1c021a02130c12020e0c0d2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2235.length) := [(0x1858e871f6b21bac4682,3,38),(0x59a8a8515cd375baacd30,10,24),(0xb8b9f5d0b42250c0dbd0,10,38),(0x345b4281641453d79a442,11,18),(0x123d4ba867f8b24d91b4c,11,43),(0x3c67782134a69f270346,12,38),(0xa9b4c02ba340d5ab91a0,12,43),(0x9e33dfd052b57f75b0e8,13,13),(0x34ccff862157ff645e9c,13,18),(0x18861c28fc88d8fa5f1a4,13,29),(0x59de86f75bb33475d9dcc,13,45),(0x49c2f7943e5985bfdc79c,13,50),(0xc2fc54aaf450f02ee92,14,18),(0x22d74443d35a7a236ef8,14,22),(0x44ae28abed45199e457fc,14,35),(0x1a46f08dd7f3ee19bc90,14,39),(0x4155ea0c6f2b74d7fc426,14,44),(0x19230ffde075a98dd6e3a,14,49),(0x510d3e071486e58a61f4,15,15),(0x1053d1f95b3f0f274754,15,29),(0x57eedded5866072cea20,15,34),(0x2d4510f9ce091d41024f6,16,45),(0x2efafbf7995dea98dde68,16,51),(0x5fb35478c209cc20edb0,16,52),(0x1dbef4b354eef9cbaaca2,18,18),(0x3049d9cb7eda984c0d2c,18,29),(0x4e02e1b8216a30da5bb4,18,34),(0x63f570250f72716f450aa,18,35),(0x3c2b2d0ce551136603b,18,39),(0x52d0fac351292b035516,18,43),(0x1e83b9ce9e6402bc8e76,18,44),(0xd89638963a7f1bd16ecf,18,51),(0x154531ab2b1252946b282,20,48),(0x22649f53141290b9ea972,21,51),(0xf21e11049d7d5ece6b6c,22,48),(0x2e36f1cefbb257deeb546,22,51),(0x3992b56a9750c50fe864,23,40),(0x37a75413e31433744a34,23,45),(0x6aa5a79ccea9544ff5f8,24,29),(0x555e5aaafd0731909a54,24,32),(0x6cea6136a83792ed3f8,24,34),(0xff6a3c5c79f7625e5a70,24,35),(0x273ddde6f48aba8dbad6,24,43),(0x40dda076421519942e1c8,24,45),(0xf5ca532f9e7ff9052a70,24,47),(0x107bcff9e8cf4289dbc2,24,48),(0x3d16a862b18b97c3cdeaa,24,49),(0x48c16d55da681375e90,25,25),(0xe54267fa5a2b5c7c1034,25,36),(0x29a50adf2df6747a5106,25,48),(0x4b8aff49175a9bf72a9ee,25,50),(0x54425028cbd1bbe8bdf0,25,51),(0x42ef137e6e50ee8d49bc,26,50),(0x1ff0b0d2caab88d12b3e0,27,35),(0x628f6df81af0bd533f754,28,36),(0x12a7e22cbed98c5edfbf0,29,36),(0x1e42d6b23818aaa79dc6,29,43),(0x32955e8d3bcc96569948c,29,45),(0xdce2f6904c35d0661ff4,31,35),(0x1bd6b4793110d7b40d622,31,46),(0x5a5ca30abb7c89e7cf5e,31,49),(0x51147a949879748dee470,32,36),(0x45309fc6d4005e9effc,32,38),(0xb8f30552504e93b7c38,32,39),(0x7cd4e79f2dcf162735a8,32,50),(0xe2b19b39743adf2df508,32,51),(0xd98052021242c46f780,33,36),(0x14a370893dbea94e5a85c,33,50),(0x1be66091570e761e9a1d0,33,51),(0xc7dd4a94e1343d6a522,35,41),(0x1f3cf90a4bb8880c73e4,35,42),(0xd8d0879ecd2e1e7abe14,36,43),(0xbdd2c7d7b1b45c96d1f36,36,45),(0xfe8f9f5a6581a9d87629,38,49),(0x59096605d67c7eb1c7c,39,43),(0x1694a97742e0a0b645fb,39,51),(0x13d82e0e11db0209658d1,40,48),(0xa64e33e4c4df620dacf,41,45),(0x4c333f30cac77e5cc99,43,43),(0x3d2c4f34c3e2d22a44d5,43,48),(0x279c13fd6d6b4cca81109,45,50),(0x435415b766c783278380,48,48),(0x45c92d789d89304a4b473,48,49),(0x439b05ea3c89eeceb066a,49,51),(0x3916aea3e4ea148574134,50,52)]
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
theorem conclusion : AffineWireTree.Solves t2235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2235

namespace W113Vega13.C04.N2236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x47f1a12fb72dc5c0378,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302013102]⟩,⟨2,0xb3515dce8d30e5bb24,0x110210000111,[.raw 2 0x35f7fd5 27 0x233423331e30052d012b021b0e18021308120c0d0a0b2817013102]⟩,⟨2,0xacc7fd7c0ede9ebfd4,0x1001010111120,[.raw 2 0x1f7755f 21 0x3232012b01260a1d0a1c0a1a0a180a0d3211013402]⟩,⟨2,0x1c15bb0c7df9d684f16,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x145f8a88d0bebe1bc9a,0x1001010101120,[.raw 2 0x1f7775f 10 0x1320209040134020404]⟩,⟨2,0x34bbd97454bfb232e9c,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x13222769bdf2fa1e9ee,0x111011000021,[.raw 2 0x3575ffd 31 0x12c0205d53203903102f72d102b01290a2102a21d0a1a0a1001960f068715]⟩,⟨2,0x3b96d02643b76e717a,0x1000100111120,[.raw 2 0x1fdf55f 31 0x5d53203903102f72d102b01290a2102a21d0a1a0a1001960f068715012c02]⟩,⟨2,0x44915286ca0db5c3b4,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2236.length) := [(0x70e46bd5f9c3b202dbc,11,29),(0x33bc20d1aae979fe700,11,43),(0xb414c458abb02951a0c,12,17),(0x9bfd8323d825d7fbc,12,32),(0xf2bf331b81099d77c8,12,38),(0xf219be2a407285dc14,13,14),(0x172b36600c36040e1a4,13,18),(0x2f5cc4a487cbf8e04e8,13,22),(0x231a3ee3495f7da550c,13,26),(0x1ecdbaaf656482fec70,13,28),(0x1c39f7f1f06b272fb6c,13,29),(0xf9d821de786844ce2,13,43),(0x3bbb73c3c2a38772bc0,13,46),(0x992365c55b91d149c4,14,29),(0x764f3885579e395c7f8,14,35),(0x768c05049e9051cceb6,14,50),(0x73ac388a0c0f4ad2ed6,14,52),(0x875d7f3799e4ade8f4,15,15),(0x256782b34d1873238c,15,18),(0x104b973a92f53ef9a8,15,32),(0x18010429288ff7568d8,15,45),(0x577ba29063a9591fede,15,51),(0x81bd3b48e25e309eb4,15,52),(0x15d5a3c08155471dfc,16,51),(0x92f24a5e0475f996f4,17,35),(0x3c18728dfed03dcb4b0,18,18),(0x115feeeaf2cea5acacf4,18,34),(0x2a90fa2392662c417a,18,43),(0x27bb6177219de913916,20,48),(0x17e200f32e20f3cc864,21,50),(0x3201c02b8f41440513e,21,51),(0x5f202935a83c403bec2,22,48),(0xa6140bda855b07cd478,22,51),(0x20d08d600c80fd1d2fe,23,50),(0x168ae070bfa21cef9744,24,35),(0x102144a4eecd3263870c,24,46),(0xf0bf7f800f1dc93fb0,24,48),(0x5fdd248fd57f4d8989e,24,49),(0x2ef1e5d3a0a412146b4,25,35),(0x8ef0d0644362bd324fc,26,50),(0x4703550d7f50896cf9c,27,35),(0x26e874405e810aba100,28,48),(0x12c86f3f526830e4a06,28,52),(0x3c8ce8f3d3007301bc,29,43),(0xb32c4ead561caba5114,29,45),(0x40cf8154215f8ded690,29,48),(0x18790d3f208953263ce,29,52),(0xcec009e937c72a028e,30,45),(0xb5e3b79db0144a5a20,31,35),(0x199307f127cc9df3b6,31,45),(0x26d9f441d6637b4993a,31,46),(0xa88dcdeff612b1e2230,32,36),(0x61ec9d976e35933a38,32,38),(0x5eb17b7a94fa7b851e,32,45),(0x66c92b03bdda2c4d0bc,32,50),(0x5c2b4b8b237703a2994,32,51),(0x1832f7ff70e61e8b65c,32,52),(0x2e301fdc989da13d144,33,51),(0x8d70389806fb0df4c8,34,43),(0xb27bb9fbe500a5129c,35,42),(0x86c4a0fac325308fc,35,43),(0x39e7cb03e2808631d150,36,46),(0x8131bcdc61d892f744,37,43),(0x703c3ee8ceb38aac,38,38),(0x3f956186f1e553fa95,38,45),(0xa18d55cf7a0ce9f590,38,46),(0x244deb57afe5901b9f1,38,49),(0x18309aec554065a35,39,43),(0x268752bd20869a30337,40,50),(0x6f97cb2dd2c98c0856,41,51),(0x69b40ebb9cda28955,43,43),(0x665fad0a8eb747257,43,44),(0x7ae2e8ac715c42e3a5,43,49),(0x5041dee00f7fd76fc4,43,52),(0xa50e96da5f1ff34ed2b,44,46),(0x175930755da4909057d8,45,50),(0x60383368c159503ea09,45,51),(0xa3f500bd68d87030e6d,45,52),(0x4f48a500b36aaffff4,46,52),(0xb21b64a631443f167eb,48,49),(0x95fa9d43df56dbcecfb,49,51),(0x820571499b2f6b1a310,50,51),(0x5fbe128430e31dc77d2,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2236

namespace W113Vega13.C04.N2240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6f02e,0x11012000011,[.raw 2 0x3d77ff5 21 0x1350205360532052d0a24022002120411020d0f11]⟩,⟨2,0x22d57,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,30666,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x25638,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360222020c06012802]⟩,⟨2,20038,0x110012000111,[.raw 2 0x35f7fd5 10 0x136012d012c06013102]⟩,⟨2,0x20997,0x1100100111120,[.raw 2 0x17df55f 31 0x19b320531072b0221021e401d041a021344120410440f020d01af19013502]⟩,⟨2,65243,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2240.length) := [(12510,0,0),(27478,0,1),(25239,0,2),(26569,0,3),(27771,0,4),(26111,0,5),(26282,0,6),(26600,0,7),(27121,0,8),(27302,0,9),(25989,0,10),(25614,0,11),(27783,0,12),(0xac821,0,46),(0x31810,0,52),(12862,1,1),(27287,1,2),(26615,1,3),(25757,1,4),(26965,1,5),(26640,1,6),(26590,1,7),(26295,1,8),(26588,1,9),(26487,1,10),(27034,1,11),(25977,1,12),(12849,2,2),(0x1118bf,2,3),(27449,2,4),(26545,2,5),(26040,2,6),(26574,2,7),(27037,2,8),(26591,2,9),(26286,2,10),(25755,2,11),(27444,2,12),(13252,3,3),(26499,3,4),(26492,3,5),(26587,3,6),(26541,3,7),(26515,3,8),(26535,3,9),(26570,3,10),(26552,3,11),(26502,3,12),(93495,3,14),(0x1fd353,3,15),(0x1ae81,3,16),(0xd5f99,3,18),(0x1d4b1,3,26),(87730,3,31),(14641,3,42),(0x79aed,3,48),(0x1f6f77,3,50),(0x3437e5,3,54),(12798,4,4),(26648,4,5),(26928,4,6),(26578,4,7),(26108,4,8),(26803,4,9),(26492,4,10),(27177,4,11),(25794,4,12),(23774,4,18),(13147,5,5),(26512,5,6),(26477,5,7),(26597,5,8),(26987,5,9),(26112,5,10),(26200,5,11),(26847,5,12),(13296,6,6),(26555,6,7),(26714,6,8),(26375,6,9),(26817,6,10),(26497,6,11),(26795,6,12),(13277,7,7),(26516,7,8),(26682,7,9),(26443,7,10),(26568,7,11),(26483,7,12),(0x40839d,7,46),(13152,8,8),(26338,8,9),(26746,8,10),(26889,8,11),(26090,8,12),(11925,9,9),(28683,9,10),(27454,9,11),(25381,9,12),(12499,10,10),(0x380513,10,11),(27515,10,12),(0x63ff88,10,36),(0x368bc1,10,45),(71970,10,54),(12936,11,11),(27456,11,12),(0x31cdf8,11,29),(0x9bc08,11,32),(0x5484e5,11,34),(18902,11,43),(0x284c78,11,46),(854,11,47),(0x19217,11,49),(0x1435bb,11,52),(12692,12,12),(0x126419,12,32),(0x1ef58,12,43),(0x14bc84,12,45),(0x3cb171,12,54),(27292,13,13),(0x2223c,13,18),(55493,13,29),(407,13,43),(0x763c8,13,46),(0x80bdf,13,50),(0x18835,13,53),(4114,14,43),(42580,15,18),(7668,16,43),(38067,16,45),(39127,17,43),(0x84051,18,18),(0x40ca0,18,24),(17126,18,32),(28233,18,43),(0x58244,18,45),(0xc6577,18,50),(9522,19,43),(0x2755a,22,45),(0x1f833,24,29),(0x1624b7,24,34),(5664,24,43),(0x29473,24,50),(71182,24,52),(0x5f971,24,53),(0x324f3,29,36),(0x8b73b,29,45),(0x2f5f0,29,50),(0x2ede2,29,54),(23271,31,43),(0x1d4e6,31,52),(20950,32,32),(0x51949,32,54),(5317,33,43),(0x18a638,34,36),(0x211810,34,45),(0x244a70,34,50),(0x4f394a,34,54),(0x186131,35,36),(0xec743,35,50),(0x117734,36,46),(27072,43,45),(22858,43,50),(0x41561,45,45),(0x7b34a,45,47),(0x11fd83,45,49),(0x18c29b,46,50),(0x2aec6,50,52),(0xe7652,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(496,![29,14,-7,0,29,-3,-37,40,-2,14,-18,4,-30]),(1131,![18,-20,21,0,-26,-2,11,-2,-7,40,-29,3,-2]),(479,![40,-21,24,0,-21,13,5,1,-13,-39,32,29,-36])]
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
theorem conclusion : AffineWireTree.Solves t2240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2240

namespace W113Vega13.C04.N2241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8d225c1a840ec0752,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,0x3f6ce7251c7ea05e8,0x12011000011,[.raw 2 0x3df5ff5 13 0x135021936012b0126320b1909]⟩,⟨2,0x2015d28193c2fa1d8,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,0x3a7bf8deb89950426,0x11011000021,[.raw 2 0x3d75ffd 31 0x13502019b320531072b0221021e401d041a021344120410440f020d01af19]⟩,⟨2,0x2c471c2112cc43db6,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2853598988ed5b7e6,0x110110201100,[.raw 2 0x35d7f5f 36 0x12f020b0473350182337d32782d052b01fa230421341d0619041602153412320d02891b]⟩,⟨2,0x17bce447ac98e979c,0x1001001210011,[.raw 2 0x1f7ddf5 36 0x73350182337d32782d052b01fa230421341d0619041602153412320d02891b012f020b04]⟩,⟨2,0x191d37d557854590a,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x27661a16a5531d2c,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013602]⟩,⟨2,0xa57946eb14e69a82,0x1001010201011,[.raw 2 0x1f77f75 32 0x1360132012c067330052d042b3620021b021a061326120211020e2e0d018217]⟩,⟨2,0x398c49372b655d62,0x1000010201110,[.raw 2 0x1ff7f57 25 0x132022330012b0220021d0e1c021a02130c12020e0c0d2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2241.length) := [(0x5e75ec1dc27fcecb18,3,36),(0x1d01cc4d962796623e,3,45),(0x33885246fbda6d0940,3,50),(0x133982199599ca3804,4,29),(0x5c3f41c8c83e9d197e,7,54),(0x300bb062ca43db2dd6,10,45),(0x169afb6f8c7957cc50,11,15),(0x152ec785001d149c56,11,45),(0x9711e3c2124470350,12,18),(0x9f73705e360233724,12,31),(0x155a4dbf53f46b5bb0,12,32),(0x63d06f9f148dc526b6,12,45),(0x424f9c39421c11f1be,12,52),(0x3c2ace78edca85e420,12,53),(0x31d89f60bcb0c9028,13,13),(0x702bbaa58e0696e34,13,18),(0x144bf46a7fba055fc,13,33),(0x3e84ee1bfe0d29760,13,35),(0x61083e2186889a132,13,44),(0x19aeb13227a6a26fb0,13,50),(0x8d4a67ff38eb89838,13,53),(0x1264cdf8c3353990,14,18),(0x14f09cf364b2c509c,14,32),(0x299e6bbf44a3be3e,14,43),(0x2a5cabd6ad90a5040,14,45),(0x1c2ab5a528459daee,15,45),(0x7409ac26de9e97ee6,15,50),(0x3bbe567a6f4683128,17,18),(0xaf5f658893c5d4458,18,18),(0x232ddf9a60cff43148,18,35),(0x2fd15e26d796cf262,18,43),(0x4f7c82de97982d98a,18,51),(0x16425f82466fbf0d2,23,43),(0x1fe2674c336e0b35fe,23,54),(0x3dab411acefa7a590,24,32),(0x2499d9cc1916fdc80,24,48),(0x8cfda4f3b0a7a7eec,24,50),(0xfca1d22930b654750,24,54),(0x40cbf397f9b22f9ec,25,35),(0x696f1cac3c7727a10,26,50),(0x41ea2063bb521a910,28,50),(0x362cc5c4e65fe274c,29,33),(0xcaf1043ce41a35998,29,36),(0x203592a4638bab588,29,53),(0x5237dbf6d957e96a0,31,32),(0x6a5fad6940ec90c,31,43),(0x3e18cca36c884d9de,31,46),(0x11b607de8ae7280a44,31,54),(0xcb2e6b672548d01a8,32,36),(0xc9a62f177492ba870,32,45),(0x81d0def742aee5aaa,32,47),(0xaed1ed060a092ea22,32,49),(0x8b5c8660e1f1e9208,32,50),(0xc85a389c1277d0242,32,52),(0x1669e6848a585023a,33,50),(0x51c814fb2209b3330,34,36),(0x75abbf8f644005ea64,35,36),(0x3363946c038ffe7a7a,35,44),(0x2b44015f89c40bc034,35,53),(0xdb6c49f6c56cd3f8,36,46),(0xf6017334ce13ecbc2,36,54),(0x6c49e28746afb1e,38,38),(0x7707f2a4d2948101,38,45),(0x2ec8abb408cf7ee8,38,50),(0x1971d3747617b4f2,39,43),(0x322b7f4e8bde04ed,39,45),(0x3c6110ad051e0541e,40,54),(0x21184c69668cd32,42,43),(0x294d90442c52ba51,43,43),(0x1bab6c22c46e5db4b,43,45),(0xc3d9954c51c3b88a,43,48),(0x165b6cd8c5b51d268,43,50),(0x2c52405b31c98745,43,51),(0x4f81ce1533514559,43,53),(0x84df7e1b210fada1,43,54),(0xc459649332ac0671c,45,46),(0x194114b0c57a170818,46,50),(0x50fef07df81ebb867,51,52),(0x4cf2e3bce957de23a,51,53),(0xbebd8bc5421ce87d4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2241

namespace W113Vega13.C04.N2243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x38a00,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013502]⟩,⟨2,0x416ee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,50305,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,94786,0x110012001111,[.raw 2 0x35f7f55 10 0x1360135013406013302]⟩,⟨2,99995,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x27625,0x1000010101120,[.raw 2 0x1ff775f 24 0x132020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,6843,0x110010201111,[.raw 2 0x35f7f55 12 0x13601350134022208013302]⟩,⟨2,57156,0x1000010201110,[.raw 2 0x1ff7f57 17 0x1320205350530021d041c0219020e0a0d]⟩,⟨2,29649,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2243.length) := [(13784,0,0),(25301,0,1),(27614,0,2),(26616,0,3),(25940,0,4),(26809,0,5),(27052,0,6),(26540,0,7),(26136,0,8),(26888,0,9),(26538,0,10),(27609,0,11),(25906,0,12),(0x31a31,0,13),(14294,1,1),(25986,1,2),(26368,1,3),(27111,1,4),(26011,1,5),(25817,1,6),(26521,1,7),(26556,1,8),(25307,1,9),(26867,1,10),(25346,1,11),(27143,1,12),(14558,2,2),(26268,2,3),(25373,2,4),(26532,2,5),(26897,2,6),(26193,2,7),(25734,2,8),(26844,2,9),(26225,2,10),(27608,2,11),(25136,2,12),(13351,3,3),(26719,3,4),(26572,3,5),(26625,3,6),(26617,3,7),(26470,3,8),(26166,3,9),(26883,3,10),(26688,3,11),(26720,3,12),(13625,4,4),(26397,4,5),(26348,4,6),(26702,4,7),(26701,4,8),(25671,4,9),(27110,4,10),(26059,4,11),(27291,4,12),(0x22fb24,4,36),(80236,4,48),(13338,5,5),(26688,5,6),(26543,5,7),(26570,5,8),(26920,5,9),(26380,5,10),(26763,5,11),(26412,5,12),(13422,6,6),(26538,6,7),(26362,6,8),(26629,6,9),(26644,6,10),(27109,6,11),(26312,6,12),(13316,7,7),(26531,7,8),(26361,7,9),(26744,7,10),(26509,7,11),(26733,7,12),(13509,8,8),(27175,8,9),(26115,8,10),(26038,8,11),(26782,8,12),(14665,9,9),(24752,9,10),(26503,9,11),(25752,9,12),(13910,10,10),(26819,10,11),(27076,10,12),(13858,11,11),(25953,11,12),(0x1f6310,11,52),(0x31b552,11,54),(13681,12,12),(0x296c9,12,24),(0x1b06de,12,32),(3439,12,38),(0x1e3f57,12,45),(91932,13,29),(390,13,43),(81435,13,44),(0x458c3,13,46),(11417,14,43),(0x30986,14,52),(0x5c559,14,53),(0x1a5de,15,45),(0x477ce,15,52),(0x47f62,16,45),(4475,17,43),(13243,18,18),(26758,18,43),(0x37cc1,18,45),(0x4b981,18,51),(0x32513,18,52),(0x2fcb2,24,29),(0x128ad0,24,34),(0x71239,24,35),(36899,24,36),(0x946c1,24,44),(0x9a3a4,24,46),(37348,24,48),(0x6f0e7,24,50),(0xcde02,24,52),(0x7f28c,26,36),(93991,26,52),(0x97202,29,54),(8479,31,43),(1320,32,32),(885,32,43),(0x1d79b,32,47),(0x28afa,32,48),(0x843e6,32,50),(0x7eff7,32,53),(0x2811d,33,48),(0x1a60d1,34,36),(0xab9dc,34,45),(0x1783ae,34,54),(0x1c0661,35,36),(0xd7dfd,35,45),(0x6c83a,35,49),(0x1bc3ed,35,50),(0x58191,35,51),(0x49859,35,52),(74006,36,43),(0x40460,36,45),(0xcfc99,36,46),(0x343cc,37,45),(5552,38,50),(1973,43,43),(83171,43,44),(42039,43,51),(0x6b60b,45,49),(98741,45,50),(0x1eb343,46,50),(29877,46,53),(0x16ccea,46,54),(0x42af2,47,52),(0x101e3f,47,54),(0x98150,50,50),(32574,50,52),(0x1204ab,50,53),(0x163fcd,52,52),(0x1cbbf4,52,53),(0x2946d3,52,54),(0x1cb386,53,53),(0xea3b1,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43720,![2,1,-1,0,3,-1,-3,4,0,0,-2,2,-3]),(3318,![3,-3,4,0,-3,1,1,-1,-1,3,-2,2,-3]),(582,![28,-35,40,-4,-26,8,12,-5,-6,34,-19,25,-28]),(771,![16,-6,16,8,3,-1,10,3,-19,-40,31,23,0]),(0x396dc,![1,1,-1,0,1,1,0,0,-4,1,-2,1,4])]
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
theorem conclusion : AffineWireTree.Solves t2243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2243

namespace W113Vega13.C04.N2244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5ad23e490b1526b13744,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293367d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x24bdbfc0de9a3c7190c2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,0x4e67cbad9efcd6baddac,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293367d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x1487c62d6f6565c7a12c,0x1000100111120,[.raw 2 0x1fdf55f 28 0x1c83601af326431642d0c2b072950210a190a10280f039015012c02]⟩,⟨2,0x4a537e511d2c41a11f6,0x1100100211100,[.raw 2 0x17dfd5f 29 0x13502029334019630042b052a042902ac230a1d281c32190a13039015]⟩,⟨2,0x22cc1fda6d3da562d3ae,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2f2f8ae6bdeb2b327c2,0x1001200111000,[.raw 2 0x1f7f57f 29 0x1360205353c30052d022b02201e1f041b021904131212020e180d5019]⟩,⟨2,0x234917a4bf20609672fc,0x110211000111,[.raw 2 0x35f5fd5 29 0x5353c30052d022b02201e1f041b021904131212020e180d5019013602]⟩,⟨2,0x5b124725d453b7265a2,0x11011200011,[.raw 2 0x3d75ff5 29 0x29334019630042b052a042902ac230a1d281c32190a13039015013502]⟩,⟨2,0x1008a2c6e4e06d8eb4f8,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090136012d012c06]⟩,⟨2,0x233ee0ba6fb352632726,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x2cec0ef21cef0c911810,0x1001010101020,[.raw 2 0x1f7777f 29 0x1360132012c060a30142d012b0820061f061d021b021302120c0d2315]⟩,⟨2,0xb6354b9ab3f6ed29864,0x1001010201010,[.raw 2 0x1f77f77 25 0x1360132012c06053505300a2d0a2c0420021d0219020e0a11]⟩,⟨2,0x1071871b2f5ff5f7cd0,0x1001010201011,[.raw 2 0x1f77f75 23 0x1360132012d022c08053505300420021d0219020e0a0d]⟩,⟨2,0x48ef94952d9671f05b8,0x1000100211101,[.raw 2 0x1fdfd5d 36 0x12d0201e1364b35193301af324b3004f12c062b0629022703260196235a20141902f71b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2244.length) := [(0x82824ec96b5833cd9ba,0,41),(0xf1ef2b8179e8d218da44,7,29),(0x38eb031578e68a1c2750,13,13),(0x2ed0813a4cded8e07694,13,18),(0x609ed891f828a7bb47c,13,22),(0x118279ffb8aa1910c780,13,28),(0x330a289d4d5e2660311c,13,29),(0x14a5b8ecceac561e6320,13,33),(0x22f376124df91a3fe0d0,13,34),(0x9389515ccf0b7295e580,13,35),(0x165f10012bac05d941e,13,44),(0xb5ebaf511755591accba,13,50),(0x267606a29a4a8b105e68,14,14),(0xbe7cd0db06575fa81ac,14,17),(0x1d0740091ea0cdcfc3cc,14,32),(0x45d1a80ebbbcf34e83d0,14,35),(0x57543fb5cf091c3ce16,14,43),(0x5f788cb774885402392a,15,50),(0x1790b4de1b77451f83c2,15,52),(0x8896c3999ac816d7a44c,18,18),(0x1dda63c04bb97ec97b0c,18,25),(0x37ebedf9230f9b09062c,18,32),(0x19be096dfb0c210733a8,18,43),(0x1b4cb7a6469da00acc16,20,52),(0x1d143f6e5bf9af222246,21,52),(0x50082528c172ca9e21f0,22,45),(0x54062afa292d017046e0,22,50),(0x68ee29f03e67bcd255a4,23,35),(0x2ce5d4aa12fcf899330,23,43),(0x7b9476f3c456624c3e28,23,45),(0x45f0d00146306b891b3a,23,46),(0xbcd3b8e9e0a3d5ffe0,23,52),(0x1efae31d99cf739ea5a88,23,54),(0x22b9a9eb7837398116f4,24,29),(0x18ef5566a9d3950d9c,24,43),(0x1a3640953b89f01fd0ca,24,46),(0xcda4e9f88d00d9919a58,24,48),(0x30c745ba473d413c90c,25,29),(0xc50dc860258688a57c12,25,44),(0x2d6f6f6c0114efe5b794,25,52),(0x17d4d5ad21b007cf2f3ec,26,36),(0x8f78dc06ffa8640d51b8,26,45),(0xaad897def0481985c6e4,26,50),(0x77a062a09f8a54bb016,27,43),(0x504114ae80b085319b46,27,48),(0x55a47d04fa5ad55d9a16,29,44),(0x32fcf93de2cf3ccf62f0,29,48),(0x4a2d69d6ca7690bf942,31,43),(0x324c489d7bd3e6c71196,31,46),(0x352011b4b2aea12425e8,31,52),(0x17dac1a56493f953ac96,31,54),(0x1e61629300c017213de50,32,36),(0x570e7e4635ce01bc1ae,32,39),(0xa53adeb5b44be4bf96,32,42),(0x838fb062d289b7a897da,32,54),(0x75bf3123919dc9aed94,33,33),(0xf6ea1d381700061f09c4,33,36),(0x24d9659f953bf82c67e0,33,45),(0xae610c15e0d9151b638,35,38),(0x15f181a3acb7edec5512,35,39),(0x1384787f2d08adf61b80,38,45),(0x2a1ab50417519a32266,38,46),(0xb8513b408a0fe15013a,38,50),(0x135a20b21aa7149555bd,38,52),(0x24709f730b9647841a85,38,54),(0x484c1e5df8d0836c04,39,43),(0xb02ca5f9a523a17a3cd,39,45),(0x6474f4076eafacc94e2,41,44),(0x1b1eb4df803231fb4d,41,52),(0x351a109cdbed70c47c1,42,45),(0x11e330f3cb9028129dd,43,43),(0x89ac8e6ca05610792f1,43,44),(0xe3ddd882f56e9459ef5,43,50),(0x13b26615492d6b769981,43,51),(0x3a62f94587291fe7a044,43,54),(0xa20595618933ed27f85,48,48),(0x416508bf0dfa38eacabe,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2244

namespace W113Vega13.C04.N2246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x363af,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x4215d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x2cca5,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13502013102]⟩,⟨2,2994,0x2110010001111,[.raw 2 0x35f7f55 8 0x135020304013302]⟩,⟨2,32245,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1901f,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340132012c020a08012802]⟩,⟨2,35718,0x1010010201110,[.raw 2 0x1df7f57 12 0x132020a040134012c012806]⟩,⟨2,39681,0x10110200100,[.raw 2 0x3dd7fdf 36 0x1300206d232242b01270a210a200a1e02de1c141a0a190a1602fc120a1002f20d079d1b]⟩,⟨2,11630,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020304]⟩,⟨2,15654,0x11011201011,[.raw 2 0x3d75f75 12 0x132012c0128020a08013402]⟩,⟨2,83375,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2246.length) := [(7235,0,0),(16357,0,1),(15589,0,2),(15176,0,3),(15104,0,4),(15297,0,5),(15640,0,6),(14920,0,7),(14881,0,8),(15007,0,9),(14997,0,10),(15564,0,11),(14855,0,12),(7412,1,1),(14386,1,2),(15278,1,3),(16267,1,4),(15284,1,5),(14195,1,6),(15433,1,7),(15644,1,8),(15024,1,9),(15498,1,10),(14791,1,11),(15086,1,12),(7938,2,2),(15220,2,3),(15301,2,4),(15090,2,5),(15961,2,6),(15159,2,7),(14974,2,8),(15554,2,9),(14855,2,10),(15200,2,11),(15654,2,12),(7658,3,3),(15154,3,4),(15327,3,5),(15333,3,6),(15357,3,7),(15336,3,8),(15345,3,9),(15365,3,10),(15366,3,11),(15352,3,12),(0x2c650,3,15),(0x2d8b2,3,16),(0x1fa6d,3,26),(0xab3f4,3,27),(0x8551b,3,28),(0x71f1a,3,33),(0x691176,3,35),(40253,3,43),(90539,3,47),(0x263d8f,3,53),(7980,4,4),(14961,4,5),(14828,4,6),(15582,4,7),(15096,4,8),(14790,4,9),(0x323882,4,10),(14225,4,11),(0xae50b,4,12),(0x1cf92,4,29),(0x4a3763,4,36),(0x19ae53,4,44),(25146,4,53),(7748,5,5),(14929,5,6),(15223,5,7),(15556,5,8),(15348,5,9),(15181,5,10),(15696,5,11),(15226,5,12),(7963,6,6),(15734,6,7),(15415,6,8),(15923,6,9),(15613,6,10),(14865,6,11),(16127,6,12),(0x87733,6,48),(0x155eb4,6,50),(7732,7,7),(15041,7,8),(15209,7,9),(0x17c78e,7,10),(14958,7,11),(15341,7,12),(0x3d91b8,7,46),(0x3b8a07,7,49),(7619,8,8),(15218,8,9),(15099,8,10),(15846,8,11),(15026,8,12),(7789,9,9),(15079,9,10),(15687,9,11),(15492,9,12),(7945,10,10),(14728,10,11),(15259,10,12),(0x147cad,10,24),(8259,11,11),(15259,11,12),(0x98953,11,32),(0x475aa,11,35),(7784,12,12),(53588,12,43),(0x58f15,12,45),(0x75d81,13,40),(18030,13,43),(0x5d230,13,44),(0x22265,13,48),(0xdf001,13,50),(12697,13,53),(7937,15,43),(797,16,43),(89954,18,32),(0x800a6,18,45),(0x7b7e3,23,50),(0x268ac,24,29),(96314,24,35),(0x53dba,24,36),(0x22f41,24,45),(0x69476,29,32),(6388,29,43),(0x1b3e59,29,44),(0x1385f7,29,45),(0xb07b9,29,53),(0x622e1,32,47),(0x5c5eb,32,50),(57970,32,52),(0xa5912,32,53),(0x54f1e,33,44),(70755,34,43),(0x45402,35,36),(41393,35,38),(0xef417,35,47),(0x20bebd,35,52),(0x2453ff,35,53),(0x12f4d9,36,40),(7307,39,43),(0x11e81e,40,44),(0x14b346,40,50),(0xc026f,40,51),(12411,43,50),(32360,43,52),(64460,43,53),(0xc554e,44,47),(0x70789,45,49),(0x273a15,45,50),(0xf8e68,45,51),(41204,46,48),(0x9d53d,46,50),(0x18e636,47,47),(0x10c0ba,47,53),(0x1fbb53,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23345,![1,2,-2,0,-1,2,-4,-2,2,-1,-2,3,-2]),(413,![6,16,-25,0,-10,18,-40,-15,16,-8,-16,34,-22]),(15053,![0,2,-3,0,4,0,-2,1,0,-2,3,-3,-1]),(349,![0,24,-27,0,40,-4,-19,12,-3,-20,26,-32,-11]),(17103,![4,-3,0,0,-1,-1,-4,2,3,1,1,-1,2]),(285,![40,-34,2,0,-8,-6,-36,16,26,12,14,-15,17])]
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
theorem conclusion : AffineWireTree.Solves t2246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2246

namespace W113Vega13.C04.N2247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x10b8ed1a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x59df57f,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350134012e020308012c02]⟩,⟨2,0x4844096,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013502]⟩,⟨2,0x8f96c39,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020135020b04]⟩,⟨2,0x2a6eb03,0x1012010001111,[.raw 2 0x1df7f55 12 0x12e02030401350134012c06]⟩,⟨2,0x51ec913,0x10110200100,[.raw 2 0x3dd7fdf 36 0x1300206d232242b01270a210a200a1e02de1c141a0a190a1602fc120a1002f20d079d1b]⟩,⟨2,0x5ff606,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340132012c020a08012802]⟩,⟨2,0x51a1ed9,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013502]⟩,⟨2,0x1383486,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020304]⟩,⟨2,0x6933dc,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013402]⟩,⟨2,0x1af26d6,0x11011200011,[.raw 2 0x3d75ff5 16 0x135012e012c022402230a0134020304]⟩,⟨2,0x735e26c,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2247.length) := [(0xeb064,0,0),(0x1d6046,0,1),(0x1d605f,0,2),(0x1d60f8,0,3),(0x1d613e,0,4),(0x1d60e5,0,5),(0x1d6064,0,6),(0x1d60ef,0,7),(0x1d60f4,0,8),(0x1d60bf,0,9),(0x1d6138,0,10),(0x1d6072,0,11),(0x1d60a3,0,12),(0x7466b07f,0,34),(0xa319f9bc,0,50),(0xeb149,1,1),(0x1d6109,1,2),(0x1d606c,1,3),(0x1d5fee,1,4),(0x1d610a,1,5),(0x1d60f7,1,6),(0x1d5fb5,1,7),(0x1d6118,1,8),(0x1d5ffb,1,9),(0x1d5e7e,1,10),(0x1d6236,1,11),(0x1d5f69,1,12),(0xeb17c,2,2),(0x1d606b,2,3),(0x1d5f82,2,4),(0x1d5fbf,2,5),(0x1d616d,2,6),(0x1d610c,2,7),(0x1d5f90,2,8),(0x1d611a,2,9),(0x1d616c,2,10),(0x1d603e,2,11),(0x1d625f,2,12),(0xeb080,3,3),(0x1d60e1,3,4),(0x1d60f4,3,5),(0x1d60ec,3,6),(0x1d60df,3,7),(0x1d60e9,3,8),(0x1d60e7,3,9),(0x1d60d3,3,10),(0x1d60c9,3,11),(0x1d6108,3,12),(0x28b4306,3,22),(0xd725630,3,31),(0xc1661878,3,36),(0x50d236e6,3,44),(0x57443a07,3,45),(0xabbd748,3,46),(0xaf1ef844,3,50),(0xeb0fd,4,4),(0x1d60ee,4,5),(0x1d5fec,4,6),(0x1d61f6,4,7),(0x1d60df,4,8),(0x1d6188,4,9),(0x1d61f8,4,10),(0x1d5ee6,4,11),(0x1d60f6,4,12),(0x73a24542,4,18),(0x4f5968a,4,29),(0x1706f2c19,4,36),(0xeb0bc,5,5),(0x1d60d1,5,6),(0x1d6046,5,7),(0x1d618e,5,8),(0x1d6064,5,9),(0x1d5fa1,5,10),(0x1d61c2,5,11),(0x1d5ffa,5,12),(0xeb0c1,6,6),(0x1d5fcf,6,7),(0x1d60e7,6,8),(0x1d600d,6,9),(0x1d5fb7,6,10),(0x1d6289,6,11),(0x1d60d0,6,12),(0xeb0f3,7,7),(0x1d6061,7,8),(0x1d610e,7,9),(0x25209012,7,10),(0x1d5ed3,7,11),(0xbd41d159,7,12),(0x6c56c325,7,29),(0x994452f4,7,46),(0xeb0bd,8,8),(0x1d60c1,8,9),(0x1d5f4c,8,10),(0x1d6162,8,11),(0x1d5fef,8,12),(0xeb02f,9,9),(0x1d62c9,9,10),(0x1d6056,9,11),(0x1d60c6,9,12),(0xeb260,10,10),(0x1d5c5a,10,11),(0x1d634e,10,12),(0x38925e6c,10,24),(0x18669e8,10,43),(0x42342f59,10,44),(0xeb20d,11,11),(0x1d6021,11,12),(0x22c862f,11,33),(0xeb132,12,12),(0x1ddd2643,12,43),(0xc0556139,12,44),(0x2e8e3e31a,12,45),(0xfb288c3,13,35),(0x3ba28ece,13,44),(0x3e8267c4,13,50),(0xb35996,13,53),(0x22ad0626,14,50),(0x1ccfc4c,15,50),(0x32b551f,16,45),(0x55aac5e,18,35),(0xcaa76f,18,40),(0xd02570,18,43),(0x87d9088,18,53),(0x8a0dae,22,43),(0x1bbce11,22,44),(0xc23718,24,35),(0xc46292,24,48),(0x4736f6a2,24,50),(0x5fb30a4,28,45),(0x3cce66d,29,32),(0x121e2b7b,29,35),(0x1063913,29,40),(0x1f6568f,29,43),(0x1ecc697c,29,44),(0x2de44e8f,29,45),(0x22a4c0f,31,34),(0xe2ac09f,31,47),(0x116f7ad7,32,46),(0x2973af84,32,50),(0x2f550efa,33,44),(0x3a71231,33,52),(0x2b2f82c0,34,45),(0xefb402c8,35,36),(0x1cfd2974,35,46),(0x9a686bce,35,50),(0x1e696059,35,52),(0x1e4e381,36,43),(0x2e6e62d,36,52),(0x2c4760,43,43),(0x28cafa6,43,44),(0x4b6ca8b,43,47),(0xa27b24,43,48),(0x1d8ade7,43,50),(0x4e1eba24,44,45),(0x4b2bfd35,44,46),(0x2ac50b28,45,47),(0x2fbdd5e3,45,50),(0x182cf5c,46,50),(0x54ab27,47,47),(0x373d7cbf,47,48),(0xf646b50,47,50),(0xb3d9de,48,48),(0x1f0b801b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5382,![11,-5,-37,0,35,8,-32,24,11,9,21,-40,-22]),(0x2cc39d,![4,-1,-21,0,-8,11,13,7,-2,25,-40,-14,14]),(0x2a46771,![1,-1,-3,0,3,1,1,1,-2,-3,1,3,4]),(0x84dfb7d,![0,2,-1,0,-1,1,1,-2,1,-1,-4,3,-2]),(0x15d056,![1,-17,15,0,8,-13,-7,16,-12,7,40,-26,19])]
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
theorem conclusion : AffineWireTree.Solves t2247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2247

namespace W113Vega13.C04.N2251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x79a042f245e796296752,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0x1eda403f72df9420229a,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x584c555b2db0ad7ce508,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13502482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0xb1ce1899219f34a57f7c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0xc7f8a12f94375621c4e8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x2a87b3473566ca0a9296,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,0x100d118ed636d2eab9fa,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013502]⟩,⟨2,0x13dbdc3e3f9aa254d3e2,0x1000210100110,[.raw 2 0x1ff77d7 13 0x1935012b012919070132020304]⟩,⟨2,0x72be41636d5432e7094,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x39148ee1f6b5c5d6989c,0x1101001211011,[.raw 2 0x177dd75 23 0x32b4623041d061c0a1922120a10140d78035513013002]⟩,⟨2,0x2499127518a1d5d0a5b4,0x1101201011011,[.raw 2 0x177dd75 30 0x6e35052b0221021f2e1d02180217021434120210320d01e6037d19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2251.length) := [(0xa6d1485a438b04437a90,3,21),(0xa8f951cf682ad3267918,3,25),(0x36ce26b45ed63feb53314,3,26),(0x29648a617a3913c34b088,3,30),(0x28428c092262d13b86f6,3,38),(0x2657dc4c2c464a0a2824,3,41),(0x2670e2f65fbac15569f4,3,42),(0x1da0e6c5164ab59821214,11,28),(0x26d22836191a89446f970,11,29),(0x4c8ecd786f3ef7ab8f1c,13,23),(0x9482f76323f91888b114,13,24),(0x4ba0a9eed6f011b2c2cd0,13,35),(0x1eeff916a5f14d4b4ee,13,43),(0x2e14ef271a385ec3cf3a,13,46),(0x17acdab272e09be9f72b8,13,51),(0x143931c2dfd1ec859212,14,43),(0xb5cbba31649c2b903c8,14,44),(0x2553661dcb122313cf2,14,51),(0x23863b743ae0ba94d3f4,15,32),(0x3f0eb87ebece28dc9bf2,15,45),(0x68b58200eef6772c3456,16,40),(0x1f3da92d4c56f5bee684,16,43),(0x43c7b89013fdbeca43fa,16,45),(0x1619c389c3b86c43fdcc,18,18),(0x36331f00756a55418d78,18,33),(0x1f1cf0d62508c62b31d40,18,35),(0xf2a74293b53628929cd8,18,36),(0x83ceea70cc86a9e727a,18,43),(0xbf245c340b504d418a94,18,45),(0xa330ed43615826ec790,19,43),(0x826ffea9027202e4e10,20,40),(0x32711f7120358300bb0a,20,50),(0x50e8cc902496614e76c4,20,53),(0xa6324c0812560734f214,22,44),(0x826ffea9027202e4e10,22,52),(0x13391a5c844ac3a705e4,23,49),(0x11b3f8166c675053dbb8c,23,51),(0xaaed182d6c92053ea648,24,25),(0x85959bb71a283cfc3d6,24,43),(0x90d153d9b5062ea424cc,24,45),(0xaaec2efcd8def26c0d78,24,46),(0xd6c4dfe9ee6a7e591e50,24,47),(0x5a3731fa7f879545664a,24,51),(0x20901ad4c2a4fec88ce0,25,25),(0x4142490840f368fce42,25,49),(0x1099a894bf3ecc40e2904,26,35),(0xb42193c8c63a62a4fcc8,26,51),(0x3625e9a5b887029d1c0,28,33),(0x1c9dacdae087e3bfae40,28,52),(0x6b81c7294d34396a160,29,32),(0x244497338bfef76c6940c,29,40),(0x1642f652dee78e820176,29,43),(0x2a1b48eb3c033475e832,29,50),(0x1017a528405c76d6fdfdc,31,35),(0x14a93c0cdacaebb2bac8,31,49),(0x4bc7be0bc2ed0e9a9d04,32,32),(0x10a532933c22f6cef2a4,32,33),(0x103ac630dfd266c352b16,32,52),(0x10747858e218a10132314,33,34),(0x4344f5ef11b0786d48d4,35,39),(0x22ff42135cc9ec58a39c,35,41),(0x3ef05d9d4a63e22cb694,35,42),(0x12f5f52cd2e08cbfcdf,38,43),(0x1633e0ce852e80b04c21,38,53),(0x1679fe3e1af2e8dc38b9,39,40),(0x5abedbc2518558d5c8,39,43),(0x6a8b33955cfe39346c7,39,44),(0x2d8ef262d60b74e4e86b,39,50),(0x1e33b2606a148fae3c9d,39,53),(0x23d76d088f87ddb72e00,40,41),(0xe3a5867a1f6626e179,42,43),(0x3762847ad64ab5410a9a,43,51),(0x1fdb39ba9038b62bb7e0,43,53),(0x19340ca5982f400ff2add,44,44),(0x5f32b265f9a1263aecf13,44,51),(0xfb9bb4a6535148c34a30,45,45),(0x606ea097451ca5f876fa,45,49),(0x3e3fa5487e76e1ab8203,47,47),(0x25ac4f1b8b3926a6a7e9a,48,48),(0x2fdb4924dc8a42a8134f,48,50),(0x1e40f50a39829143bdb75,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2251

namespace W113Vega13.C04.N2253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b8a9,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201350134013106]⟩,⟨2,0x28695,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,17855,0x10110200100,[.raw 2 0x3dd7fdf 32 0x130020196350b2b012702ac230a210a1a3c1901b4123c103c0d04a60303c217]⟩,⟨2,20782,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340131012f06013502]⟩,⟨2,33262,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,14572,0x1020110100100,[.raw 2 0x1fd77df 12 0x13401310130060135020304]⟩,⟨2,6890,0x1121001010011,[.raw 2 0x177ddf5 10 0x1350134013106012f02]⟩,⟨2,26810,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012b192801261907]⟩,⟨2,0x19420,0x1121001011011,[.raw 2 0x177dd75 12 0x13501340131020308013002]⟩,⟨2,0x3f17d,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,32774,0x1101001211011,[.raw 2 0x177dd75 32 0x196350b2b012702ac230a210a1a3c1901b4123c103c0d04a60303c217013002]⟩,⟨2,0x227f3,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2253.length) := [(1418,0,0),(2075,0,1),(2083,0,2),(2755,0,3),(2926,0,4),(2661,0,5),(2665,0,6),(2652,0,7),(2781,0,8),(2774,0,9),(2795,0,10),(2770,0,11),(2622,0,12),(1408,1,1),(2972,1,2),(2624,1,3),(2143,1,4),(2853,1,5),(2755,1,6),(2577,1,7),(2705,1,8),(2584,1,9),(2682,1,10),(2967,1,11),(2681,1,12),(1525,2,2),(2576,2,3),(2089,2,4),(2651,2,5),(2769,2,6),(2649,2,7),(2693,2,8),(2634,2,9),(2658,2,10),(2741,2,11),(2723,2,12),(1293,3,3),(2707,3,4),(2558,3,5),(2560,3,6),(2599,3,7),(2550,3,8),(2585,3,9),(2566,3,10),(2517,3,11),(2541,3,12),(0x1fc2d0,3,15),(0x20ebe,3,21),(54622,3,22),(0x73d24,3,26),(0x9e529,3,44),(0xf3a84,3,48),(0x15353f,3,52),(0x5f338,3,54),(1408,4,4),(2819,4,5),(2737,4,6),(2844,4,7),(2569,4,8),(2684,4,9),(2573,4,10),(2462,4,11),(2894,4,12),(732,5,5),(2450,5,6),(2561,5,7),(3077,5,8),(3178,5,9),(3061,5,10),(2213,5,11),(2459,5,12),(1222,6,6),(2434,6,7),(2608,6,8),(2569,6,9),(2627,6,10),(2643,6,11),(2373,6,12),(1117,7,7),(2717,7,8),(2521,7,9),(2683,7,10),(3120,7,11),(2114,7,12),(0x15d593,7,35),(0x91d5b,7,46),(0x111c98,7,51),(0x9c9a8,7,53),(1077,8,8),(2222,8,9),(2193,8,10),(2449,8,11),(2693,8,12),(1112,9,9),(2254,9,10),(2736,9,11),(2552,9,12),(1120,10,10),(2451,10,11),(2761,10,12),(711,11,11),(3238,11,12),(0x94df6,11,32),(0x3a31c,11,35),(0x100db4,11,45),(0x23245d,11,48),(0x46b33,11,51),(990,12,12),(0x31b46,13,24),(19187,13,45),(11824,15,43),(0x3261c,15,54),(0x79531,16,45),(21030,17,43),(0x18b16,18,18),(0xbfaa3,18,34),(0x96423,18,36),(15097,18,43),(22496,19,43),(17988,20,43),(12585,23,43),(50076,23,49),(44880,24,25),(0x1cc492,24,35),(0x55efe,24,45),(0x2b0bb,24,46),(0xd9b39,24,49),(0x2f3d3,24,51),(22240,25,25),(0x349e6,29,45),(17060,32,43),(49758,32,48),(35737,32,54),(0xbe232,34,36),(0x341c8,34,40),(0x1d192,34,45),(0x462f8,34,54),(0x43e941,35,36),(0x2205c8,35,44),(0x6cfed,35,54),(0x1728d0,36,40),(26215,36,43),(0xa6de6,36,46),(0x81f5a,36,47),(0x2a192,36,49),(0x10be98,36,50),(0x451be,36,51),(2541,39,43),(0x19b47f,40,49),(111,42,43),(16510,43,45),(22212,43,47),(5861,43,48),(0x188c3,44,45),(0xc9281,44,53),(0x332a6,45,49),(0x194a5,46,52),(0x366c5,47,47),(0x2365bc,47,48),(0xcea19,47,52),(58712,47,54),(0x172aff,49,54),(0x5fa6d,50,52),(0x5956f,51,52),(0x597f2,52,52),(0x100600,52,53),(0xc8dc8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40629,![0,1,-1,0,-4,1,-1,-2,2,1,-1,1,1]),(1179,![2,6,-3,0,-4,-28,4,19,9,19,6,-40,23]),(1604,![7,-1,-2,0,-12,40,10,19,-29,-21,-28,-22,26])]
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
theorem conclusion : AffineWireTree.Solves t2253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2253

namespace W113Vega13.C04.N2254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5f54e257b85b163c8425c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013102]⟩,⟨2,0x58b3d74b23fac3b83448,0x1120010000111,[.raw 2 0x17f7fd5 10 0x1340201350131012f06]⟩,⟨2,0xd59c5715e6d5dc400ed4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x663be6c684a78f084e738,0x1002100111100,[.raw 2 0x1fdf55f 29 0x37362d333732322f052e0a2d022b28180214121206116e037819012c02]⟩,⟨2,0x248b4d2ee2d0f01bee580,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012b192801261907]⟩,⟨2,0x3accf5737ac58b4c5480c,0x1002100110100,[.raw 2 0x1fdf5df 33 0x1af3601963301af32019630192d062b012a01821832120a1102de15012c020304]⟩,⟨2,0x234e42e0bc07da08415ec,0x10110200100,[.raw 2 0x3dd7fdf 30 0x130025f36052b01be230c211a1f181e0c1a0c1670123e0d01be0301fa17]⟩,⟨2,0x61c6443039793d076ffc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x3b102db45cb54fbc1770,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340131012f06013502]⟩,⟨2,0x5673c74bfba52ca00aa00,0x1121001010011,[.raw 2 0x177ddf5 28 0x373637330532192e01260a210a1d0a1c0a12200d3c03018717012f02]⟩,⟨2,0x18bbbe8cce91462d262a8,0x112011000011,[.raw 2 0x35f5ff5 29 0x12c0237362d333732322f052e0a2d022b28180214121206116e037819]⟩,⟨2,0x1293e80a6523627ba4750,0x1110010000121,[.raw 2 0x15f7fdd 19 0x134020f360531052c05280220061f02180a0f]⟩,⟨2,0x1e8026ba20b32a962c934,0x1000100111120,[.raw 2 0x1fdf55f 25 0x32361931192d032b23240d210d170d100a0f23036415012c02]⟩,⟨2,0x1829be02330025d84a924,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x14ca7c455ed3ba7885d80,0x1110010200110,[.raw 2 0x15f7fd7 32 0x7d3601e13432300227032632240196230a201e1e0a190a10640b029319012802]⟩,⟨2,0x1c65ea9f1da04a971acb0,0x110101001121,[.raw 2 0x35ddf5d 31 0x2933302932f0b2b01271421781f6e1d0a16781203f40304d8150136020704]⟩,⟨2,0x160f2a708bf04432106f0,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x11de52fe2b1c3f82fe48,0x1101001211011,[.raw 2 0x177dd75 30 0x5f36052b01be230c211a1f181e0c1a0c1670123e0d01be0301fa17013002]⟩,⟨2,0x8672bb8b3621038f0c10,0x1120001000111,[.raw 2 0x17fdfd5 14 0x1330201360132012f020702030a]⟩,⟨2,0x13448907a1d22b36dd1e0,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1360134012f0206080128020b04]⟩,⟨2,0x3becb10504b475f87a70,0x121001011011,[.raw 2 0x377dd75 12 0x13502030401340131013006]⟩,⟨2,0x1d0043b2c2c4e0af4bf70,0x1001001210011,[.raw 2 0x1f7ddf5 30 0x3c3655333231192d032b0a280a1d1e1c4a190a160a1201f517012f020b04]⟩,⟨2,0xcc135bd5865690c1e8b8,0x1001000110120,[.raw 2 0x1f7f5df 34 0x6d23602933202932d212b062a162601fa230a20781a3c0e08e515012c0224020306]⟩,⟨2,0x1e1e91c908f9b7ff7d7c0,0x1001010210010,[.raw 2 0x1f77df7 33 0x1360207041434193305302d2f0f2c012b14280a230820041f041c1412020e371b]⟩,⟨2,0x53d278a4fc1dbd184b68,0x110101201101,[.raw 2 0x35ddf5d 33 0x1434193305302d2f0f2c012b14280a230820041f041c1412020e371b0136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2254.length) := [(0x5d7fdd1da7d0b30f08ad0,3,26),(0xaab07904cc5c82f971bc8,3,31),(0x23bf0e199f05a85d078b4,3,38),(0xb1dc6a0df209573cec460,11,32),(0x9dec9822dd3e8e417504,13,13),(0xf3c19338e190fbf1da70,13,23),(0x8b3a6009e285ed5af6d80,13,51),(0x29c57c70c0b7658c10cfc,14,54),(0x3efd64a92cec626050778,15,45),(0x13d016ac54a627ca523968,16,45),(0x9c64a25b3c748360b890,17,52),(0x52bb5643ac61c34725934,18,18),(0x91cbce348126fcea312c8,18,32),(0x1be05c5a2c3b666ea98a0,18,43),(0xa909235502a207a353820,18,45),(0x757a082384b5acaada884,19,50),(0x2d95ae25b8e618e02d2ec,21,44),(0xa886b7e37b1c7aea80f8,22,31),(0x6aeb137cea99bc0eb1b18,22,52),(0xb12706c392fab6222d1f0,23,23),(0x6124c95736d273d8a6288,23,46),(0x11abc9aa6524fafa03cfa4,23,49),(0x1c346ab70d994377959ec,23,51),(0x50af5fe3038ca855455f8,23,54),(0xcb36db13efd7bf43d4d8,24,33),(0xf31ef484c6f789248e4,24,38),(0x1d9746d3fdbf62b7c7620,24,43),(0xfd3cb2c359cca949cc4c4,24,45),(0x33bd728b1354ed75f474,24,46),(0xe1490ba557e8ccafa0454,24,47),(0x1dda839c9dcd5f3c43ff0c,24,49),(0x5d3b1467d06eb654c5dec,24,51),(0x728c4a41af3402a04714c,24,54),(0x3e21c17a2f6a1183112dc,25,44),(0x59ff3d3f1f39677d66978,25,51),(0x6fcf6c2d1e4f506c6de18,25,54),(0xad807c9c45ee65117de64,26,51),(0x5593b89337423cb3018f8,26,52),(0x1732f5722e3809386c54f4,26,54),(0x45d45563a0dcfffe4f34,27,54),(0x2222777e3196a45ed84b90,28,36),(0x11f47f6d6942ade1c1470,31,45),(0x12a3a3f1ab7965eb1d03a0,31,47),(0x23e537034966fb078a0ac,31,51),(0xadd9b9e23f745070dcf80,31,54),(0x7d9eb33dafdd1be1f8fb0,32,48),(0x2991f1913b133a7e4a9d0,35,39),(0x688755abec8131375b28,35,41),(0x79c758c3f68ccf0b1f264,36,43),(0x17256f3709e49e652a402,38,47),(0x108ba8d009d90c6349f36,38,50),(0xa18a3ab19c47c9c17e5e,38,54),(0x2fb870ad3fe9ffc7dd1c,39,43),(0x464917b92f7bc2b09b90,39,44),(0x271d51da2eded3a5d394,39,48),(0x3eedfcab51a593aac1a2,41,44),(0x143c5828bff84d567922,41,50),(0xa050be7333ee0133f77,43,43),(0x10aee6a72bc99cb2af82a,43,47),(0x98732657d0a86158b0e2,43,48),(0x3914fa6b082f616f7074a,43,49),(0x11a81da1a914c159c34e6,43,50),(0x29f9b102cd1b2a87425ce,43,51),(0x1c28eefa9803a6f2e62a90,44,54),(0x9cb1bdb86da7277df0c11,47,47),(0x1767c849445eb3358550ea,48,48),(0xb5b5b5e23564034a3413a,50,54)]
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
theorem conclusion : AffineWireTree.Solves t2254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2254

namespace W113Vega13.C04.N2258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,76650,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013402]⟩,⟨2,63300,0x1110012000111,[.raw 2 0x15f7fd5 8 0x136020c04013402]⟩,⟨2,80647,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x2cf73,0x20110100100,[.raw 2 0x3fd77df 8 0x130020137020404]⟩,⟨2,0x3bb03,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f020537092b03d6230620021e081a68135c12040e600d03ea15]⟩,⟨2,4378,0x20110110100,[.raw 2 0x3fd75df 8 0x130020404013702]⟩,⟨2,95081,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x2b015,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,45247,0x1121001011011,[.raw 2 0x177dd75 8 0x137020404013002]⟩,⟨2,29886,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2258.length) := [(17550,0,0),(35269,0,1),(35425,0,2),(35346,0,3),(35106,0,4),(35044,0,5),(35195,0,6),(34925,0,7),(35305,0,8),(35258,0,9),(35394,0,10),(35437,0,11),(35024,0,12),(17438,1,1),(35083,1,2),(35278,1,3),(35243,1,4),(35177,1,5),(35293,1,6),(35234,1,7),(35344,1,8),(35478,1,9),(35467,1,10),(35474,1,11),(35283,1,12),(17424,2,2),(35014,2,3),(35366,2,4),(35368,2,5),(35274,2,6),(35677,2,7),(35121,2,8),(35323,2,9),(35144,2,10),(35057,2,11),(35578,2,12),(17541,3,3),(35371,3,4),(35403,3,5),(35248,3,6),(35518,3,7),(35048,3,8),(35049,3,9),(35001,3,10),(35028,3,11),(35343,3,12),(0x144558,3,50),(17516,4,4),(34999,4,5),(35188,4,6),(34929,4,7),(35353,4,8),(35338,4,9),(35380,4,10),(35297,4,11),(35116,4,12),(0x2207a7,4,48),(0x1bf266,4,53),(17502,5,5),(35174,5,6),(34823,5,7),(35386,5,8),(35374,5,9),(35436,5,10),(35404,5,11),(35035,5,12),(17608,6,6),(35160,6,7),(35241,6,8),(35194,6,9),(35220,6,10),(35204,6,11),(35158,6,12),(17268,7,7),(35495,7,8),(35438,7,9),(35609,7,10),(35571,7,11),(34865,7,12),(0x47ece4,7,48),(17496,8,8),(35004,8,9),(34985,8,10),(35072,8,11),(35287,8,12),(17461,9,9),(34963,9,10),(35055,9,11),(35210,9,12),(17449,10,10),(34905,10,11),(35338,10,12),(17398,11,11),(35442,11,12),(67785,11,29),(0x88ae6,11,32),(46741,11,43),(0x22b605,11,45),(0x10967c,11,48),(0xd096c,11,51),(17476,12,12),(15655,13,18),(0x76476,13,24),(0x432c1,13,31),(0x98db9,13,44),(0x7268a,13,45),(0x3bcf2,13,50),(0xd9ec1,13,53),(52366,13,54),(20062,14,43),(70582,15,31),(48929,15,43),(0x2c4e2,15,50),(83054,15,52),(5667,16,43),(0x4f8d0,16,45),(82952,16,50),(0xd8655,18,34),(0x6ad0d,18,36),(33080,19,43),(18184,24,25),(40419,24,34),(0x161ebd,24,35),(27012,24,36),(26235,24,43),(0xc269a,24,45),(0x1dd6c,24,47),(0x30428,24,52),(43449,24,53),(0xca18e,24,55),(6245,25,43),(5007,26,43),(96582,26,53),(5413,27,43),(0x58c46,29,44),(42076,29,50),(2776,30,43),(0x695ec,31,34),(2952,31,35),(40034,31,43),(0x41e32,31,55),(94048,32,36),(20525,34,54),(0x44c277,35,36),(0x2dc8e0,35,44),(0x21f1f,35,53),(0xd6c20,35,54),(0x39018f,36,45),(0x135227,36,48),(0x2a68eb,36,50),(31394,36,51),(0x18ef4a,36,52),(0x412812,36,55),(658,43,43),(54902,43,48),(0x133fb0,44,45),(0x25017,44,55),(0x17c525,47,47),(0x1a2947,47,53),(0xfa5c0,48,48),(0x5be4d,48,50),(0x3c832,48,53),(0x82eec,48,54),(0x60966,50,52),(0x24922,52,52),(0x3b340,53,53),(0x77e4f,53,54),(0x121a92,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76245,![2,0,-1,-1,-4,4,-1,-2,0,0,-3,3,1]),(15740,![1,1,-2,1,-3,-2,-1,-1,3,3,0,-4,3]),(552,![9,14,-15,5,-29,-16,-8,-8,25,25,4,-40,28]),(1519,![17,14,-16,-21,15,22,1,40,-20,-20,-29,-29,20])]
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
theorem conclusion : AffineWireTree.Solves t2258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2258

namespace W113Vega13.C04.N2259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7f890cf2d9e3424b840,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xf729ebe1b4321572c0,0x1110010200111,[.raw 2 0x15f7fd5 34 0x7d37323602c535019633192d012b082a082902de2302de220a1a140f04a619013402]⟩,⟨2,0xaccc945a51d9ec2280,0x1110012000111,[.raw 2 0x15f7fd5 8 0x136020c04013402]⟩,⟨2,0x19b808401f2c285c5c0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x170e833f6c87f541d80,0x1110010001121,[.raw 2 0x15f7f5d 11 0x135021934012b01291907]⟩,⟨2,0x6bfb7e9768be2bbd40,0x1110010001211,[.raw 2 0x15f7f75 29 0x135020a371e34053314320f30052d012b0a23041902180611060e2819]⟩,⟨2,0x1753eca1e1c84d38b80,0x1110020001111,[.raw 2 0x15fff55 10 0x1350201370131012c06]⟩,⟨2,0x5936fb2099157496f40,0x10110200100,[.raw 2 0x3dd7fdf 25 0x130023c353c34032b4623041d061c0a1922120a10140d5515]⟩,⟨2,0x2e5a207d9e1866164c0,0x1000120110100,[.raw 2 0x1fdf5df 12 0x137020c0401350134012c06]⟩,⟨2,0x2a560642eaccfcd5fc0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370135013106012c02]⟩,⟨2,0x3b5c0ab01cd79a8a6c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x412c899707639db61c0,0x1000102111100,[.raw 2 0x1fdf55f 14 0x13701350134013301310a012c02]⟩,⟨2,0x3f577a28a507e224b80,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201370135013106]⟩,⟨2,0x3771a0e3c0626b2380,0x1000102110100,[.raw 2 0x1fdf5df 14 0x137013301310601350134012c06]⟩,⟨2,0x662404ff389e98c280,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2259.length) := [(0x24968aef40f995e7680,3,41),(0x183be66e10778e377800,10,24),(0xa861b27b6494213b900,10,36),(0xd93a903e7d478618a00,10,48),(0x4d36419fc8dc14c1d680,11,51),(0x659598317caf456780,13,24),(0x2bfc4bdcce261556400,13,25),(0x91321061cd086f2bc80,13,34),(0x803d71176c652403e80,13,45),(0xcdf3f112d4ddc423cc0,13,48),(0x9485190f11f0ee59500,13,52),(0x3092390d0e1f19af380,15,29),(0x9be5ad662c3528626a,15,43),(0xc09f39439c1134ed800,15,47),(0x952dcab0c3346fd9080,15,53),(0x470c418309a0d58a100,16,34),(0xc1a8f25460da9dbcea,16,43),(0x69275679d6571913680,16,45),(0x85a4ff774d6f4985000,16,50),(0x4b5e07dc6bdc826100,17,29),(0xa31e8f54a9af81d3880,18,18),(0x3efe1ebd6b09141ecc00,18,34),(0x571421abaee97361280,18,35),(0x1708867a4c4f4ce5c6a,18,43),(0x14b2d5995c781f511240,18,44),(0x1cd4652d81693e4856,19,43),(0xc2ae1d7e534de9ed480,22,53),(0x5c013c7a52e615c3e80,24,34),(0xea0107df599f633ca80,24,35),(0x958ef73b21073fc1b6,24,43),(0x15f7cea79cf1b505f100,24,49),(0x45e8f66ada656a34f00,24,51),(0x371b95df4ed3a332e00,25,25),(0x6c8dcad9a61f77a9d4,26,43),(0xc59e627f752a3622440,26,53),(0x801f17cd16974315c0,27,43),(0x26d8e2541de737684f80,29,36),(0x8ea7e48e5089dc180,29,38),(0x865ba6b34db1d5f80,29,39),(0x6c6ce15f9d0c4306ca,29,43),(0x7eb0f80d3951f1a74c0,29,47),(0xa625079beef3b572680,29,50),(0xf0ce91448a62a894040,29,52),(0x7e6374ea344f0cdf40,30,53),(0xb07d5fe20a9cc7b5e80,31,34),(0x3e38bc998d22ae9c380,31,35),(0x846d8574cfeb7affc40,31,51),(0x14648a926b04fc193c80,32,36),(0x4df805cd1fa812e2700,32,53),(0x1f1bc422f6ae7da4a300,34,36),(0x2289d28238ad327a68e,34,43),(0x69a4413bc8d928728580,34,55),(0x8184214cb1e8f620b700,35,36),(0x261c930f81d9eddb3c0,35,39),(0x20a629c0146470d6fa80,35,44),(0x31c11ed081454c017d00,35,55),(0x38f7cec03e55f57cdc80,36,45),(0x29c37f87783a90de5800,36,46),(0x535139b9a70207e540,38,47),(0x1bde31f6a27309b5860,38,53),(0x342f66ba4ac3317940,39,46),(0x203fb3cdd0d94b165e0,39,51),(0x3fc976870a123e6a480,39,52),(0x14035a2e29f3cb61480,41,53),(0x176be02149b542e231,42,43),(0x6abd881bbe6f24de0,43,43),(0x6412408e70464d6407,43,53),(0x6ec1d01cbfa277f680,43,55),(0x12aa91c28e8a0d6c6d80,44,44),(0xc6e96a842482a9885a0,44,46),(0x5190e0d9d78fb3c59e20,45,49),(0xf9158b52c447bcfa180,46,47),(0x1bc317e8b6ba770fb500,46,48),(0x3c7c9370bee44f8fb060,47,47),(0x23855900ffb0372be0a0,48,50),(0x2dbab9cc8afefe0beea0,49,55),(0x6454931516b75bc2440,51,55)]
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
theorem conclusion : AffineWireTree.Solves t2259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2259

namespace W113Vega13.C04.N2260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x452edf67837f19d1295f9c,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293367d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x6304d542ef4caf21adbec,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013402]⟩,⟨2,0x182a7d8277be195687bf8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020704013402]⟩,⟨2,0x7ebacf98e16854dd8c910,0x1020100111100,[.raw 2 0x1fdf55f 29 0x64363233053105305f2f322d022b022114200216020f280d6919012c02]⟩,⟨2,0x8103b1793df211f3e4d9c,0x1110010001121,[.raw 2 0x15f7f5d 11 0x135021934012b01291907]⟩,⟨2,0x34f0d4077e04ba60dd91c4,0x112011000111,[.raw 2 0x35f5fd5 27 0x53205300f2d412c012b0a20021f041a081802120c0e3717013602]⟩,⟨2,0x320f4d7c9e7c97d9dbc30,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090136012d012c06]⟩,⟨2,0x12f75aec7a875f4c4fee54,0x110201000111,[.raw 2 0x35fdfd5 30 0x2ac33029330192d0c2b022a0a2001821f01821d6e12058a130136020704]⟩,⟨2,0x1deb9e9ead64f40cb78e4c,0x20110101100,[.raw 2 0x3fd775f 28 0x12f0269366933042b02210220021d281c041602130211580d01dc17]⟩,⟨2,0x5c542c458fe35cdd3edf8,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x1c36b5b0c240676730068,0x1001210111000,[.raw 2 0x1f7757f 30 0x13602070402ac33029330192d0c2b022a0a2001821f01821d6e12058a13]⟩,⟨2,0xb70c8af821685df4b1c88,0x1020100110100,[.raw 2 0x1fdf5df 38 0xac63605a3330ac630192e05d52d1c2b0229012602a2200a1404a60d0af81701350134012c06]⟩,⟨2,0xf55aa39cd3f80e4d4ebac,0x1121001010011,[.raw 2 0x177ddf5 28 0x69366933042b02210220021d281c041602130211580d01dc17012f02]⟩,⟨2,0x28d1ac6276b189481d300,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020704]⟩,⟨2,0x77eeae446fb61bf04728,0x1020100101100,[.raw 2 0x1fdf75f 12 0x1360133012f06012c020404]⟩,⟨2,0x4586607083a25b76e44,0x121011001011,[.raw 2 0x3775f75 38 0x1350134012c060ac63605a3330ac630192e05d52d1c2b0229012602a2200a1404a60d0af817]⟩,⟨2,0xe1eed730e6d0b42bacf10,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x18736018c330a31052d062b02203a1c741904160413040d02ac17012f020b04]⟩,⟨2,0xfe3b3107e81aff1285ffc,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x17d831a20bfc5f44d3800,0x1010010200111,[.raw 2 0x1df7fd5 23 0x5360a350a330f300a2202210619021614110134020b04]⟩,⟨2,0x4ead4315c626351fc78cc,0x1001000110120,[.raw 2 0x1f7f5df 35 0x4636193319321430052b5a231e2206190e1802120611160d5f1901350134012c022408]⟩,⟨2,0xa401774f3516819c44ba8,0x1020100100100,[.raw 2 0x1fdf7df 16 0x136013301300601350134012c020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2260.length) := [(0x12c65afd0a01ebb1ef9f0,0,41),(0x5c106220c29edea20da8,11,41),(0x20d0a62ccc722aa6d31bb0,13,13),(0x3b8973fd2691d7ce3ea9ec,13,51),(0xff253ddf339bfcb7a6f70,14,51),(0xae0cc652a57f51c4f8c78,14,53),(0x1c6a354cd2c33d01b1702,15,43),(0x7923396b2f213dc1328d0,15,45),(0xa287a258fa57c9a5462f8,16,32),(0x22535c3d38828310e5e86,16,43),(0xccb89721765878f6971928,16,45),(0x4c92ffbc5ad84ec73c01c,17,43),(0x1a401d72808282affe2440,18,18),(0x7a6d44582f32f7d596060,18,19),(0x15249be4499b7c1d39e968,18,29),(0x2ff2880a101b9ac4c02364,18,32),(0x22e2482d75648f053b264,18,43),(0x2c3fb2a8e9fba4b7bb3768,18,51),(0x4a80bfd11bc3e94fec9f4,19,32),(0x114721bd0a0d804fa25c,20,43),(0x32f1683b3f87bac1b4838,20,45),(0x10008d4fd821433c3f98d0,21,53),(0x6669eecbcda1ae4e63d20,22,23),(0x1590f1de0abd2dee9b31b0,22,31),(0x22a479d2d9b4316a5bdb40,23,25),(0x9573e19a4246af1a96460,23,33),(0x28bdb7d2393c96b4facbe4,23,51),(0x1b441370b66259a02034ee8,23,54),(0x9c4fcbcaf44b3cb3a8f68,24,32),(0x4e5282906ee391eeb741a8,24,48),(0x32133323999c4b662eb48,25,26),(0x354c4d4111cd9a44b4cf8,25,33),(0x13cdcd157c0eee261e0d44,26,45),(0x20f6c9934ff8868e3a9f2c,26,51),(0x337af40ebf8cc42fef0894,26,53),(0x9c7337d7c4c45d6e6b390,27,32),(0x1bcb76e55a22d079b07124,27,48),(0xaab18c623bf2131511d388,28,36),(0x10d77d4468096f3db1a608,29,31),(0x3a2685c4f0440268abb54,29,43),(0x1170b38c286c66ebd44858,29,50),(0x25de3b64a8607be91da08,30,32),(0x29454bfb219103c6b80e5c,30,48),(0x22fab6897df0916a5d9ea0,31,32),(0x41064bc6f295433446378,32,38),(0x8ab836d197341e122b00,32,39),(0x48b66e424e851d09ba62,32,41),(0x7c8cd32ef9d0ab142c200,33,33),(0xb45352bab92f7ab0a2c64,33,49),(0x74b343e9180418d92714c,33,51),(0xd022179f518c6932c48c4,35,38),(0x36d7686684f2ca86c367c,35,39),(0xf241bd6c460b0da608954,35,41),(0xe4e1eca99f0e3df4345ac,35,42),(0x49bf8b1d20755c800370e,38,47),(0x4d7cb9846bc86ea4c2e26,38,48),(0xdfec0f08cb9f5ef6823d0,38,53),(0x1c5ea066d681f7599da410,38,54),(0x13022b8501712e76682e6,39,43),(0x9bd05046b348c95d473b2,39,44),(0x2c3f0acef244eeac59d28,39,53),(0x30e08fe1de734e03fd6e4,40,41),(0x716f3b81e96b53cad193,41,43),(0x8288ab5c9b9db1b698efe,41,44),(0x5fbd15fc4065875969914,41,50),(0x25fecef9dd3a45d2dc61,42,43),(0xf5ae826f4bb0a48b89bfd,43,45),(0x412d205fd9564053271c1,43,51),(0x16febdc40d335948bc04fc,43,54),(0x2220c252c7399674babfa4,45,45),(0x4d7d80ed097c48a5b40d82,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2260

namespace W113Vega13.C04.N2263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3e1c7,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020704013402]⟩,⟨2,953,0x1110012001111,[.raw 2 0x15f7f55 10 0x1330207020306013502]⟩,⟨2,67189,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x1bd27,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,47493,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,18173,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013502]⟩,⟨2,0x1da1c,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x18a39,0x110201000011,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,34754,0x20110100100,[.raw 2 0x3fd77df 10 0x130020137020c020306]⟩,⟨2,49103,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,60435,0x1001210110100,[.raw 2 0x1f775df 27 0x5321930012b02190e1802130812020f020e080d23150136020304]⟩,⟨2,67320,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,13553,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,50368,0x1121001011011,[.raw 2 0x177dd75 10 0x137020c020306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2263.length) := [(3193,0,0),(7894,0,1),(7485,0,2),(6532,0,3),(6155,0,4),(6260,0,5),(6668,0,6),(6990,0,7),(6324,0,8),(6749,0,9),(6646,0,10),(6230,0,11),(0xa1da26,0,12),(85782,0,49),(0x1659ae,0,54),(3192,1,1),(6404,1,2),(6571,1,3),(7231,1,4),(6059,1,5),(6706,1,6),(6924,1,7),(6275,1,8),(6543,1,9),(7024,1,10),(6606,1,11),(6618,1,12),(2963,2,2),(6615,2,3),(8056,2,4),(6955,2,5),(6653,2,6),(6172,2,7),(6649,2,8),(6846,2,9),(5800,2,10),(6215,2,11),(6328,2,12),(3429,3,3),(6556,3,4),(6863,3,5),(6814,3,6),(6854,3,7),(6863,3,8),(6820,3,9),(6887,3,10),(6882,3,11),(6893,3,12),(0x3dab8,3,17),(0x4d152,3,24),(10611,3,29),(0x36283,3,31),(32362,3,32),(0xa28b2,3,33),(0x41480,3,45),(0xf2e47,3,48),(3165,4,4),(6718,4,5),(6276,4,6),(6307,4,7),(6681,4,8),(6204,4,9),(6641,4,10),(7275,4,11),(6904,4,12),(3652,5,5),(6395,5,6),(6752,5,7),(7167,5,8),(6630,5,9),(6573,5,10),(7028,5,11),(7394,5,12),(3512,6,6),(6934,6,7),(6808,6,8),(6764,6,9),(7356,6,10),(7056,6,11),(6597,6,12),(3979,7,7),(6212,7,8),(7197,7,9),(6908,7,10),(5896,7,11),(7451,7,12),(0x1adf00,7,35),(0x1425fe,7,46),(0x130664,7,47),(0x181b0a,7,48),(0x2bf94e,7,51),(3641,8,8),(6597,8,9),(6827,8,10),(7250,8,11),(6501,8,12),(3403,9,9),(7305,9,10),(6967,9,11),(6986,9,12),(3409,10,10),(6396,10,11),(6228,10,12),(3748,11,11),(5936,11,12),(0x2f4e80,11,35),(89414,11,43),(0x1524a4,11,45),(26886,11,47),(0xb4c8c,11,51),(0x1aa353,11,52),(3896,12,12),(0x2ed03,12,24),(0x1ae97,12,43),(5186,12,45),(0x22fbc,13,14),(0x2a5cb,13,18),(0xafb39,13,44),(0x70a46,13,45),(0x31f69,13,51),(31233,14,43),(63760,15,24),(11330,15,43),(0x7b4f3,15,44),(0x1d220,15,45),(10312,16,43),(0x37109,16,45),(0x538a7,18,54),(32096,23,54),(0xab7e5,24,35),(75405,24,49),(0x73c98,24,51),(0x1f00b,24,54),(0xbf055,31,34),(0x977a3,31,35),(7541,31,43),(0x1a3f5,31,54),(14929,31,55),(0x4a9cf,34,51),(0x4d6dc,34,53),(0x15efaf,35,44),(0xf2d7a,35,45),(0x24682,35,54),(0x26ae4,36,45),(0x4d5d9,36,46),(0x43886,36,50),(0xdec8a,36,51),(39027,37,43),(121,39,43),(15576,39,45),(0xe264b,40,54),(14579,43,44),(19018,43,47),(70014,43,51),(51234,43,54),(2788,44,53),(0x7f029,44,54),(0x6bd51,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24aef,![1,1,1,0,0,-1,-1,4,-3,0,0,0,4]),(1150,![14,7,6,0,1,-7,-9,40,-27,-3,4,-1,36]),(196,![15,7,-3,0,-16,-11,1,31,-9,0,6,-40,37]),(396,![5,-25,34,0,-23,3,-17,10,0,-40,36,36,21]),(849,![3,5,-11,0,24,22,2,-21,-3,-8,-8,9,-40]),(1341,![3,9,-6,0,40,-17,11,-38,7,4,-14,27,-11]),(1822,![3,3,-16,0,-19,40,11,-25,-3,-7,-11,-8,-30]),(6254,![4,0,3,0,-20,-16,12,1,6,-28,40,30,-23]),(989,![10,29,-31,0,-8,-33,28,16,-15,40,9,-24,-28])]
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
theorem conclusion : AffineWireTree.Solves t2263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2263

namespace W113Vega13.C04.N2264
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2264.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x59c0782672b9c78f802b4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x4f62648091d0af096da4,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x619d4a2c006fb70032464,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13702012c020404]⟩,⟨2,0x3d1c36d7eea82e36306d4,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x4bfce6135a0f4f1395fc,0x1001210101100,[.raw 2 0x1f7775f 10 0x1370209040136020404]⟩,⟨2,0x4367fcb3dd4359e140454,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩,⟨2,0x20337f4668ce8ce6a6e64,0x1001210100100,[.raw 2 0x1f777df 16 0x1370135012e020b0801360204020306]⟩,⟨2,0xca27066373e8de0c803c,0x110201010011,[.raw 2 0x35fddf5 10 0x1360204040137020904]⟩,⟨2,0x30a854a77be29832b10f0,0x110201011011,[.raw 2 0x35fdd75 16 0x136020402030601370135012e020b08]⟩,⟨2,0xf3ca7ef4232ea149f208,0x1000102110100,[.raw 2 0x1fdf5df 32 0x2ac3702c53501af3301af2d072b022632243c200a19780d02de15012c020304]⟩,⟨2,0x1b8e44439ede821fcd2e4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020704013402]⟩,⟨2,0xf5e810f83392671a03a0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x1b3846472f1a3a5a57c9c,0x1110012001111,[.raw 2 0x15f7f55 23 0xf370f330a230220061f021a020e080d28031e13013502]⟩,⟨2,0x5d0e21e7c49bd3166f40,0x111012001011,[.raw 2 0x3577f75 32 0x12c02030402ac3702c53501af3301af2d072b022632243c200a19780d02de15]⟩,⟨2,0x31aed4171bd20841f430,0x111001010211,[.raw 2 0x357ddf5 23 0x1432012b0a230420021c041a040e040d0a031913013702]⟩,⟨2,0x351df719650fb7b9341b8,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x53373b2754e0d88139590,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0729012602ac230a1a78183c0d02c50f0136020304]⟩,⟨2,0x6ec1ef8e63ad9b7a9ef4,0x10210100100,[.raw 2 0x3df77df 30 0x130026e36052b0221021f021d2e180217021434120210320d01e6037d19]⟩,⟨2,0x1d44aa751e9a255b37838,0x1010010200111,[.raw 2 0x1df7fd5 31 0x19371e3605331e30192d012b3223021a02190c16020f140d3c190134020b04]⟩,⟨2,0x1ada6ca5babea199a78a8,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020704]⟩,⟨2,0xca8e27cfae9c6fd91bf0,0x1101211000,[.raw 2 0x3f5dd7f 25 0x1340219373733192d4b2c012b7822021f0c19160f020e5515]⟩,⟨2,0x3d20f9cad24799ef59f4,0x1101201011011,[.raw 2 0x177dd75 30 0x6e36052b0221021f021d2e180217021434120210320d01e6037d19013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2264.length) := [(0xc97e29921982ea17c278,3,39),(0xc29d41d607eb3fa5a1b8,3,42),(0x75fb3c4f0170a2baadd60,13,14),(0x149f573e7224c93c76030,13,26),(0x21c66c684fcd363e201f90,13,35),(0x4ff08d7b3b353974a8f4,13,38),(0xa33fbc9af5decf952ccd0,14,51),(0x149214c704ae813a5a1e0,15,32),(0xe4dcaf8b61a90346126f0,15,45),(0xb401263dfb233e29252c,15,51),(0x1a8369e1d485a21f2742,16,43),(0x34f3c640c3343e65ff6c,17,43),(0x5429aab131419b66ab38,18,18),(0x2f94a5d31726a448d37b8,18,25),(0x3ad6f8396d01bc5310a60,18,32),(0x46e35d5ddd13b12d0b68,18,33),(0x77cdc01073804321a5424,18,53),(0x35b2a67ca2ff120876a80,19,45),(0x2bd39f12e9e0ee6d2ef4,20,47),(0x113808a5bb553ae4e8d204,20,55),(0x14a63ed989979e562e908,22,26),(0x38a62ee8c1e58570df078,22,31),(0x1f59d7871f248cbe457d4,22,47),(0x21fa6097f45c29de3b5c0,24,25),(0x1e376abb53437c11ef20,24,52),(0x354f8996de9402bf46850,24,53),(0xeec15ea02d60ddd7b5f70,25,46),(0x15b634f13fa5950eecac,25,51),(0x206cdf98a9e13a3f1eef38,26,35),(0xf86a24738b1a2949c4f0,26,49),(0x493b46c33841e017a604,27,47),(0x7ce262349ebceed67814c,27,54),(0x10721c06308e9698e3f48,28,33),(0x24a60b08a08dff0d9790,29,32),(0x90dd88848a31bd1b0f180,29,52),(0x513d6207cdcab0e86d540,29,53),(0x430f38d4c330f8dbc19e4,30,50),(0x45b810521deb83cb56b40,31,35),(0x66442c787c0f446112aa4,31,47),(0xa36ec258a4ec16d611340,31,51),(0xb377f82f14661467bc414,31,54),(0x7e033046579f22d81e5c,32,43),(0x1268fb7a87173d0f60ec40,33,34),(0x641467dd456a3ea0ed4d0,33,35),(0x4f217db8a458083754744,33,51),(0x41d09fb208fb6484c514c,35,38),(0x28c1baf072e236f8b5eb8,35,39),(0x63f6a4627bb80ae02328c,35,41),(0x2a4682d25279a4c440ca4,35,42),(0x3825d30ee0b6e1a5cd8,38,43),(0x24290070d956780eb828,38,48),(0x1526e0e767d7667c753c,38,51),(0x5158f5b935596a58d80a4,38,55),(0x159cc4e577d0844bd52e,39,43),(0x1e5c3d6b7a67933bc364e,39,44),(0x1b5fed109d2b9ca1dadac,39,50),(0x19dbd8e8bc2974df7a75,41,43),(0x18be6bc88a8c1ae1b1a6c,41,45),(0x12145d0e8fa947396b71a,41,50),(0x81a8e8a1466c256ea870,41,55),(0x7e9a5804bc771776dad,42,43),(0x640becc8d809abfa3ce,43,43),(0x1241a2a6a9c14e144743b,43,45),(0x521cd4090c743fd08165,43,49),(0x6f20bdc74ac6bbd7ff28,43,51),(0x1aaf24477d88764d6b2ac,43,55),(0x288dde0008f899997887a,44,44),(0x537e92588804eb40c6d52,45,45),(0xf7c0605e04e2ad235dfaa,48,48),(0x15e5c5c5c28b497edf0a88,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2264 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2264

namespace W113Vega13.C04.N2265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c531,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020704013402]⟩,⟨2,2631,0x1110012001111,[.raw 2 0x15f7f55 10 0x1330207020306013502]⟩,⟨2,0x331f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,52740,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x433d3,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,43710,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013502]⟩,⟨2,19352,0x1000102110100,[.raw 2 0x1fdf5df 14 0x13601350133022408012c020304]⟩,⟨2,42597,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13601340133022408012c02]⟩,⟨2,0x229f5,0x111021000011,[.raw 2 0x357dff5 8 0x12c020136022404]⟩,⟨2,7220,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020706013402]⟩,⟨2,23577,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2265.length) := [(8511,0,0),(17240,0,1),(17548,0,2),(17301,0,3),(17638,0,4),(17414,0,5),(17091,0,6),(17357,0,7),(17496,0,8),(17143,0,9),(17116,0,10),(16654,0,11),(17726,0,12),(8844,1,1),(17395,1,2),(17295,1,3),(17292,1,4),(17200,1,5),(17250,1,6),(17317,1,7),(17070,1,8),(17251,1,9),(17169,1,10),(17115,1,11),(17390,1,12),(8510,2,2),(17291,2,3),(17472,2,4),(17266,2,5),(17124,2,6),(17312,2,7),(17499,2,8),(17052,2,9),(17348,2,10),(17341,2,11),(17284,2,12),(8626,3,3),(17309,3,4),(17325,3,5),(17346,3,6),(17294,3,7),(17319,3,8),(17377,3,9),(17262,3,10),(17263,3,11),(17265,3,12),(0xcccce,3,15),(0x7000a,3,23),(0x209c3,3,24),(0x23f2a,3,26),(0x1473c2,3,27),(0x46fe4,3,28),(0x4700d,3,30),(0x18758,3,31),(0x37e3b,3,32),(0xf3bdf,3,33),(8557,4,4),(17097,4,5),(17260,4,6),(17177,4,7),(17444,4,8),(16545,4,9),(17910,4,10),(17926,4,11),(17382,4,12),(8670,5,5),(17656,5,6),(17433,5,7),(16865,5,8),(17207,5,9),(17478,5,10),(17644,5,11),(17791,5,12),(8809,6,6),(17529,6,7),(16873,6,8),(18087,6,9),(16694,6,10),(16901,6,11),(17486,6,12),(0x18c2a,6,43),(8672,7,7),(16996,7,8),(17345,7,9),(17168,7,10),(17358,7,11),(17635,7,12),(0xc3a4f,7,46),(0x307b9,7,51),(9093,8,8),(16561,8,9),(18295,8,10),(17932,8,11),(16725,8,12),(9376,9,9),(17378,9,10),(18119,9,11),(16368,9,12),(8478,10,10),(16513,10,11),(16820,10,12),(0x60e7d,10,36),(7958,11,11),(16994,11,12),(0x2d964a,11,34),(0xb11a6,11,35),(0x4021a8,11,51),(9492,12,12),(0x140e4a,12,31),(85201,12,43),(0x715c77,12,45),(0x114775,12,54),(8162,13,43),(6744,13,45),(0xa14c5,13,47),(34969,13,54),(16075,15,47),(12544,16,43),(0x41a94,16,45),(7560,17,43),(50121,18,18),(0x2806f,18,25),(0x475c5,18,34),(42313,18,35),(0x660cd,18,44),(69818,18,49),(0x6341c,18,53),(7143,19,43),(5583,20,43),(0x684c0,24,35),(0x8be77,24,51),(4454,25,43),(0x4ad8b,25,44),(16167,25,46),(0x3ae91,29,36),(0x4964d,29,47),(0x317b4,29,54),(0x13f00b,31,34),(22456,31,46),(0x4922b,31,51),(0x44f9d2,34,36),(0x3e145,34,45),(0x1a2867,34,53),(0x3a914e,34,54),(0x58d25e,35,36),(0xbcd0d,35,44),(0x1fa7a,35,46),(0x21ca4,36,43),(0x54fb72,36,50),(0x45b0b,36,51),(0x1e3564,36,52),(98854,36,54),(689,38,43),(2062,42,43),(37386,43,45),(0x7308d,44,44),(0x45bf1,44,46),(0x27a266,44,51),(0x45895,44,54),(0x197c8,45,49),(0x7eac9,46,48),(0x8027b,46,54),(0x23a796,47,47),(0x54de6,47,50),(0xc08ae,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(115,![34,15,-16,0,-21,24,4,13,-6,0,-40,-1,-8]),(3791,![3,-5,-1,0,-3,3,6,-40,17,13,-4,15,-33]),(1584,![15,6,1,0,-22,-10,15,-1,-21,-14,22,40,3]),(726,![31,31,-28,0,29,25,-26,-9,1,2,-40,13,-16]),(1278,![8,8,-3,0,-10,12,17,13,-35,-6,-18,-2,40]),(1907,![8,-3,5,0,15,0,-16,-1,18,-40,8,-8,23])]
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
theorem conclusion : AffineWireTree.Solves t2265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2265

namespace W113Vega13.C04.N2270
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2270.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f973,0x11021000011,[.raw 2 0x3d7dff5 13 0x134021937012b012632241909]⟩,⟨2,99540,0x12011000011,[.raw 2 0x3df5ff5 23 0x1340223360f330f2d012b0620021c02181012020f2813]⟩,⟨2,0x1a722,0x1100120111100,[.raw 2 0x17df55f 13 0x1937012b012632241909013402]⟩,⟨2,0x290e0,0x1102100111100,[.raw 2 0x17df55f 23 0x23360f330f2d012b0620021c02181012020f2813013402]⟩,⟨2,0x2b573,0x10110201100,[.raw 2 0x3dd7f5f 29 0x12f020a37092b039a230820021e041906165c135812020e5a0d03bd17]⟩,⟨2,46811,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136022404012802]⟩,⟨2,0x1b511,0x1112010000110,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,22485,0x1101001210011,[.raw 2 0x177ddf5 29 0xa37092b039a230820021e041906165c135812020e5a0d03bd17012f02]⟩,⟨2,4803,0x1110021000111,[.raw 2 0x15fdfd5 6 0x13502013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2270.length) := [(4542,0,0),(9062,0,1),(9494,0,2),(9352,0,3),(9113,0,4),(9700,0,5),(9018,0,6),(9998,0,7),(9136,0,8),(8643,0,9),(10548,0,10),(9738,0,11),(8443,0,12),(4612,1,1),(9597,1,2),(9385,1,3),(9065,1,4),(9384,1,5),(9375,1,6),(9473,1,7),(9439,1,8),(8763,1,9),(10148,1,10),(9211,1,11),(9117,1,12),(4652,2,2),(9442,2,3),(9719,2,4),(9475,2,5),(8997,2,6),(9336,2,7),(9034,2,8),(9600,2,9),(8615,2,10),(9623,2,11),(9785,2,12),(4687,3,3),(0x427dcb,3,4),(9361,3,5),(9375,3,6),(9327,3,7),(9413,3,8),(9365,3,9),(9315,3,10),(9379,3,11),(9349,3,12),(0x15685e,3,15),(0xc61d1,3,17),(0x15ec87,3,31),(0x44066,3,32),(0x1aeddf,3,36),(51704,3,41),(0xe5d5a,3,45),(0x19e29c,3,48),(0x3f1d4,3,50),(0xea681,3,53),(0x28e2fa,3,55),(4719,4,4),(9301,4,5),(9379,4,6),(9085,4,7),(9709,4,8),(9336,4,9),(9275,4,10),(9509,4,11),(10075,4,12),(4651,5,5),(9478,5,6),(9291,5,7),(9284,5,8),(9483,5,9),(9159,5,10),(9376,5,11),(9831,5,12),(4469,6,6),(9881,6,7),(10368,6,8),(8225,6,9),(9852,6,10),(9238,6,11),(8869,6,12),(0x2dc28,6,18),(0x6e321,6,29),(0x27c71,6,54),(4643,7,7),(8341,7,8),(10367,7,9),(9349,7,10),(9177,7,11),(9069,7,12),(5059,8,8),(9196,8,9),(9008,8,10),(9314,8,11),(9629,8,12),(4595,9,9),(10622,9,10),(10393,9,11),(7867,9,12),(3980,10,10),(7955,10,11),(9853,10,12),(4246,11,11),(11413,11,12),(0xbade0,11,45),(4567,12,12),(0x1193a4,12,23),(0xe167f,12,31),(0x4149f0,12,52),(0x74700,12,53),(0x2fe090,12,55),(18511,13,18),(0x1e77b,13,48),(27226,15,43),(45308,16,43),(0x29a05,18,18),(78847,18,23),(0x4946c,18,32),(61134,18,43),(0x6fc58,18,51),(0x71101,18,55),(30455,19,43),(0x1b3c9,22,36),(14079,22,43),(0xbafaf,23,34),(0x1d602,24,34),(3525,24,43),(18204,27,43),(0x6bbae,28,36),(60060,29,31),(4934,29,43),(0xc6f65,29,55),(0x61a9d,31,34),(69579,31,54),(0x19eb5,32,34),(0xfcdd1,32,36),(0x237b2,32,52),(0xc8e91,32,54),(5656,33,43),(0x6697b3,34,36),(0x2e819,34,38),(36043,34,43),(0x46a66,34,51),(0x26a34e,34,55),(0x2748a1,35,36),(0x385674,35,45),(0x55961b,35,52),(0x453aa3,36,45),(0xab151,36,47),(0x63dd5d,36,50),(0x554b6,36,51),(0x34a72c,36,54),(0x6b43c,36,55),(24911,39,45),(22019,43,45),(17954,43,54),(19288,43,55),(0x33fed,45,47),(0x3de21,45,51),(13922,45,55),(0x2a561,47,55),(0x76ce1,48,52),(0x6a8a5,52,52),(0xa68da,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25,![17,-2,7,0,-15,13,15,5,-14,-40,27,1,12]),(1063,![6,10,-6,0,8,-10,-6,0,7,-14,2,40,-20]),(1783,![6,9,-7,0,4,-2,40,-33,-10,9,-5,3,-6]),(0x20012,![1,-2,2,0,-1,-1,1,-3,1,4,-2,4,-4]),(2268,![22,12,-10,0,1,-9,6,-5,-1,34,-40,-29,29]),(580,![13,-26,36,0,-36,-14,28,-8,-6,-1,37,-16,40]),(729,![17,-5,1,0,-19,0,-23,40,-35,31,16,-14,-27]),(3062,![7,16,-26,0,-13,-9,40,-11,15,-5,16,-35,-40])]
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
theorem conclusion : AffineWireTree.Solves t2270 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2270

namespace W113Vega13.C04.N2272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2217b86b44c69f9f9b8,0x12011000011,[.raw 2 0x3df5ff5 23 0x1340223360f330f2d012b0620021c02181012020f2813]⟩,⟨2,0x14d4a96d85e0b64d720,0x1102100111100,[.raw 2 0x17df55f 23 0x23360f330f2d012b0620021c02181012020f2813013402]⟩,⟨2,0x20ac4b3cd9b4a1f2a38,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x229c9337bc353a8d5d0,0x1120010001111,[.raw 2 0x17f7f55 14 0x138020137013301320223020c0a]⟩,⟨2,0x43088a574f05050240,0x110201000110,[.raw 2 0x35fdfd7 33 0x137020b04233805344b330530232e232d01290a2402190a171212020d0a0c691b]⟩,⟨2,0x268a13917d2fda9b00,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x21bae00d1844124168,0x10210100100,[.raw 2 0x3df77df 37 0x1300203db3802de370390336431152b01273224141f281d0a180a1702de1201b40d048d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2272.length) := [(0x1c791f33124e4c15920,3,32),(0x12f76216b2b2c7978d8,3,38),(0x72b53fc0bd97dd7fc78,3,48),(0xaf82041563802f547f0,11,18),(0x3e52db4b31a545ddee0,11,32),(0x3a4d9b7a6c6a7b8b6d8,11,43),(0x12f7f9dd5680e500f6d8,11,50),(0xc364fbb78f7bc10a570,12,23),(0x8df9939c43a33942e50,12,31),(0x7a6730b69c329552d0,13,18),(0x3f710de44de8073450,13,25),(0x62527b933fd9458620,13,31),(0x3741912c063394e4800,13,35),(0x253823156f6963f13ac,13,45),(0x480a4063b6cc8d32ff8,13,52),(0x2e9f18f6a3fa37feeb8,13,56),(0x2768df53aceb600aaa,15,43),(0xa237a89fb97a77ad6,16,43),(0x1e2438908cd2dd92a84,16,45),(0x2c7835b090e013a93e,17,43),(0x12176e6cddfbb2b3660,17,51),(0x4ab1266237f11269a90,18,18),(0x1a2287ab8445b74ace0,18,32),(0x893ee185b593edb83c,18,43),(0x2c7f802f1f202cae120,18,50),(0x49c438c34222bb9b28,19,43),(0xdd3c025178f43dddf0,19,51),(0x38d33f4fd5b11e478c0,23,34),(0x8f07e28054f482d1180,23,35),(0xce43631231ef024920,24,24),(0x21a827e8a658bbb6f00,24,49),(0xf7c15e972712c26d28,24,51),(0x11f24ddcfccccb7fe90,24,56),(0x1ab0f48e9b3515620f0,25,29),(0x3fad3a9334221c4ffb0,25,35),(0x15ba312d5b6cabf4d6,25,43),(0x25654ae327ed0f6796c,25,45),(0x1bec4d97b7845a14450,28,36),(0x2d03ccc38f29c983c50,28,48),(0x6d584a760361fc85f10,28,51),(0x1560857b761b6f8c240,29,31),(0x10f39909e5e9d76c770,29,32),(0x4b745e76a9abf6d850,29,48),(0x2779db9c248fe9fb70,29,50),(0x33de7ec97f18ae6860,29,51),(0x117d9804b66141a72e0,29,52),(0x10ed9465c0154c90aa0,31,32),(0x2f49b8d879580ffcc70,31,34),(0x3521e277ba9161297d0,31,35),(0x219038a3e7484a07a14,31,45),(0xc6be176b563aeab328,31,49),(0x37e08791c6df9feaf70,31,54),(0xfcd7db5c0067af27f0,32,32),(0xa76254c94e5230a28,32,39),(0x152f6ec6e423b2ad460,32,51),(0x1a50472011ba5b05200,32,54),(0x446f1090d81b9e7f850,32,55),(0x1bce0fed73240d62738,32,56),(0x4853eb3003d5aa75d10,34,48),(0x5cc442be2b46af88ea8,34,52),(0x162c546a88e0d60e5948,34,53),(0x791c5b98cbd635c9390,35,48),(0x779be276aee5c8789a0,35,52),(0x1023cde9469019a2578,35,55),(0x18244b61caeafd2606,36,43),(0x61e8c23438722bf54a8,36,45),(0x97de8934e0fc534f910,36,50),(0x1a3c84b86841dcc41c0,36,56),(0x1a494737818fc3d30c,39,45),(0x35e8b2c2fd8dfa007c,41,50),(0x569f06eadb75f7c2bc,41,51),(0x56758c60e1de466af,43,43),(0x8ffb294743a0bdacf1,43,48),(0xb09cd10e029a832173,43,49),(0x30d66e8ad383a007c9,43,51),(0x3c98573d8c622dcc8a,43,54),(0x443f02a8e09827136ae,45,51),(0xda863158bf7f0a10390,45,55),(0x4f72831f93cb9a87524,45,56),(0x1607097b3b4913ff620,48,50),(0xd4a58a7a91fe8e2ab68,49,53),(0x1b6da9dd796480ef73d8,52,55),(0x38ee2abf7a36b87c4a0,53,56),(0x439e9ce3e2bd933d824,55,56),(0x690756836af28ac3a0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2272

namespace W113Vega13.C04.N2273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19fcd,0x1102100111100,[.raw 2 0x17df55f 23 0x23360f330f2d012b0620021c02181012020f2813013402]⟩,⟨2,0x3ae67,0x12011000011,[.raw 2 0x3df5ff5 23 0x1340223360f330f2d012b0620021c02181012020f2813]⟩,⟨2,32168,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1380136012d020308012c02]⟩,⟨2,5029,0x1102100110100,[.raw 2 0x17df5df 14 0x1380136012d020b080134020304]⟩,⟨2,79020,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380136012d06012c020304]⟩,⟨2,10647,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x3dc42,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,23907,0x1112010000111,[.raw 2 0x15f7fd5 10 0x12e020b040138020304]⟩,⟨2,66631,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013802]⟩,⟨2,0x1a222,0x1110012000111,[.raw 2 0x15f7fd5 8 0x135020138020304]⟩,⟨2,9576,0x1001210111001,[.raw 2 0x1f7757d 14 0x133012d012c020c080137020b04]⟩,⟨2,2327,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,62960,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360224022306012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2273.length) := [(573,0,0),(825,0,1),(2070,0,2),(1490,0,3),(1030,0,4),(1834,0,5),(1786,0,6),(1421,0,7),(2190,0,8),(1352,0,9),(2021,0,10),(2060,0,11),(1333,0,12),(57,1,1),(2219,1,2),(2245,1,3),(1149,1,4),(1905,1,5),(1897,1,6),(504,1,7),(2125,1,8),(1053,1,9),(2260,1,10),(2401,1,11),(191,1,12),(178,2,2),(2247,2,3),(2985,2,4),(1016,2,5),(1147,2,6),(2479,2,7),(817,2,8),(1914,2,9),(993,2,10),(599,2,11),(2355,2,12),(612,3,3),(1285,3,4),(1468,3,5),(1466,3,6),(0x20c45e,3,7),(1485,3,8),(1474,3,9),(1448,3,10),(1440,3,11),(1468,3,12),(0x1355de,3,15),(0x108233,3,31),(0xa4ec5,3,32),(0x6e6df,3,33),(0x6c072,3,48),(0x61925,3,53),(160,4,4),(1999,4,5),(2291,4,6),(390,4,7),(1890,4,8),(1005,4,9),(1965,4,10),(2086,4,11),(858,4,12),(776,5,5),(1504,5,6),(1897,5,7),(1542,5,8),(2005,5,9),(1164,5,10),(1576,5,11),(1984,5,12),(322,6,6),(2066,6,7),(1992,6,8),(2105,6,9),(1432,6,10),(1903,6,11),(1053,6,12),(748,7,7),(1873,7,8),(854,7,9),(2940,7,10),(1889,7,11),(1495,7,12),(0x8f6269,7,34),(545,8,8),(2024,8,9),(1108,8,10),(1194,8,11),(2630,8,12),(753,9,9),(1854,9,10),(2205,9,11),(1052,9,12),(668,10,10),(819,10,11),(3103,10,12),(0x5a303c,11,11),(2440,11,12),(0x2e6a9,11,13),(0x50c18,11,32),(0x49621d,11,45),(0x1e374,11,50),(0x139a91,11,54),(12,12,12),(0xadc4f,12,23),(68186,12,24),(0x7f842,12,31),(0x1d40a0,12,35),(0x272ba,12,43),(0x6f15e,12,45),(0x46aab5,12,51),(0x1c296a,12,52),(0x4f6ab1,12,53),(14258,13,35),(0x46dcf,13,44),(11041,13,47),(0x224bf,13,51),(36694,15,43),(10898,16,43),(3182,17,43),(70322,17,45),(0xd7149,18,45),(0x20698,18,54),(20549,19,43),(2034,20,43),(0x306ae,23,35),(0x4cb3d,24,45),(0x3c24c,25,45),(0x39a2f,27,35),(15895,27,43),(0x1af95,29,31),(56164,29,48),(0x249b3,29,51),(0x3b044,29,52),(0x511c8,31,34),(0x7af9a,31,35),(0x755fb,31,54),(0x2c1eb,32,34),(0xb6023,32,36),(0x58b03,32,44),(0x18aac,32,47),(0x1fa49,32,54),(0xf3a3d,34,51),(0x18b543,35,36),(0x47a51,35,46),(0x19d1f,35,50),(0xcc472,35,52),(0x553e5,35,54),(58255,35,55),(47197,36,43),(0x2114b6,36,45),(0x49a70b,36,50),(55997,39,45),(61,42,43),(71139,43,45),(40106,43,53),(23485,43,54),(1596,43,55),(53089,45,51),(0xc9895,47,55),(0x2fb02,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(601,![18,-9,12,0,-9,2,-12,3,-2,-18,40,1,-17]),(56,![3,15,-13,0,28,-11,-40,28,8,9,-2,-6,-12]),(53236,![3,4,-4,0,1,1,3,0,-1,-4,0,-4,-1]),(151,![19,2,5,0,20,-6,-40,12,-4,16,-8,34,-18]),(5648,![13,-7,12,0,-8,-9,-19,34,-6,-21,40,-16,10]),(422,![22,36,-27,0,23,-11,1,20,-26,13,-24,-26,40]),(1033,![19,4,-16,0,-2,12,-4,-3,0,6,2,-32,-40])]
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
theorem conclusion : AffineWireTree.Solves t2273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2273

namespace W113Vega13.C04.N2274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6c83d,0x11012000011,[.raw 2 0x3d77ff5 15 0x134021936012b0126320c320b190b]⟩,⟨2,0x38c23,0x1100102111100,[.raw 2 0x17df55f 15 0x1936012b0126320c320b190b013402]⟩,⟨2,0x3fca4,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,16472,0x1011010000211,[.raw 2 0x1d77ff5 13 0x12e021936012b0126320b1909]⟩,⟨2,34268,0x1120111000,[.raw 2 0x3f5f57f 6 0x13302013502]⟩,⟨2,11017,0x100101111200,[.raw 2 0x37dd57f 13 0x1936012b0126320b1909012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2274.length) := [(1053,0,0),(4524,0,1),(1924,0,2),(3512,0,3),(4191,0,4),(5415,0,5),(3726,0,6),(3777,0,7),(2643,0,8),(3386,0,9),(3270,0,10),(4493,0,11),(3826,0,12),(0x263643,0,52),(927,1,1),(4760,1,2),(4315,1,3),(3539,1,4),(1892,1,5),(3302,1,6),(3767,1,7),(4614,1,8),(3878,1,9),(4414,1,10),(3172,1,11),(3224,1,12),(826,2,2),(4304,2,3),(4976,2,4),(5667,2,5),(3453,2,6),(3337,2,7),(2297,2,8),(2675,2,9),(2640,2,10),(3644,2,11),(3938,2,12),(1630,3,3),(3285,3,4),(3446,3,5),(3524,3,6),(3432,3,7),(3483,3,8),(3497,3,9),(3447,3,10),(3481,3,11),(3474,3,12),(0x331f24,3,15),(0x5fe3b,3,16),(0x56299,3,17),(0xd3318,3,18),(0x13cc86,3,19),(0xec600,3,31),(0xdfd86,3,32),(0x42e2e3,3,36),(0x1dab16,3,45),(0x3a1b7,3,48),(0x146d46,3,53),(1402,4,4),(2419,4,5),(3417,4,6),(3767,4,7),(4094,4,8),(3913,4,9),(4049,4,10),(3508,4,11),(3194,4,12),(527,5,5),(3506,5,6),(4055,5,7),(5196,5,8),(4457,5,9),(4897,5,10),(3341,5,11),(3071,5,12),(1792,6,6),(3969,6,7),(3754,6,8),(3961,6,9),(3951,6,10),(4200,6,11),(3598,6,12),(1621,7,7),(3508,7,8),(3516,7,9),(3199,7,10),(3299,7,11),(3987,7,12),(1357,8,8),(3363,8,9),(2982,8,10),(4246,8,11),(4004,8,12),(1724,9,9),(3280,9,10),(3419,9,11),(3919,9,12),(1390,10,10),(3564,10,11),(4144,10,12),(0x14672a,10,36),(1064,11,11),(0x549b4f,11,12),(0x1cc4a1,11,18),(0x4b028,11,29),(0x7ccbca,11,34),(0x159a9e,11,35),(0x21f70,11,46),(0x732a6,11,49),(0x71020b,11,50),(0x58d941,11,52),(0x54adea,12,12),(0xa6a52,12,13),(0x85814,12,24),(0x2ea882,12,36),(26374,12,38),(0xf28de,12,45),(0x2f08c0,12,50),(0x4579e,12,53),(0x549ec2,12,54),(0x3a3ab,13,34),(0x2622f,13,52),(0x98b0d,15,34),(19977,15,43),(39744,16,43),(0x30c06,17,18),(20845,17,43),(0x3e263,18,18),(0x62584,18,24),(0xe360f,18,35),(81307,18,43),(0x21ca7,18,45),(0x4023a,18,54),(25044,19,43),(0x26293,24,29),(0x28cfa5,24,34),(5669,26,43),(20062,27,43),(1323,28,43),(0x2dccf,29,51),(0xeda0b,29,54),(2620,32,43),(0x2ec17,32,45),(6462,33,43),(0x454fee,34,36),(10819,34,38),(0x2e5283,34,53),(0x2a1df7,34,54),(0x574920,35,36),(0x1b1dba,35,45),(0x341df,35,51),(0x874e1,36,46),(0x64d899,36,50),(17890,39,45),(284,42,43),(826,43,43),(25760,43,45),(0x4d0d4,44,52),(0xaa8cd,45,47),(0x65b79,45,49),(0x8b42f,46,53),(0x45473,46,54),(0x3d7a8,47,50),(0x2bc90,48,50),(26117,50,51),(0x287663,51,52),(0xa9838,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63,![40,-13,20,0,-35,-15,5,4,14,18,-7,-1,0]),(0x456c4,![2,2,-1,0,1,-2,-1,2,-3,4,-2,0,0]),(258,![37,-30,36,0,-13,-40,0,-3,24,12,11,-8,0]),(1199,![40,29,-24,0,-10,-7,-19,25,-6,7,-6,-4,-2]),(54287,![2,-1,1,0,-1,-1,3,-2,-1,4,-3,1,0]),(1206,![13,-7,0,0,0,-6,11,-6,13,-9,0,-40,-2]),(252,![5,-23,26,0,-21,-40,-11,24,21,14,35,9,-24])]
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
theorem conclusion : AffineWireTree.Solves t2274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2274

namespace W113Vega13.C04.N2275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa4c926e4b562a8c65b8,0x2100111100,[.raw 2 0x3fdf55f 31 0x37350a33053205300f2d012b0a20021f041a04180212100e3719012c020c04]⟩,⟨2,0x6a0eadf858684b64d68,0x1002100111100,[.raw 2 0x1fdf55f 29 0x2ac357d3102932e01af2d062b01260a147811320f0a0d04d815012c02]⟩,⟨2,0x3cc42ee1f2cfae659c8,0x12011000011,[.raw 2 0x3df5ff5 29 0x1340201af35072b041d021b041a02164812061102104a0f460e01be17]⟩,⟨2,0x19372df9d4755b2d060,0x1012011000011,[.raw 2 0x1df5ff5 33 0x134020c0437350a33053205300f2d012b0a20021f041a04180212100e6e0b371b]⟩,⟨2,0x5c9bd199dc9d7c18a38,0x1112011000011,[.raw 2 0x15f5ff5 31 0x12c020c0437350a33053205300f2d012b0a20021f041a04180212100e3719]⟩,⟨2,0x82983f66f1566cc7e0,0x1200111000,[.raw 2 0x3f7f57f 25 0x13502012b012a012901d224142114170a100a0f3e0e019b13]⟩,⟨2,0x5b8cb6178c5365d7910,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135020c0405321930012b0e1f021902130812020f020e080d2315]⟩,⟨2,0x269949161b5d43ec100,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x446d5e3566bd354c678,0x110110201100,[.raw 2 0x35d7f5f 33 0x12f020b040a350f340532052d012b0a241e230220021d06190612020d320c1e1b]⟩,⟨2,0x4346d354f05a4763b20,0x1100100111120,[.raw 2 0x17df55f 27 0x1935042b28241423022102191a120c10100f0e0d14034117013402]⟩,⟨2,0x7cd739e9387dbcde0,0x1201111000,[.raw 2 0x3f7d57f 12 0x135020604012e0224020b06]⟩,⟨2,0x239fb00c4f9ce3b1d10,0x10110200100,[.raw 2 0x3dd7fdf 29 0x130020a350a34052b6e2304210a1c0e193a121210240d01a003018717]⟩,⟨2,0x394b036eee0889f8d60,0x110211000111,[.raw 2 0x35f5fd5 27 0x5321930012b0e1f021902130812020f020e080d23150135020c04]⟩,⟨2,0x1b57622eb77108cfdd0,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x9e9b1932270860f2e08,0x1001001210011,[.raw 2 0x1f7ddf5 33 0xa350f340532052d012b0a241e230220021d06190612020d320c1e1b012f020b04]⟩,⟨2,0x16664f51491b60c5120,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e020135020b020606]⟩,⟨2,0x15cd0afd782c2013a88,0x1112010000111,[.raw 2 0x15f7fd5 10 0x12e020b040135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2275.length) := [(0x459da2334a997b92be0,3,15),(0x2557ca8c3037033c8280,3,26),(0x22f57b4b1e8dcd5e760,3,38),(0x3a42026c9a3d95f22260,12,23),(0xf3262eb7d7a250d68b0,12,26),(0x3ee501b0256ee9893c0,13,13),(0x2bc3d3e6e1fdb056dd0,13,16),(0x4a625ee1c0843651c80,13,18),(0x83cef41a4c74151d740,13,25),(0x3553b7a043ef0c57c40,13,31),(0x2d56f43c29662651d820,13,35),(0x6b7459e0859999357c8,13,52),(0x386309cd21689bd2ea0,15,15),(0x60d853c0fae85eed8e8,15,53),(0x4f3a49aa79358930448,16,51),(0x1b99a344fef648cd1920,17,53),(0x10c62a64f9702e30a7c0,18,18),(0x167d3d2b828ea7e8af30,18,25),(0xd12a9b51615fefd5450,18,32),(0x3fd7b3f03650aed9850,18,33),(0x407cba35b9211cf73fc,18,43),(0x7edbc3e479f465b6b30,18,50),(0xb0c8c17503249fd44a0,20,45),(0xb9e810f6604fff1000,22,43),(0x2bb03e3d462696e8300,22,45),(0xb72541413caff7ab520,23,35),(0x2074519ff3a14de12ae,23,43),(0x1a72384215d2e2d217f8,23,45),(0x2b9fa22c0e2c4551dc68,23,53),(0x28117aaa4533bbdd76,24,43),(0x2c1805d1a612b1a7078,24,47),(0x301d9b54cd64953f1b0,24,53),(0xa7e826dd30b376cff0,25,33),(0xe95df57908fc1adda6,25,43),(0x3073b8dac9de810fd690,25,52),(0xb0c85824e3cbe7185f0,26,35),(0x27206d6ea1e7f88d4460,26,36),(0x1b9a9f14ff44e083ca,26,43),(0x1a633c7b373b2f9a0ca0,26,45),(0x6042f838890130b9580,28,36),(0x1b0ab4bc21cc9257690,29,31),(0xcbd18ba9ee53bfe05b8,30,45),(0x9f55b278c5c23568d20,31,32),(0x49e34ed8646f277590,31,33),(0x31ce26de2c1938b98ca0,31,35),(0xb06c45d1e96837119f0,31,50),(0x1009fe6cf3df46943588,31,53),(0x13ed1b8304b35642bdc,32,43),(0x48b90652fa845ab6c90,32,45),(0xb9cbf06b3cd4fded670,32,49),(0xf4a6d07ccd5b38ad850,32,52),(0x34fe0397e9997e9fc70,32,53),(0xa7e826dd30b376cff0,33,33),(0x53b7d137475723ecfd80,33,36),(0xc4dbc1a09e7b509b740,33,52),(0x2d526fcffb468a9f9a8,35,38),(0x1b3bdca7b63188fb4a0,35,39),(0x2ee1b81c829dff1ba08,35,41),(0x12804124aa3bc7daf200,36,40),(0x26fe0f79378a601c960,36,50),(0xa3f08b7c0dd2d4ffec8,36,53),(0x17c1b94262cad13e5ac,38,45),(0x1c811e12fbcc6f7cfdc,38,47),(0x2b2800982123fe6442c,38,53),(0x28e8d3812338395daf,39,43),(0xdc203fa51caa0be5e8,39,45),(0xeabd44695de3073bc6,40,43),(0x18e6a6fc148f5625b4c,41,53),(0x52dc20b52b6c05d23,42,43),(0x4e9bd88283760f5c48,43,43),(0x756c1b2ff671f248ee,43,48),(0xb463a3bc1468d67852,43,53),(0x17d38c12a8a060e3bba0,48,48),(0xfe3cf16fada279462b0,49,52),(0x235b00d0d8118f566d64,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2275

namespace W113Vega13.C04.N2278
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2278.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x548f20ee0481cdfc26,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x1c8315f58d24090b58,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13002032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,0x3503f4af71aba68610,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xfdd0bc1e52c471d98,0x1110020000111,[.raw 2 0x15fffd5 8 0x136020133020604]⟩,⟨2,0x1d65cf500b238e2742,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x1bab783dec984062b0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602013102]⟩,⟨2,0x31de88b5bf2f85d08,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013602]⟩,⟨2,0xe0d357e66b9d58916,0x1001201111000,[.raw 2 0x1f7d57f 31 0x1310201aa36053455335030052d032b0a22241f221d041b02131c1201b419]⟩,⟨2,0x51f229d9cf7ba1a8a,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013602]⟩,⟨2,0x35462b9d2d3960dd8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013402]⟩,⟨2,0xfe43d38ee323e028a,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2278.length) := [(0xc207ad72239ea5c19c,3,13),(0x4be35ef6799025bd84,3,25),(0x6a4d679877f32780e4,3,27),(0xb2a89494ce080ad740,3,30),(0xc805d578daa894ae54,3,31),(0x5642f4399549a7a26,3,38),(0xd5bf2caad0f1c0b28,3,41),(0xad95bc0a464d6259d8,3,51),(0x4a7a727dfce657060,13,31),(0x25915c11cd9c91828,13,43),(0x5c3b768199aa3c356a,13,44),(0x3d153ac7f3073b3c7a,13,47),(0x11cb34d21160a28244,16,32),(0x12b2da35e828ce05a0,16,35),(0x920284d59659891488,16,45),(0x118fa7fa020d16bf28,16,50),(0x53831fc6adb75baaf0,18,18),(0x11e779ca92717b354,18,29),(0x43446f2fe5a8338c2c,18,34),(0x90fc398d533f6b0440,18,35),(0x92730ef44046828b44,18,36),(0xace44ec7fb7359878,18,43),(0x5868215e46d59f0770,18,44),(0x1b037e27b9c69bd216,18,51),(0xa1953fac814e145d0,18,52),(0x2b4a0558129d7d904c,18,54),(0x6a02d731ab6f0c914,19,43),(0xb66bcc30004c9716,22,43),(0x3dcc1a78d4d52de33e,22,51),(0x647ee8fe73bca43148,23,35),(0x273b31825fb53068,23,43),(0x9b4091251b2332c30c,23,49),(0x1302bcb1739ce734a14,24,35),(0xc0c6c4a9786792921e,24,49),(0x258fc920f50a93ed1c,25,25),(0xfe7e93f9b28254142,25,53),(0xab60c016cd80ff38,26,43),(0x566c7914a1c464c416,26,53),(0xadf1ecfa6d9e9478,27,43),(0x15b6e590074c4508e0,29,31),(0x2dd78567c6b7059c70,29,32),(0xef5d39450f6fcea0,29,40),(0xb708f041f5523e6842,29,45),(0x14bdd1177d5150ea2c,29,50),(0xe540156d52b550c20a,29,51),(0x8321697a8a13c58fd4,31,35),(0x1b8aeb724f9387a32,31,43),(0xd3857252ba07cfe10,32,36),(0x36479b655611f66cc,32,39),(0x178adb088243891dea,32,44),(0xc12301d2ad1a72da,32,47),(0x3578fce8b2b7df53c4,32,48),(0x1798447481ee015b0c,32,54),(0x4484d4d91c102feee8,33,36),(0x4e048278d63cc4ada,33,44),(0x33c951c28144e8607c4,35,36),(0x1720d3c2fb027f57df0,35,51),(0x2f43b90a26932cd8560,35,52),(0x2507bcdd134fc3343e,36,45),(0x1d4477a543bb4bd6bfa,36,50),(0x201557257db6395c0a2,36,51),(0x23b458ab5313216064,36,52),(0x7b815af3b37db3462,38,46),(0x107e357a99badc9dc,38,47),(0x13a7b905e7ecad358,39,43),(0x7d5adde5158e4362c,39,50),(0x26a08590252b97f0e,39,51),(0x451982f5be7a53cf,41,43),(0x66aaec5ceefe3318,42,43),(0xd958a9be5f8d212af,43,44),(0x46e39a7c45fc1481a,43,53),(0xba27df4cbddf09593d,44,44),(0x25a35c90cd34e76627f,44,50),(0x7dcd0e9b83caebf0df,44,51),(0x16a2d787266f371e0ed,45,49),(0xe10336c904f6d769fc,45,54),(0x149114f83b1f09e1611,46,47),(0x15578da45aeb94b885c,47,47),(0x1838c428f3d6811971,48,50),(0x1342d7535126b49491,48,53),(0x2605b28782b4b646b1,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2278 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2278

namespace W113Vega13.C04.N2279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2d68e43b6d2cb820,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x28de313ad02c9938,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0xc5fbd12e95709c0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360134012e06012c02]⟩,⟨2,0x14597b37ba8b00ee,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013602]⟩,⟨2,0x163532eae378a5ea,0x1112010000111,[.raw 2 0x15f7fd5 10 0x134012e012c06013602]⟩,⟨2,0x1bbc645c059b828,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13602013502]⟩,⟨2,0x9395880239976e8,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0xaa533060751b040,0x1101110020,[.raw 2 0x3f5d5ff 11 0x1936012b01291907013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2279.length) := [(0xb4916a323a0886e,3,38),(0xdc649caaa1877416,3,47),(0x16b47ed4c450bdc8,10,48),(0x110c2cd24cce4a88,11,18),(0x8463adb4a87d6a34,12,23),(0x7b788d31c62b99f8,12,32),(0x174defa5af94a0a1c,12,45),(0x1a30a57cf3cf7f0,13,43),(0x3239e61cfe34746c,13,44),(0x82c7247331ba8ac,13,47),(0x72a880ac4c3c9e4a,13,53),(0x70517e1b00c27936,13,54),(0x314158f137bd67a,14,43),(0x2cbd7d36ba5102e,16,43),(0x5af570c2ff8f9a34,16,45),(0x163a9c66d101eff8,16,50),(0x30b6d0764f45c090,18,18),(0xd1fa1851a10bb8,18,34),(0x4a27c82145735488,18,35),(0x241d8670454eeff8,18,36),(0x789cbdc0e3edd9c,18,43),(0xe95600c41742a88,18,44),(0x8c97fa99ee45eb4,18,51),(0x35198c62a9d53374,19,35),(0x38a3085add44978,19,43),(0xeb2d38ecacbd5c,20,43),(0x1ced99d271bf141c,21,53),(0x135ce3fb730e84,22,43),(0x256345296f17e060,22,51),(0x419f9abd67d78d4a,22,53),(0xdc8ad68cb4c2b8,23,43),(0x527f03b7f747b2d6,23,49),(0x933592bdd8186ce8,24,35),(0x68cf56e5005758b8,24,49),(0x1285e699852b4ba0,25,25),(0x10741c415cad16e4,25,35),(0x135ab74e4b897dc6,26,53),(0xaaba57258f1ed4a,27,53),(0x1cd91c9ad21d31b4,29,31),(0x110cdb0dd95fe6fc,29,32),(0x128c9b56ba753190,29,36),(0x3b2eaeae28fcc99a,29,45),(0x1c0afcb6a2807eca,29,50),(0x74f9e0d90edc7d50,29,51),(0x10f93f356b0e3e74,30,53),(0x5bf597fb2e37eb38,31,35),(0x2a3a11ed31d0b396,31,53),(0x2c5c369a6b8440e4,31,54),(0x27acfa9098cdcec,32,39),(0x26525437b4bd7eec,32,48),(0x4c93d96ecdd8d88,32,49),(0x435aea2a1278bf8,32,53),(0x340157cadf8b4520,33,36),(0x6809ada61f5ac,33,43),(0x941720e5962c12b0,34,50),(0x632781c56342e4d0,34,52),(0x1effd54fa71655db0,35,36),(0xf6f2d63be4476e,35,42),(0x16255623f78508660,35,51),(0x125b139e7a2230dca,35,52),(0x78eeb2c74f9189a4,36,45),(0x70de690daeb9d4c0,36,50),(0x13cf3b54a5a538eb0,36,51),(0x6355737ec962f290,36,52),(0x1bbf58646030564,38,46),(0x3b6b8d0c60fb630,38,47),(0x450790c7e46ae3,38,53),(0xa5def9c5da32b7,39,43),(0x2b04bc1996fbea0,39,50),(0x12d449750be9a24,39,51),(0x46db517475114,43,43),(0x316fe655737a6c0,43,45),(0x60c86217837424,43,53),(0x25c91fc8d9817bfc,44,44),(0x8d5c9e97474e4442,44,50),(0x39f12de4a885e0e0,44,52),(0x4cdd5e6b34f28a,45,49),(0x5693337f03f04e94,46,47),(0x7c1e6d858dbbe304,46,48),(0x871a47cf4e62eaba,47,47),(0x462cbd0c91124418,47,54),(0x5e4ad4d31739b12f,48,54),(0x24de947cfba19ea0,49,51),(0x6e62428f036d047,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2279

namespace W113Vega13.C04.N2280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc89566c,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x787df51,0x1112010000111,[.raw 2 0x15f7fd5 10 0x12e020b040135020304]⟩,⟨2,0x13c2665,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013502]⟩,⟨2,0x2e267f0,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1350134012e06012c020304]⟩,⟨2,0x2db782,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350134012e020308012c02]⟩,⟨2,0xff88478,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402012c02]⟩,⟨2,0x33aab1a,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13502012e020b020306]⟩,⟨2,0x4c54c1c,0x2101111000,[.raw 2 0x3fdd57f 10 0x135020304012e020b04]⟩,⟨2,0x6b89c4,0x1101210000,[.raw 2 0x3f5ddff 14 0x13502012e02240223020b02030a]⟩,⟨2,0x15e4c00,0x11011200011,[.raw 2 0x3d75ff5 16 0x135012e012c0224022302030c013402]⟩,⟨2,0x65b9497,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15012f02]⟩,⟨2,0x1f02188,0x1110210000111,[.raw 2 0x15f7fd5 12 0x12e0224020b060135020304]⟩,⟨2,0x12f46da,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2280.length) := [(0x18ead,0,0),(0x32198,0,1),(0x32732,0,2),(0x24ca5f8b,0,3),(0x32057,0,4),(0x322ca,0,5),(0x3268c,0,6),(0x327a8,0,7),(0x32668,0,8),(0x32746,0,9),(0x328e3,0,10),(0x31fc0,0,11),(0x32438,0,12),(0x1912a,1,1),(0x327c3,1,2),(0x323a0,1,3),(0x31f0d,1,4),(0x323f1,1,5),(0x324ba,1,6),(0x3291a,1,7),(0x324d1,1,8),(0x32772,1,9),(0x3299d,1,10),(0x321ce,1,11),(0x3265a,1,12),(0x191fe,2,2),(0x323a8,2,3),(0x32570,2,4),(0x3261a,2,5),(0x3266a,2,6),(0x321e5,2,7),(0x3236c,2,8),(0x32470,2,9),(0x3203c,2,10),(0x327ae,2,11),(0x3267d,2,12),(0x192a0,3,3),(0xb2ead5e3,3,4),(0x324c4,3,5),(0x324e3,3,6),(0x324ea,3,7),(0x324d8,3,8),(0x324d5,3,9),(0x3252f,3,10),(0x324f9,3,11),(0x324ea,3,12),(0x9e75ccc,3,26),(0xfdd77b4,3,28),(0x14a06536,3,30),(0x2a725590,3,31),(0x106ed81c,3,48),(0x1428da35,3,51),(0x1913e,4,4),(0x324b4,4,5),(0x32470,4,6),(0x32596,4,7),(0x32985,4,8),(0x326e6,4,9),(0x32806,4,10),(0x3217f,4,11),(0x3205c,4,12),(0x19214,5,5),(0x3227f,5,6),(0x32586,5,7),(0x32669,5,8),(0x32384,5,9),(0x326b3,5,10),(0x322c5,5,11),(0x322cd,5,12),(0x18f00,6,6),(0x32a6c,6,7),(0x322df,6,8),(0x32165,6,9),(0x32d5c,6,10),(0x324cd,6,11),(0x3256a,6,12),(0x1917d,7,7),(0x31f2b,7,8),(0x326ff,7,9),(0x31ce5,7,10),(0x32576,7,11),(0x329a3,7,12),(0x19485,8,8),(0x322e3,8,9),(0x3201d,8,10),(0x3245b,8,11),(0x31e45,8,12),(0x18fe3,9,9),(0x3270e,9,10),(0x326e1,9,11),(0x32705,9,12),(0x18bee,10,10),(0x3298d,10,11),(0x32847,10,12),(0x192bb,11,11),(0x32534,11,12),(0x19553,12,12),(0x29d6f574,12,13),(0x1238a4fa,12,31),(0x7800c2f,12,43),(0x33b69b598,12,45),(0xe2b3376c,12,51),(0xffd58bc,12,52),(0xa1dbdb1,13,18),(0x16ee17f,13,34),(0x8e0b97a,13,35),(0x70deeb,13,43),(0x506e7cec,13,44),(0x13e2740,14,43),(0x8597fa,15,43),(0xa55102,16,43),(0x15515c5,16,45),(0x101d826,18,32),(0x1291fe6,18,43),(0xe38d6c,18,52),(0x1bee64eb,18,53),(0x6be82f,19,43),(0xcf268,20,43),(0x8e451b6,22,51),(0x75e83a0,24,34),(0x18089546,24,36),(0xa433a,24,43),(0x81678bb,29,31),(0x4dbc08,29,43),(0x3e605bd,29,45),(0x1cb1fe39,29,51),(0x4fe91ec,29,52),(0x1297d51c,31,34),(0xfe168f3,31,35),(0x1065bc9,31,46),(0xa0d3fa1,32,34),(0x26bc5b6b,32,36),(0x2424924,32,44),(0x197203d1,32,46),(0x61f4189a,34,45),(0x6abe890,34,50),(0x1052cee2d,35,36),(0xb1134d97,35,46),(0x9fa9b5dc,35,51),(0x106965493,35,52),(0x5534576,36,43),(0x3c04b029,36,45),(0xc0fc2098,36,50),(0x2b0abaf6,36,51),(0x244d86,42,43),(0x1b178f0,43,46),(0x8d6dec5a,44,45),(0x31156932,44,46),(0x739a5c9,44,50),(0x351178e2,45,51),(0x14dd6de,46,48),(0xf536129,47,47),(0xc5c4373,47,50),(0x9a0d30,47,51),(0x720805e,49,51),(0xedec28e,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5f9e1,![16,28,-24,0,20,4,20,20,-15,-15,-35,-40,38]),(0x15552b,![40,15,-12,0,10,12,10,-38,-4,6,-39,37,-26]),(0xb5480,![6,29,-31,0,30,5,21,-23,9,-23,-40,13,-4]),(0x28b913,![5,4,9,0,-5,-7,6,-4,-16,-11,11,40,26]),(0x1b13b,![6,19,-15,0,13,3,-11,26,-35,11,-11,-27,40]),(0xc4986,![5,-9,8,0,-1,-5,-40,19,4,-5,40,-2,-17]),(0xdffef,![34,13,5,0,-17,-18,13,1,-26,-5,21,40,21]),(0x1095dd,![4,-8,4,0,-7,-5,16,-27,26,-10,6,23,-40]),(0x2902b,![40,24,-13,0,36,6,-13,-7,-16,-33,-21,20,24]),(0x135d43,![1,4,-8,0,4,10,23,-19,-10,31,-40,-17,4]),(0xcadba,![3,11,1,0,-20,-10,11,29,-39,15,15,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t2280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2280

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2280 : AffineWireTree.Solves t2280 goal := N2280.conclusion
theorem solve2279 : AffineWireTree.Solves t2279 goal := N2279.conclusion
theorem solve2278 : AffineWireTree.Solves t2278 goal := N2278.conclusion
theorem solve2277 : AffineWireTree.Solves t2277 goal := AffineWireTree.combine t2277 l2277 goal solve2278 solve2279
theorem solve2276 : AffineWireTree.Solves t2276 goal := AffineWireTree.combine t2276 l2276 goal solve2277 solve2280
theorem solve2275 : AffineWireTree.Solves t2275 goal := N2275.conclusion
theorem solve2274 : AffineWireTree.Solves t2274 goal := N2274.conclusion
theorem solve2273 : AffineWireTree.Solves t2273 goal := N2273.conclusion
theorem solve2272 : AffineWireTree.Solves t2272 goal := N2272.conclusion
theorem solve2271 : AffineWireTree.Solves t2271 goal := AffineWireTree.combine t2271 l2271 goal solve2272 solve2273
theorem solve2270 : AffineWireTree.Solves t2270 goal := N2270.conclusion
theorem solve2269 : AffineWireTree.Solves t2269 goal := AffineWireTree.combine t2269 l2269 goal solve2270 solve2271
theorem solve2268 : AffineWireTree.Solves t2268 goal := AffineWireTree.combine t2268 l2268 goal solve2269 solve2274
theorem solve2267 : AffineWireTree.Solves t2267 goal := AffineWireTree.combine t2267 l2267 goal solve2268 solve2275
theorem solve2266 : AffineWireTree.Solves t2266 goal := AffineWireTree.combine t2266 l2266 goal solve2267 solve2276
theorem solve2265 : AffineWireTree.Solves t2265 goal := N2265.conclusion
theorem solve2264 : AffineWireTree.Solves t2264 goal := N2264.conclusion
theorem solve2263 : AffineWireTree.Solves t2263 goal := N2263.conclusion
theorem solve2262 : AffineWireTree.Solves t2262 goal := AffineWireTree.combine t2262 l2262 goal solve2263 solve2264
theorem solve2261 : AffineWireTree.Solves t2261 goal := AffineWireTree.combine t2261 l2261 goal solve2262 solve2265
theorem solve2260 : AffineWireTree.Solves t2260 goal := N2260.conclusion
theorem solve2259 : AffineWireTree.Solves t2259 goal := N2259.conclusion
theorem solve2258 : AffineWireTree.Solves t2258 goal := N2258.conclusion
theorem solve2257 : AffineWireTree.Solves t2257 goal := AffineWireTree.combine t2257 l2257 goal solve2258 solve2259
theorem solve2256 : AffineWireTree.Solves t2256 goal := AffineWireTree.combine t2256 l2256 goal solve2257 solve2260
theorem solve2255 : AffineWireTree.Solves t2255 goal := AffineWireTree.combine t2255 l2255 goal solve2256 solve2261
theorem solve2254 : AffineWireTree.Solves t2254 goal := N2254.conclusion
theorem solve2253 : AffineWireTree.Solves t2253 goal := N2253.conclusion
theorem solve2252 : AffineWireTree.Solves t2252 goal := AffineWireTree.combine t2252 l2252 goal solve2253 solve2254
theorem solve2251 : AffineWireTree.Solves t2251 goal := N2251.conclusion
theorem solve2250 : AffineWireTree.Solves t2250 goal := AffineWireTree.combine t2250 l2250 goal solve2251 solve2252
theorem solve2249 : AffineWireTree.Solves t2249 goal := AffineWireTree.combine t2249 l2249 goal solve2250 solve2255
theorem solve2248 : AffineWireTree.Solves t2248 goal := AffineWireTree.combine t2248 l2248 goal solve2249 solve2266
theorem solve2247 : AffineWireTree.Solves t2247 goal := N2247.conclusion
theorem solve2246 : AffineWireTree.Solves t2246 goal := N2246.conclusion
theorem solve2245 : AffineWireTree.Solves t2245 goal := AffineWireTree.combine t2245 l2245 goal solve2246 solve2247
theorem solve2244 : AffineWireTree.Solves t2244 goal := N2244.conclusion
theorem solve2243 : AffineWireTree.Solves t2243 goal := N2243.conclusion
theorem solve2242 : AffineWireTree.Solves t2242 goal := AffineWireTree.combine t2242 l2242 goal solve2243 solve2244
theorem solve2241 : AffineWireTree.Solves t2241 goal := N2241.conclusion
theorem solve2240 : AffineWireTree.Solves t2240 goal := N2240.conclusion
theorem solve2239 : AffineWireTree.Solves t2239 goal := AffineWireTree.combine t2239 l2239 goal solve2240 solve2241
theorem solve2238 : AffineWireTree.Solves t2238 goal := AffineWireTree.combine t2238 l2238 goal solve2239 solve2242
theorem solve2237 : AffineWireTree.Solves t2237 goal := AffineWireTree.combine t2237 l2237 goal solve2238 solve2245
theorem solve2236 : AffineWireTree.Solves t2236 goal := N2236.conclusion
theorem solve2235 : AffineWireTree.Solves t2235 goal := N2235.conclusion
theorem solve2234 : AffineWireTree.Solves t2234 goal := AffineWireTree.combine t2234 l2234 goal solve2235 solve2236
theorem solve2233 : AffineWireTree.Solves t2233 goal := AffineWireTree.combine t2233 l2233 goal solve2234 solve2237
theorem solve2232 : AffineWireTree.Solves t2232 goal := AffineWireTree.combine t2232 l2232 goal solve2233 solve2248
theorem solve2231 : AffineWireTree.Solves t2231 goal := N2231.conclusion
theorem solve2230 : AffineWireTree.Solves t2230 goal := N2230.conclusion
theorem solve2229 : AffineWireTree.Solves t2229 goal := N2229.conclusion
theorem solve2228 : AffineWireTree.Solves t2228 goal := AffineWireTree.combine t2228 l2228 goal solve2229 solve2230
theorem solve2227 : AffineWireTree.Solves t2227 goal := N2227.conclusion
theorem solve2226 : AffineWireTree.Solves t2226 goal := N2226.conclusion
theorem solve2225 : AffineWireTree.Solves t2225 goal := AffineWireTree.combine t2225 l2225 goal solve2226 solve2227
theorem solve2224 : AffineWireTree.Solves t2224 goal := AffineWireTree.combine t2224 l2224 goal solve2225 solve2228
theorem solve2223 : AffineWireTree.Solves t2223 goal := AffineWireTree.combine t2223 l2223 goal solve2224 solve2231
theorem solve2222 : AffineWireTree.Solves t2222 goal := N2222.conclusion
theorem solve2221 : AffineWireTree.Solves t2221 goal := N2221.conclusion
theorem solve2220 : AffineWireTree.Solves t2220 goal := AffineWireTree.combine t2220 l2220 goal solve2221 solve2222
theorem solve2219 : AffineWireTree.Solves t2219 goal := N2219.conclusion
theorem solve2218 : AffineWireTree.Solves t2218 goal := N2218.conclusion
theorem solve2217 : AffineWireTree.Solves t2217 goal := AffineWireTree.combine t2217 l2217 goal solve2218 solve2219
theorem solve2216 : AffineWireTree.Solves t2216 goal := AffineWireTree.combine t2216 l2216 goal solve2217 solve2220
theorem solve2215 : AffineWireTree.Solves t2215 goal := AffineWireTree.combine t2215 l2215 goal solve2216 solve2223
theorem solve2214 : AffineWireTree.Solves t2214 goal := AffineWireTree.combine t2214 l2214 goal solve2215 solve2232
theorem solve2213 : AffineWireTree.Solves t2213 goal := N2213.conclusion
theorem solve2212 : AffineWireTree.Solves t2212 goal := N2212.conclusion
theorem solve2211 : AffineWireTree.Solves t2211 goal := AffineWireTree.combine t2211 l2211 goal solve2212 solve2213
theorem solve2210 : AffineWireTree.Solves t2210 goal := N2210.conclusion
theorem solve2209 : AffineWireTree.Solves t2209 goal := AffineWireTree.combine t2209 l2209 goal solve2210 solve2211
theorem solve2208 : AffineWireTree.Solves t2208 goal := N2208.conclusion
theorem solve2207 : AffineWireTree.Solves t2207 goal := N2207.conclusion
theorem solve2206 : AffineWireTree.Solves t2206 goal := N2206.conclusion
theorem solve2205 : AffineWireTree.Solves t2205 goal := N2205.conclusion
theorem solve2204 : AffineWireTree.Solves t2204 goal := N2204.conclusion
theorem solve2203 : AffineWireTree.Solves t2203 goal := AffineWireTree.combine t2203 l2203 goal solve2204 solve2205
theorem solve2202 : AffineWireTree.Solves t2202 goal := AffineWireTree.combine t2202 l2202 goal solve2203 solve2206
theorem solve2201 : AffineWireTree.Solves t2201 goal := AffineWireTree.combine t2201 l2201 goal solve2202 solve2207
theorem solve2200 : AffineWireTree.Solves t2200 goal := AffineWireTree.combine t2200 l2200 goal solve2201 solve2208
theorem solve2199 : AffineWireTree.Solves t2199 goal := N2199.conclusion
theorem solve2198 : AffineWireTree.Solves t2198 goal := N2198.conclusion
theorem solve2197 : AffineWireTree.Solves t2197 goal := AffineWireTree.combine t2197 l2197 goal solve2198 solve2199
theorem solve2196 : AffineWireTree.Solves t2196 goal := AffineWireTree.combine t2196 l2196 goal solve2197 solve2200
theorem solve2195 : AffineWireTree.Solves t2195 goal := AffineWireTree.combine t2195 l2195 goal solve2196 solve2209
theorem solve2194 : AffineWireTree.Solves t2194 goal := N2194.conclusion
theorem solve2193 : AffineWireTree.Solves t2193 goal := N2193.conclusion
theorem solve2192 : AffineWireTree.Solves t2192 goal := N2192.conclusion
theorem solve2191 : AffineWireTree.Solves t2191 goal := AffineWireTree.combine t2191 l2191 goal solve2192 solve2193
theorem solve2190 : AffineWireTree.Solves t2190 goal := N2190.conclusion
theorem solve2189 : AffineWireTree.Solves t2189 goal := AffineWireTree.combine t2189 l2189 goal solve2190 solve2191
theorem solve2188 : AffineWireTree.Solves t2188 goal := AffineWireTree.combine t2188 l2188 goal solve2189 solve2194
theorem solve2187 : AffineWireTree.Solves t2187 goal := N2187.conclusion
theorem solve2186 : AffineWireTree.Solves t2186 goal := N2186.conclusion
theorem solve2185 : AffineWireTree.Solves t2185 goal := AffineWireTree.combine t2185 l2185 goal solve2186 solve2187
theorem solve2184 : AffineWireTree.Solves t2184 goal := AffineWireTree.combine t2184 l2184 goal solve2185 solve2188
theorem solve2183 : AffineWireTree.Solves t2183 goal := N2183.conclusion
theorem solve2182 : AffineWireTree.Solves t2182 goal := N2182.conclusion
theorem solve2181 : AffineWireTree.Solves t2181 goal := AffineWireTree.combine t2181 l2181 goal solve2182 solve2183
theorem solve2180 : AffineWireTree.Solves t2180 goal := N2180.conclusion
theorem solve2179 : AffineWireTree.Solves t2179 goal := AffineWireTree.combine t2179 l2179 goal solve2180 solve2181
theorem solve2178 : AffineWireTree.Solves t2178 goal := AffineWireTree.combine t2178 l2178 goal solve2179 solve2184
theorem solve2177 : AffineWireTree.Solves t2177 goal := AffineWireTree.combine t2177 l2177 goal solve2178 solve2195
theorem solve2176 : AffineWireTree.Solves t2176 goal := AffineWireTree.combine t2176 l2176 goal solve2177 solve2214
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v1794 : Valid t1794 x := by
      refine push_valid 38 t1793 ⟨l1793, false⟩ x v1793 ?_
      change 0 ≤ evalLinear l1793 x
      rw [e1793]
      exact hpos 5767 (by decide)
    have e1794 : evalLinear l1794 x = signedMass w 6739 := eval_mask w 6739 l1794 (by decide +kernel)
    have v2176 : Valid t2176 x := by
      refine push_valid 38 t1794 ⟨negLinear l1794, true⟩ x v1794 ?_
      change 0 < evalLinear (negLinear l1794) x
      rw [evalLinear_neg, e1794]
      exact neg_pos.mpr (hneg 6739 (by decide))
    exact solve2176 x (fun j => hw.nonneg _) (weights_mass w hw) v2176
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
