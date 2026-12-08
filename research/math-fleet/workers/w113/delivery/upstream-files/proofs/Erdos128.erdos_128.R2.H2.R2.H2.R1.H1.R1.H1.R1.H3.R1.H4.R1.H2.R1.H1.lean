import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t566 := AffineClosure.positive t565 l565
def l566 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t567 := AffineClosure.positive t566 l566
def l567 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t568 := AffineClosure.positive t567 l567
def l568 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t569 := AffineClosure.positive t568 l568
def l569 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t570 := AffineClosure.positive t569 l569
def l570 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t571 := AffineClosure.positive t570 l570
def l571 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t572 := AffineClosure.positive t571 l571
def t573 := AffineClosure.negative t571 l571
def l573 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t574 := AffineClosure.positive t573 l573
def t575 := AffineClosure.negative t573 l573
def t576 := AffineClosure.negative t570 l570
def t577 := AffineClosure.negative t569 l569
def l577 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t578 := AffineClosure.positive t577 l577
def l578 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t579 := AffineClosure.positive t578 l578
def l579 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t580 := AffineClosure.positive t579 l579
def t581 := AffineClosure.negative t579 l579
def t582 := AffineClosure.negative t578 l578
def l582 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t583 := AffineClosure.positive t582 l582
def t584 := AffineClosure.negative t582 l582
def t585 := AffineClosure.negative t577 l577
def l585 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t586 := AffineClosure.positive t585 l585
def t587 := AffineClosure.negative t585 l585
def t588 := AffineClosure.negative t568 l568
def t589 := AffineClosure.negative t567 l567
def l589 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t590 := AffineClosure.positive t589 l589
def l590 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t591 := AffineClosure.positive t590 l590
def t592 := AffineClosure.negative t590 l590
def l592 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t593 := AffineClosure.positive t592 l592
def l593 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t594 := AffineClosure.positive t593 l593
def l594 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t595 := AffineClosure.positive t594 l594
def t596 := AffineClosure.negative t594 l594
def t597 := AffineClosure.negative t593 l593
def t598 := AffineClosure.negative t592 l592
def l598 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t599 := AffineClosure.positive t598 l598
def t600 := AffineClosure.negative t598 l598
def t601 := AffineClosure.negative t589 l589
def l601 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t602 := AffineClosure.positive t601 l601
def t603 := AffineClosure.negative t601 l601
def t604 := AffineClosure.negative t566 l566
def l604 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t605 := AffineClosure.positive t604 l604
def l605 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t606 := AffineClosure.positive t605 l605
def l606 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t607 := AffineClosure.positive t606 l606
def l607 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t608 := AffineClosure.positive t607 l607
def t609 := AffineClosure.negative t607 l607
def t610 := AffineClosure.negative t606 l606
def l610 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t611 := AffineClosure.positive t610 l610
def l611 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t612 := AffineClosure.positive t611 l611
def l612 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t613 := AffineClosure.positive t612 l612
def t614 := AffineClosure.negative t612 l612
def t615 := AffineClosure.negative t611 l611
def t616 := AffineClosure.negative t610 l610
def t617 := AffineClosure.negative t605 l605
def l617 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t618 := AffineClosure.positive t617 l617
def l618 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t619 := AffineClosure.positive t618 l618
def t620 := AffineClosure.negative t618 l618
def l620 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,1,-1,-1]
def t621 := AffineClosure.positive t620 l620
def l621 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t622 := AffineClosure.positive t621 l621
def t623 := AffineClosure.negative t621 l621
def l623 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t624 := AffineClosure.positive t623 l623
def t625 := AffineClosure.negative t623 l623
def l625 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t626 := AffineClosure.positive t625 l625
def t627 := AffineClosure.negative t625 l625
def t628 := AffineClosure.negative t620 l620
def l628 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,1,1,-1,1]
def t629 := AffineClosure.positive t628 l628
def l629 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t630 := AffineClosure.positive t629 l629
def t631 := AffineClosure.negative t629 l629
def t632 := AffineClosure.negative t628 l628
def t633 := AffineClosure.negative t617 l617
def l633 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t634 := AffineClosure.positive t633 l633
def t635 := AffineClosure.negative t633 l633
def l635 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t636 := AffineClosure.positive t635 l635
def t637 := AffineClosure.negative t635 l635
def t638 := AffineClosure.negative t604 l604
def l638 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t639 := AffineClosure.positive t638 l638
def l639 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t640 := AffineClosure.positive t639 l639
def t641 := AffineClosure.negative t639 l639
def t642 := AffineClosure.negative t638 l638
end W113Vega13.C08

namespace W113Vega13.C08.N572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc2d89796b2fd77a70b88,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020131020604]⟩,⟨2,0x10aeac9fd03e6ab2c9d6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x65f9351c8829acaba6a8,0x1021010000011,[.raw 2 0x1f77ff5 26 0x13402012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x4eee219d7b3eef6ea82,0x1021011000011,[.raw 2 0x1f75ff5 21 0x13402060405320531052c0a220620021d02180f0f]⟩,⟨2,0xf098119826699b88fbfe,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020134020b020606]⟩,⟨2,0x25573ae24576de925cb4,0x2100100111100,[.raw 2 0x37df55f 10 0x130020b040134020604]⟩,⟨2,0x9a1625ddaa96b6d8468,0x2101100111000,[.raw 2 0x375f57f 8 0x13102012c020604]⟩,⟨2,0x33437a1353da63b7f04e,0x120100111100,[.raw 2 0x37df55f 21 0x5320531052c0a220620021d02180f0f0134020604]⟩,⟨2,0x1379f39a1c5d1d470638,0x110011001112,[.raw 2 0x35f5f57 32 0x1320206047d3401fa3319311930192d072b022a01fa23641d2811320901af17]⟩,⟨2,0x7aa6493860a84cedf2f4,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x48ba825c4a8fa8c7696,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4ff495f7b647462a48fe,0x1001200110001,[.raw 2 0x1f7f5fd 32 0x7d3401fa3319311930192d072b022a01fa23641d2811320901af17012e020604]⟩,⟨2,0x79013bf061e52e09846,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x47fe3229a9083d88c058,0x1021001110001,[.raw 2 0x1f7d5fd 31 0x2933401c82d092b042a01c8236e200a190a150a120a11280e01fa17012e02]⟩,⟨2,0x2b758a6d568fa3b0d58e,0x120010001111,[.raw 2 0x37f7f55 17 0x132020a3405330420021d02190211050d]⟩,⟨2,0xd978fe4e51d666262ea,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t572.length) := [(0x58cab719ddbe0e3c57f0,1,41),(0x12dfc745391f128390,3,40),(0x202dd75a648d422c280c,13,25),(0x1979d88b82eb627031528,13,50),(0x1046e224670d290aeac4,13,52),(0x2731293a5b25898b4c80,14,25),(0xc9d408405780f4cb1214,14,35),(0x6cdac6fbca289d796b3a,14,50),(0xb92ee90a5a16725b3b96,14,52),(0x90344edd162221b34c60,15,47),(0x84c231cb0a36b2c7a92,16,43),(0x528929a7154a85a8d374,17,18),(0x31f28c16812f1ce70aa2,18,49),(0x1227f2b009f3158a51cb0,19,49),(0x2c5515fdd3b5a835ecda,20,46),(0x35b35f411da36b2dad10,20,47),(0x62a1fb652649dee2535c,21,25),(0xb4352a11dfe2b1587d4,21,29),(0x3dadd8406bae0969310c,21,46),(0x3bcc3899dc728faa7f68,22,25),(0x12016c67cc7ac5b524,22,35),(0x1097d778106ed29b00de,22,50),(0x23f9756f154f8c12882c0,22,52),(0x355888747f1f8e46afc0,23,25),(0x37b71c6a7f88470e1b58,23,29),(0x96782c31b86afda4aa14,24,29),(0xf64d37c00733b74be78,24,30),(0xa0b67f97669cda91b198,24,39),(0x1a592d1a4510ac24f3da0,24,51),(0x24514337828ba4fbf91c,25,26),(0x3ea36f745e3b2d47a068,25,29),(0x3e7aabe23770667de308,25,33),(0xff576f52f832cf4e62e,25,38),(0x18965cb50f427c72d4b4c,26,35),(0x1478d3e8ba6fa58c2ec70,26,49),(0x1f63b09f0f500e63c668,27,29),(0x3250eafadb4cb8439c72,27,45),(0x4e2bf76443cb379ec98,29,29),(0x42c5d63d922c68fa3eec,29,32),(0xa7132365e71c9baaf68,29,33),(0x52afee2e557929c73dc,29,38),(0xf50e12fe2b2019d6d52,29,42),(0x101ec584fa812e46157c,29,43),(0x11fe943f4bc0b05c0ae4,30,33),(0x1822cdf3d2c2f8ae98e8e,30,39),(0x3b8a2a1b0aa71831bb5c,30,43),(0xe7a6e21e221543e18a02,30,46),(0x937390d1735749168280,30,47),(0x7baaec8c76502f89a18a,32,47),(0x31dad00198e23bea77dd8,33,35),(0x23323d992a1fe891a18a2,33,46),(0x284e3a7d50fff6379dce,33,47),(0x3b92be88f4f8e7b4f33a,35,38),(0x34f579797a39dec3dbb0,35,41),(0x40f28a11738b374800d0,35,42),(0x42f8ba3eb118f307143e,36,43),(0x1bad35244c006e3d662f,38,45),(0x407d2a621b33238c2fb,38,47),(0xd200551ed3e06ddd7c1,38,51),(0x1e918f4ffc43bbf2fabe,38,52),(0x5286bef11a6a9c918a98,39,47),(0x178590e5295a968a2f0,40,43),(0xee6878a3563ea8ce4e5,40,50),(0x52b17bb9b73c8b019fb,40,52),(0x2a5dd995aa052af2d8,41,43),(0xc8eb4ed9d9dcdae6ea6,41,48),(0x2084e94b416c7ef3ab1e,42,46),(0x228fd5a1abd29c080306,42,48),(0x2385b314769c844fba2,42,51),(0x1d3712acea30cb885555,42,52),(0x4badb3c04c9353c644f,43,43),(0x43cd2e74a4d6e8eb4c64,43,45),(0x7dd4e17f2d61b79a4a3,43,46),(0x3248a80f47080b447627,43,49),(0x8f610d94f969949660d8,43,52),(0x1221e00b9bbe0c6f9ae03,48,49)]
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
theorem conclusion : AffineWireTree.Solves t572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N572

namespace W113Vega13.C08.N574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4412c2a616ba7a30a6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020b04]⟩,⟨2,0x6cc7228b3b3adacb2,0x120100111100,[.raw 2 0x37df55f 19 0x5320531052c0a220620021d02180f0f013502]⟩,⟨2,0x5f83275e9d16d2c00,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020134020904]⟩,⟨2,0x3007cff6bacb2f658c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x11f910c4c2372a9926,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x15003654cb45df7eb4,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x22d272d2a67472b60e,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0xe0587b6231a28076,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13302012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x153dc37ba03c1dd7c4,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x1ae93d84b7b579ee,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013302]⟩,⟨2,0xf8f302f8104ac2046,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t574.length) := [(0x62d9126bff19972f2,1,40),(0xd87461f051e948672,1,41),(0xf1648d358c0a0ae1a,1,42),(0x2fdab190084d379af0,3,18),(0x4df5ca7672774e78c,3,40),(0xa67a6189b06131c37e,13,50),(0xbb986bc3065e0e53c0,14,35),(0x2b957ddad19a34e6fa,14,53),(0x602020a66efdd50ba2,15,51),(0x163e2b3267bc165fc8,17,45),(0x1305e5f1c541d1128e,17,49),(0x7be8a10e48435dcb0,18,50),(0x3e2fff654b8a1b050,19,29),(0x1971f145ef961faaa2,19,49),(0x4f114dae6caf518c4,20,29),(0x37337b895039271e3a,20,46),(0x851aae4a86fc222d4e,21,46),(0x60357b32c4eee3d496,21,53),(0x62fb8e647844107bac,22,35),(0xe531f48d2e1b9dafc,22,49),(0x16e16e99dce4dff464,22,50),(0xfa9c817ff8a8d0a04,24,25),(0x10dce7e850d168c088,24,29),(0x88e98f9fe3e4f47e4,24,30),(0x9030bdb34303102ca,24,47),(0xcb6688f94183879b4,25,26),(0x8fc62b95bccdca750,25,33),(0x1d1edab45824ee588,25,38),(0x170cac11e1eafacd2,25,43),(0x1fd811c24cde6290c0,25,45),(0x50d2155752edbc7f8,25,53),(0x1a8954a478c3c25244,26,29),(0x963a7db7729d0f1264,26,35),(0x1ce164316797ec0b70,26,46),(0xd6a16e2d5b1333428,26,49),(0xdcc335f690fdc6902,26,50),(0x44ba1f555a9c6f2b82,27,45),(0x1e43f3b0bb567090fa,27,46),(0x75f36c2c44de5b73c,27,53),(0xb27d58de9355128cc,28,29),(0x1783b7381c93d743b4,29,29),(0xb560a7ed4967614ac,29,30),(0x1f8d20fd2bf143bb28,29,32),(0x32899b4d78737234,29,41),(0x572f723895f107194,29,42),(0x1271175a6845dcd2da,29,43),(0xfde8e7e4c5f14d70e,30,39),(0x20e88009cc2bcf47e,30,43),(0x81c4aeab6f86a3071e,30,46),(0xc86c625e6a0f0dbf64,33,35),(0x512b70050c26f1ef86,33,46),(0x19cfa010fee21c7ed0,33,49),(0x31bb5cf087bd92c3e8,33,50),(0x17ab3b06ad83669a6,35,38),(0xd4940c653e5f92496,35,40),(0x18bf30b9cb1ffe31fa,35,41),(0x1233aeb5469d6eccbe,35,42),(0x318fa065119c93974c,35,43),(0xd4c7a2be323d1c594,36,43),(0x4d5bea8d9f07a4183,38,45),(0x2c7cfc353434eb058,38,47),(0x3cff793ba847191f0,38,51),(0x31a0954cec0dfa7fa,38,53),(0x8900074cbb401a068e,39,47),(0x7eaefdd96c47572d,40,43),(0x3a361b99965c56c49,40,53),(0x3d7e39c6ff5233398,41,48),(0x20b32540844daaf3b,42,44),(0x62ca05889b9829a9c,42,51),(0xcbc460b1eb80ce4a,42,53),(0x97b11b0e974269f0,43,43),(0x2246b372133d72a95,43,45),(0x1c6adcfaa4c43c8616,43,46),(0xa475154faba0826ac,43,49),(0x2621f8826724fd9915,43,51),(0x2385c9a42e160e0230,43,53),(0x38d416731d315c9808,44,47),(0x4d1f742a83a0968d2,45,52),(0x2a02c520587230f548,47,47),(0x6a6c81b98c35e9a71d,48,49),(0x30a944d7cccb66187f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N574

namespace W113Vega13.C08.N575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x100f5c4dd8cce59c,0x100100111200,[.raw 2 0x37df57f 10 0x13502012c0209020606]⟩,⟨2,0x6c2ef587abb903c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x68f4a6eb5e5fed0,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x66dc0bf71666ad8,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x8d5b8fc92ae6c00,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x337908f13ace794,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x28feb36ba96bf4,0x110010200111,[.raw 2 0x35f7fd5 13 0x192e012b012a32231909012d02]⟩,⟨2,0x39801b05e6ccbbc,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x1e045a8a2e0cdc0,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t575.length) := [(0x8acc8a036110d10,1,14),(0x442ffb4a6f8fcbf8,1,37),(0x1b8e78824a2a3a84,1,49),(0x48eea8489571e40,3,40),(0x1b75b14a2f6b240,13,35),(0x8a555d12f64998,13,43),(0x2098eb7da55a8274,13,51),(0xb0cba21c130af70,13,53),(0x1621282af1f48a14,14,50),(0x725fc8829af9288,15,45),(0xded63f67f8f1414,17,45),(0xb39037a841fb954,18,45),(0x3bae1285b0b67cb8,20,35),(0x5e8027f55f18b40,20,39),(0x11f2443f81bc6e8,20,47),(0x148cc678dc54260,20,50),(0x1178581f11765f4,20,51),(0x22f0b03e22ecbe8,22,25),(0x6d2b596e57f8612,22,29),(0xaec42bf2b4fa564,22,44),(0x371f6cc6b7e62f8,22,46),(0x31c5d9959bdaa78,22,47),(0x83fbd56914e5998,22,50),(0x9c6445ff1660750,24,35),(0x8e2131997565c30,24,45),(0x162b4be3acc3df94,24,46),(0x16855446497f790,25,25),(0x258360ce129a3f0,25,27),(0x127fd1e802202f8,25,29),(0x34ee276aae2a6a8,25,35),(0x16e44c96eccd85a0,25,39),(0x59a26391a3db80,25,43),(0xa1d5d0f30913278,25,47),(0xc6335209e9e2588,25,50),(0x921506c0e089b58,25,51),(0xa8f7f88dcb698f0,25,53),(0x15be962f0d73c7c8,26,35),(0xad8859d90aadffc,26,46),(0x2efebeeec84da64,28,29),(0x2cf14755b9d61f4,28,45),(0xad440ec4ec4fe14,29,29),(0x433db923c7a9162,29,31),(0x250574c527d6d2de,29,35),(0xa2b299ae99771a5,29,39),(0xce84df8694d956,29,42),(0x163cdb42d722eab,29,43),(0x20318d1b0d0b645c,29,44),(0x24bd022894fd7e6,29,47),(0x2a45db7ef266ca8,31,47),(0x412ee34699e9e34,31,50),(0x4b66f2ed9a6644,32,45),(0x8f310b74fdf754c,32,46),(0x38d83c7a08a07420,33,35),(0x3e5b42f818363ca0,33,46),(0x298811297d16cc4,35,38),(0xb2522b0f8325838,35,43),(0x6ecc650ec01b2618,35,44),(0x1eb4fc66ad79bee8,35,48),(0x640c8d7911b5b48,36,43),(0xc44268ef60d35da,37,39),(0x3b7cf08b06132,40,43),(0x3bde97baea88ac,40,44),(0x127722381537bce,40,50),(0xe2d1806e68e0e0,40,51),(0x13c24e30c7cb838,42,44),(0x34eeb207c88f8c2,42,45),(0x1faf9a6e5a294e,43,43),(0x3ae2853b72571b6,43,45),(0x2404be79302e1c2,43,46),(0x294a1aad001faaa,43,49),(0xaa496e943cdda1c,44,47),(0x2260967f3200180e,44,49),(0x30b9dcdce7243e3a,44,50),(0x8054b77a8b8d43d8,44,51),(0x43a24e1027896bfe,45,53),(0x17a0e00ead9ca73a,46,48),(0x55d6a0c190ee257c,46,53),(0x3295515fbc7d18e4,47,47),(0x214e185d3b8390da,47,51),(0xda604d845a47a6a,48,49),(0x50347e2ea29a17c,50,50),(0x2d3a7b3f160c69ac,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N575

namespace W113Vega13.C08.N576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,70307,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x320ad,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020131020604]⟩,⟨2,14355,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x12c0201330131012f020608]⟩,⟨2,28861,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,45400,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x38f3a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020133020704]⟩,⟨2,0x1b06e,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,50587,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020133020c04]⟩,⟨2,38713,0x2101101111000,[.raw 2 0x375d57f 8 0x131020604012c02]⟩,⟨2,66383,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,55646,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04012f02]⟩,⟨2,80799,0x121001010011,[.raw 2 0x377ddf5 8 0x13302012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t576.length) := [(6140,0,0),(14472,0,1),(15505,0,2),(13901,0,3),(13805,0,4),(13851,0,5),(13618,0,6),(14212,0,7),(13900,0,8),(13175,0,9),(14733,0,10),(13268,0,11),(13199,0,12),(6724,1,1),(13293,1,2),(14222,1,3),(14210,1,4),(13804,1,5),(14058,1,6),(13920,1,7),(13807,1,8),(14120,1,9),(13745,1,10),(0x1e2ef6,1,11),(14163,1,12),(0x3d127,1,14),(0xa262e,1,17),(0x80937,1,46),(0x1f7512,1,47),(0x21cf63,1,49),(6149,2,2),(14026,2,3),(13928,2,4),(13853,2,5),(14269,2,6),(13951,2,7),(13842,2,8),(14537,2,9),(13538,2,10),(13809,2,11),(14396,2,12),(6680,3,3),(13730,3,4),(14062,3,5),(13819,3,6),(13897,3,7),(14051,3,8),(13905,3,9),(14010,3,10),(14321,3,11),(13580,3,12),(0xb3ab0,3,25),(0x332bf7,3,35),(0x1b394,3,43),(0x2c588,3,49),(6586,4,4),(14177,4,5),(13909,4,6),(14411,4,7),(14268,4,8),(13722,4,9),(14558,4,10),(13387,4,11),(13098,4,12),(6524,5,5),(14244,5,6),(14053,5,7),(13037,5,8),(14524,5,9),(14254,5,10),(13758,5,11),(14913,5,12),(6816,6,6),(13750,6,7),(14245,6,8),(13404,6,9),(13787,6,10),(14248,6,11),(13515,6,12),(52479,6,49),(6474,7,7),(14042,7,8),(14087,7,9),(12565,7,10),(15028,7,11),(14491,7,12),(6501,8,8),(14466,8,9),(14193,8,10),(13713,8,11),(14826,8,12),(6310,9,9),(14312,9,10),(14003,9,11),(12989,9,12),(0x1ce3f,9,25),(0x2bcf7,9,29),(36971,9,30),(0x10cf15,9,35),(0xb4e35,9,36),(0x25ba84,9,44),(0xa4ca0,9,45),(5928,10,10),(15317,10,11),(14718,10,12),(6333,11,11),(13761,11,12),(0xc6d80,11,45),(6199,12,12),(0xb22a9,13,50),(21672,14,29),(0x8233c,14,45),(0x1904f,14,51),(0x34e15,17,35),(0x72eec,18,35),(2315,18,43),(0x2c8a2,18,51),(0x50542,24,35),(0x4d9b1,24,45),(0x2d730,25,25),(0x1c13c,25,29),(28209,25,37),(5821,25,40),(0x4ac8a,25,44),(0x58382,25,45),(0x3ce69,25,46),(0x268ab,25,47),(0xa6114,25,51),(0xaf1f0,27,45),(0x46a2e,27,46),(0x24a82,29,29),(1101,29,40),(698,29,43),(0x3ab34,29,44),(0x25414,29,47),(0x7ede7,29,50),(0xcdad8,31,46),(77825,32,50),(87637,35,42),(0x28f184,35,44),(0x36c367,35,46),(0x53a23,35,47),(0x2b0a7,35,48),(0x7e568,35,49),(0xe989e,35,50),(24677,36,43),(34509,37,43),(65373,39,47),(916,40,43),(4021,40,44),(17033,40,51),(2427,43,44),(23801,43,45),(17814,43,49),(11981,43,51),(0x1618b9,44,44),(0x1e230,44,47),(0x5a17f,44,49),(0xf9d98,44,50),(40832,45,49),(0xc4ffe,45,50),(79560,46,50),(0xb22ba,47,50),(99519,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(370,![5,6,9,8,31,-9,-17,-29,-9,-40,-31,34,20]),(1310,![30,-12,-40,6,-21,14,4,18,14,-7,11,-12,-13]),(172,![8,10,6,-15,-4,38,-17,-27,38,-15,-40,38,-29]),(1092,![38,-10,-29,4,13,-13,12,-23,-13,36,-39,20,40]),(2943,![19,25,-3,-40,-6,-15,-1,3,-15,3,16,14,-11])]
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
theorem conclusion : AffineWireTree.Solves t576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N576

namespace W113Vega13.C08.N580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3431b0711ed8f1fe00612,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x60d2955b073f9a140d4e4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x28d5dd7a123cf9ed394ae,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x194fe8226ad72d1279be,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13202643101af2e082b032a501f0a1b28160a1002ac11]⟩,⟨2,0xb7895a3072c05d902e12,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020134020b020606]⟩,⟨2,0xc11f9cb603aa5458c290,0x10011200111,[.raw 2 0x3df5fd5 25 0x1435143414332832142c012b7823181f021e02152d15013102]⟩,⟨2,0x3d0bcabb62ba286572a64,0x120110000110,[.raw 2 0x37d7fd7 29 0x133027d351e3428310a30142c022b4623222006160e12020e46035519]⟩,⟨2,0x34bb4afb5a1a3c7597714,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020135020b04]⟩,⟨2,0x148b5ac3ff2f31f778242,0x2100100111100,[.raw 2 0x37df55f 8 0x130020b04013502]⟩,⟨2,0x45766dca91543c86d01dc,0x120100111100,[.raw 2 0x37df55f 30 0x5345f335f31042b5020021d021c021a26160410020f020e01cd19013502]⟩,⟨2,0x349232325dd01833bbf72,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x1ce9424b64e73b496a14e,0x1021001111001,[.raw 2 0x1f7d57d 29 0x7d351e3428310a30142c022b4623222006160e12020e46035519013302]⟩,⟨2,0x8e28ed58411aacf84076,0x1021011000011,[.raw 2 0x1f75ff5 30 0x1350205345f335f31042b5020021d021c021a26160410020f020e01cd19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t580.length) := [(0x62c9b7dce9db9bb4ad51c,1,26),(0x1957d9fb54164d0eb7456,1,38),(0x28fc6d85bc9b035ed6066,3,38),(0x36fa29e2d3aaebaa94cee,3,41),(0x14558ddbdf6ffab39551c,13,25),(0x1eb7ecd11a919c0377738,13,31),(0x862dd81ddf59190561d72,14,53),(0x88292ba11041165830eb0,15,46),(0x3ec4607bd6e6ca8fa48c,16,43),(0x2ac9b029edeefa36ba096,16,46),(0x2699330052fe475986ec2,16,48),(0x2699330052fe475986ec2,16,52),(0xa961d9a35f51aea56bac,17,25),(0xad78d13bd5eab5d71e588,17,49),(0x5662097a72d9189e9d2c6,18,49),(0xa70b36ec9b5b38b5ed840,19,49),(0x11ecfbd025d8c2cb3a2fa8,20,35),(0x1e45e794c794282f5745c,20,46),(0xedfc3ac553a9b294f95e,20,52),(0x2ea7217949ad6416f8958,21,29),(0x4486a8c0d8b23092ef9fc,21,46),(0xaa925d6568297d3239d0,22,22),(0xa4992341bf055d06b76e0,22,44),(0x4d58c1b287747117a96de,22,46),(0x2576f240fa621032a636,22,49),(0x6833472494490f5d75840,22,53),(0x1fa67014bbe5634737032,23,50),(0xe52f282f83b6fc1a4e3b4,24,45),(0x86667df3178c6c58e10c,25,25),(0x48ee61c82afba8d96c98,25,29),(0x17084fa2ace93f9244ccc,25,33),(0xe58df4fa73a65604cd0,25,38),(0x1ba860eb9153d5d99a0e94,26,35),(0x51e27a137318742c6f94e,27,53),(0x3e52a25450c1f389be426,28,45),(0x88ffe01e25cf0b499332,28,53),(0x19732e9cafda07fceeea4,29,30),(0x25c2b6b9811accb3f00f4,29,31),(0x1330cddffe20335a4d858,29,33),(0x72b414a6027932e617ae,29,43),(0xf6d1d5e5d646be9e040c,30,32),(0xc10c25b26fa0a969e74,30,33),(0x2de1358bf231e0e5b097c,30,46),(0x4828708cf67167513aad2,30,51),(0x2ca58dc7818fa904f4dae,30,52),(0x1094d8ee9218fe2d5ded8,31,32),(0x1ec79b9137416c38ff2a0,32,39),(0x14c628c66f42ef3d458fa,32,52),(0xfa4770d3e1c1225886fd4,33,35),(0x5dc3444ec2568dc04dd12,33,46),(0x17a662dfd6554d186ab08,35,38),(0x7d740a0ba2d503ec8736,35,40),(0x3e1fe62a12eadf95e4db4,35,41),(0x9bb03162dd2db19ad61a,35,43),(0xfcd0d84530b13b2dbd34,36,43),(0xa70dc4b6db58deff1bb,38,45),(0x1053faa9152e4574ca9ea,38,52),(0x838a51a1c05036ffce4d5,39,39),(0x1103ad0bae47b1f96c9da,39,43),(0xd2575db50e6d41ced0d,40,43),(0xc91ec96abfb2ab802697,40,44),(0x10a25659654f219cb2c3,40,52),(0x1139d72205c04968ed4e8,40,53),(0x166a78d7591f5bdc79aa,41,43),(0x108a828905f6ff6547d67,41,44),(0x135c390e07b8c26e1de87,41,46),(0x110ae4bc9fa7d5c797daa,41,52),(0x28177c7ad8a8ed7e084c,42,44),(0x92182759d3e5adc256f9,42,49),(0x1d6f57be147aebdeba7f6,42,50),(0x4531949881f75850afc6,42,51),(0x29045a262ee60974d058,42,53),(0xb11af4f1cafbc4f9bef,43,43),(0x918d42d33f28a3967a27,43,45),(0x919cda94fd06c51761e8,43,46),(0x7bddd4ef4d741c083d96,43,47),(0x242c83d97fdb80bc048df,43,49),(0x1746fbfe4b46dc3844814,43,53),(0xc4d91e0da6cd82438e60d,47,47)]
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
theorem conclusion : AffineWireTree.Solves t580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N580

namespace W113Vega13.C08.N581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x48e9dee89049bda0be,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3925636916dd016f2,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x2509a492ff1f2060,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020134020b020606]⟩,⟨2,0x8a50b2e22752e178c,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x13202643101af2e082b032a501f0a1b28160a1002ac11]⟩,⟨2,0x10cf18407467b04a14,0x1001201111000,[.raw 2 0x1f7d57f 11 0x12d02192e012b012a1907]⟩,⟨2,0x282bbc3aab93bebe8,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13202012c020b020306]⟩,⟨2,0x12e7f2784609c2ac90,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x219aeea8d4b0376328,0x100100111200,[.raw 2 0x37df57f 23 0x135020534052f052d0a2c021d0219060e0a060a030f13]⟩,⟨2,0x287fb56142acd885a8,0x100100121100,[.raw 2 0x37df75f 23 0x135020534052f052d0a2c021d0219060d0a060a030f13]⟩,⟨2,0x876144a767b368110,0x1001201111001,[.raw 2 0x1f7d57d 23 0x3a92d0b2b062a0a21321f0a173c163c1203c211013302]⟩,⟨2,0x1cf76bb0933247afae,0x110210000110,[.raw 2 0x35f7fd7 23 0x1330203a92d0b2b062a0a21321f0a173c163c1203c211]⟩,⟨2,0x12051055e468f02b1a,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t581.length) := [(0x4583cf948063e47058,1,13),(0x31eb6a02c92a3aad7c,3,40),(0x10e01777a6302cfc94,3,41),(0x52fb19ef65b795a8c,3,42),(0xa223e7ea42d24c2f4,3,43),(0x26effb43c80149d0f8,13,25),(0xc725edb0b1afda740,13,35),(0xf416e6a66e7a52cc,13,43),(0x1a4be6206801c9b500,13,46),(0x6b79ba40483a092ed4,13,51),(0x19be7eebda36d88bc0,13,52),(0x2f872ce306c0660ac,15,46),(0x38bfbaff6e156ca56c,16,44),(0x2bb076c886fec536e0,16,52),(0x9537aa254fa4f035ee,17,45),(0xc433fb18042ab8f3a,17,50),(0x18d0d3910fd98b149c,17,52),(0x31f28c98b7fbf08c94,17,53),(0x5679d807b29838f68,18,45),(0x2c7941d1fad5b1c310,19,49),(0xaa2144f64735120ec0,20,35),(0x331c75c0636ecbfb04,20,51),(0xd76089b6e58f86860,21,29),(0xa9457ac7b6f86ff5c8,21,35),(0x12a6569e10bdcb5810,22,29),(0x543fc7e64332ae4f90,22,44),(0x14c63d1626d2814850,22,49),(0x2beae4db6af2c1ce90,23,35),(0x348afde08ccb240590,24,35),(0x8784036a1226bfc00,25,25),(0x21d5085d6d09ed1d18,25,29),(0x23b0d54996b211b138,25,35),(0x13b377e1a65b6af50,25,43),(0x3d7b7d3ac9ce5b139c,25,46),(0xc51e235a08f4292bd4,25,47),(0x777104a469f6ef974,25,49),(0xc970d1100ccb8b7cb8,26,35),(0x729e86a5e035ced9e0,26,45),(0xee067c5ab9af1220c0,26,46),(0x2bb7be894591f5452c,26,51),(0x4b8622cb7d12cb1ac,27,50),(0x195cc826cbe7812118,28,29),(0x47961bc33e1ea28d48,28,44),(0x2035cbf983cf0b3c2c,28,45),(0x13adde42516d2d4510,29,30),(0x804084b83efdbd030,29,31),(0x368580496d9c3147c,29,40),(0x23f74508b08d82dec,29,42),(0x6b0b55465573c0a14,29,43),(0x5ac0ea5ebada0e35b8,29,47),(0x58ddeda7ba19492448,30,51),(0x7c60a0d140eb582610,32,46),(0x1e13f821b22d89526c,32,52),(0xd2e37a5c929b499420,33,35),(0x99945f48e82af0c7cc,33,46),(0x423576ff88fce6c918,33,51),(0xaab7d143b3515eac,34,44),(0x325a7000995939d88,35,38),(0x2380b89244ab558442,35,43),(0x15e0ab64deeba95b16,36,43),(0x1058d370201d1179e,38,46),(0x22fa2990e53f58a9c,38,52),(0xcbe8f3bf9efe00e,38,53),(0xb56a04c12ecdf95614,39,44),(0x1f030c003d9d274a,40,43),(0xd70973de729e4c7b8,40,44),(0x2fa12eff103c2e662,40,47),(0x4fdbe4b7d240bef20,41,44),(0xb43ea06590110702c,42,45),(0x3c0b95d6d5d9e171,43,43),(0x40f64b87bbe5a5e23,43,44),(0xc447f33456e7ca202,43,45),(0x52b076e6944c2fe9,43,46),(0x985401c040d3fe755,43,49),(0x16d6fed9d1ded3b8700,47,47),(0xc32c813a0d2f34200,48,52),(0xe794693d2beb041ca,49,49),(0x8c90d0909a4e3d77c,49,52),(0x23c9adb7b9a25463bc,50,52),(0x80ea95edc43a030b04,51,51)]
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
theorem conclusion : AffineWireTree.Solves t581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N581

namespace W113Vega13.C08.N583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25324,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502012d02]⟩,⟨2,11826,0x110012001111,[.raw 2 0x35f7f55 8 0x135020304013202]⟩,⟨2,0x47ed4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,5692,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x4a383,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020135020904]⟩,⟨2,46417,0x2101101110000,[.raw 2 0x375d5ff 10 0x132020b04012c020304]⟩,⟨2,6008,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020904]⟩,⟨2,0x258ca,0x110210000110,[.raw 2 0x35f7fd7 23 0x1330203a92d0b2b062a0a21321f0a173c163c1203c211]⟩,⟨2,25284,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t583.length) := [(2159,0,0),(1699,0,1),(2380,0,2),(2721,0,3),(2243,0,4),(3145,0,5),(3172,0,6),(2569,0,7),(3130,0,8),(3399,0,9),(2127,0,10),(3065,0,11),(2734,0,12),(1626,1,1),(3176,1,2),(2891,1,3),(3736,1,4),(2681,1,5),(2795,1,6),(2350,1,7),(2620,1,8),(2146,1,9),(3216,1,10),(3046,1,11),(3235,1,12),(0x166b69,1,13),(0x117190,1,49),(0xa36d3,1,50),(1360,2,2),(2916,2,3),(3197,2,4),(2823,2,5),(3156,2,6),(2736,2,7),(2823,2,8),(3158,2,9),(2601,2,10),(2676,2,11),(3550,2,12),(0x2a371f,2,45),(0x308b4e,2,46),(0x3ae32f,2,51),(1449,3,3),(2788,3,4),(2922,3,5),(2881,3,6),(2914,3,7),(2913,3,8),(2899,3,9),(2924,3,10),(2899,3,11),(2936,3,12),(0xb490c,3,22),(0x7ff50,3,37),(57886,3,40),(26153,3,42),(2053,4,4),(2317,4,5),(2441,4,6),(2810,4,7),(2354,4,8),(2022,4,9),(3544,4,10),(2556,4,11),(2469,4,12),(1606,5,5),(2927,5,6),(3133,5,7),(3228,5,8),(3088,5,9),(2252,5,10),(3367,5,11),(2600,5,12),(1169,6,6),(3295,6,7),(2918,6,8),(2627,6,9),(3551,6,10),(2837,6,11),(2080,6,12),(1141,7,7),(3112,7,8),(2893,7,9),(2266,7,10),(3435,7,11),(3446,7,12),(1627,8,8),(3090,8,9),(2251,8,10),(3377,8,11),(2592,8,12),(1180,9,9),(3378,9,10),(3324,9,11),(2150,9,12),(0x399c3f,9,44),(0x12ce72,9,45),(0x186f64,9,47),(0x1119d8,9,50),(1888,10,10),(1424,10,11),(4753,10,12),(1815,11,11),(2426,11,12),(939,12,12),(0x25ebe,13,39),(0x1fc1b,13,44),(8532,15,43),(47582,18,29),(0x56a7b,18,35),(16363,19,29),(1977,21,35),(21557,21,46),(0x223fe,22,35),(94451,23,35),(32607,25,29),(0x325af,25,39),(1831,25,43),(9807,25,46),(0xa88c8,25,47),(36253,25,48),(0x3961e,25,51),(31668,26,29),(0x1439d8,26,35),(0x55c77,26,46),(63489,27,29),(0x3b312,27,35),(0x6e02a,27,45),(55509,27,46),(50962,27,50),(0x38731,29,31),(0x113854,29,34),(0x8fee3,29,47),(0x285ed,31,45),(27743,31,49),(0xa4c5d,33,35),(75314,35,38),(0x1f761,35,42),(3033,35,43),(0x28a1e0,35,44),(0x1d139c,35,45),(0x4aa832,35,48),(38887,38,44),(35218,39,43),(0x146ab2,39,46),(0x99e12,39,52),(2914,43,43),(89514,43,44),(0x29cbe,43,45),(4393,43,47),(40348,43,48),(52211,43,49),(17325,43,51),(49450,43,52),(0x117940,44,44),(0x1064b0,44,47),(0xc32ae,44,53),(0x251205,45,48),(0xc71e1,46,47),(0x3a0ffe,46,48),(0xe2314,46,53),(0x11e5f8,47,47),(0x2b8b2,47,52),(10944,47,53),(0x34a0b,48,49),(0x1193d9,48,50),(47095,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3009,![4,-1,-2,0,-4,3,-1,0,3,0,-3,3,0]),(32,![1,-25,7,0,-9,-3,24,-32,-3,-40,10,20,14]),(102,![34,-20,-8,0,-32,-8,12,2,-8,21,39,-40,18]),(2024,![7,1,16,0,-12,0,-24,14,0,-23,30,6,-40]),(305,![34,-26,-9,0,-34,21,3,9,21,16,-40,28,-19]),(169,![32,27,-8,0,-21,-9,4,39,-9,26,11,-40,-3])]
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
theorem conclusion : AffineWireTree.Solves t583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N583

namespace W113Vega13.C08.N584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8537508055700d90,0x1001200111000,[.raw 2 0x1f7f57f 28 0x1350201af331932072b0c2a052632210a20018c1f3c190a0e03f415]⟩,⟨2,0x29027475a02131bec,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x662c3ecf67c86f614,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x58dae0d749e48524,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xd1b345de29138a80,0x110011020111,[.raw 2 0x35f5fd5 29 0x193301c82e0b2b01260a215a20141e0a1a5a19640e0a0d029317013502]⟩,⟨2,0x56d8cd9a12a77f20,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013502]⟩,⟨2,0x1cc4198e9e254f3e8,0x110211000111,[.raw 2 0x35f5fd5 28 0x1af331932072b0c2a052632210a20018c1f3c190a0e03f415013502]⟩,⟨2,0x7f88c1a85bdea3988,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020904]⟩,⟨2,0x15cc2a98aec4b7fe4,0x110210001111,[.raw 2 0x35f7f55 23 0x643101af2e082b032a501f0a1b28160a1002ac11013202]⟩,⟨2,0x27d836972b6f08440,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x1935012b012a1907012e020604]⟩,⟨2,0x2a1ae169fb451e1c4,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t584.length) := [(0xcaa055087d37805c,1,41),(0x203bb7216ad547350,3,40),(0xb786ab5b237f354c,3,41),(0x16beef1bc176c282c,6,40),(0x4da9702220ac61b10,13,22),(0x22adff87b7df4a558,13,25),(0x34342a05cfc037be0,14,14),(0x154cd7b52525a7c40,14,29),(0x24618fd10d793d7a80,14,35),(0x35401b44dcde236a0,14,52),(0x5e5333cd35f01788,17,18),(0x4bada1ec747aa2c8,17,19),(0x503b769e600592a30,17,49),(0x10a3b23e54bdb140fc,17,53),(0xd57eb2391b316388,18,18),(0x411843bd86a17238,19,19),(0x9150277bd2937518,19,53),(0x96241fc8b3ba37648,20,35),(0x29c547612051b28,20,43),(0x2ae7596c2d977e918,20,46),(0x4ee0d2b67e158e8e0,20,47),(0x25541d32326e14118,20,51),(0x45bfb2aca22413418,21,29),(0xae5f3eaf955a3023c,22,44),(0xb1b5c1ae93c90a48,23,25),(0x4de124aec7847c080,24,25),(0x6aed99fb4c83df44,24,39),(0x913c875ad8d48e,24,43),(0x63fd554a87b06ad7c,24,47),(0x9eb1ac264ca2a818,25,26),(0xe761027546628f70,25,29),(0x1e3d7438f8927b708,25,30),(0x116ffa40184250d50,25,31),(0x54718b64c1250e370,25,33),(0xa1d12a968d709c4,25,38),(0x3dd9e60366751ec8,25,40),(0x1679153e24277f9508,26,35),(0x18468dff1a3a31bec,26,46),(0x45e8a92a53b4a4c18,26,49),(0x2427286252ff66698,26,52),(0x1bf520571c585f8a,27,43),(0x60f3657b08139574,29,38),(0x17234d0bba3d0e58,29,40),(0x17234d0bba3d0e58,29,42),(0x1307e4603ef60be7a,29,43),(0xef31a62b4697d130,30,31),(0x4ebebca555956c1b0,30,33),(0x4f5b5807d7c380160,30,46),(0x7811b2c53256113ac,30,51),(0x9d9f5766ff172154,31,43),(0xbf2f2fb766bb9de98,33,35),(0x12852dc1c4a60703f4,33,46),(0xaf375a065412598,35,38),(0x22e531582e252b554,35,40),(0x32ed40361a57b2018,35,41),(0x963ef09bb62a9078,35,42),(0xb8883d16429851c6,38,44),(0xbfdc2ca6b249fa30,38,46),(0x144b62389413c322,38,47),(0x6aa8ebf43973d2e6,38,51),(0x11278737f327b844,38,53),(0x6a3ce14eef00156f0,39,39),(0x128f25d62b118c6c,40,43),(0x73b0813aa33147b8,40,44),(0x997243ad6ea53f4,41,43),(0x1960df3d7a6eae6bc,41,46),(0x54bb87bc5904973,42,43),(0x555c34c336c89378,42,50),(0x7f2ad30db9f5b132,42,51),(0x1aaaebc94deb215bc,42,53),(0x18eac7be28ba606d2,43,44),(0x16f5afdca396ed373,43,46),(0x351d099b183ab0b,43,51),(0x1769bc363c010205c,43,52),(0x407d126c7c7dffa97,43,53),(0xa1fc1035a3dc03368,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N584

namespace W113Vega13.C08.N586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x30d30,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13402012c020b020606]⟩,⟨2,0x8cc9d,0x1001200111000,[.raw 2 0x1f7f57f 29 0x13402192e082b022a012602de240a210a1f461e461b0a19460e039017]⟩,⟨2,68393,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,317,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,89743,0x1001201111000,[.raw 2 0x1f7d57f 11 0x12d02192e012b012a1907]⟩,⟨2,50765,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13302012e02]⟩,⟨2,14129,0x120110001110,[.raw 2 0x37d7f57 36 0x12e02323401af33019632322f02932c012b0228042602de231420501d1e1c1e0e02c51b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t586.length) := [(6023,0,0),(12968,0,1),(14558,0,2),(14504,0,3),(14175,0,4),(12425,0,5),(12908,0,6),(12721,0,7),(12499,0,8),(13404,0,9),(12927,0,10),(13217,0,11),(13058,0,12),(6592,1,1),(12602,1,2),(12508,1,3),(12249,1,4),(13526,1,5),(12906,1,6),(13357,1,7),(13448,1,8),(13642,1,9),(13527,1,10),(13259,1,11),(12970,1,12),(0x5ba52,1,13),(0x880c51,1,35),(5471,2,2),(13094,2,3),(11606,2,4),(14168,2,5),(13577,2,6),(13787,2,7),(14138,2,8),(11409,2,9),(13031,2,10),(12124,2,11),(12669,2,12),(6695,3,3),(14424,3,4),(12855,3,5),(13879,3,6),(13471,3,7),(12840,3,8),(11946,3,9),(12431,3,10),(12128,3,11),(13181,3,12),(0x8a35b,3,36),(88786,3,40),(0x339833,3,48),(6458,4,4),(13391,4,5),(12893,4,6),(13093,4,7),(13508,4,8),(11179,4,9),(12814,4,10),(12178,4,11),(12180,4,12),(0x4b070b,4,35),(6413,5,5),(13346,5,6),(13144,5,7),(12802,5,8),(13975,5,9),(13212,5,10),(13501,5,11),(13557,5,12),(7156,6,6),(13890,6,7),(13304,6,8),(12351,6,9),(12865,6,10),(12559,6,11),(13621,6,12),(0x1386045,6,36),(6615,7,7),(13108,7,8),(12702,7,9),(12796,7,10),(13151,7,11),(13886,7,12),(6389,8,8),(13972,8,9),(13192,8,10),(13482,8,11),(13564,8,12),(6604,9,9),(13625,9,10),(13765,9,11),(12851,9,12),(0x91a89,9,13),(0x267637,9,35),(0x637f6d,9,50),(6632,10,10),(13698,10,11),(13357,10,12),(0x88ef8a,10,35),(6737,11,11),(12806,11,12),(0x2c8718,11,52),(6556,12,12),(0x397ae1,12,35),(0x6117cd,12,52),(24928,13,14),(53114,13,29),(26449,13,33),(0x57a52,13,44),(0x96b4f,13,51),(0xf7d4f,14,35),(96995,14,44),(22269,15,43),(0x1a3c0,15,52),(0x121631,16,46),(54098,16,52),(63679,17,29),(0x1d76a0,17,35),(80201,17,44),(0x3322d,18,50),(29690,19,43),(0xbc6cf,19,46),(0x2f89f,19,52),(0x4d5a0,20,35),(0x348af,21,46),(0x1d42c2,23,35),(0xc625b,23,46),(9650,24,43),(0x36321,24,44),(42141,24,50),(19748,25,32),(745,25,38),(5504,25,44),(0xb8245,25,45),(0x2fa1e,25,46),(17581,25,48),(12818,25,50),(0x32075,26,50),(0x42aec,27,35),(25997,27,43),(0x6d331,27,46),(0x1b3f6c,27,50),(195,28,43),(15158,29,32),(4529,29,38),(98657,29,48),(24276,29,49),(8095,30,43),(58649,31,43),(0x39a88,31,46),(0x5f854,32,36),(0xbc16f,32,46),(0x2663c,32,52),(0x1dda5,34,43),(0x11d589,34,50),(0x491e7,35,42),(3537,36,43),(98144,39,43),(0x25aa5d,39,46),(2022,41,43),(829,42,43),(90797,42,46),(0x2544c,44,51),(0x31b45f,44,52),(0x9d7c2,45,48),(0xfd9bd,47,50),(0x13ef6f,48,51),(0x34025,48,52),(0x1a72cf,49,52),(0x320504,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(382,![21,5,-39,0,-36,21,0,-11,21,-40,-7,-2,0]),(2940,![0,4,2,0,1,0,0,-4,0,-2,-4,4,3]),(247,![18,-15,-40,0,-30,18,0,20,18,-13,9,-20,-21]),(1020,![27,10,-18,-1,-40,27,-1,-12,27,-14,-7,-27,-28]),(33,![1,-15,18,40,9,1,40,24,1,-39,-16,-28,12])]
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
theorem conclusion : AffineWireTree.Solves t586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N586

namespace W113Vega13.C08.N587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1cdfb,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402012d02]⟩,⟨2,0x40f57,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c0201340131012d06]⟩,⟨2,0x4def9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020134020904]⟩,⟨2,20994,0x2101101110000,[.raw 2 0x375d5ff 12 0x1340132013106012c020304]⟩,⟨2,23514,0x2101101111000,[.raw 2 0x375d57f 10 0x1340131012d06012c02]⟩,⟨2,60552,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401340132013106]⟩,⟨2,24322,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x1330201340132012e022208]⟩,⟨2,2097,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13302012e02]⟩,⟨2,0x1a9be,0x110110002110,[.raw 2 0x35d7fd7 6 0x12e02013302]⟩,⟨2,55969,0x110112000110,[.raw 2 0x35d7fd7 10 0x1340132012e06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t587.length) := [(982,0,0),(2858,0,1),(3179,0,2),(2800,0,3),(717,0,4),(2927,0,5),(2938,0,6),(3240,0,7),(2860,0,8),(3242,0,9),(3557,0,10),(2072,0,11),(2382,0,12),(1185,1,1),(2352,1,2),(2415,1,3),(3717,1,4),(2634,1,5),(2280,1,6),(1849,1,7),(2666,1,8),(2112,1,9),(1649,1,10),(3708,1,11),(2497,1,12),(0x88c5c,1,13),(52075,1,29),(82824,1,40),(0x20998,1,50),(1287,2,2),(2392,2,3),(3581,2,4),(2149,2,5),(2442,2,6),(2235,2,7),(2206,2,8),(2068,2,9),(2583,2,10),(2314,2,11),(2740,2,12),(0x70faaa,2,35),(0x7c1c2b,2,46),(0x53bd38,2,50),(1308,3,3),(2824,3,4),(2558,3,5),(2585,3,6),(2601,3,7),(2600,3,8),(2595,3,9),(2610,3,10),(2615,3,11),(2572,3,12),(0xdce04,3,44),(1255,4,4),(2723,4,5),(2607,4,6),(2134,4,7),(2709,4,8),(2109,4,9),(1874,4,10),(3627,4,11),(3314,4,12),(1342,5,5),(2614,5,6),(2892,5,7),(2697,5,8),(2901,5,9),(2419,5,10),(2525,5,11),(2465,5,12),(1374,6,6),(2647,6,7),(2584,6,8),(2632,6,9),(2803,6,10),(2394,6,11),(2557,6,12),(1314,7,7),(2867,7,8),(3018,7,9),(2948,7,10),(2763,7,11),(1971,7,12),(1345,8,8),(2859,8,9),(2389,8,10),(2511,8,11),(2491,8,12),(1663,9,9),(2892,9,10),(2495,9,11),(2044,9,12),(35187,9,25),(0x399d1a,9,44),(0x20dd8,9,49),(2042,10,10),(1351,10,11),(2270,10,12),(23199,10,43),(1482,11,11),(3137,11,12),(0x2da266,11,51),(1518,12,12),(0x549d2,13,39),(9190,13,44),(8325,13,48),(0x2187f,13,51),(23834,14,44),(0x4c8a8,15,46),(0xad8ea,16,35),(0x73ccd,20,35),(44787,21,46),(98340,22,35),(0x4f20a,22,46),(0x87263,23,35),(0x33d49,23,46),(90280,24,44),(0x2b278,25,39),(0x2729d,25,47),(0x22ee0,25,48),(26751,26,29),(0x79152,26,35),(0x5fa3a,26,45),(48507,27,29),(0x2ed32,29,31),(0xfd2e0,29,34),(0x20ac7,29,39),(133,29,43),(0x30571,29,48),(1034,32,43),(0x6b127,33,35),(0x304ac,33,46),(0xd7d2e,35,39),(25202,35,42),(0x24120,35,43),(0x3e3028,35,44),(0x1aeb94,35,48),(69906,36,43),(0x5c90d,37,51),(31375,38,44),(10469,39,40),(0x15804a,39,46),(0x7980e,39,50),(1542,40,43),(29848,40,51),(9085,42,46),(3174,43,43),(0x23e2e,43,44),(0x22cf1,43,45),(88104,43,46),(27094,43,47),(37713,43,49),(38680,43,50),(0x12b95f,44,44),(0x15bf52,44,46),(15977,44,47),(0xa4933,44,52),(0x18e5fc,45,48),(76084,45,52),(0x6a1c8,46,47),(0x187a48,46,48),(0x6eab6,47,47),(0x62b83,47,49),(74539,48,50),(0x187ec,49,51),(0x26686,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31,![18,-20,4,0,-20,-8,0,11,-8,12,40,-33,-7]),(49,![21,-3,-28,0,-26,19,-5,26,19,40,-6,6,-33]),(137,![2,21,-1,0,-5,-10,4,26,-10,6,12,-40,10]),(694,![14,-14,-16,0,-18,20,8,2,20,21,-15,29,-40]),(2158,![20,-9,-2,0,-30,0,15,20,0,7,33,-40,-9])]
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
theorem conclusion : AffineWireTree.Solves t587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N587

namespace W113Vega13.C08.N588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x64c06,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4a3b5,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020131020b020906]⟩,⟨2,16943,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,3340,0x110010201110,[.raw 2 0x35f7f57 13 0x12e022304192d012b012a1907]⟩,⟨2,0x4034a,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t588.length) := [(2279,0,0),(3709,0,1),(3263,0,2),(3432,0,3),(4570,0,4),(2942,0,5),(3236,0,6),(3411,0,7),(2926,0,8),(2978,0,9),(3036,0,10),(2830,0,11),(2882,0,12),(2940,1,1),(3425,1,2),(4754,1,3),(3815,1,4),(1832,1,5),(4851,1,6),(3286,1,7),(1826,1,8),(3131,1,9),(2773,1,10),(4095,1,11),(5341,1,12),(0x28091,1,13),(43716,1,38),(46741,1,40),(1969,2,2),(2852,2,3),(4055,2,4),(3714,2,5),(2903,2,6),(2807,2,7),(3704,2,8),(3260,2,9),(3270,2,10),(3850,2,11),(3720,2,12),(2780,3,3),(3616,3,4),(2414,3,5),(4810,3,6),(3847,3,7),(2357,3,8),(3047,3,9),(2443,3,10),(4767,3,11),(4682,3,12),(79816,3,34),(0x237490,3,37),(21789,3,40),(58926,3,41),(2487,4,4),(2847,4,5),(2728,4,6),(2193,4,7),(2753,4,8),(2784,4,9),(2314,4,10),(4238,4,11),(3834,4,12),(0x10fa07,4,46),(2429,5,5),(2476,5,6),(3659,5,7),(4895,5,8),(4056,5,9),(4596,5,10),(2838,5,11),(2395,5,12),(2736,6,6),(4386,6,7),(2525,6,8),(3716,6,9),(3176,6,10),(3814,6,11),(4381,6,12),(2413,7,7),(3683,7,8),(4138,7,9),(4238,7,10),(2632,7,11),(2937,7,12),(2476,8,8),(4097,8,9),(4645,8,10),(2909,8,11),(2429,8,12),(1809,9,9),(3946,9,10),(3110,9,11),(3069,9,12),(0x1bb31,9,37),(0x37aa08,9,44),(2659,10,10),(1690,10,11),(2673,10,12),(3198,11,11),(4711,11,12),(2632,12,12),(0x6ee22d,12,35),(67165,13,34),(0x24da8,13,44),(0x3d26e,13,48),(0x202da,14,45),(21160,15,46),(94,16,35),(0x15466c,17,45),(0x82264,19,35),(0x2ea85,20,46),(0xde3ce,21,35),(69338,21,46),(6464,22,29),(88952,22,37),(7358,22,40),(0x582ce,23,35),(0x72a05,24,35),(0x37ef9,24,44),(0xab405,24,45),(26735,25,29),(0x1905f,25,35),(0x6148d,25,45),(0xb333d,25,46),(28377,25,48),(0x109766,26,35),(86574,26,45),(0x131359,26,46),(45655,27,29),(0x602b4,27,45),(0x1edd1,29,31),(0x1a0d3f,29,34),(788,29,40),(5412,29,42),(0x25a1a,29,44),(48909,29,47),(0x92769,29,49),(0x2f85d,30,46),(66538,32,34),(0x1af2a,32,46),(0x7044d,33,46),(38513,34,38),(70320,35,43),(0x149233,35,44),(0x24f31d,35,48),(0x35c2eb,35,49),(4130,36,43),(0x510dd,36,48),(36608,37,47),(0x420b3,37,49),(21903,38,44),(62665,38,46),(21724,38,49),(1834,40,43),(6743,40,48),(28770,40,49),(1340,43,43),(90465,43,44),(0x381dc,43,45),(11486,43,48),(0x119db8,44,44),(0x141c22,44,45),(0xeee00,44,46),(46133,44,47),(0x1f18ef,44,49),(0x197f7f,45,49),(0x10f04d,46,48),(0x1a2570,46,49),(0xa7a39,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3,![1,-1,1,-8,24,9,-14,-20,9,-40,-35,39,6]),(654,![32,-11,-10,33,-40,-8,24,11,-8,23,-6,24,0]),(676,![2,-7,4,11,15,3,-15,-25,3,-12,-20,40,12]),(195,![5,-40,-4,-11,-6,23,-11,5,23,-1,1,4,-30]),(641,![38,-8,-35,39,39,-1,-40,3,-1,-32,9,-15,-12]),(469,![21,-10,-25,26,-40,-5,29,34,-5,30,24,-24,-14]),(142,![13,-37,-2,2,-8,11,-10,10,11,13,-32,40,-27]),(106,![10,29,-8,40,4,-30,33,1,-30,-9,-35,37,24])]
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
theorem conclusion : AffineWireTree.Solves t588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N588

namespace W113Vega13.C08.N591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x37a45158b43d1a41e0132,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013102]⟩,⟨2,0x114f42f7d87790d2aa002,0x2011011000011,[.raw 2 0x3d75ff5 10 0x130012d012c06013102]⟩,⟨2,0x4d7f641e88f2b6ca135c8,0x2100100111100,[.raw 2 0x37df55f 10 0x131020130012d012c06]⟩,⟨2,0x47233f9baf7dea82266f8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013002]⟩,⟨2,0x29ef8142313ad1c9e9852,0x111011000012,[.raw 2 0x3575ff7 15 0x1300219321931192d012b012a190b]⟩,⟨2,0x2c9e05c2e336821722f9c,0x1000100111102,[.raw 2 0x1fdf55f 15 0x19321931192d012b012a190b013002]⟩,⟨2,0x10e65f5357eb33d27ee97c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c0201310130012d06]⟩,⟨2,0xc9070809c0a83ff7c9ae,0x110010001112,[.raw 2 0x35f7f57 15 0x1320131013006192d012b012a1907]⟩,⟨2,0x26f58926e1ab5ec943626,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x5971f8c97f312fa3ab318,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x3f3390e471abd0338d014,0x110010201110,[.raw 2 0x35f7f57 13 0x12e022304192d012b012a1907]⟩,⟨2,0x23f92b92415fa44e3732a,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t591.length) := [(0x3dfab1d443676221f4898,13,25),(0x2a9e0230f455784b26350,13,29),(0x11f40ce84af435e9616396,13,44),(0x15c8cda9628b09b3f061bc,13,50),(0x212db4391ea59fe0a37fc,16,32),(0xa9221e954996afae1f3c0,16,35),(0xca5742d39ca177ec01fce,16,49),(0x2f0ab3dfbc28e2f7006e0,17,34),(0x1d93115195de467a5a6d4,17,35),(0x21d7028fdb0058fe9c9b64,17,45),(0x376983168b58a2d1f011c,18,18),(0x3d867dc270252e7191e86,18,45),(0xce6f0bec1310a337ca06,18,49),(0x63652baff6047f7973568,19,34),(0x7156628662f81170767e0,19,49),(0x1b15f34b39f24204ea0c4,20,24),(0xd8e0c2f0c19927109ed68,20,25),(0x384f421e221c3a462bfb0,20,30),(0xa26238fe02215d490c99e,20,44),(0x7e99aab30deb29b0a95f8,20,46),(0xa3939b72b2258a544e736,20,47),(0x8bbf50c361c17a581fc20,20,50),(0x7b06405e9c0012fc19476,21,44),(0x248725d25ccc37292bade,21,45),(0xfac94e409d5cfc3d72614,22,44),(0xbda02e879828339fa6fc0,23,35),(0x1082c738f3cdf0c33fb5ca,23,45),(0x6ac8e6f4070e6c8955e0a,24,48),(0xe5cd0ad49531ddc40a7c,25,25),(0x2b961f80317d161d82968,25,29),(0x17efc365b6f4c4f8589064,25,35),(0xcdf88a33612827e05f8a,25,38),(0x83b3f0e4b897989e7a78,25,45),(0x5dd869bf4e40eade429de,25,50),(0xef4b6890fc9e0c6d8aea0,26,35),(0x55136c1d9467e1de7a81a,26,45),(0x1e7da11d6d373714445792,26,46),(0x42768d3640a3cda5dfda8,27,29),(0x7490e97853bf46fc82272,27,46),(0x8ab01a57227315cb55e74,29,30),(0x1272e812096b84166bba0,29,31),(0x883b8affdec66ae45b66,29,38),(0x2e658842dfbd97d715a2,29,41),(0x2c7130b9089317c0fc4e,29,43),(0xaedcfe3a825a37cfd88b2,30,45),(0xbe11710201c52896837a2,30,46),(0x6845f50b229263fa8b850,30,50),(0x8299832ac54cbea66dde4,31,45),(0x1d394ed2e829f84141eec,32,32),(0x2798e9c8652bd6e1e4ae2e,32,44),(0x3e488005f6050bb180833c,33,35),(0x25e5129abff5d29b91f772,33,46),(0x6e13bed8cf441460b91d0,34,43),(0x1b6875a4ea47f05ecc5dc,34,49),(0x319f989cdb7d67f7f602c,35,38),(0x31517beb224d29c6c6aa4,35,41),(0x9c7059f945bacf13e1bc,35,42),(0x71896cf7ecfedd45b5dc4,36,43),(0x149ba891fe20a62ecf7f,38,44),(0x2e36fbaea0e22f718dfad,38,45),(0x2dd2a2ee8d9fdfdaa2f6b,38,46),(0x26d17d86b26b0d3df0d2,38,48),(0x14e1c35be7b48185c42bc,38,50),(0x50e869a4b6f6ae050ad31,39,47),(0x9dff0f7d6ba19cb6477,40,43),(0x306e95e9310f239ecc3b0,40,50),(0x7385ab744f782ebc9be,41,43),(0x19ea9baa1d1a154f1d06b,41,44),(0x34656190a4cd2b4e5cf0e,41,46),(0x39dfd6076acc4a9e6fa74,42,45),(0x55abfb6ea653e2b8ae8c,42,47),(0x1ee6615a1a6a6b7e36d4,43,43),(0x2f4d538e06355fab73c95,43,44),(0xc678e39d379b7855e837b,43,45),(0x1cff6d459c99974a3cd84,43,46),(0x6c45d0d9ce3257a414c9f,43,48),(0x460b55c1b87d17ab97ba1,44,44),(0x20fc8a1c3716697e233dba,44,50),(0x2142896f77e37118c05067,47,47),(0x2517424890a9132cbfd98f,49,49)]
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
theorem conclusion : AffineWireTree.Solves t591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N591

namespace W113Vega13.C08.N595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8c969ae16df1d1e8,0x111012000011,[.raw 2 0x3577ff5 10 0x1300201350131012d06]⟩,⟨2,0x3c6acc4445227cac44,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020132020304]⟩,⟨2,0x19d35baa71bcf13e54,0x110012000111,[.raw 2 0x35f7fd5 8 0x135020b04012d02]⟩,⟨2,0x649548857776fc020,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x12c021933193232304b2e642d012b0126642332221420141d0a1c32097d1b]⟩,⟨2,0x34019130d46af39644,0x2100100111100,[.raw 2 0x37df55f 10 0x131020130012d012c06]⟩,⟨2,0xda4f33ff52edff29c,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x11074dec0adf0eda58,0x1100100111200,[.raw 2 0x17df57f 8 0x131020135020904]⟩,⟨2,0xeb617f4db8f464308,0x111021000011,[.raw 2 0x357dff5 19 0x1300205330531052e0a240220041904180f0f]⟩,⟨2,0x861d00837e6cf408,0x2011011000011,[.raw 2 0x3d75ff5 10 0x130012d012c06013102]⟩,⟨2,0x1a8362f8a9f9cb7220,0x1020010101110,[.raw 2 0x1ff7757 34 0x12e012d012c0223080196330196327d307d2f062b0126781d0a1c0a1b321102c515]⟩,⟨2,0x2f9f85695aacee1f0,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1350134013106013002]⟩,⟨2,0xac28d1c5e9ee2cd4,0x2010010001111,[.raw 2 0x3df7f55 8 0x12c020304013202]⟩,⟨2,0x169dbe2ea3a5433a0c,0x120110001110,[.raw 2 0x37d7f57 40 0x12e0208813305ee3201e12f07e82d03db2c152b01290a2613c4230a2004d81d01d2150a140bf51b]⟩,⟨2,0x1288f83812bd72b294,0x121101010001,[.raw 2 0x375ddfd 34 0x196330196327d307d2f062b0126781d0a1c0a1b321102c515012e012d012c022308]⟩,⟨2,0x7016d3480a311cc40,0x1021001110001,[.raw 2 0x1f7d5fd 40 0x8813305ee3201e12f07e82d03db2c152b01290a2613c4230a2004d81d01d2150a140bf51b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t595.length) := [(0x392799e5664b460190,1,13),(0x96c6f4596bcb6da8c0,1,32),(0x166fb4db6bbb5b1188,1,40),(0x16473fd88c8cb048834,1,49),(0x164f417caa66473f68,3,40),(0x76e272bceed3e5cc70,9,48),(0x4b58e7ba8e19b18f94,13,53),(0x238719194758c3f510,15,46),(0x5ac3915d0adec3e3d0,16,35),(0x8e637b982699fad00,16,43),(0x2ec5a1c908568b548,17,25),(0x724679d876ca914c8,20,25),(0x26b68ddde58365a818,20,35),(0x1dbf210a4fae815f14,20,44),(0x2d03e263254ae1083a,20,53),(0xb961d8ef639e8c7f68,21,35),(0x84018658368c25540,21,45),(0x481f15a8116742610,21,53),(0x166002b33e091f0810,22,25),(0x324c85f721d8c3684c,22,44),(0x92d1f911c0c6e3c0e6,22,45),(0x5b95aea7c515375f60,22,48),(0xda997c036818deab60,23,35),(0x326362343801b1f21e,23,45),(0x90efdc8c32c0622f0,24,24),(0x9e02586081474bfb0,24,25),(0x172d7af45b48ffaee0,24,29),(0x7a252be7eb3c0a7c8,24,35),(0x43e57a5900884cc40,25,26),(0x7307f771160783eaf4,25,44),(0x6bf9989b85d73ca73e,25,45),(0x8b23561b3b7deb072,25,53),(0x123adf93925dec9a28,26,35),(0xa11c1bbcf3a523b9e4,26,46),(0xbf6fa93fc87413dbc,26,50),(0x16f81866f8c6f2d6fc,28,46),(0x153219646b5b51460,29,43),(0x1d7b6621d187faf7e8,29,47),(0x1bdcf7a1bd4d51c344,29,48),(0x4619a4c462f7cd6aae,29,53),(0x195c9b96fb6a05c27a,30,45),(0x24e1011f1b0400d198,31,35),(0x124d408314b5eba8d8,33,35),(0x71b9d3dfff46cfbfdc,33,46),(0x153647db5c303ac488,34,43),(0xb85b0b97ec4cf0bdc,35,42),(0x21d39a3e1a851637964,35,44),(0x205b1a22e2970b518,36,43),(0x9bbbc9f10e5d09b5e0,36,49),(0x20c4c0f168020b66a,38,46),(0xd3c822f59302aee8,38,53),(0x12effb34dbf3fdfad98,39,44),(0x8dcbd856ecd29330,40,43),(0x2f9a3fb9213dbe2f0,40,45),(0x708dd62f88f1dae0c,40,46),(0x4907554510914c577,40,53),(0x425f0ab5477b2856,41,43),(0x2779d1ac5686bd83e,41,46),(0x5087d651a36e03fe5,41,53),(0xc245fdd516d527881,42,45),(0x17b847a6271964f8fe,42,46),(0xe9391d1c78ad020c,43,43),(0x1d211b6c25c216dd36,43,45),(0x161627caeeee546b8,43,46),(0x206ac09e0514ace722,43,48),(0x11251621302082c2c,43,51),(0x700e0f53075199b4,43,52),(0xd6b1fdcbb5bc6334c6,44,44),(0xb6f9d8e07ef2205c2,44,47),(0x687634d65c147ab52,44,51),(0x4e713179e2ac854ce3,45,47),(0x12340665394362603a2,47,47),(0xb616a251947997a89b,48,53),(0x3e572dfcd7f737350e,49,49),(0x8a0d86128d7ef6b440,50,52),(0x9726fc0830f8d76de2,51,51),(0x37ec03d119680c3a35,53,53)]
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
theorem conclusion : AffineWireTree.Solves t595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N595

namespace W113Vega13.C08.N596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x36fb4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013002]⟩,⟨2,47673,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013102]⟩,⟨2,0x33b29,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020132020304]⟩,⟨2,3433,0x1020010000111,[.raw 2 0x1ff7fd5 34 0x12c0202c53504f13002c52d0b2b192701260284200a1d141c0a1a78140a0d05bc19]⟩,⟨2,43748,0x2100100111100,[.raw 2 0x37df55f 10 0x131020130012d012c06]⟩,⟨2,0x388d9,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,11293,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5330531052e0a240220041904180f0f013002]⟩,⟨2,6791,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,7621,0x120110001110,[.raw 2 0x37d7f57 40 0x12e0208813305ee3201e12f07e82d03db2c152b01290a2613c4230a2004d81d01d2150a140bf51b]⟩,⟨2,51085,0x1020010101110,[.raw 2 0x1ff7757 34 0x12e012d012c0223080196330196327d307d2f062b0126781d0a1c0a1b321102c515]⟩,⟨2,60586,0x121101010001,[.raw 2 0x375ddfd 34 0x196330196327d307d2f062b0126781d0a1c0a1b321102c515012e012d012c022308]⟩,⟨2,28532,0x1001021110001,[.raw 2 0x1f7d5fd 31 0x1af3301963201af3001af2f082b012a022601a0190a124611039015012e02]⟩,⟨2,70641,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t596.length) := [(1505,0,0),(3046,0,1),(3452,0,2),(3685,0,3),(2494,0,4),(2920,0,5),(3514,0,6),(3584,0,7),(2888,0,8),(3531,0,9),(3523,0,10),(2833,0,11),(2411,0,12),(1872,1,1),(3106,1,2),(2873,1,3),(3382,1,4),(3321,1,5),(3526,1,6),(2768,1,7),(3343,1,8),(2891,1,9),(3241,1,10),(3173,1,11),(3361,1,12),(68259,1,43),(0xd117b,1,45),(0x6b1340,1,48),(0x46ef86,1,50),(1618,2,2),(2915,2,3),(3996,2,4),(3354,2,5),(2466,2,6),(2580,2,7),(3358,2,8),(2585,2,9),(2584,2,10),(3240,2,11),(3844,2,12),(0x29a46,2,25),(0x893ee,2,29),(0x18acad,2,45),(0x18cf72,2,48),(0x4ad4d,2,53),(1142,3,3),(3629,3,4),(3430,3,5),(3235,3,6),(3137,3,7),(3444,3,8),(2906,3,9),(3359,3,10),(2631,3,11),(2439,3,12),(0x322e56,3,36),(0x37cc8,3,43),(0x403491,3,44),(0x24d2bf,3,53),(1562,4,4),(3485,4,5),(2734,4,6),(2702,4,7),(3435,4,8),(2637,4,9),(2789,4,10),(3027,4,11),(3631,4,12),(1642,5,5),(2607,5,6),(2818,5,7),(3257,5,8),(2870,5,9),(2628,5,10),(3618,5,11),(4259,5,12),(2227,6,6),(3690,6,7),(2602,6,8),(3934,6,9),(3935,6,10),(3241,6,11),(2287,6,12),(1928,7,7),(2816,7,8),(3991,7,9),(3657,7,10),(3169,7,11),(2431,7,12),(1651,8,8),(2899,8,9),(2646,8,10),(3664,8,11),(4228,8,12),(1968,9,9),(3855,9,10),(2973,9,11),(2044,9,12),(0xb149f,9,25),(0x81bd9,9,48),(1822,10,10),(3352,10,11),(2641,10,12),(1499,11,11),(2997,11,12),(2020,12,12),(0xc9865,12,35),(0x226a5,15,44),(5863,17,25),(0xe6122,17,45),(0xa2442,20,35),(5689,20,43),(0x3f5ab,21,44),(0x419fd,21,46),(48863,22,25),(0x1df2c,22,35),(0x74b27,23,35),(662,25,29),(19254,25,43),(0x794f4,25,44),(0x57968,25,47),(94681,25,51),(6454,26,29),(0x593cd,26,35),(73665,26,36),(0x3b9bd,26,44),(0x7462a,26,46),(0xc5d75,27,46),(3702,28,46),(17793,29,43),(0x3b305,29,47),(0x3d60d,29,51),(3829,30,44),(0x1c8d4,30,45),(0xd0cf5,31,35),(0x227c9,31,45),(0x461fa,31,46),(0x5e948,32,44),(0x9dc58,33,35),(0x7ed5f,33,46),(0x97930,34,46),(485,35,38),(0x25c876,35,39),(0xc00b9,35,44),(90180,35,45),(0x37e8ca,35,49),(0x2142a,36,43),(0x229f39,36,46),(0x33e5c,36,51),(3021,38,44),(26728,39,43),(0x1ca12b,39,44),(0x210e9b,39,45),(0x2412be,39,46),(0x50058,39,48),(0xe9ae4,39,50),(3849,41,43),(25485,43,45),(0x188fe,43,48),(33126,43,53),(0x6d380,44,44),(0xa046b,44,51),(0x4d180,47,47),(0x79773,47,53),(0x3f572,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(148,![1,-40,4,-5,-12,8,-29,21,8,11,-5,-6,-6]),(20543,![0,0,1,1,0,1,-3,-3,1,-3,-2,3,4]),(2716,![19,-6,-22,4,-18,-21,33,26,-21,30,25,-4,-40]),(545,![8,13,-7,40,5,-29,-1,-4,-29,13,-14,30,34])]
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
theorem conclusion : AffineWireTree.Solves t596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N596

namespace W113Vega13.C08.N597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x34a34d7a7c6eee9a51374,0x110012000111,[.raw 2 0x35f7fd5 22 0x1c834092b042a01c823501f0a1e320e03a90f012d02]⟩,⟨2,0x370f079d4cc5cdc609a74,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020132020304]⟩,⟨2,0xa477a421ca45d45b5240,0x2010010001111,[.raw 2 0x3df7f55 8 0x12c020304013202]⟩,⟨2,0x7504c608598e289ac9c0,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x12c021933193232304b2e642d012b0126642332221420141d0a1c32097d1b]⟩,⟨2,0x238f30229eb4aaa13c704,0x121101010001,[.raw 2 0x375ddfd 34 0x196330196327d307d2f062b0126781d0a1c0a1b321102c515012e012d012c022308]⟩,⟨2,0x324d4016850733fb07148,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013002]⟩,⟨2,0x11a8333affee1533526e4,0x1001201111000,[.raw 2 0x1f7d57f 11 0x12d02192e012b012a1907]⟩,⟨2,0x4fd0fcf73e2d33376690,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192d012b012a1907012e022304]⟩,⟨2,0x3b42c3184c7baa248d46,0x2100100111100,[.raw 2 0x37df55f 10 0x131020130012d012c06]⟩,⟨2,0x274cf4dfc6570835de672,0x120101010011,[.raw 2 0x37dddf5 39 0x32341933192d022b6424322304212c1d0419061304120e101e036e1b01340133012d022202090a]⟩,⟨2,0x8d2c4edf8b47f4fb5234,0x1020010100110,[.raw 2 0x1ff77d7 43 0x134012d012c02220801c83301af3001962e01962d072b02260a1f6e1d501c0a180a12461101960303c21b]⟩,⟨2,0x13606e5cccb459b311536,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0xe28a01d365b9f393c88,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x121f2688490dcbfd8e83c,0x1001021110001,[.raw 2 0x1f7d5fd 31 0x1af3301963201af3001af2f082b012a022601a0190a124611039015012e02]⟩,⟨2,0x2817a998928c005ec7e8,0x2101101110010,[.raw 2 0x375d5f7 8 0x132020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t597.length) := [(0x3019109a01b40c1920e94,1,15),(0xa8600f735cc6cb531d2e,1,40),(0x1ab76d026c686bf24988,1,41),(0xd59b551afe31dbe8de0a,3,40),(0xcf8b0a81a2b0dc6fb604,13,26),(0x29e8bb7fb572785036284,13,31),(0x348e75015dcb36720d60,13,43),(0x772f3846830182debde6,14,52),(0x7ef10ba658eb802d45dbc,16,35),(0x84d3066cf7188bfcb808e,16,44),(0x2b4ef3339f2f32915c98,17,18),(0x3b15db81447f8c83def4,17,19),(0xd0d9aa52304057f57494,17,25),(0xdf24f855c33dcf05c4b8,17,29),(0x32c18a352abd6a1ae5860,17,48),(0x30845dccca899c2d792e6,17,50),(0x110d81627d62e960893ce,18,45),(0x73d2f99c4791869c80894,19,35),(0x2ced04e9c4ccd623b96ca,19,49),(0x5783232525a34992d120,20,25),(0x1a63e67c0f35eb2c06580,20,35),(0x4a8890816851018f918,20,43),(0x298875b1d569d3877326c,20,52),(0x10d08f814255785da244,21,43),(0x4f9b671c8e01d3fcf6940,21,52),(0x439fc9cf6fb2d176e1f28,22,34),(0x13502f31fc58fbb14e4f0,22,44),(0x4b9eeb33808db46341116,22,48),(0x4bd3f6031d2df4d3c20f2,22,51),(0x948e667a1022272346b6,23,52),(0x1b242b775c86ee37851c,24,24),(0x1acb114f873139e88c2dc,24,27),(0x46d2b1757d15d01626e8,24,29),(0x265a2bb3bd738e71de176,24,47),(0x23a05486fa7d28387fa54,24,52),(0x85b58942f34366a62a30,25,26),(0x5a070344d2b484c78864,25,29),(0x24b09940781ad2dae7718,25,45),(0x26be83bc63e0b32b36f7c,26,35),(0x1b7efc28b74219ea6ca72,26,49),(0x3486814ff364cf934021c,27,29),(0x167a446f675ff8b6816e,27,43),(0x8e4b98b096b07b7ce5486,27,48),(0x560011099126419028ae2,27,52),(0x38ef51c83fa69fb4445a8,28,45),(0x3af8df8a1861ed724f02,29,43),(0xaa28951925ab31d1e380,29,47),(0x42668b322cd9ee821878,30,43),(0x492affb360af6c8bd163a,30,45),(0xfb401484c1e4506fa9a2a,30,46),(0x803d8e70cd23f680f7df8,31,34),(0x1b87f3d683c1bc3b146e,31,43),(0xf1973cb75fba944374bc,31,50),(0x19f740951c780210e5b9a,31,51),(0x5a4c079b71edfbd867ae8,31,52),(0x28ea6fc0c9b7937900484,32,46),(0x667550fd6f33fe528bed4,33,35),(0xdfdc69bce37766c5d970,33,48),(0x114139ef8dedb2c462520,33,50),(0xcedfe23663c7d33e947a,33,52),(0x4cb555077d1367eac30be,34,42),(0x600778fbeb3df44d03ad8,35,44),(0x41ca9b82e0c2bc16bab3,38,52),(0x51f773fdf28ffea86ff1,39,40),(0xeeb3609989ef7cefe71,40,43),(0x43291e932ade8e7d29b2,40,45),(0x110acf1a840c818b3675,41,43),(0x34799557bb49b2b6e03b8,42,45),(0xbf3e24eef000400a4e38,42,46),(0x10399784a0f19bf43fd94,42,51),(0x2c252d1191be89cd2baa7,42,52),(0xa079d5faeac898222ec3,43,47),(0x39ce71b748be87bc1b59,43,48),(0x122a5f9d29a94f3c65ecc,43,52),(0x7bfe2aa52f0c5bd741132,47,47),(0xf3735092893d53ae09525,49,49),(0xf714c8f4c89ae082e61a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N597

namespace W113Vega13.C08.N599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,35711,0x2010010001111,[.raw 2 0x3df7f55 8 0x12c020304013202]⟩,⟨2,0x3fc97,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020132020304]⟩,⟨2,1538,0x1010010001121,[.raw 2 0x1df7f5d 8 0x12c020304013302]⟩,⟨2,96577,0x2101101110000,[.raw 2 0x375d5ff 8 0x13202012c020304]⟩,⟨2,0x398fc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013002]⟩,⟨2,0x44344,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,89766,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t599.length) := [(6357,0,0),(14673,0,1),(14140,0,2),(14094,0,3),(12888,0,4),(12933,0,5),(15846,0,6),(15350,0,7),(12956,0,8),(15998,0,9),(15548,0,10),(15271,0,11),(13482,0,12),(6880,1,1),(13897,1,2),(13913,1,3),(14625,1,4),(13763,1,5),(13825,1,6),(13783,1,7),(13746,1,8),(13861,1,9),(13769,1,10),(0xca0a3e,1,11),(13795,1,12),(7017,2,2),(14048,2,3),(13979,2,4),(14569,2,5),(13391,2,6),(13631,2,7),(14578,2,8),(13315,2,9),(13518,2,10),(13669,2,11),(14339,2,12),(22599,2,24),(87759,2,25),(0x65191b,2,45),(0x377655,2,46),(0x2a6d75,2,48),(0x37c61,2,52),(7013,3,3),(14098,3,4),(13908,3,5),(13971,3,6),(13916,3,7),(13928,3,8),(13990,3,9),(13921,3,10),(13952,3,11),(13954,3,12),(65112,3,19),(85228,3,29),(20681,3,40),(27719,3,42),(5955,4,4),(16053,4,5),(13289,4,6),(14046,4,7),(16087,4,8),(12950,4,9),(13699,4,10),(14194,4,11),(15310,4,12),(6872,5,5),(13580,5,6),(13632,5,7),(13762,5,8),(13630,5,9),(14246,5,10),(12533,5,11),(14099,5,12),(7156,6,6),(14048,6,7),(13527,6,8),(14321,6,9),(13610,6,10),(15029,6,11),(13430,6,12),(0x7d960,6,52),(6943,7,7),(13621,7,8),(14076,7,9),(13650,7,10),(14407,7,11),(13584,7,12),(6873,8,8),(13656,8,9),(14230,8,10),(12467,8,11),(14146,8,12),(0x242fd,9,9),(13522,9,10),(15281,9,11),(13420,9,12),(73972,9,26),(0x174aa0,9,48),(0x13e67f,9,51),(6624,10,10),(14359,10,11),(13896,10,12),(7441,11,11),(12935,11,12),(7093,12,12),(7963,13,43),(75063,13,44),(0x63eaf,14,44),(62774,16,43),(0x1e9430,17,35),(0x94f05,17,52),(0x103021,20,35),(0x32bc2,20,47),(0x4ed5f,21,52),(0x152ed3,22,35),(38128,22,43),(0x11eddc,22,44),(0x15b493,22,45),(0xdf5fd,22,46),(0x32258,22,52),(85020,24,44),(0x302f1,24,52),(11434,25,33),(20910,25,43),(3525,26,32),(0xa4bbb,26,35),(0x23cb9,26,44),(0xb6654,26,45),(0x6470b,26,52),(0x7ccab,27,44),(8778,28,43),(27954,29,39),(67856,29,47),(28530,29,51),(4964,30,43),(0x378c7,30,52),(0x1c9c9b,31,35),(32915,31,43),(0x2d200,31,44),(0x18b09a,31,45),(0xea94f,31,46),(20512,31,48),(0x117bb7,31,52),(53080,33,48),(0x101662,34,34),(0x172c43,34,36),(0x424a0,34,39),(0x1b82d,34,47),(0x11ed3d,34,49),(0xe109b,35,39),(0x4b8325,35,44),(0xdeaee,35,46),(0xd9351,35,47),(0x54e99,35,49),(46782,39,43),(0x411bec,39,48),(0x192a49,39,52),(6983,40,51),(76,41,43),(4534,43,43),(53903,43,44),(31644,43,47),(0x301bf,43,48),(0x1ffcad,44,46),(0x3dfa6,44,47),(0x100ccd,44,48),(0x137048,45,47),(0x450da,46,47),(0x1afeb,47,47),(0xfca18,48,48),(0x36926,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(364,![38,0,-16,0,-40,29,-18,-9,29,-24,-27,18,10]),(3162,![36,1,-14,0,-27,-27,29,15,-27,32,6,40,-23])]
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
theorem conclusion : AffineWireTree.Solves t599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N599

namespace W113Vega13.C08.N600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9f0b25b,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020132020304]⟩,⟨2,0xae9046,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1310130012c06012d02]⟩,⟨2,0xbcd7fb5,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x84dd106,0x1010010000121,[.raw 2 0x1df7fdd 8 0x12c020133020304]⟩,⟨2,0x11e7c354,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013002]⟩,⟨2,0xed7faa,0x101101111020,[.raw 2 0x375d57f 8 0x133020304012c02]⟩,⟨2,0x560f9b9,0x1101001210011,[.raw 2 0x177ddf5 14 0x134013301310130012c0a012f02]⟩,⟨2,0x2b978a0,0x110110201100,[.raw 2 0x35d7f5f 14 0x1310130012f0601340133012c06]⟩,⟨2,0x1f0814d,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1340133012c0601310130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t600.length) := [(0x6eead,0,0),(0xdda56,0,1),(0xde0c1,0,2),(0xddd67,0,3),(0xde406,0,4),(0xde2cf,0,5),(0xdde9a,0,6),(0xde2c4,0,7),(0xde28e,0,8),(0xde070,0,9),(0xde204,0,10),(0xdddfb,0,11),(0xddfde,0,12),(0x6ee52,1,1),(0xde4b1,1,2),(0xddbb1,1,3),(0xddf62,1,4),(0xde3c1,1,5),(0xddd2e,1,6),(0xde246,1,7),(0xde3c0,1,8),(0xde03a,1,9),(0xde228,1,10),(0xdde59,1,11),(0xddf64,1,12),(0x2a18281a,1,36),(0x6ef78,2,2),(0xde3bc,2,3),(0xddd55,2,4),(0xdddec,2,5),(0xde4d6,2,6),(0xde250,2,7),(0xdddf8,2,8),(0xde36b,2,9),(0xde204,2,10),(0xde25d,2,11),(0xddfa8,2,12),(0xbadba746,2,35),(0x1ce070e76,2,45),(0xe9ba99be,2,48),(0x6ed54,3,3),(0xde271,3,4),(0xde2be,3,5),(0xddc82,3,6),(0xde13c,3,7),(0xde2f9,3,8),(0xddf80,3,9),(0xde124,3,10),(0xddd71,3,11),(0xdde88,3,12),(0x98f87b1,3,36),(0xb7c1d5d,3,43),(0x2d0dcc32,3,45),(0x1fa8d0819,3,50),(0x6effa,4,4),(0xde0e5,4,5),(0xde1fa,4,6),(0xde034,4,7),(0xde0ea,4,8),(0xde124,4,9),(0xde084,4,10),(0xde273,4,11),(0xde10a,4,12),(0x6ee19,5,5),(0xde4cd,5,6),(0xde297,5,7),(0xddc42,5,8),(0xde35e,5,9),(0xde1ea,5,10),(0xde0ca,5,11),(0xdde1c,5,12),(0x6ed3e,6,6),(0xdddc6,6,7),(0xde4c2,6,8),(0xddc97,6,9),(0xdde9d,6,10),(0xddf0a,6,11),(0xde27c,6,12),(0x6ee54,7,7),(0xde28d,7,8),(0xddd34,7,9),(0xdddb1,7,10),(0xde1f8,7,11),(0xde40e,7,12),(0x9dcc7e23,7,44),(0x6ee26,8,8),(0xde374,8,9),(0xde1e0,8,10),(0xde0ae,8,11),(0xdde34,8,12),(0x6ee7c,9,9),(0xdde13,9,10),(0xde0c0,9,11),(0xde37a,9,12),(0x411c836,9,25),(0x26a1c19,9,44),(0x6ef35,10,10),(0xde1a5,10,11),(0xde321,10,12),(0x6ef03,11,11),(0xddeba,11,12),(0x6edff,12,12),(0x11127598,14,51),(0xbfabf0a,15,46),(0x2a956,16,43),(0x1de20cbe,18,51),(0x1253a3,20,43),(0x1abe572a,21,35),(0xc57a68e,21,46),(0xc07f55,22,35),(0x2d6ecd0,22,36),(0xb109b3,22,43),(0x656e979,22,44),(0x94946d3,22,46),(0x1332a8fb,22,48),(0x36c6d888,24,35),(0x6e7c9e,24,44),(0xc5b63b,25,29),(0x1d05195,25,34),(0x1278083,25,43),(0xfc598e5,25,51),(0x5b5fcc3,26,35),(0x7c4dc27,26,36),(0x23b0b2fd,26,44),(0x1d6b3a31,26,45),(0x2cfb424b,26,46),(0x5fb502d,26,50),(0x158d84b1,27,44),(0x3c2e53db,27,46),(0x9a16a2f,27,51),(0x161046d5,28,44),(0xf14711,29,39),(0x1426527,29,43),(0xf67316d,29,47),(0x1fd0532,29,48),(0xf48f870,29,51),(0x3326a46,29,52),(0x16b6f95,30,43),(0x1f8ac59,30,44),(0x8590be8,31,34),(0x758da67,31,35),(0xbc8bcc9,31,46),(0x1f65fd11,32,46),(0x19c42ce6,33,35),(0x102491cb,33,46),(0xdc5a575,33,48),(0x2edc31c5,34,39),(0x623c041,34,43),(0x1287690a5,34,46),(0x94b05c6,34,47),(0x101011887,34,52),(0x66cc30ab,35,39),(0x28b0814,35,42),(0x61eaf131,35,44),(0x47c491ac,35,47),(0x9ccd75ef,35,49),(0x3ea3748,36,43),(0x1a345b1,37,51),(0x3e6d86,40,43),(0x187fea,42,51),(0x5074679,43,48),(0x10101a09d,45,47),(0x6b5936e0,46,47),(0x87845f61,47,48),(0xf3aece9,47,50),(0x49913c0e,48,51),(0x51cb0ee3,50,51),(0x3629c386,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30334,![40,14,-2,14,-33,20,-13,-36,20,-21,-23,30,24]),(0x53743,![20,29,-1,29,-4,3,-9,-32,3,-13,-18,28,40]),(0x329a6c,![24,26,-30,26,-11,-32,40,16,-32,27,12,11,-18]),(0x129df9,![14,40,-4,40,5,-7,12,-21,-7,-14,-20,15,34]),(0x2f17fae,![4,2,-4,2,-3,-2,2,3,-2,4,1,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N600

namespace W113Vega13.C08.N602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xddedaed1cb65e33b0860,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x126453a754ec9231ab10,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x8896a8dd0bb67ae25b80,0x12011000011,[.raw 2 0x3df5ff5 34 0x1310278327d2e052b01fa22041d021a0218021602120198110210020f020e02841b]⟩,⟨2,0x6c9c6e1b7c5daa749160,0x21011000011,[.raw 2 0x3f75ff5 31 0x1310201a032052d0a2c072b4620061d0616021248114810060f020d01be19]⟩,⟨2,0x3b2aa63ac53398037870,0x1120100111100,[.raw 2 0x17df55f 31 0x1a032052d0a2c072b4620061d0616021248114810060f020d01be19013102]⟩,⟨2,0x874b947082accedcac0,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x4e673dfcfb82dceb7800,0x1102100111100,[.raw 2 0x17df55f 34 0x78327d2e052b01fa22041d021a0218021602120198110210020f020e02841b013102]⟩,⟨2,0x3d5def0faadca5d22500,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x12c0219323230322e4b2d012b01263223322214200a1d0a1c0a116419]⟩,⟨2,0x9be3263f91e09526ccc0,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x515ac31deb2280e2b3d0,0x10211000011,[.raw 2 0x3df5ff5 36 0x13102240478327d2e052b01fa22041d021a0218021602120198110210020f020e02841b]⟩,⟨2,0x62ca20dcbec0af0f8710,0x120110001110,[.raw 2 0x37d7f57 31 0x12e0202933201c82d092b042a01c8236e200a190a150a120a11280e01fa17]⟩,⟨2,0xa72408b796e95535b680,0x1021010000011,[.raw 2 0x1f77ff5 24 0x13202012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x8781731ccc74474dad20,0x120101111100,[.raw 2 0x37dd55f 24 0x12a022903261e2166200a1e141a0a160a12029813013202]⟩,⟨2,0x10f4a919eed20c8773880,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x2eaad8ff49d45ec632b0,0x1021001110001,[.raw 2 0x1f7d5fd 31 0x2933201c82d092b042a01c8236e200a190a150a120a11280e01fa17012e02]⟩,⟨2,0x7e637c1f0a0a0bb8c80,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t602.length) := [(0x2b465167cef2561bbaa60,1,13),(0x6b5adba9d0a8a526bbe0,1,14),(0x261fad420e0f7e20f460,1,30),(0x5cd14509e0012d69e430,1,38),(0x3277f682e4fe8e19aa9c0,3,18),(0x1876ba96b377e585b880,3,26),(0x1c627cbab5bd0bea4cd0,3,40),(0xe7e674a61da2c7679a0,11,19),(0x303b1c5898959cdee8b00,11,26),(0x155def2015540f6885f8,13,43),(0x13a54b58ffe79a7c39070,13,44),(0x2162aad32d951c9d8470,14,49),(0x131b5a8e8b584f7a3060,15,39),(0x19c3f00d339d9ee4cfba0,16,34),(0xe03f6269d5be788401e0,16,39),(0x2a213817af3f157557a8,16,43),(0x1b958f0045565660cd400,16,44),(0x2fd57e9e484a5e17f670,16,46),(0x52ef5969daba0a6caa80,17,17),(0xbb49f14767417484eee0,17,18),(0x8da653bab863dd8fa8e0,17,19),(0x732b185e1503f6f22460,17,25),(0x30186a9c13d3cd8eaa90,18,46),(0x76f53b63bd15946d11a0,18,50),(0x394f110c12f90a411840,19,19),(0x54b0a6b314075c768f00,19,46),(0x263df04daa5c943ccf340,20,35),(0xd7662ac79241f7ca2460,22,25),(0xf12132d98b57ff675190,22,44),(0x520222b5432847071c30,22,45),(0x194c32931853a5ec41540,22,50),(0x1641f5a4b8acabade8f20,23,50),(0x35e64924b579caab35a0,24,24),(0x15985c1e866e3b052af00,24,34),(0xd21c89bb70fe28a88c40,24,35),(0xb622bafc836b47c45ec0,24,45),(0xa3dbbd4455ba4f5ebe20,24,47),(0x777161a6715dea6ab4e0,25,26),(0xad57aacb26d7b515ea80,25,29),(0x19b9d708afa7719cf89e0,25,34),(0x1c348d24c8ff02af15e10,25,39),(0x12a32c77660f101240a6,25,43),(0x1560348f95cae0b4473e0,26,46),(0x53c95e1c9f6088dd868,28,43),(0x5e31fb46d666e84d1c80,29,30),(0xa6646d5a9a468e39ad40,29,31),(0x91ca5f4281f723187f0,29,42),(0x104959177c2c1ef3b9d0,29,43),(0x25974dc46fcdc327d9c0,29,48),(0xac08157bc3a675ab9ad0,29,49),(0x138fad65cf98ca6d1b0c0,30,32),(0x1715c4e768c70120bafc,30,43),(0x64fe910304dd171994de0,30,46),(0x29f8160d3658bb3e1e460,31,50),(0x18f966fed3bc16919060,32,36),(0x28226e242d882fc204b30,32,39),(0x1c6449211dfdd04e6e8,32,43),(0x1c22ff7c9590c7c21d9a0,33,35),(0x1fb3debdb827c0853ca6,33,43),(0x3280daba22ef3a939560,35,41),(0x1a28316c8de9b611fdb0,35,42),(0x13268bde9570a0572368,38,49),(0x23307190f9b87a88a847,39,43),(0x55fee4bd3cb4232416f,40,43),(0x6ee410f99b0f4e17dd0,40,44),(0x8be0beaa2ff2705e610,40,49),(0x35877a23dcaf104a8e08,42,45),(0x12ed1334e4b856effd90,42,46),(0x4e12ce4ae154e2056d0,42,49),(0x36fb78760e65e54fa3b0,42,50),(0x30945ef3adc5d75e8e,43,43),(0x17b1ceced5c14be624dd,43,45),(0x1bb9bb836256a6ac8b9,43,50),(0x9350eeaecbc2525b13c0,44,44),(0x3785121fb4ef3e79e250,47,47),(0x44190eb9fe97b78138000,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N602

namespace W113Vega13.C08.N603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x72117501cc0a4b851332,0x11012000011,[.raw 2 0x3d77ff5 8 0x131020132020c04]⟩,⟨2,0x1907731b7efc416dbb52,0x11011000012,[.raw 2 0x3d75ff7 31 0x1310201c83201c82e02f72c0b2b012a02de220a1601a0125a11141003a915]⟩,⟨2,0x3043b8be4c815d7d3aa,0x111012000011,[.raw 2 0x3577ff5 10 0x130020132012d012c06]⟩,⟨2,0xf54772779320426ff8c,0x1010010000112,[.raw 2 0x1df7fd7 36 0x12c0201a53201a0310530502e032b01a022021d041c021b041a02186412018c0901ff1b]⟩,⟨2,0x9b7d5654500c5b2a12d4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x33b8b9bd3cc14451fb12,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020132020904]⟩,⟨2,0x1b6ac46788fbe48a9560,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320130012c06012d02]⟩,⟨2,0x4a89ef3ae5a354819f3a,0x100102111100,[.raw 2 0x37df55f 10 0x132020130012d012c06]⟩,⟨2,0x816a29abddf49d48b76,0x1100102111100,[.raw 2 0x17df55f 8 0x132020c04013102]⟩,⟨2,0x242f7039224655386908,0x110010201110,[.raw 2 0x35f7f57 13 0x12e022304192d012b012a1907]⟩,⟨2,0x3fc9868c93196741da9a,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x2a012c364a9f7fc3f68,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x192d012b012a1907012e022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t603.length) := [(0xf77812c4fc1fd143d2c8,1,13),(0x317a84b73ee4103d5520,1,38),(0x1c5ec19f8b56c330fc844,3,16),(0xc4c2b6b7d929e187520,3,40),(0x22f132f24f0d14c40384,3,41),(0x8813d0f04bf9bff5e2b0,9,25),(0x14267fcac91e5e41b29d8,11,19),(0x2c2e77ea34b08ed802e,13,43),(0x658d20e23f1aaa585b7a,13,49),(0x725d54ac11293d7bf122,13,50),(0xbfb26030d5f07def604,16,18),(0xedff1c09206b2a4d7c4,16,33),(0x1006ceb0624e1915122e,16,43),(0x649190f25e3c7d49f8e,16,45),(0x3fa8debba95c2dc4e89c,17,17),(0xa7e028ba5e939abb344,17,19),(0x19eaabe2006d24d0e7c6c,17,35),(0x45e265e49e1a29880708,18,18),(0xa3e0daea7104916c7eb4,18,45),(0x319fb9eadaddf33374b8,19,29),(0x72628f6569d03f7150b4,20,25),(0x2b8129ed9b3e2273c0f2,21,46),(0xe40974ca5d64c9d3b54,22,25),(0x80edeedb63873f88e934,22,36),(0xa1f217a8a1a6ab4672e,22,43),(0xb8edd82caf0585f95994,22,46),(0x4b641f1366a932a16a3e,23,45),(0xe40974ca5d64c9d3b54,24,24),(0x10db4d62d1ff2883bb6c,24,26),(0x7fbd14305f8f28532e18,24,35),(0x184b6d08600949bb4884,25,26),(0x376751b7d7debedc3f44,25,29),(0x2db506dba826da008de,25,43),(0x137b76428830dd292e9d0,26,35),(0x19b820f723882c9f0d12c,26,46),(0x1003ece6e532d419a2386,27,46),(0x41df4d1446b814dfd528,28,36),(0x9262b0432d7f51f47266,28,46),(0xbe25be9048e37c2f3920,29,36),(0x636b28a89ec3f05c466,29,43),(0x653c59013b4ca6d311c8,29,46),(0x21a8f9099b033dda5f306,29,50),(0x143ec82829705f564f2e4,30,34),(0x1c79e0e9f4a2bf3eb1f30,30,35),(0x81679ac77d0b88fc8f12,30,46),(0x5bbb3a03e68649450046,31,44),(0x2ae7abace057ad85c4b0,31,45),(0x14c19faee9ce0136d6f60,32,35),(0x3009be2dc4668f4f1a0c,32,36),(0x49d91b38c28d1da468,32,43),(0x17c0dea166b89e1361ff2,32,44),(0x62f43a75d1ab673582d4,32,47),(0x7ca29de16f7dadfcf826,32,50),(0x17f83099077d61379a8c0,33,35),(0xb8ead076111f3d45e914,33,44),(0x16dc9e921836491cda1ec,33,46),(0xe979d48679918c928e6,34,38),(0x1441507799f64378d200,34,41),(0xf7d67a5238b97fe940a,34,42),(0x1b29c8cc759fb3283c9e,35,42),(0x4261fd7bdf765cf27d6a,35,43),(0x1973aabb16828db110f2,36,45),(0x28b2a6d78a2224c37fa1,38,46),(0xe8275ae25a872ebdd14,38,49),(0x10c2df30a02ca49378e,38,50),(0x1f21a3b85b9d496cbd9,40,43),(0x18b88fdd0c680e5ce36d,40,49),(0x23a1b1557afc56ca34,41,43),(0x36e1403bf95e0c5c43e5,41,44),(0x1b092cd3034360b0b73b,41,46),(0x1f3156c0f0c277310e1a,41,49),(0xd110d16f505315fef75,42,44),(0x273d6ab15635dd439236,42,45),(0x132a285b06d888611e8,43,43),(0x2e6d65c2748f031dddcb,43,45),(0x1ea0495cff0c3979e0d3,43,49),(0x66740001ddc23b3ff9dc,45,47),(0x4ddce30f1a72304b59e1e,45,50),(0xdb417f57adbc3c265bc5,47,47),(0x1a5213f1bf8e99033a11d,49,49)]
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
theorem conclusion : AffineWireTree.Solves t603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N603

namespace W113Vega13.C08.N608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc06671f2cd85f4ec0c60,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4aabd5c59606175ad81e,0x1020010000111,[.raw 2 0x1ff7fd5 19 0x12c0219331931192d012b012832233209190f]⟩,⟨2,0x2ccd7971594cf1fdb020,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x3a7e9723a85d551d1112,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x8ab782fe76ee70204240,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x2b95f8581c1c33b2cf00,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x766489921144c40adc80,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x115f74181de13156becc,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0xf24ff16a7eb2fa1fca0,0x1021010100110,[.raw 2 0x1f777d7 19 0x131012d012c022302090a1933012b01281907]⟩,⟨2,0x2e7ab25ffff67a79384,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013302]⟩,⟨2,0x7f4910956ba995941b28,0x120101011001,[.raw 2 0x37ddd7d 19 0x1933012b012819070131012d012c022302090a]⟩,⟨2,0x144233f755ac532554dc,0x1001010120110,[.raw 2 0x1f777d7 26 0x5330531052f052c1423021d021906180a111933012b01281907]⟩,⟨2,0x5b6492f41e972fed479e,0x120101001110,[.raw 2 0x37ddf57 19 0x133021931192d192c012b012832233209190f]⟩,⟨2,0x54c3a4558dfb9348bfc8,0x110101001210,[.raw 2 0x35ddf77 21 0x133020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x280febb90308a26750ae,0x120101111000,[.raw 2 0x37dd57f 19 0x19331931192d012b01283223190d012c020904]⟩,⟨2,0x50d97890a055d4f8fc0c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t608.length) := [(0x8d5cfcdb5cc7eaeb7cd4,3,38),(0xb3916d0273f0115b0bd8,9,22),(0xbd3dff61f8407f2be480,13,14),(0x5a60eb0bf3f517cb5130,13,27),(0xc15c1731d369ef4bf3a,13,43),(0x39412968546f3aec039c,14,20),(0x657e10953e73211152b8,14,29),(0xcfe51055a8642c705f36,14,49),(0x6177bce2eac42c3ea2c,15,43),(0x10a8e5971152c1b3c0e40,15,50),(0x389c8aa9f3c66ea06b97c,17,35),(0xcc4f0d43e1081439e60c,17,46),(0x1196f6bab83e566077fea,17,47),(0x244fcec1c625c52c0bd24,17,49),(0x8bd148c9dacf0df24d5c,20,24),(0xabaff1c7a9cdeaeedd34,20,44),(0x153cd447cd6dae67a249a,21,49),(0x43d0161164f2346de3f6,22,44),(0x231f300c6ad6eabab9b8a,22,50),(0x70ca90a046039bc2b4a,23,40),(0x1de571c079cd43b9b684,24,24),(0x1c775fc18a9bc22b6b62,24,38),(0x77bbf74c8bd510e2322,24,40),(0x6e7e7d9dd6150b763d3e,24,45),(0xa78be982f1a91076d8ec,24,48),(0x92498c4c049a2eb95e48,25,25),(0x1aa115e408a8cb90ee6c,25,27),(0x2b627b020cdd8ccd25f4,25,29),(0x1cf8547b0ee5c197a50a,25,38),(0x50054f82c116eb24e60,25,43),(0x74744be340e52b2b1cf4,25,44),(0xe6b443c56f7b1e642cd0,25,51),(0x1a4888c4f0c5946b28a1c,26,35),(0xc01185d6f8e4b44e9eca,26,49),(0x8253f89d73efc3e9fd0c,26,50),(0x63f2372f93c13983d4d4,27,29),(0x28c84c78e467b1e65b244,27,35),(0x775f136f006ce1bb768,27,40),(0x8039c70bf7a71eefb240,27,44),(0x161b0fc85e1a6fdebe440,27,45),(0xcb12bd87d36c0b7e982,28,40),(0x8ad0f3e40eeca564d44c,29,31),(0x386528ff383c76bf3a0,29,43),(0x7f7cbb3b82ba91040058,30,35),(0xfc1fef7941bcb8a37fdc,31,35),(0x9199e8ad39398d9698,31,40),(0x16935a97ceb37427935f8,31,49),(0x19a0034c2120f0bf1f4,32,40),(0x1356d9bcb5c573164786,32,43),(0x5b70c472677f01454242,32,50),(0x2794deb845bb12d858680,33,35),(0x326e9961a86c6dd8ff84c,33,49),(0x1c33e07f3b69a4a33f24,35,38),(0x444818bfd10d10b26b16,35,41),(0x931ead09be5647fe7b0c,35,42),(0x11f69118a308292ac69c,35,43),(0x277a8930e8964cc973a,38,43),(0x1e05ca310069f7db10a2,38,45),(0x1c6bb3c67963a8e5546b,38,46),(0x7d386d0c2a7a8bca88f2,38,51),(0x11f5886b63a9ac5fd9d5,39,40),(0x168afa272966f5f263d,40,42),(0x20e9af9aadf9a51087d,40,43),(0x208f3b5df26bedcf93da,40,44),(0x1b1f0261355da69015a1,40,48),(0x15fe4b74599ddb2ea86,41,43),(0x1cfba9cf9a672c0ae74e,42,44),(0x98d19c1a3cce1d4d629d,42,45),(0x71a6a799f6ae1ae314d0,42,49),(0x2cd0d5636962769001,43,43),(0x4b62ffce6fd183bad899,43,45),(0x35d2a7488c8c7e0062c7,43,46),(0x453683a67437c3ac3806,43,47),(0x2754a88da62f649ced8ea,44,44),(0x1d95f66b537765e3d1f14,47,47),(0x5204eeb726ebefefc884f,47,48)]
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
theorem conclusion : AffineWireTree.Solves t608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N608

namespace W113Vega13.C08.N609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29e03,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,9536,0x110020001111,[.raw 2 0x35fff55 12 0x1320201330131012d020608]⟩,⟨2,0x23f05,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,10614,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,16417,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,1477,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1bd95,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x3bec7,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x2e5e7,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1330132012d060131020604]⟩,⟨2,8219,0x1001120110000,[.raw 2 0x1f5f5ff 12 0x1330131012d060132020604]⟩,⟨2,37526,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,5348,0x110121001110,[.raw 2 0x35ddf57 8 0x12e020604013302]⟩,⟨2,42691,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t609.length) := [(2170,0,0),(5042,0,1),(5619,0,2),(5078,0,3),(5112,0,4),(5129,0,5),(4731,0,6),(4584,0,7),(5116,0,8),(4772,0,9),(5249,0,10),(5201,0,11),(5134,0,12),(2433,1,1),(5454,1,2),(5057,1,3),(5238,1,4),(4870,1,5),(4719,1,6),(4950,1,7),(4872,1,8),(5572,1,9),(5178,1,10),(4884,1,11),(4976,1,12),(1887,2,2),(4930,2,3),(4699,2,4),(5276,2,5),(5635,2,6),(5152,2,7),(5258,2,8),(4204,2,9),(4809,2,10),(5053,2,11),(4836,2,12),(0x195a1,2,13),(2502,3,3),(5008,3,4),(5008,3,5),(5054,3,6),(4964,3,7),(5000,3,8),(4965,3,9),(4997,3,10),(5081,3,11),(5006,3,12),(0x3727a2,3,35),(0x19443,3,43),(0x5dfa7c,3,44),(0x2629e9,3,45),(0x34b02a,3,50),(2471,4,4),(5177,4,5),(4687,4,6),(4942,4,7),(5188,4,8),(4800,4,9),(5191,4,10),(4621,4,11),(5204,4,12),(2428,5,5),(4918,5,6),(4992,5,7),(4886,5,8),(5437,5,9),(5233,5,10),(4881,5,11),(4918,5,12),(2588,6,6),(5546,6,7),(4858,6,8),(0xb4a19,6,9),(5234,6,10),(4602,6,11),(5268,6,12),(0x6cfa1,6,29),(0x3c9115,6,50),(2512,7,7),(5028,7,8),(4373,7,9),(4438,7,10),(5992,7,11),(5046,7,12),(2428,8,8),(5471,8,9),(5214,8,10),(4820,8,11),(4942,8,12),(1636,9,9),(4863,9,10),(5685,9,11),(4943,9,12),(0xcb31a,9,13),(0xac3b0,9,25),(0x2b7688,9,35),(83906,9,43),(0x578a6d,9,44),(3005,10,10),(4318,10,11),(4440,10,12),(2380,11,11),(5764,11,12),(2416,12,12),(0x1b765a,12,50),(0x2231e,13,44),(0x322d4,13,48),(40224,14,25),(0x1c9a8,14,29),(0x12ad57,14,35),(0xcf656,14,45),(74052,14,49),(33456,17,29),(0x2086a,17,35),(0x1c939a,17,45),(43610,17,46),(0xe2d62,17,49),(61084,18,25),(0x190d6,18,29),(0x90976,18,35),(0x29960,18,45),(0x9f3b4,18,46),(0x60fd7,18,50),(0x32a97,20,35),(0x3241d,22,35),(0xaff21,22,45),(0x1b89a,22,46),(0x198f7b,22,49),(0x810fd,23,45),(0x41be2,24,35),(94483,24,45),(24156,24,47),(42189,25,28),(0xdbd28,26,35),(32387,27,29),(76835,29,31),(49539,29,51),(0xce155,31,49),(0x4b7a5,31,51),(0x39e6b,32,50),(50053,33,51),(0x213fa,34,43),(0x75b65,35,44),(0x1d98a,35,47),(2996,38,43),(25834,39,40),(3391,40,43),(44887,43,44),(17619,43,45),(7367,43,46),(0x288d4,43,47),(9821,43,48),(6149,43,51),(0x16dea8,44,44),(0x12d86d,44,51),(0x10765a,45,51),(0x5aef5,46,47),(0x45872,47,47),(43076,47,48),(0xa2b78,47,49),(0x27c4a,47,50),(0x5d9b1,48,50),(91284,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(790,![4,10,-9,-1,13,3,-40,-21,3,-14,-12,5,13]),(601,![11,5,-1,0,3,4,-12,-12,4,9,37,-40,-8]),(860,![18,23,-40,0,-24,14,-9,7,14,-20,12,-33,12]),(1200,![9,-9,17,2,-1,-7,-13,15,-7,40,19,-36,4]),(803,![18,-1,-20,2,-7,-2,40,21,-2,20,-4,8,-23])]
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
theorem conclusion : AffineWireTree.Solves t609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N609

namespace W113Vega13.C08.N613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x354233cb781e73f67e,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0xaf17bd3e5c305a30c6,0x110210001111,[.raw 2 0x35f7f55 23 0x2932e082b032a281f0a1b281628120a1002ac11013202]⟩,⟨2,0x12b5972771b0f9966e1c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x15b431f27177dcb97df6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x5a2918fb382f84600b2,0x1020010001111,[.raw 2 0x1ff7f55 21 0x12c020304193519321931012b012832233209190f]⟩,⟨2,0xfebc942cda6097aa74,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0xe286bc6f4e30b828236,0x110101001210,[.raw 2 0x35ddf77 21 0x135020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xb4e3b2b8ede9c95bd10,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0x4cb9fd2f3f6f86395e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x961c527a3f3728413ca,0x120101001110,[.raw 2 0x37ddf57 19 0x135021932192e192c012b012832233209190f]⟩,⟨2,0x24623857f8247bec910,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013502]⟩,⟨2,0x67b0065694135e006b6,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0xaeded77f58a550e1d2e,0x120101011001,[.raw 2 0x37ddd7d 19 0x1935012b012819070132012e012c022302090a]⟩,⟨2,0x8e4381bf2c9517cd550,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,0x7586c239b2e19d8d836,0x120101110000,[.raw 2 0x37dd5ff 21 0x193519321931012b01283223190d012c0209020306]⟩,⟨2,0x4021c899941ee2fcd06,0x1001010120110,[.raw 2 0x1f777d7 26 0x5350531052f052c1423021d021906180a111935012b01281907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t613.length) := [(0x28598d487cfc4065944,3,40),(0x798dde4b8e0481c8006,7,38),(0x3926faf1747f4bdfbd68,9,22),(0xcb864de4b503be262e,11,43),(0x512cc1a25a36778df10,13,14),(0x84c3543ec7a70dfc920,13,25),(0xe8a9b415eac5f4e4d84,13,27),(0xd5b33ec546675ee9fe,13,43),(0x19eb24a8bc2f7c664a88,14,29),(0x20cf3163071b12c3a074,14,44),(0xed6b3df951bf2268146,14,45),(0x349b35f9657172d82e7e,14,46),(0x1b2ccb513bb7aa43b96,15,43),(0x9a361a8e17ff4d95f32,17,47),(0x226a26f3d8010e823d52,17,49),(0x127fa4815c6c4da5b90,18,40),(0xd8eee46dd076c3aa63e,18,48),(0x385daa7e272292b07634,19,35),(0x149ec3f9c7e8250d5e44,20,24),(0xa749629270051b77cc4,20,52),(0xb76c82fcf9c6261b15e,21,49),(0x347011bd40bbcd4760c,22,40),(0x27fd699053eae123d1e4,22,44),(0xb4c9467ca196b219b32,22,46),(0xba6ca5c3e4b40fef0c2,22,49),(0x86ffa0697855f48e00,23,40),(0x57b207766f1b30feba54,23,50),(0x27de344cc9cb91ab6a0,24,24),(0xaa448a4dce0113ebbf0,24,34),(0x2034c2b29ccf7ff4988,24,38),(0x8ffde20cf40caca6d4,24,40),(0xc94176438da91ff5472,24,47),(0x1bdfa197429715088342,24,48),(0x6ed14ff70626d54723c,25,25),(0x125b472fbae2494dfe84,25,29),(0x123ec03d05272013ea8,25,38),(0x1a9faf5a21913367b138,26,35),(0x18136dec39582d639b08,27,35),(0x10c65012fce7d0c5d20,27,44),(0x34ff7484abbdbf787b6a,27,45),(0x21455d0dd6aa357635e,28,43),(0xd68b09e9083aae684c0,28,46),(0x6665fa5f82d67fe048,29,43),(0x2973353ce80266119306,29,52),(0x197d8f52deb851f960bc,31,35),(0x1135ff136203181b39c,31,40),(0xb2e5c31e43fff5dafc6,31,49),(0xcd702a94a32711908c,32,43),(0x39d4c51709fbb9bb1a8,32,49),(0xf01ebfd0ff180a843c,32,52),(0x4f06b48827485074fc50,33,35),(0x7054156ae3c5eb6d2016,33,49),(0xce6e5261262b3f7068,34,40),(0xec67c174ec0a320e336,35,38),(0x2de2042be3c0d6aed0c,35,41),(0x129525ad40c6fd5f50f8,35,42),(0x45854799001be160eca,35,43),(0x2e3bcd9ceecd59bfd2,38,43),(0x4459a28ceed74a1a99a,38,46),(0x9dfcca4e65811b45e6,38,49),(0x8bb5ce50b1d0bd32ea1,38,53),(0x5b609d1d9fe4aee73f,40,43),(0x199dfec6b248d198672,40,44),(0x7cbcffebf8f85368b04,40,46),(0x537d4b50d63f73e4bdd,40,52),(0x6605dae3611930450b8,42,46),(0x66853b4c2e73bb4f6c5,42,49),(0x4800be1cc9728103,43,43),(0x70335bb8ac04c4d2dde,43,46),(0x28fdf22f2dd9f91e3e5,43,47),(0x490f18073b695809f181,44,44),(0x10913ca89070caff8992,44,52),(0x6daff9f5341da90ea6ed,45,52),(0x569b917c7a0f8f738cf5,47,47),(0x8a22ae1556e7fce43a8f,47,48),(0x64b775b3916b455cd050,50,52)]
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
theorem conclusion : AffineWireTree.Solves t613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N613

namespace W113Vega13.C08.N614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,22456,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x3666d,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x12f0201350134022e012d02230a]⟩,⟨2,53960,0x2101001010011,[.raw 2 0x377ddf5 16 0x12f0201350134022e022d012c02230c]⟩,⟨2,0x31189,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,99635,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,62480,0x2101101110000,[.raw 2 0x375d5ff 10 0x132020b04012c020304]⟩,⟨2,3850,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,54618,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020135020304]⟩,⟨2,62480,0x110101001112,[.raw 2 0x35ddf57 8 0x133020304013502]⟩,⟨2,12449,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13502012e020604]⟩,⟨2,18532,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1350203040131020604]⟩,⟨2,11910,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020133020304]⟩,⟨2,78417,0x1001010111002,[.raw 2 0x1f7757f 8 0x135020304013302]⟩,⟨2,760,0x210110100100,[.raw 2 0x3dd77df 16 0x13501340132022e02230a012f020304]⟩,⟨2,34712,0x2010110100100,[.raw 2 0x3dd77df 20 0x13501340132022e012d012c02230e012f020304]⟩,⟨2,3775,0x210110101100,[.raw 2 0x3dd775f 14 0x1350134022e012d02230a012f02]⟩,⟨2,56041,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t614.length) := [(16862,0,0),(33701,0,1),(33364,0,2),(32504,0,3),(33683,0,4),(32122,0,5),(32864,0,6),(32368,0,7),(32203,0,8),(32658,0,9),(32624,0,10),(32744,0,11),(32430,0,12),(16009,1,1),(32797,1,2),(32655,1,3),(34560,1,4),(32528,1,5),(32675,1,6),(32455,1,7),(32563,1,8),(32831,1,9),(32751,1,10),(33187,1,11),(32955,1,12),(16157,2,2),(33036,2,3),(32652,2,4),(33493,2,5),(33019,2,6),(33276,2,7),(33439,2,8),(32875,2,9),(32680,2,10),(32983,2,11),(33030,2,12),(16624,3,3),(32829,3,4),(33183,3,5),(33151,3,6),(33164,3,7),(33166,3,8),(33133,3,9),(33161,3,10),(33136,3,11),(33156,3,12),(0x356d9,3,15),(28981,3,40),(37223,3,43),(15849,4,4),(33198,4,5),(33069,4,6),(33146,4,7),(33142,4,8),(32573,4,9),(32297,4,10),(32547,4,11),(32538,4,12),(16418,5,5),(33346,5,6),(33116,5,7),(32853,5,8),(33318,5,9),(33412,5,10),(33184,5,11),(33107,5,12),(15687,6,6),(32435,6,7),(33384,6,8),(0x94abe4,6,9),(33336,6,10),(32992,6,11),(33581,6,12),(0x2aee92,6,52),(16384,7,7),(33076,7,8),(33059,7,9),(33242,7,10),(33453,7,11),(33442,7,12),(16416,8,8),(33342,8,9),(33443,8,10),(33208,8,11),(33145,8,12),(0x33542b,9,9),(32872,9,10),(33420,9,11),(33275,9,12),(0x28ab6,9,32),(65166,9,43),(0x582ff8,9,44),(0x55168d,9,45),(0x2d16f5,9,47),(16162,10,10),(34146,10,11),(33312,10,12),(15801,11,11),(32869,11,12),(16485,12,12),(47029,13,52),(242,14,29),(5782,14,43),(0x9d65f,17,49),(0x18f12,20,46),(8210,20,49),(0x1fc23,21,35),(0x4d626,21,46),(0x1dc85,22,29),(0x41b30,22,46),(0x9a3e1,23,35),(0x1b38e,24,29),(30948,24,35),(0x79145,24,45),(62648,25,29),(11647,25,40),(15414,25,52),(0x880e5,26,35),(4387,26,38),(17809,26,45),(54603,27,29),(0x10c2e2,27,35),(0x93a7c,27,49),(0x2f959,28,49),(57247,29,31),(0x49964,29,44),(0x7ecb8,29,52),(0x3e8a7,29,53),(7457,31,35),(6190,31,40),(0x698ea,31,46),(0x5ebbc,32,35),(0x23ac9,32,49),(68354,33,46),(0xb3679,34,44),(0x26546,35,39),(52284,35,43),(0x7eebf,35,52),(0x6a6f9,35,53),(5455,37,43),(19831,38,39),(1548,38,43),(12338,39,40),(3372,40,43),(3944,40,52),(1292,42,49),(59638,43,46),(14117,43,47),(80446,43,52),(0x1beb87,44,44),(78517,44,45),(0x8fba9,44,53),(0xb63cf,45,47),(0x2bec12,45,52),(0xee480,46,52),(0x146daa,47,47),(0x30ab6,47,48),(0x487cd,47,52),(0x738fc,48,48),(0x1397a1,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(651,![20,17,-32,0,-40,22,21,23,22,-9,-23,-1,-9]),(780,![12,-4,-8,0,1,11,-40,-17,11,-15,-15,16,13]),(1025,![12,9,-5,0,-2,5,-20,1,5,2,23,-40,-4])]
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
theorem conclusion : AffineWireTree.Solves t614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N614

namespace W113Vega13.C08.N615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x19bdf,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x225ba,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,86044,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,31632,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,90154,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,75669,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x1d026,0x110210001111,[.raw 2 0x35f7f55 23 0x2932e082b032a281f0a1b281628120a1002ac11013202]⟩,⟨2,0x3e3bf,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,96599,0x1001201111001,[.raw 2 0x1f7d57d 23 0x7d3302ac2d062b012a0a213c173c163c1203c211013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t615.length) := [(3936,0,0),(8080,0,1),(6589,0,2),(6265,0,3),(4997,0,4),(5643,0,5),(6639,0,6),(7100,0,7),(5727,0,8),(6529,0,9),(6844,0,10),(6041,0,11),(6834,0,12),(3194,1,1),(5819,1,2),(6459,1,3),(6737,1,4),(6101,1,5),(6485,1,6),(6932,1,7),(6173,1,8),(6401,1,9),(6568,1,10),(6135,1,11),(6396,1,12),(3301,2,2),(6517,2,3),(7926,2,4),(6256,2,5),(7241,2,6),(7048,2,7),(6223,2,8),(6339,2,9),(6008,2,10),(6329,2,11),(5535,2,12),(3893,3,3),(6325,3,4),(6565,3,5),(6131,3,6),(7177,3,7),(6508,3,8),(6354,3,9),(6558,3,10),(0x247031,3,11),(6678,3,12),(0x48e3b,3,24),(98414,3,40),(16610,3,43),(0x4f89d9,3,44),(0x795b4,3,49),(3592,4,4),(6596,4,5),(6213,4,6),(5820,4,7),(6450,4,8),(6416,4,9),(6142,4,10),(6357,4,11),(5872,4,12),(3641,5,5),(5753,5,6),(5514,5,7),(7289,5,8),(6343,5,9),(6356,5,10),(7040,5,11),(6895,5,12),(3333,6,6),(6198,6,7),(5731,6,8),(0x6e0622,6,9),(7617,6,10),(5996,6,11),(7290,6,12),(3322,7,7),(5607,7,8),(6921,7,9),(7545,7,10),(5986,7,11),(7741,7,12),(3670,8,8),(6365,8,9),(6394,8,10),(7040,8,11),(6849,8,12),(3317,9,9),(6507,9,10),(6668,9,11),(6469,9,12),(44595,9,13),(0xcab25,9,32),(0x5b8d38,9,44),(0x25359d,9,47),(0x4661ff,9,50),(3164,10,10),(6735,10,11),(6243,10,12),(3332,11,11),(6736,11,12),(0x1e80d3,11,35),(0x37f81c,11,46),(3028,12,12),(56350,13,35),(41540,13,43),(52716,13,49),(60711,14,29),(0xa121a,14,35),(9617,14,46),(36044,14,49),(0x68db3,14,52),(22345,16,43),(0x3c2e0,17,52),(23442,18,43),(0x6f4a0,18,52),(0x134fca,22,35),(8392,22,40),(7407,22,43),(0xa642c,22,49),(0xb8c20,22,52),(0x1f7a2,24,29),(42247,24,32),(57703,24,45),(14391,24,52),(3441,25,43),(0x722f9,25,49),(3293,26,40),(0x25a9b,27,29),(27704,27,52),(0x50120,29,31),(0x123668,29,35),(7110,29,43),(0x2463b,29,44),(0x4419c,29,47),(134,29,49),(0x3e06a,30,49),(0x42832,31,35),(0x405f0,31,46),(0x3905a,32,47),(83381,32,48),(0x7aa34,33,49),(0x864be,34,44),(32875,35,42),(0x1a6ad,35,43),(0x3f628,35,44),(0x20541a,35,46),(0x81565,35,47),(0x19e3e,35,49),(0xa0219,35,51),(18575,39,40),(5359,39,47),(2231,40,43),(3796,40,44),(39131,40,51),(22146,43,44),(692,43,45),(63115,43,47),(15615,43,52),(0x195f21,44,44),(98870,44,47),(0xdf807,44,49),(45692,44,52),(42458,47,48),(0x6d9dc,47,50),(0x7e4c9,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(972,![25,10,-40,0,-29,21,-27,-10,24,-12,-6,13,14]),(655,![8,-1,-21,0,-4,8,33,40,6,-6,-19,6,-30]),(1301,![28,-8,1,0,-24,-2,-15,28,-9,29,37,-40,-7]),(55427,![2,1,-2,0,-2,1,-4,-3,1,0,2,-1,2]),(624,![40,17,-7,3,-29,-23,20,37,-23,10,16,-16,5]),(207,![2,-2,-5,-40,-6,2,20,-15,2,11,4,6,0])]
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
theorem conclusion : AffineWireTree.Solves t615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N615

namespace W113Vega13.C08.N616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11ca0f541a8932dde900,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c02053305320a2f0f2e0a2d05250a230220061202111e15]⟩,⟨2,0x6c2c7d312d5a5b52baa,0x2010010001111,[.raw 2 0x3df7f55 23 0x12c02030405330f320f31052f0a2302200612020e1411]⟩,⟨2,0x5c99c05825bef7d5d1e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x4b095ef20b46fd26d0a,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x12c020a330f2e0f2d052514230620061d061c020e0a092315]⟩,⟨2,0x18fdee696027c237664,0x1020010001111,[.raw 2 0x1ff7f55 23 0x12c02030405330a320a310a230220021d041c020e0f11]⟩,⟨2,0x21401d1a8275df64b52,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x1e18f8e496410e515a0,0x2101101110000,[.raw 2 0x375d5ff 23 0x5330f320f31052f0a2302200612020e1411012c020304]⟩,⟨2,0x4a0f09d20022611e556,0x2101101111000,[.raw 2 0x375d57f 25 0x53305320a2f0f2e0a2d05250a230220061202111e15012c02]⟩,⟨2,0x19943aa135ccca97a62,0x1001201111001,[.raw 2 0x1f7d57d 23 0x3a92d0b2b062a0a21321f0a173c163c1203c211013102]⟩,⟨2,0x5214660e9ec3473f56e,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x8f0b61b61e2a379b140,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0xe97dc244cd0ace3649c,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d33052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0x11a8f74d9db9e5361bc2,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x1933012b012a1907012e020604]⟩,⟨2,0x6c6c237b9fde5d16bc2,0x1001020111001,[.raw 2 0x1f7f57d 25 0x3c2330c2b062a01283c1f0a1a3c163c1203db110131020604]⟩,⟨2,0x481a89d1093addf68f4,0x110210000110,[.raw 2 0x35f7fd7 23 0x1310203a92d0b2b062a0a21321f0a173c163c1203c211]⟩,⟨2,0x8f388d3f7641bc6bc48,0x110101020011,[.raw 2 0x35ddff5 23 0x533052f052c14240a230220021f061d0f110133020204]⟩,⟨2,0x2276baa538e66b61020,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,0x1648f661afb6ebc511c,0x110121001110,[.raw 2 0x35ddf57 13 0x12e0206041933012b012a1907]⟩,⟨2,0xc74fcc32f915c7480c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t616.length) := [(0x5ed65676b50005849c4,6,42),(0x197c640f79b15dc1e94,9,41),(0x367e5a4d8fc2cf2a6f6,12,43),(0x1424eebb2421939c5610,13,22),(0x101c5a31e418f8e0fa44,13,47),(0x83cd60f96a3d09d4bb4,14,25),(0xdc4752988c8c3179a96,14,44),(0x699e1e25706173e23de,14,47),(0x1d0b7992b91f033ee350,16,35),(0xd70d497889fbc5ce52,16,43),(0x13f68062619f1f079e3e,16,46),(0xea74738a01267f7c138,16,47),(0x35c33959412a8b2d9ec,16,49),(0xcd443fc9ef61a201e8c,17,17),(0x2f5eb9d0c7d50851550,17,26),(0x15159d8b748a11a72e8a,17,48),(0xd94de5f0207fd28e6e6,17,51),(0x5a58075afad7bd1da5c,18,25),(0x1a5cff9350588365844,18,43),(0x29cf9140571b9a3c3fc,18,51),(0x107c6dcb24358ea62dc4,19,35),(0x1c8785ea1ff0b60f86d0,19,47),(0x2832654ad1f882433ee,19,49),(0x3a0d4b539b525e342d8,20,21),(0x6a8b3ad145964a28758,20,22),(0x3fff087da6008430a94,20,35),(0x835e8a4bed64a87a6e0,21,29),(0x59d58239619e5b8596c,21,50),(0x7da99563c11505a43c0,22,32),(0x8a89b57373ce719828,22,38),(0xb0ee3201f136ad14fb6,22,39),(0xd5823abd828e12c04,22,41),(0x3dd05ba26126fe171a00,22,44),(0x11bc184fbc5efeffd3c8,22,49),(0x2163e391802a0aa2630a,23,51),(0x1f39b9a91b1726c74750,24,35),(0x229bbf736d3036672d06,24,50),(0xd9495dc8bb189e78fb2,24,51),(0x90e55ec43bd0828bec,25,27),(0xd4e08537cd85a0d3ac,25,28),(0x986f349525dbc1fa048,25,29),(0x905e8a66f06fe0a055c,26,32),(0x12edbae8f414e82a6a44,26,51),(0x194307e1f06c5a8c6fc,27,29),(0x64da038415ba28c2c90,27,30),(0x187922478b35e99d2088,27,50),(0xaecb92d4e671242ffe0,28,29),(0x58cb1426f72ca25090e,28,39),(0x739990bd89535251344,29,31),(0x131aeef37aca00e5bb4,29,40),(0xbb18e0cdd152c3dd96,29,42),(0x4cf6685bab21fa25c48,29,43),(0x27e7ba97260646c59dc,31,40),(0xab46a66eb9e0faa252,32,43),(0x6c7b685e6fc1127690c,33,35),(0x244ccc5260c0f890562e,33,49),(0xa40a324a702087f6cb4,35,41),(0x495ac78da66082ffe47,37,43),(0x4cd4ea1bfcee41f4de,38,51),(0x24fb3006b7e3a11f57,39,42),(0x305c3302f43187be9,40,43),(0x1531ba40ca2be282077,40,44),(0x360fbe0fb056acea1cf,41,46),(0x14f4301584093b651b4,42,44),(0x22a08ea272b3d16671,42,45),(0x99a4334da7a3cf876f7,42,46),(0x6cef522e31f931502d8,42,50),(0x4d3a8969101fc12f7c2,42,51),(0xa830c6313d969a726e3,43,44),(0x3d7603c77d867b96575,43,47),(0x24dc015c116073286de,43,48),(0xd09134439ca93e8eb3,43,50),(0xc3b6366aa7f3f549276,43,51)]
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
theorem conclusion : AffineWireTree.Solves t616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N616

namespace W113Vega13.C08.N619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x20cea,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x26741,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,11143,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0x754ad,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,17296,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩,⟨2,26137,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13302012e020604]⟩,⟨2,0x1be14,0x1001000111002,[.raw 2 0x1f7f57f 23 0x13302192f192c022b012a012632240a1f141e141b6413]⟩,⟨2,58916,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t619.length) := [(7132,0,0),(13276,0,1),(12608,0,2),(14744,0,3),(11671,0,4),(14400,0,5),(14124,0,6),(14150,0,7),(14150,0,8),(13744,0,9),(14469,0,10),(12618,0,11),(12632,0,12),(7050,1,1),(12916,1,2),(13640,1,3),(13825,1,4),(13952,1,5),(13238,1,6),(13102,1,7),(13298,1,8),(12366,1,9),(12857,1,10),(14474,1,11),(13552,1,12),(7898,2,2),(12765,2,3),(14573,2,4),(11852,2,5),(13784,2,6),(13954,2,7),(12957,2,8),(15167,2,9),(13695,2,10),(13250,2,11),(14288,2,12),(45899,2,37),(54933,2,38),(7636,3,3),(13517,3,4),(13491,3,5),(15232,3,6),(14431,3,7),(12507,3,8),(13339,3,9),(13489,3,10),(13654,3,11),(11765,3,12),(7281,4,4),(12552,4,5),(14407,4,6),(13975,4,7),(12474,4,8),(14093,4,9),(12928,4,10),(15259,4,11),(14377,4,12),(7476,5,5),(12699,5,6),(12867,5,7),(14357,5,8),(12161,5,9),(13472,5,10),(13338,5,11),(13190,5,12),(7596,6,6),(14500,6,7),(12087,6,8),(13828,6,9),(13339,6,10),(13714,6,11),(12164,6,12),(0x6c33e,6,24),(7090,7,7),(12755,7,8),(14053,7,9),(13645,7,10),(13128,7,11),(12631,7,12),(7508,8,8),(13366,8,9),(14125,8,10),(12225,8,11),(13878,8,12),(7701,9,9),(14235,9,10),(11968,9,11),(13541,9,12),(0x1c6c5,9,38),(0x555b2a,9,44),(7153,10,10),(11933,10,11),(13098,10,12),(8008,11,11),(13731,11,12),(0x6f5bb,11,35),(82815,11,43),(7484,12,12),(33160,14,24),(0x1aae1,14,25),(0x55ff8,14,29),(0x114a64,14,35),(0x21f2e,14,39),(24964,14,43),(0x43aca,14,45),(0x3fa67,14,46),(38670,17,25),(0x227bf,18,44),(80641,23,44),(17385,24,29),(0x54b09,24,44),(0x87765,24,45),(0x6c688,24,47),(0x25245,25,27),(6546,25,29),(27670,25,31),(2376,25,32),(1552,25,42),(0x3bfc3,25,45),(0x50792,25,49),(0x479d1,25,51),(72449,27,29),(0x474ac,27,39),(21267,27,44),(0xe1cd4,27,45),(0x283ca,29,31),(10364,29,42),(7981,29,43),(84887,29,44),(0x7f5b5,29,47),(53733,29,48),(0x488fb,29,51),(0x6d582,31,35),(0xdf9cc,31,46),(0x2f2db,32,35),(14667,32,43),(33417,35,42),(0x109492,35,46),(0x34cd53,35,47),(0x12bd97,35,50),(0x194c2b,36,51),(0xfde23,37,39),(43054,37,43),(0x5e08e,37,44),(0x4a11e,37,50),(2698,38,43),(9043,38,50),(0x2403b0,39,51),(2581,40,43),(16437,40,44),(7230,40,50),(48628,42,46),(2189,43,43),(25438,43,46),(0x29535,43,47),(19941,43,50),(0x233d18,44,44),(6797,44,45),(0x15593b,44,46),(0x6e9d4,44,47),(0xc9d88,44,51),(0x13eb4d,45,47),(0x1a6879,45,51),(0x1c3164,46,47),(0xb6a36,46,48),(0x3c371,46,49),(0x60703,46,51),(0x8e2c4,47,48),(0x4b570,48,51),(0x15b836,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(365,![26,-20,13,38,-8,-18,40,32,-15,33,21,-31,-35]),(381,![29,0,-35,3,-40,33,-16,-8,30,-14,16,-28,-13]),(247,![8,21,-34,38,7,15,25,6,-26,-39,-22,40,-27]),(12488,![0,2,-4,4,1,-4,-1,1,3,2,-3,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N619

namespace W113Vega13.C08.N622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3811f,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,72776,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2a63d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,24135,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,15530,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0x59897,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,23490,0x1001002111001,[.raw 2 0x1f7f57d 6 0x13102013302]⟩,⟨2,70811,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩,⟨2,23224,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t622.length) := [(669,0,0),(3148,0,1),(3711,0,2),(2270,0,3),(2264,0,4),(4736,0,5),(4391,0,6),(3203,0,7),(2602,0,8),(3094,0,9),(3226,0,10),(3835,0,11),(2206,0,12),(1511,1,1),(2787,1,2),(3402,1,3),(2676,1,4),(2892,1,5),(2973,1,6),(3213,1,7),(3344,1,8),(2958,1,9),(3092,1,10),(2843,1,11),(3166,1,12),(1409,2,2),(3333,2,3),(3814,2,4),(2041,2,5),(2195,2,6),(2805,2,7),(3140,2,8),(2999,2,9),(2686,2,10),(2629,2,11),(3652,2,12),(853,3,3),(4279,3,4),(3217,3,5),(3390,3,6),(2148,3,7),(2340,3,8),(2048,3,9),(1549,3,10),(4526,3,11),(3253,3,12),(1056,4,4),(2298,4,5),(2069,4,6),(3548,4,7),(3515,4,8),(4656,4,9),(4126,4,10),(1971,4,11),(4111,4,12),(1977,5,5),(3938,5,6),(3748,5,7),(3144,5,8),(1887,5,9),(3717,5,10),(2190,5,11),(1052,5,12),(1909,6,6),(3833,6,7),(2921,6,8),(2493,6,9),(3721,6,10),(2096,6,11),(1734,6,12),(0x12ec76,6,52),(1396,7,7),(2408,7,8),(1875,7,9),(2202,7,10),(3691,7,11),(2465,7,12),(1196,8,8),(3537,8,9),(2406,8,10),(3613,8,11),(3616,8,12),(1339,9,9),(2464,9,10),(4061,9,11),(2510,9,12),(0xe7325,9,35),(0x194dc,9,43),(0x5882cd,9,44),(0x943c6d,9,45),(0xf2565,9,51),(1167,10,10),(4093,10,11),(1915,10,12),(815,11,11),(3724,11,12),(84082,11,43),(2447,12,12),(76762,13,44),(58539,13,48),(61503,13,49),(0x5a3da,13,50),(70039,13,53),(0x7a498,14,29),(0x2c85c,14,45),(12870,18,29),(0x60046,24,44),(0x31c4e,25,27),(11795,25,42),(94730,25,44),(0x5a461,25,49),(0x29669,25,50),(0x216ced,27,35),(0x193a5,27,45),(0x195d9d,27,46),(6748,29,31),(16917,29,32),(9661,29,40),(20441,29,42),(17547,29,43),(42526,29,49),(0x7c62c,29,50),(0x2f4ad,29,53),(57140,32,47),(872,34,43),(0xad023,34,44),(0x96043,35,35),(0x1a1f74,35,44),(0x36fced,35,47),(0x2a86b5,35,48),(0x18a96,35,49),(0x59ec69,35,50),(0xa99a9,35,53),(39504,37,43),(270,38,43),(289,38,52),(49062,38,53),(59488,39,40),(726,40,43),(40732,40,44),(4719,40,48),(95322,40,49),(38334,40,50),(14214,40,53),(61283,42,46),(38834,43,44),(25336,43,46),(0x2a425,43,47),(2592,43,50),(0x22c2e3,44,44),(0xd5a22,44,45),(0xb65c6,44,46),(0x96023,44,50),(0x91d3b,44,52),(0x2d7f10,45,47),(0x15b453,45,50),(0xfca9b,45,53),(0x238cfa,46,47),(0x1dd4a9,46,48),(0x13f69d,46,49),(0x24db2c,46,50),(34061,47,47),(0x64eb1,47,53),(0xe4880,49,53),(0x1e11d,51,52),(0x6e0b8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33581,![4,2,-4,0,-4,3,-3,-1,4,-2,-3,1,1]),(536,![21,-9,-14,-11,9,0,-2,-12,10,19,22,-2,-40]),(79385,![1,2,-3,0,-1,3,-4,-2,1,-2,0,0,1]),(354,![21,0,-15,-5,-18,40,33,16,-13,-21,8,-10,-37]),(330,![20,-6,-8,39,-34,-11,-16,23,15,24,33,-40,8]),(47030,![3,-1,-1,0,3,-4,-1,-1,4,-4,1,0,-4]),(1013,![26,-15,-10,4,25,-36,-11,-6,40,-35,8,3,-39])]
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
theorem conclusion : AffineWireTree.Solves t622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N622

namespace W113Vega13.C08.N624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4519f7012d550847cff0c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4464f96119fb54b8cde8,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0x3611439df9371bc516118,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x9343569d3946549fb962,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,0x186220a183514d2b2b1ea,0x1001010121100,[.raw 2 0x1f7775f 34 0x1936012b012619070a350f33052f0a2e0a2d052c012b3c24282302200e1d020d3219]⟩,⟨2,0x77d6b5f953a16cd1bf82,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩,⟨2,0x2d821fb46bb65cf629682,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0xb1bf53e2e39df77b587e,0x1001020111001,[.raw 2 0x1f7f57d 11 0x1936012b01281907013302]⟩,⟨2,0x62ba645b985405101868,0x1001010101120,[.raw 2 0x1f7775f 29 0x136020a350f33052f0a2e0a2d052c012b3c24282302200e1d020d3219]⟩,⟨2,0x116c38c2821c5d492568,0x1001020101110,[.raw 2 0x1f7f757 11 0x136021933012b01281907]⟩,⟨2,0x520907804f46a151c31c,0x110101010021,[.raw 2 0x35dddfd 29 0xa350f33052f0a2e0a2d052c012b3c24282302200e1d020d3219013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t624.length) := [(0x241acde2ad51335d2d86,11,41),(0x3ea1f114d983b3f8b618,13,14),(0x4ada5e3e1b1ae63cc0e8,13,43),(0x27d47f2c53d3b9f474e0,13,50),(0x4f1023aa22ced52e1faa,13,54),(0x130d366b6fe7ee1ed0b1c,14,25),(0x1d723bed68a5a4da49174,14,29),(0x5301b3d3247402e0f4ec8,14,35),(0xab5b74733bbfdf9fc8a,14,38),(0x212b7419f078102d703c0,14,44),(0x2384de65a0edd482f47dc,14,45),(0xcc13b9f67ce3f7d1fabb2,14,46),(0x1ed3476b721cc3082c57a,16,46),(0x35a06ccabd8c70663e318,16,48),(0x542a305035f5f3ec3dc38,17,35),(0x1c1e1d4d63e7e6e25ddfe,17,45),(0x28960d82c6dd82bdd5c36,18,46),(0x486a2fede6d3e2bdbf718,18,48),(0xf259b3a31300f22f207a,20,44),(0xd52c60e537860ce22518,21,52),(0x61641dce27103a170a624,22,44),(0x1a699dcc8a08fa82a3928,22,46),(0x2469179259b4d6dda1bcc,24,48),(0x1061892f849bf3d874f4c,24,53),(0x39e9d0f47e22808890320,25,35),(0x68a9c2d66e7f54633542,25,49),(0x74ff1961efd7ce4fb00b6,25,50),(0xc7d00ab813384f3507dc,25,52),(0x1fc1f2b7a8ba234b35a18,25,53),(0x7dcf2bab93fef0bcfc102,25,54),(0x7111ecc488eed1447f78,27,32),(0x62c82aa3e8efbecc4c308,27,35),(0xb572651431dcfc235157a,27,45),(0x2718c062fb5e4f3669928,27,51),(0x11b2c7c143f8a9b29c0c8,29,29),(0x29b02866983ab1eea39d6,29,37),(0x1cb69687215af0eee6a4,29,42),(0x3573c04bb84c6a26d8a,29,43),(0x671eea05aa9a4967be210,29,44),(0x94e8215814b3a93d2e0f4,30,50),(0x2ffc0f750ba6aec5bb89c,31,35),(0xeff0af23197517d2b6e,31,40),(0xf898859f30b267e2b250,31,46),(0x5c7f93f4ec5fe5bbdf28,31,52),(0x1fe18b0d98360549b6a6,32,38),(0xd5f5918119b0142cec2,32,40),(0x3b79eb535a60c86b9a870,33,35),(0xccd99ab70f5b61739cc6,35,42),(0x5df64ff2646ac030c00c,36,40),(0x374683840d6d1765f53,38,38),(0x1dafcf86aeb42b2316eb,38,43),(0x8e1fafacfc7b2cd5b836,38,44),(0xc0adb65fbcea68449fb9,38,49),(0x198e0f0544a0df80a135a,38,51),(0x3e50663750bd0cb7a755,38,53),(0x23df1e78cd025e2271770,38,54),(0x1dab3ed6b1fd51c1b1d0a,39,50),(0x1fd3d809555402edb9eba,39,52),(0xee8a3e82db4a1bbf619,39,53),(0x15655b59b5c4ced14ad,40,40),(0xebc4a9c331f33acbc8,40,43),(0x2c36b04ae175792ca735,40,44),(0xadf3f6741af99c124685,40,49),(0x10010672d6a9bd5bdd09,40,50),(0xc81e84156c181c756815,40,52),(0x282c06f41bb8a484d5b5,41,47),(0x22823879598384a7537f,42,45),(0x5f894627a6ef81936dd,43,43),(0x216680c4578f4db26f46,43,44),(0xb129b3228a712d428ec3,43,47),(0x121c595ea92197f90d88,43,50),(0x9b00eb4f6a2c5be4d31a,43,53),(0xe41d9daef87fcf359026f,44,44),(0x12ae52fae0ac56f4e06cb2,44,52),(0x4366b19f89e3283dd0322,44,53),(0x525344f478b880619753,45,54),(0xc7130676b90fb70348ef1,46,50),(0x23dcf65242a014f52e406,46,53),(0x41cd2cafc7dfbe2d7f575,47,48),(0x45727b7c35271e1a8c4e9,51,52),(0x53e66a9a7a1619ffe72cd,52,52)]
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
theorem conclusion : AffineWireTree.Solves t624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N624

namespace W113Vega13.C08.N626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x31b555b6b9767da98a5ee,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x3119133993d43d959f7be,0x110110002110,[.raw 2 0x35d7fd7 6 0x12e02013102]⟩,⟨2,0x68e9981bb286d6d071ac0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xfdac5669949f30f89bc4,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x12c0232371935322e322d032802260196230a200a1e281d019615]⟩,⟨2,0x113026f5eadeca03213b4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020137020b020606]⟩,⟨2,0x1d6e83c515334a12ab68e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩,⟨2,0x7af4193d0967bf794af00,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x89fd4dcc925c26817034,0x110112000110,[.raw 2 0x35d7fd7 6 0x13302013102]⟩,⟨2,0x1df78893766df364f3ada,0x1110010000211,[.raw 2 0x15f7ff5 10 0x12c020b040137020604]⟩,⟨2,0x25a3a9517ec175770898a,0x120101010001,[.raw 2 0x37dddfd 16 0x136020134012f012e012d012c02230c]⟩,⟨2,0x1b5540f5c0ba5f0a0c824,0x1001000111201,[.raw 2 0x1f7f57d 12 0x1370131012c020b08013302]⟩,⟨2,0xa22ea72d8ca4fb99f6c4,0x101100111200,[.raw 2 0x375f57f 10 0x137020b04012c020604]⟩,⟨2,0x7ff294e65e1b167241f6,0x10100121100,[.raw 2 0x3ddf75f 18 0x1370136012e012d012c02230c012f020704]⟩,⟨2,0x135eb4bbc644b3bd18fde,0x1021010101110,[.raw 2 0x1f77757 16 0x134012f012e012d012c02230c013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t626.length) := [(0xf64ff9c7eccdbf0e0e98,13,25),(0x458a089d5adf3d12f4d4,13,43),(0x9faed25252860bca601e,13,44),(0xc63cd6b3b843ba38bb59a,13,50),(0x490bd49f35198255c3d2c,14,25),(0x36fa6d30e0fd3fe8c2508,14,29),(0xbc797c1d4dfa69bd413a4,14,35),(0x7e01e5a23d28097df11a,14,43),(0x139f9ff0b338d02d8c490c,14,44),(0x1028dc4dddf4fe28375576,14,45),(0x1d26138385c7ccaba114dc,14,46),(0x139ec8bfa0d07ce41d5170,17,35),(0x1cfa7133df27a06c9df38,17,46),(0x7c028e4fb8f82d0746900,18,46),(0x3f9823a096b7907d5314a,18,48),(0x7adc57305dbfffcab0df8,20,44),(0xe9b19701078af6079ec,22,44),(0x227cdbe64871ecf305aa4,23,35),(0x1fde7e11c38b1fe3ff20,24,43),(0x774b34c2db2055364d1de,24,44),(0x124578a8ce2ce7adb9fbc8,24,45),(0x2262e1200fb0b0fae4448,24,53),(0x140849e53e3740740ee00,25,25),(0x108156dfd9a11f72378b2c,25,35),(0x6480db03e68560ac4bcc,25,38),(0x4a89a3ff2264ac205d230,25,50),(0x17900dbc486b1b16f868c,25,52),(0x336da97b6693c50485ec4,25,53),(0x1298e409690dd729b047c,25,55),(0x2584d6ae808603990f00,26,35),(0x394fa057ffc9f488679cc,27,29),(0x21a68276e02f3709f05558,27,35),(0x1631cad6b0035320506df0,27,45),(0x16e4c28c8accaeca6e9c2,27,54),(0x232f4ee5488cd11e9222,29,42),(0x23f9b0b43adfd20a451e,29,43),(0x45e17b1fb36960ed9d1e8,30,50),(0x90d22607b66ef28c1ad6c,31,35),(0x828300ce52aa5c6728484,31,46),(0x80c95c74a260a8e9d8c24,32,50),(0x9626882be4e26eac8766,32,51),(0x15865e0d43e46a5faeee,32,55),(0xf491309444896dee2f7e0,34,34),(0x1524e049be1fe38a017ade,34,48),(0x3ab451666275f5df78e2,35,42),(0xd44aaf270aae548e1,38,38),(0xed4c80f516a563e6217,38,43),(0x1b026a8dc8372fc32281e,38,49),(0x10ccb2431f8464888204c,38,50),(0x2f952b8e79dc47637ab82,38,51),(0x2f71492ff4bf3abbfd8db,38,55),(0x1b960a11fb15b455b284ea,39,50),(0xab49e9abffa8fa3fa74,40,43),(0x1076804a6ac791447156c,40,44),(0x20ea4436ede2c1ae377a,40,45),(0x22846bb697b9ac616ce30,40,49),(0x9c6e45529971ce9ecb87,41,55),(0x8170b4e7892172762a36,42,44),(0x7fc6c4ca6ff7b154a102,42,46),(0x7b84f5fef11d0c4b9d7f,42,53),(0x2e79d009a6d854a0a85c,42,55),(0xf9a6fce965d8bad69fa,43,43),(0x7c3f1d717a0a8c81b892,43,44),(0xe659f339775ddcdba69f,43,46),(0x12a5a2aedf9c0335816c4,43,47),(0xe51d958f9a9bf5084adb,43,53),(0xb2359faafd81f24a107ae,44,44),(0x2b0c8e70d1b1d4ecb75ebe,44,52),(0x123a89168a39375dd47512,47,47),(0x1e140a8a49d5cd8ac991ca,47,48),(0x17de22ae0d83c8ae0036d7,47,55),(0xa618009f9ff43433cc3df,48,48),(0xa6c702c55de463eb170d0,51,51),(0xcfe94f4b2d6acac27be7,51,55),(0x1372cb2ba90f632cb9419a,52,52),(0x96feec89229fe3e8b0f5a,52,53),(0xbd4b10ffdc56fdb2700a1,54,54),(0x18ff927e454fa49ae399d,54,55)]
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
theorem conclusion : AffineWireTree.Solves t626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N626

namespace W113Vega13.C08.N627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1bc4dbd6d816a078d49d2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xdfff7c4f11e4812169fc,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x2db3b09f61c74851ad5e,0x1101001020011,[.raw 2 0x177dff5 11 0x12f02012b192701261907]⟩,⟨2,0x7efd34f29131a33c69be,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xfe6661acb43072dbb5c6,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x49ecac215d29c5b8e64c,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x1e1183d219d488962bb3c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201370134012f06]⟩,⟨2,0x7c0d1b3fb3a29e4f44ac,0x120110001110,[.raw 2 0x37d7f57 16 0x12e0201360134012f012d012c02230c]⟩,⟨2,0x1b83ab3fd8779acebe08,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,0x10a0b06267c057789b792,0x120101010001,[.raw 2 0x37dddfd 16 0x136020134012f012e012d012c02230c]⟩,⟨2,0x5c50a28cbb01624ce32a,0x1020010101110,[.raw 2 0x1ff7757 16 0x12e012d012c02230801360134012f06]⟩,⟨2,0x608438a96e91cc6f9224,0x1001002111001,[.raw 2 0x1f7f57d 6 0x13102013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t627.length) := [(0x3356c8e516f07d20bd24,13,25),(0x5798b4de5bdb65c3e9ba4,13,50),(0x1309c0100f5f652a74370,14,25),(0x9083c5a79eaab4c8f83c,14,29),(0x9d7365dfe4956a0671c0,14,35),(0x21f1d246769be30cb1930,14,53),(0x22c063e107f696f942c,16,46),(0x1399c878334353b56f5d2,16,47),(0xb1b078b78b580df8d33c,18,46),(0x31bcdcf88ef72ec64a602,18,48),(0x5f61030de668cc4f0366,19,47),(0x55ff7d6f085a4716094,20,34),(0x8a5232f0a7032adbec62,20,44),(0x9e20dd375c032a23cab4,21,25),(0x26493029639491a3ddaa4,22,35),(0x3eceb8720404650bad060,22,46),(0x1ad63b02362a1eac6424,22,53),(0x7d82fc9c3e0930968802,22,55),(0x1eebc95d883315c217d8,24,24),(0x3763df66218452149b0a4,24,45),(0x5efb23c8262d255b9a50,25,25),(0xe1a93407e44baf7a390,25,26),(0x8c0180662ca4f61555b8,25,32),(0xc88f911db1565540da,25,38),(0x2b51c08785acb831533c,25,43),(0x78fc59c692f3f04a3cda,25,44),(0x3d2ffa965294242abaad0,26,35),(0x3483476ef75b10bd260,26,46),(0x9ca3fa4171d9c84b8152,26,55),(0x4fe4c2f6eaf5f3f81598,27,29),(0x4045d6e89ff12f743ae7e,27,45),(0x50cb2e21cc0b16bab09a,27,51),(0x1aec3f3cefed4529665f2,27,52),(0x225678fbc1d91ecd4936c,28,35),(0x2f9a1f0455feecfd6c1c,29,30),(0xb3a407d17f5925d6896,29,38),(0x32c6ba2397e7b989226,29,40),(0x1db25e1736193b55aef0,29,42),(0x4b12a297447fa0f709c0,29,43),(0xd0d63b11b2ca0e7c9906,29,51),(0x41e5043e2ae53070ca976,30,46),(0x6f76abe7a98890f5789d8,31,35),(0x119df620c435d37615180,31,46),(0x8511461c67540b742d9e,31,51),(0xb24d75a311b36cb959c,31,52),(0xb9d5db0f650481e7afda,32,47),(0x1c3b74cb81454f7515996,33,46),(0xfc90eb1a92daf018456,33,55),(0x892bddc41dcae7a302aba,34,48),(0x453bed4652d894bae932,35,40),(0x22008f940a71937c37a6,35,41),(0x161be92da4f306d8aae28,35,42),(0x45c8728db587f23bd4a2,35,43),(0x4d1cbb5c752642638f788,35,53),(0x493404a39c503dda584b,37,39),(0x1b04faec90b65f6b3a8e,37,43),(0x37f0733bd6d9d70dba727,37,44),(0xad0877d75dd30d44a14,38,49),(0x649fdfdbc87468870bd5,38,51),(0x5ade90241cc0e3834c2c,39,40),(0xabb34d4bf3c19b3b4f4,39,42),(0x5e53c0b52c0551a7c40,40,43),(0x38e6b1723dd4825da25,40,44),(0x7cbb79fd7a6039ac6a8e,40,49),(0xcfae742190fda777e53,40,50),(0x8e37568316f2778f8f2,40,52),(0x53620b38fcec5a7616e,41,44),(0x3a2f57d5bb0f3a81c969,41,47),(0x3496652717567463676,42,44),(0x10883143229ff79a9b26,42,45),(0xd8a9aa432156ae90ed95,42,46),(0x10f743325c6f158a4f441,43,46),(0xf44ec24bd3076befd02,43,47),(0x1b45bd838673aba9e88a,43,54),(0x60a771397a8ead9daf80,43,55),(0x78e86b23c9c6d42c90d9f,44,44),(0x8a9988a8a51c1e2b9f4d8,44,52),(0x12c5feb132bfee61589c4,51,51),(0x3316c7c1581f04ef7c0d6,52,52),(0x3bcaa57f5649e658c47e3,52,55)]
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
theorem conclusion : AffineWireTree.Solves t627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N627

namespace W113Vega13.C08.N630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ee2cfa36ebd40ef70b8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x30535a557d56a83ff96c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x21420208fcaf52fb0808,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x24ab502511bfa3ab89c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x2292decfb7f9df4b0150,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x1aafd814bbcf1e604c20,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x2b6e5d5a64e8bab3610,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x5e78dbb8a835e2bd22bc,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201360209020706]⟩,⟨2,0x935732405449d36dcf8,0x2100001010011,[.raw 2 0x37fddf5 8 0x134020135020704]⟩,⟨2,0xc871daf44ec80dadba0,0x1100001010021,[.raw 2 0x17fddfd 8 0x134020127020904]⟩,⟨2,0xaa85f1709a5fb0c2370,0x1000110121100,[.raw 2 0x1fd775f 21 0x19341930192c012b0128141e1e184b0f0136020904]⟩,⟨2,0x13862fde972b3ef7654,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013602]⟩,⟨2,0xcc759480a8447970914,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x229ab061acc28c060f0c,0x1001002111001,[.raw 2 0x1f7f57d 6 0x13102013302]⟩,⟨2,0x7fbc96b2752219ca4dc,0x1001001211001,[.raw 2 0x1f7dd7d 8 0x131020133022204]⟩,⟨2,0x1ed105066e3c1b65a3f4,0x110001020011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xd921e4f6279227a2a3c,0x120001010011,[.raw 2 0x37fddf5 8 0x136020135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t630.length) := [(0x7c51bd9eaebbd4f8048,9,14),(0x8f3554b88a4a61c5a00,9,31),(0x938955bcfb8157420500,9,44),(0x25aa29b9c3c0a926133c4,9,52),(0x2686d4305e9b13c04b30,13,44),(0x1decf7eebc3c0e5a6854,13,50),(0x2f974a39655aa84eec58,13,53),(0x792d8cf30eff2282d0,13,54),(0x131cc206e4c68091c930,14,24),(0x1a2d48ea84a942f859338,14,35),(0x1bc5c5360817f0ee1fb4,14,45),(0x26cacede1bf81543e3fc,14,46),(0x13c5fd48e628381f2aa28,16,35),(0x6af69f97ce62cd114878,16,50),(0xd3705318ac621d16ef0,17,17),(0x74ab275c5eb76104efb4,17,46),(0x682a6ec42844a6dd87a8,17,48),(0x2c978175611c14612514,17,52),(0xbeb272dda31459767b40,18,35),(0x47f4ceac3f1d465f2b70,20,35),(0x2a7f14094ac1643c2d50,20,44),(0x123c2c8e32d1f5e097994,20,50),(0x1952bf6e7214f52659c4,21,46),(0x1821e5dc1b353afca450,22,44),(0x1690a5986093ce78dac8,22,50),(0x109a4363ce9846cbca38,24,32),(0x8d94b589fc31d4d82c,24,38),(0x5835ef9c9caf5112737c,24,49),(0x38aa26965c92aa8b0b58,25,25),(0x32e943fa8a07e3b02a50,25,29),(0x26465069882379766524,25,39),(0x8c1e7dc72d33ad0e90e,25,40),(0xee9db5f042fe6a3e7e0,25,44),(0x29c8f7757b1e205a4d8,25,45),(0x49ccffcf8f9a17a92eb0,27,39),(0x31bc8acbe5f27c351e2c,27,45),(0x9c61c5631cb9f7ce0244,27,46),(0x3a49b70acc1f68dcb380,29,29),(0x11e0d51ff5f079c3aa90,29,35),(0x454a18b23168b7c4b8a4,29,37),(0x8a5149539863625d666,29,40),(0xa17750ee03414ef8fbc,29,42),(0x87093fd282bac2533674,29,50),(0x7dc9692f777b527e4e68,29,52),(0x787305837cc0c1f3e2b0,31,46),(0x19204433579c153f0124,32,46),(0x11f53ffae58f158a63960,33,35),(0x122e8deda7c0ca3174ac,33,46),(0x267a1762fa8f3ca5b5cf8,34,34),(0x512144584a60036acf7c,34,52),(0x169b3c79449473b3883a8,34,53),(0x16c2cdfcc7ade03bef698,35,52),(0x24f8f328fce116d00a24,35,53),(0x4162b9421be1e863099a,37,39),(0x160d33c3174a7004ea2,37,43),(0x7175a4fbf810222e7fe,38,44),(0x13b890099efbb169454,38,49),(0x31dfc6130cf14286e81,39,40),(0x16aeac1e42b4ef71c9,40,40),(0xd72492cfcbdf559d3c,40,43),(0x5c73e2737a0533b8249,40,44),(0x126e151cf3a53471af1e,40,49),(0x1dfe5d6b1a8dc1cc309b,40,50),(0x1ad80fb4ba2dc6878c9a,43,46),(0xe5e089424ce9c39d012,43,52),(0x9645a8129580df3b38,43,53),(0xfea7f49485442c44aa40,44,44),(0x20d26c931b109d7e4148,46,49),(0xc10005d08f25424a6c38,47,48),(0xf14f5fcb63d36ebf9d9a,47,52),(0x678027dafeb1f9388a4e,47,53),(0x4698d30b4571c7655446,48,52),(0x234c4648ab34d0d3e759a,50,52),(0x18516b6e0cec2bfeae356,50,54),(0xed301db4ac33f1fdd308,54,54)]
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
theorem conclusion : AffineWireTree.Solves t630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N630

namespace W113Vega13.C08.N631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29b11,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x5d727,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x1c3e2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,66391,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,94356,0x2100001010011,[.raw 2 0x37fddf5 35 0x1340203a93603a93501c82c0a2b012a112801c8271b260a1f501b5a1601be140bf519]⟩,⟨2,9978,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,41983,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,45669,0x1001002111001,[.raw 2 0x1f7f57d 6 0x13102013302]⟩,⟨2,21680,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,49020,0x1001210101100,[.raw 2 0x1f7775f 32 0x1360201e1344b2c032b0529032801962701962414213c201e1f01961d04bf17]⟩,⟨2,1713,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t631.length) := [(4617,0,0),(7333,0,1),(4407,0,2),(7517,0,3),(5491,0,4),(6751,0,5),(5790,0,6),(5702,0,7),(6837,0,8),(4660,0,9),(5688,0,10),(6035,0,11),(5698,0,12),(3029,1,1),(5522,1,2),(7232,1,3),(6574,1,4),(6633,1,5),(5765,1,6),(5699,1,7),(6673,1,8),(5459,1,9),(6277,1,10),(6120,1,11),(6337,1,12),(4071,2,2),(5339,2,3),(7681,2,4),(5700,2,5),(6507,2,6),(6395,2,7),(5651,2,8),(7446,2,9),(6629,2,10),(6544,2,11),(6890,2,12),(0x13befc,2,35),(2981,3,3),(4668,3,4),(6558,3,5),(7075,3,6),(7965,3,7),(6489,3,8),(7069,3,9),(6260,3,10),(5849,3,11),(6040,3,12),(3738,4,4),(5297,4,5),(6795,4,6),(6481,4,7),(5276,4,8),(7538,4,9),(6370,4,10),(6421,4,11),(6406,4,12),(3426,5,5),(6612,5,6),(6888,5,7),(6817,5,8),(6295,5,9),(6294,5,10),(6344,5,11),(6134,5,12),(3990,6,6),(6794,6,7),(6626,6,8),(5794,6,9),(5704,6,10),(7367,6,11),(4952,6,12),(0x11f6d4,6,29),(2992,7,7),(6966,7,8),(5116,7,9),(5792,7,10),(7367,7,11),(5776,7,12),(3387,8,8),(6389,8,9),(6305,8,10),(6291,8,11),(6132,8,12),(2911,9,9),(6653,9,10),(6832,9,11),(6825,9,12),(0x30117,9,25),(34889,9,38),(0x4e9aab,9,44),(0x5c559,9,51),(3724,10,10),(5779,10,11),(7129,10,12),(3469,11,11),(5694,11,12),(9669,11,43),(3881,12,12),(64452,12,43),(42317,13,43),(81172,13,44),(33518,13,54),(96810,14,25),(7448,14,43),(37101,18,43),(0x4ac9b,20,35),(22919,24,27),(0x19e49,25,27),(0x26b19,25,44),(0x5b534,25,49),(0x1da3d,25,50),(0x26cdf,25,53),(0x5b247,25,54),(54017,26,35),(0x47ed1,27,29),(0x2f6d0,27,35),(2460,27,38),(0x62e96,27,45),(0x17d1b4,27,46),(0x1acaf,29,45),(36860,29,49),(0x669a9,29,52),(0x668f4,29,54),(0xe8dfc,31,35),(4151,32,52),(0x6092c,35,39),(58529,35,42),(0x60b19,35,44),(0x18df64,35,46),(0x51051c,35,47),(0x9fa8f,35,50),(0x115f02,35,53),(0x4b3d7,35,54),(0x1b08f,36,52),(1270,37,43),(0x8ae97,37,47),(0x30817,37,49),(0x555ba,37,50),(10733,37,52),(1778,38,43),(77246,39,40),(1202,40,43),(877,40,49),(9330,40,50),(6032,40,54),(82843,43,47),(33775,43,50),(49193,43,52),(52221,43,53),(0xb9638,44,44),(0x9da41,44,46),(0x1a215,44,50),(0x1a85f4,44,54),(0x3555b5,45,47),(0x10e497,45,50),(94366,45,52),(0x45865a,45,54),(0xf149c,46,49),(0x230c3c,46,50),(0x4871c4,46,52),(0x234f18,46,53),(0x239b96,46,54),(0x87acd,47,51),(0x687ca,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(210,![27,11,-40,-2,-33,25,-26,-10,25,-10,-3,3,5]),(990,![6,1,-15,3,-1,8,40,6,8,-7,8,3,-38]),(204,![18,16,-4,-40,-15,-9,6,29,-12,34,8,-21,3]),(254,![15,29,-33,22,-19,-3,-40,-31,-3,2,39,-34,38]),(38507,![1,2,-2,-1,-2,4,-2,-2,4,-3,-4,2,-1]),(296,![40,14,-36,33,-37,17,9,14,17,-25,-17,2,-16]),(1618,![20,16,-7,-15,-25,0,-31,-7,0,10,34,-40,27])]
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
theorem conclusion : AffineWireTree.Solves t631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N631

namespace W113Vega13.C08.N632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3ac29,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,41321,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,89937,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,98736,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,10618,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x28687,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x23c7e,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130027d35193219314b2c0128322704266423321d0a0d01fa09320301af19]⟩,⟨2,41810,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,0x283dd,0x1100001010021,[.raw 2 0x17fddfd 8 0x134020127020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t632.length) := [(31479,0,0),(64883,0,1),(65876,0,2),(64710,0,3),(64543,0,4),(64366,0,5),(65192,0,6),(64745,0,7),(64439,0,8),(64893,0,9),(64883,0,10),(64692,0,11),(64758,0,12),(32318,1,1),(64583,1,2),(64539,1,3),(64728,1,4),(64471,1,5),(64499,1,6),(64530,1,7),(64528,1,8),(64528,1,9),(64708,1,10),(64673,1,11),(64569,1,12),(31863,2,2),(64484,2,3),(64605,2,4),(64846,2,5),(64086,2,6),(64541,2,7),(64901,2,8),(64360,2,9),(64381,2,10),(64562,2,11),(64374,2,12),(0x16d285,2,35),(32366,3,3),(64535,3,4),(64715,3,5),(64470,3,6),(64587,3,7),(64586,3,8),(64574,3,9),(64613,3,10),(64674,3,11),(64766,3,12),(32150,4,4),(64981,4,5),(64533,4,6),(64806,4,7),(64984,4,8),(64618,4,9),(64406,4,10),(64625,4,11),(64531,4,12),(32175,5,5),(64727,5,6),(64434,5,7),(64317,5,8),(64678,5,9),(64761,5,10),(64665,5,11),(64761,5,12),(32150,6,6),(64377,6,7),(64742,6,8),(64579,6,9),(64619,6,10),(64910,6,11),(64724,6,12),(99214,6,53),(32130,7,7),(64417,7,8),(64584,7,9),(64748,7,10),(64867,7,11),(64809,7,12),(32151,8,8),(64644,8,9),(64750,8,10),(64678,8,11),(64718,8,12),(32326,9,9),(64635,9,10),(64652,9,11),(64667,9,12),(0x48588,9,21),(0x793c7,9,25),(0x23aea,9,37),(0xe6efd,9,39),(95313,9,40),(0x17bd2c,9,44),(0x28f5b4,9,45),(32288,10,10),(64533,10,11),(64561,10,12),(32183,11,11),(64468,11,12),(32279,12,12),(4206,13,43),(48498,14,29),(12365,14,43),(0x1a635,17,35),(0x547cc,19,35),(0x2024f,20,50),(81382,21,53),(0x6723d,22,44),(96828,24,47),(0x39e18,24,48),(0xa6a33,24,52),(144,25,40),(0x2cbad,25,44),(0x875c8,27,35),(0x9f991,27,45),(0x1714da,27,46),(0x1d0d2,27,53),(0x19e38,28,53),(36448,29,29),(8277,29,40),(36724,29,42),(22655,29,43),(0x2d93f,29,44),(22660,29,49),(0x83ef4,29,50),(0x87868,29,52),(0x24d81,29,53),(0x3101f,31,35),(0x5e34f,33,35),(69893,34,39),(0x87aad,34,45),(0x84dc4,34,49),(70374,35,42),(0xccac7,35,44),(0x8c6ca,35,46),(0x2a268,35,47),(0xbe56c,35,48),(0x39153b,35,50),(0x28f150,35,52),(0xa442b,37,39),(8044,37,43),(0x968bd,37,53),(214,38,43),(49111,39,40),(23591,39,42),(0x5fd83,39,44),(0x33757,39,50),(0x4c7c9,39,53),(3408,40,43),(49595,40,44),(55928,40,49),(14735,40,50),(10699,40,53),(41431,43,46),(4975,43,47),(71006,43,52),(0x12f6fc,44,44),(0x1a18a,44,45),(0x78b82,44,46),(0x30f11,44,53),(0xfb71e,45,50),(0x141c9c,46,48),(0xeb10a,46,49),(0x281069,46,50),(0x1cfe88,46,52),(0x1aa18,48,48),(0x3fa78,48,52),(0x14fb28,49,53),(0xa1b6e,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(730,![33,6,-40,-1,-36,28,-15,10,29,-2,-9,4,-5]),(15146,![0,2,3,-1,-1,1,1,-3,1,0,-4,2,-1]),(299,![18,-9,-9,-14,11,-11,-35,-40,-11,-7,9,33,19]),(73565,![1,2,-2,-2,2,-3,3,1,0,-4,-2,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N632

namespace W113Vega13.C08.N634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,85733,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x2d0c2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x25528,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x1e43c,0x110210001111,[.raw 2 0x35f7f55 23 0x2932e082b032a281f0a1b281628120a1002ac11013202]⟩,⟨2,0x25048,0x1000100121100,[.raw 2 0x1fdf75f 34 0x1300204f13304f12e1a2b012609e223141e02841d0a1c02841b141a02980d0aad17]⟩,⟨2,0x36298,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,76864,0x1001001211001,[.raw 2 0x1f7dd7d 15 0x131021932322e012b012a3223190b]⟩,⟨2,2582,0x110110002110,[.raw 2 0x35d7fd7 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t634.length) := [(7061,0,0),(15716,0,1),(17454,0,2),(15769,0,3),(17169,0,4),(15348,0,5),(16264,0,6),(15510,0,7),(15443,0,8),(15943,0,9),(15140,0,10),(16598,0,11),(15755,0,12),(7678,1,1),(16404,1,2),(15745,1,3),(16841,1,4),(15783,1,5),(15704,1,6),(15656,1,7),(15716,1,8),(15467,1,9),(15514,1,10),(16006,1,11),(15975,1,12),(7313,2,2),(16124,2,3),(15141,2,4),(16049,2,5),(15844,2,6),(16543,2,7),(15953,2,8),(16235,2,9),(16541,2,10),(15333,2,11),(15835,2,12),(7860,3,3),(16030,3,4),(16008,3,5),(15833,3,6),(15699,3,7),(16035,3,8),(15688,3,9),(15828,3,10),(15966,3,11),(16009,3,12),(7238,4,4),(16101,4,5),(15759,4,6),(16246,4,7),(16270,4,8),(15931,4,9),(16542,4,10),(15350,4,11),(15783,4,12),(7913,5,5),(16209,5,6),(16091,5,7),(15766,5,8),(16194,5,9),(15925,5,10),(16092,5,11),(15973,5,12),(7820,6,6),(15718,6,7),(16150,6,8),(0xc0e7c,6,9),(15934,6,10),(15784,6,11),(16081,6,12),(7715,7,7),(16049,7,8),(15581,7,9),(15553,7,10),(16195,7,11),(16033,7,12),(25196,7,29),(7871,8,8),(16186,8,9),(15920,8,10),(16045,8,11),(15944,8,12),(7553,9,9),(15819,9,10),(15755,9,11),(16214,9,12),(41677,9,32),(0x1e3bb3,9,39),(0x5f59cb,9,44),(0x4d7153,9,50),(0x3bc8c,9,51),(7775,10,10),(16398,10,11),(15997,10,12),(7758,11,11),(16045,11,12),(0x6ebf6,11,29),(0x64a33f,11,35),(0x1806fd,11,39),(0x8c7b1,11,46),(0x212888,11,49),(7984,12,12),(11400,13,43),(0xb5c93,13,46),(0x3fed3,14,29),(0xa26d6,14,35),(1560,14,43),(0x52296,14,46),(26769,16,43),(0xa6243,18,35),(0x8a659,18,46),(0x59d0a,18,47),(0x9435b,19,46),(0x93466,20,35),(0x68139,22,35),(7942,22,43),(0x32767,22,44),(0x7fc31,22,46),(0x3b179,22,51),(0x24aab,24,39),(52992,24,48),(43113,24,49),(0x1aef1,25,29),(17843,25,31),(23459,25,44),(26038,25,49),(0x3567c,25,51),(41036,26,46),(0x2c048,27,29),(0x624b0,27,45),(0x4393b,27,49),(0x82b94,27,51),(77935,28,46),(0x11fbf5,29,35),(6103,29,40),(15648,29,42),(37048,29,43),(88155,30,46),(7653,31,43),(78356,31,46),(32462,32,47),(90180,33,34),(0x58ce0,33,46),(0xc7e93,34,39),(0x1e172b,34,44),(0x5bbdc,34,48),(0x197a50,34,49),(25785,35,40),(5777,35,41),(14225,35,42),(23379,35,43),(0x224fc3,35,44),(0x1277a5,35,47),(9978,37,43),(4032,40,43),(294,40,44),(26695,40,46),(26331,43,44),(27418,43,46),(0x19e69,43,47),(0x18f67,43,49),(0x17e0af,44,44),(0x12e398,44,51),(0x83df5,45,47),(40205,47,48),(0xadac3,47,50),(0xadc4b,48,50),(0x1be2d0,49,50),(0x1dc8ee,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(232,![10,-12,15,-14,-2,9,-21,-15,9,-40,-5,-13,9]),(1866,![40,16,-33,5,-35,8,-4,14,8,3,20,-17,0]),(229,![16,6,9,-5,-14,28,-22,-40,28,-1,-20,27,-1]),(0x1f68d,![1,2,1,0,-1,-3,-2,-1,-3,1,1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N634

namespace W113Vega13.C08.N636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,89273,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2d764,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,74099,0x110210001111,[.raw 2 0x35f7f55 23 0x2932e082b032a281f0a1b281628120a1002ac11013202]⟩,⟨2,4172,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,88319,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x3ad10,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,11330,0x1001010110002,[.raw 2 0x1f775ff 10 0x1340201330206020306]⟩,⟨2,63741,0x1001010111002,[.raw 2 0x1f7757f 10 0x1340203040133020604]⟩,⟨2,87577,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13402012e020604]⟩,⟨2,77198,0x110101001112,[.raw 2 0x35ddf57 10 0x1330206020306013402]⟩,⟨2,58996,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,18171,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t636.length) := [(16811,0,0),(32070,0,1),(31748,0,2),(32764,0,3),(33317,0,4),(32752,0,5),(32263,0,6),(32579,0,7),(32786,0,8),(32695,0,9),(32854,0,10),(32370,0,11),(32607,0,12),(0x393690,0,46),(16498,1,1),(33130,1,2),(32856,1,3),(32095,1,4),(32690,1,5),(32663,1,6),(32801,1,7),(32834,1,8),(32655,1,9),(32770,1,10),(32866,1,11),(32713,1,12),(16716,2,2),(32821,2,3),(31581,2,4),(32736,2,5),(33417,2,6),(32949,2,7),(32749,2,8),(33014,2,9),(32920,2,10),(32778,2,11),(32670,2,12),(16255,3,3),(32753,3,4),(32592,3,5),(32577,3,6),(32572,3,7),(32506,3,8),(32588,3,9),(32538,3,10),(32514,3,11),(32603,3,12),(0x1bc6a9,3,44),(0x189eb8,3,52),(16600,4,4),(32852,4,5),(32480,4,6),(32647,4,7),(32763,4,8),(32630,4,9),(32533,4,10),(32761,4,11),(32887,4,12),(0x581b3,4,35),(16316,5,5),(32479,5,6),(32576,5,7),(32616,5,8),(32581,5,9),(32640,5,10),(32514,5,11),(32614,5,12),(16807,6,6),(32748,6,7),(32433,6,8),(0x1d26e4,6,9),(32477,6,10),(32755,6,11),(32480,6,12),(16306,7,7),(32558,7,8),(32648,7,9),(32577,7,10),(32625,7,11),(32612,7,12),(16276,8,8),(32591,8,9),(32648,8,10),(32488,8,11),(32594,8,12),(16458,9,9),(32999,9,10),(32263,9,11),(32426,9,12),(0xdf0b8,9,25),(11724,9,38),(6774,9,43),(0x4cd3ce,9,44),(2334,9,50),(16732,10,10),(31902,10,11),(32313,10,12),(16700,11,11),(32889,11,12),(16408,12,12),(28942,13,27),(29787,13,31),(0x30c7f,14,29),(0xf447c,14,35),(6298,14,43),(0x399a7,14,45),(0xc4f9d,14,46),(0x42447,14,50),(78951,15,46),(0x71970,17,46),(0x4a8d4,18,46),(0x2e29c,20,49),(0x5366a,22,46),(0x309d8,23,49),(94558,24,29),(0x9c393,24,35),(744,24,38),(0xcdb1d,24,45),(0x45711,24,50),(916,25,38),(811,25,40),(0x27c64,25,49),(0x9fe12,26,35),(3667,26,38),(0x32d4b,26,46),(0x2016a,27,29),(0x2e0fd,27,35),(7170,27,38),(0x3ee24,27,50),(86246,29,31),(0x256bb,29,35),(0x36d5c,29,44),(0x1e29c,29,49),(0x245ed,29,51),(0x1aa88,29,52),(5081,31,40),(0x61e7b,31,46),(0x2c319,32,47),(64825,35,41),(60158,35,43),(0x4fef6,35,44),(0x7fd0e,35,47),(0x1e5e92,35,51),(1493,38,43),(31659,39,40),(4343,40,43),(29753,40,49),(6711,43,45),(7389,43,46),(0x22a19,43,47),(68690,43,51),(0x1e42f9,44,44),(0x89fd4,44,46),(0x6f2be,44,51),(0x1686ed,44,52),(0x70c1b,45,47),(0x1cab01,45,51),(0x1c7138,46,51),(0x9a545,47,47),(94889,47,48),(0xc3f03,47,50),(0x6f062,49,50),(60974,49,52),(0xfd04f,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93398,![2,1,-4,0,-4,2,2,2,2,-1,-1,0,-1]),(73,![1,0,-2,0,1,1,-4,-1,1,-1,0,0,1]),(984,![12,3,-22,0,11,5,-40,-5,5,-13,3,-2,7]),(25178,![1,0,0,0,-1,0,0,0,0,2,4,-4,-1]),(412,![11,-3,5,0,-7,3,-4,0,3,19,40,-37,-15])]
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
theorem conclusion : AffineWireTree.Solves t636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N636

namespace W113Vega13.C08.N637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d45c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,96461,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x355e2,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x19dc8,0x1020010000111,[.raw 2 0x1ff7fd5 19 0x12c0219341932192e012b012832233209190f]⟩,⟨2,0x1bd59,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,65323,0x110101001210,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,2798,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012f02]⟩,⟨2,0x1f40a,0x110210001110,[.raw 2 0x35f7f57 11 0x12e02192d012b012a1907]⟩,⟨2,10726,0x120101011001,[.raw 2 0x37ddd7d 19 0x1934012b012819070132012e012c022302090a]⟩,⟨2,66656,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012f02]⟩,⟨2,6058,0x121101111000,[.raw 2 0x375d57f 19 0x19341932192e012b012832233209190f012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t637.length) := [(18407,0,0),(36074,0,1),(35542,0,2),(35874,0,3),(35892,0,4),(35408,0,5),(34454,0,6),(34913,0,7),(35469,0,8),(35349,0,9),(34970,0,10),(35863,0,11),(36258,0,12),(17819,1,1),(35306,1,2),(36042,1,3),(35498,1,4),(35690,1,5),(35298,1,6),(35593,1,7),(35855,1,8),(35775,1,9),(35548,1,10),(35981,1,11),(36100,1,12),(18187,2,2),(35398,2,3),(36833,2,4),(34982,2,5),(36586,2,6),(36468,2,7),(35105,2,8),(36396,2,9),(35880,2,10),(35019,2,11),(34619,2,12),(0x20efe4,2,46),(18413,3,3),(34823,3,4),(35572,3,5),(35069,3,6),(35962,3,7),(35488,3,8),(36615,3,9),(35536,3,10),(36271,3,11),(36681,3,12),(0x15f597,3,34),(18807,4,4),(34779,4,5),(36210,4,6),(35855,4,7),(34738,4,8),(35800,4,9),(35494,4,10),(34765,4,11),(34368,4,12),(18303,5,5),(35509,5,6),(35160,5,7),(36536,5,8),(34820,5,9),(35835,5,10),(36053,5,11),(36165,5,12),(18737,6,6),(36877,6,7),(35472,6,8),(36247,6,9),(36532,6,10),(34779,6,11),(34184,6,12),(18548,7,7),(35123,7,8),(37088,7,9),(36259,7,10),(35062,7,11),(34801,7,12),(0x153f7a,7,49),(18237,8,8),(34755,8,9),(35788,8,10),(36012,8,11),(36126,8,12),(18819,9,9),(35939,9,10),(0x13cef6,9,11),(35413,9,12),(98297,9,14),(0x75896,9,24),(0x70176e,9,44),(0x1ec2f,9,48),(0x13a6f7,9,49),(18095,10,10),(35361,10,11),(35184,10,12),(18276,11,11),(36987,11,12),(0x197b5,11,43),(0x2c4597,11,52),(18788,12,12),(22211,13,24),(0x137ab2,13,35),(11631,13,43),(29708,14,29),(7246,14,43),(0x19cc3e,14,46),(0xb4758,14,50),(0x39729,15,46),(0xbc4e7,16,46),(3294,17,43),(0x1ae6f,17,50),(6091,18,46),(51274,20,35),(0x2b951,21,35),(17009,22,43),(57692,22,46),(17224,24,29),(0x90df9,24,35),(2286,24,40),(0x360fc,24,44),(0xa7b43,24,45),(0x4da0b,24,46),(0xb6874,24,50),(49104,25,44),(95268,25,47),(0xb7715,26,35),(0x48bd0,27,29),(0x1026c4,27,35),(13634,27,38),(8008,27,40),(0x7452a,27,45),(0x97ec8,27,46),(27236,27,49),(29733,27,52),(41460,29,31),(5095,29,35),(4773,31,40),(0x4b1ea,31,46),(0x5c2fd,31,50),(0xb58a2,34,46),(89682,35,38),(53141,35,42),(0x3a194,35,47),(0x391f02,35,51),(0xb6507,37,49),(94671,37,52),(1980,38,43),(16726,39,40),(4943,40,43),(33311,40,44),(16975,40,51),(746,42,46),(76,43,43),(0x1bdfa,43,46),(0x1c028,43,47),(50878,43,48),(40979,43,51),(15400,43,52),(0x23dcaa,44,44),(0x2283c,46,51),(0x68f68,47,47),(0xf7dab,47,50),(0x6b3e2,47,52),(0x1a3853,50,51),(28405,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(745,![21,9,-29,11,-26,17,-40,-33,17,-25,-15,26,40]),(21202,![4,0,-4,2,-3,2,0,3,2,1,2,-4,-2]),(210,![40,-2,-35,16,-34,21,2,34,21,10,19,-37,-24]),(209,![15,7,4,32,0,-22,-16,15,-22,40,-9,8,17])]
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
theorem conclusion : AffineWireTree.Solves t637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N637

namespace W113Vega13.C08.N640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2c21e44d9723ebb92,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x14f3c911cab6cecc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x1e0ea291e34d90dd0,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩,⟨2,0x2dc761a0f8b7c84f4,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x31b4ea60fc336578c,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x62777d6e84664b04,0x1021010000011,[.raw 2 0x1f77ff5 24 0x13202012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x1e8586d5f3dbf8d66,0x120101111100,[.raw 2 0x37dd55f 24 0x12a022903261e2166200a1e141a0a160a12029813013202]⟩,⟨2,0x7d0b2ce4384cc71a,0x1020100111100,[.raw 2 0x1fdf55f 25 0x14320f2e232d232c012b1e2210200214081102102815013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t640.length) := [(0x2e654641ff5e9b8664,1,11),(0x27ef817cf6240dc2,1,42),(0x7d6aa222863b7bd54,2,24),(0x584ef1933b7926788,2,25),(0x2ec01340cc2d542f4,2,29),(0x7468544fb8c9a4184,2,32),(0xa9967b8b7995ceda,2,38),(0xbb70711a148b3acda,2,46),(0x9ea0daeb35cd086e8,2,48),(0x159c82c8e39664d94a,2,49),(0x1b57177bd830db16,3,42),(0x5f7c468b47673f64,6,27),(0x226fee978679e145c,6,29),(0x1712912c922cece488,6,48),(0x2b17ac201bba289062,9,45),(0x2e353adfdee58eae8,9,49),(0x14072ca9f55aa26dae,11,39),(0xaafeb0e20bf96e94,13,43),(0x1494c7591a692ce5a,14,46),(0x2bbd9fe76d2a7d3a4,14,47),(0xef746c5eca71b7dc,15,47),(0x31fff5f3b64bbda2,16,43),(0x21a92da26283d18d2,16,47),(0x793724da24d21940,17,29),(0x5cb2e122c06981c08,17,34),(0x2381785da2cebb,17,43),(0x332d831d2b6a1d4c,17,45),(0x4963b04a5d4510852,17,47),(0x9899d2ba3d33dfaf4,18,34),(0x1ba072a8bba519edc,18,39),(0x9064766e467fcaac,18,43),(0x2894dac5dcc73dc,18,47),(0x4d28ac138e538c5c,19,34),(0x414c84d4461a165,19,43),(0xef746c5eca71b7dc,19,47),(0x17e11c0aaca644490,22,34),(0x6acee224d2900ab1a,22,50),(0x15514a4fe8dbb6444,24,35),(0x5824f91cb48742ae4,24,44),(0x54e4def10df7d738e,24,45),(0xafd8411d981097d8,25,27),(0x2afda72bf276a4f60,25,35),(0x657f850889e01112,25,48),(0x1b1abfcd8c460d9cc,26,34),(0x3fae93a0f58a5646c,26,35),(0x18b819bd6f108350,26,43),(0x5385fc02ceb2a63fc,26,46),(0xeceb1eb26ca54400,26,47),(0x266c94ee54c3f92b,27,43),(0x3797623b066b475a8,27,45),(0x10fb53694b7cbaf3c,27,46),(0x81ebad08a66a69224,27,48),(0xd38e5e80175da5a4,27,49),(0x724031a13f67a9,28,43),(0xeceb1eb26ca54400,28,47),(0x2e9824f38e6bcd590,29,35),(0x3653369f8c26a9e36,29,44),(0x3585962634fa23360,30,35),(0x6ecb225fc5f972e7,30,43),(0xe982996bc5dac4a88,30,46),(0x1622640bd206211e4,31,46),(0x73705e2f37b7e6b8,31,48),(0x7768c3676baeeb6e8,31,50),(0x1a71cbd002ebb4b48,32,35),(0x25fabec8c6e4fd2e8,32,39),(0x165261adf76a4dfd,33,43),(0x2a7ed1ef68cd07b7a,33,46),(0x4179d457997b463d8,34,34),(0x1d84c98e1f14228030,34,44),(0xecb18ba77f1e949b6,35,39),(0x7bc527c44577274ea,35,46),(0x1fe5a51ee85e8c63,39,40),(0xa91de2d00add8419,39,42),(0x1d308865a3756348,42,45),(0x62db972dca3d50a4,42,46),(0x39be05ee2b72905,43,43),(0x6b6512f3a485370e,43,46),(0x5aefbb7eeff32347,43,48),(0x232390c08293f9580,44,48),(0x1084f5157029d77678,44,50),(0x1c54c540a8b6e484c,50,50)]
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
theorem conclusion : AffineWireTree.Solves t640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N640

namespace W113Vega13.C08.N641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x87a2908be8b318c5da,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xb8c2f424b4478ebcb0,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320130012c06012d02]⟩,⟨2,0x11e906cae47b92c3c8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x8f541791ef1ba9d958,0x1000102111100,[.raw 2 0x1fdf55f 10 0x132012d012c06013002]⟩,⟨2,0x42b1871a3fc32e593a,0x110210000111,[.raw 2 0x35f7fd5 11 0x192e012b012a1907012d02]⟩,⟨2,0x15f9242a5b97887d004,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x5df95ba43337ea60fc,0x100102111100,[.raw 2 0x37df55f 10 0x132020130012d012c06]⟩,⟨2,0x3626cc35a2117bc2c8,0x100101111200,[.raw 2 0x37dd57f 8 0x13202012c020904]⟩,⟨2,0x2435f8d38100339d64,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c020132020904]⟩,⟨2,0x456646e2e901f335bc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12c020904013202]⟩,⟨2,0x3d902154b473198488,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x192d012b012a1907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t641.length) := [(0x68868274edcd291778,2,24),(0x1d1383c67776da9158,3,16),(0x1d564711b0533885414,3,18),(0x1eb180c985a70f1aa8,6,24),(0x1b4b33ff36fc2763e68,6,29),(0x5b90b47b2a04ee6217c,6,48),(0xa803f06a192072c08c,9,25),(0x37ced94ea07e36617c,13,43),(0x9b3274c70035fa51e,14,43),(0x55d4b1c8959354deb8,14,45),(0x11d45460794b7ce2e7e,14,46),(0xb31a43ececd3bba5d0,16,34),(0x3fd536e329bf5eb1a0,16,35),(0x24e3b37d8a824cab96,16,43),(0x28054aeafe47879e0b8,16,47),(0x178d7449a61e1aef0,17,43),(0x274c766b12e950d885a,17,47),(0x3006d69affba1a1e6a,17,49),(0x2912e12f43e07d53d84,18,34),(0x35fb00c78ca886d6aec,18,39),(0x2cff46f97e77a38c1c,18,43),(0x28bbf784e67fbe632b0,18,45),(0x90b0a8759c74c08738,18,47),(0xc1407e75493b5c4c,19,43),(0xbd7149889cf392de84,20,44),(0x2b73d13ee9fa54b328,21,24),(0x292092622775613762c,22,34),(0x114f13ed4dce69bec8,22,36),(0x2c284289537a67550a,22,39),(0x19d74c0734d954513c8,22,44),(0x17943791b664551a902,22,45),(0x159eaa0a8de216dd970,22,46),(0x6ac34ba598c4685d40,22,49),(0x34340226a4893e20b0,24,26),(0x332c5ec32a5557eb84,24,33),(0x3c7ebc55762b259cb6,24,44),(0x3ddc4014739d40cac,25,32),(0x1f9f66bdb7b83344d5a,25,48),(0x1b03decaaf8c2d1424a,26,45),(0x1081ad3d3d5a57c5808,26,46),(0xfa91fe97330db12908,26,49),(0xa01691a8f0274ea8,27,29),(0x142488151c5ba589614,27,48),(0x738bc024c8a982c17e,27,49),(0x2d6209dcd05edd780,29,29),(0x236f0d18040ffcef476,29,45),(0x22fc269e9050f144230,29,48),(0x877f341c74139a21c4,30,35),(0x81d493ec711724c4,30,43),(0x3255ceaafa414f8f9da,30,46),(0xfd8c23cc9105f7a9c,31,34),(0x100bfc85c50e7dd4c6,31,43),(0x12edba1732e76518348,31,46),(0x7251288be93f65a6c6,31,48),(0xf9ec30bed487d72288,32,46),(0x738bc024c8a982c17e,32,49),(0xfd5300364e68f48cb8,32,50),(0x179a478ffe7e01cb8c0,33,34),(0x12481c1c3859a4597b8,33,35),(0x3c27f36303246fb1c,33,43),(0xf3334dd2206ac222c6,33,46),(0x6f2d315a3735f7125c,33,47),(0xafe8359fd690be9ea0,34,36),(0x5ab4c8b6d5b93cfebe6,34,44),(0x3171543ba9638ab7d94,35,50),(0x126203ac9e9bcadec,38,39),(0x19ca531918059bb7f8,39,40),(0x3b20e2c0c84cd0b574,39,42),(0x6ede18069405a72b,40,44),(0x132ab7190f36a98c3,40,45),(0x11a453bac0f9f0251b,41,44),(0x144e5813b85c5eacda,42,46),(0x1bc720f1d926f6c6c,43,43),(0x23a8829cf133bae59f,43,47),(0x43296177be52438289,43,48),(0x2309026551a8793b77a,44,48),(0x182a0907fd296d4f33,47,47),(0x19e4a8855a0cf916cdd,48,48),(0x22198f7784bf03dab5e,49,50),(0x2a5f012aa90a0329a43,50,50)]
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
theorem conclusion : AffineWireTree.Solves t641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N641

namespace W113Vega13.C08.N642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x85111,0x1101001010021,[.raw 2 0x177ddfd 6 0x12f02012702]⟩,⟨2,0x35956,0x110010002111,[.raw 2 0x35f7fd5 12 0x131012e012c022308012d02]⟩,⟨2,12081,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x30133,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,15789,0x1001001112001,[.raw 2 0x1f7d5fd 12 0x131012d012c022308012e02]⟩,⟨2,10697,0x101101012001,[.raw 2 0x375ddfd 12 0x13102012e012d012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t642.length) := [(26987,0,0),(51982,0,1),(50170,0,2),(50969,0,3),(52354,0,4),(51017,0,5),(50581,0,6),(50758,0,7),(51142,0,8),(50634,0,9),(50968,0,10),(51185,0,11),(50984,0,12),(25599,1,1),(51208,1,2),(51405,1,3),(52100,1,4),(51389,1,5),(51321,1,6),(51274,1,7),(51518,1,8),(51322,1,9),(51434,1,10),(51491,1,11),(51358,1,12),(37445,1,42),(26590,2,2),(51516,2,3),(51909,2,4),(51172,2,5),(52424,2,6),(51957,2,7),(51163,2,8),(52350,2,9),(51752,2,10),(51239,2,11),(51221,2,12),(0x483a7,2,32),(48919,2,38),(0x115f93,2,48),(25778,3,3),(51073,3,4),(51819,3,5),(51660,3,6),(51720,3,7),(51678,3,8),(51659,3,9),(51610,3,10),(51685,3,11),(51858,3,12),(26112,4,4),(50823,4,5),(51649,4,6),(51415,4,7),(50686,4,8),(51628,4,9),(51135,4,10),(50870,4,11),(50911,4,12),(25980,5,5),(51347,5,6),(51589,5,7),(51950,5,8),(51382,5,9),(51659,5,10),(51856,5,11),(51916,5,12),(26033,6,6),(51742,6,7),(51382,6,8),(52012,6,9),(51652,6,10),(51421,6,11),(51382,6,12),(0x1f64a,6,24),(25844,7,7),(51610,7,8),(51732,7,9),(51668,7,10),(51566,7,11),(51577,7,12),(25964,8,8),(51385,8,9),(51680,8,10),(51869,8,11),(51929,8,12),(25985,9,9),(51642,9,10),(51403,9,11),(51416,9,12),(0x1e497,9,24),(64430,9,25),(36755,9,32),(0x546fed,9,44),(0x743856,9,45),(25844,10,10),(51656,10,11),(51657,10,12),(25908,11,11),(51843,11,12),(0xf7b30,11,39),(25928,12,12),(47998,14,25),(2650,14,29),(0x24121,17,25),(0x3b4af,17,29),(7902,17,43),(0x500f5,19,35),(0x126321,20,44),(0xa68dd,21,48),(62538,24,24),(71622,24,32),(0xf59f4,24,45),(0x4e556,24,47),(0x265dd,24,48),(0x7e2aa,25,35),(163,25,42),(0x1f2b9,25,47),(0x781f4,25,48),(0x10b497,25,49),(0xb2398,26,35),(9091,27,35),(0x288d0,27,45),(0xb4be3,27,46),(0xc2584,29,35),(5472,29,38),(0x241c2,29,47),(0x87557,29,48),(0xf9b14,29,49),(0x68866,30,35),(70529,31,46),(7348,32,32),(6019,32,43),(98657,32,46),(0x46476,32,47),(0x46ecd,32,48),(0x7489c,33,35),(0x31b220,34,39),(0x2f8d6f,34,44),(0x125100,34,47),(0x8f373,34,49),(7268,35,41),(0x25532,35,43),(0x4595ad,35,46),(0x1cb8c,35,47),(65855,35,48),(0x2c093a,35,49),(0x252f76,36,39),(0x11135e,36,49),(0xe05be,37,39),(0x2695a,37,43),(0x5d635,37,47),(1959,38,43),(13445,39,42),(0x18a308,39,44),(0x13bbc6,39,48),(0x18f86e,39,49),(6834,42,45),(31653,42,48),(2487,43,43),(0x5da19,43,44),(8095,43,45),(0x399d2,43,47),(0x29746,43,49),(0x413b69,44,45),(0x423039,44,46),(0x9a19a,44,47),(0x376e2d,44,48),(0x2bcb5,44,49),(0x1404ca,45,48),(0x1636ac,45,49),(0x25784d,46,47),(0x52bcb3,46,49),(0x2b860,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1205,![18,4,-40,4,-23,16,-21,-7,16,-19,-1,13,14]),(0x3bd0c,![1,-4,-3,4,1,1,2,-1,1,3,-1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N642

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve642 : AffineWireTree.Solves t642 goal := N642.conclusion
theorem solve641 : AffineWireTree.Solves t641 goal := N641.conclusion
theorem solve640 : AffineWireTree.Solves t640 goal := N640.conclusion
theorem solve639 : AffineWireTree.Solves t639 goal := AffineWireTree.combine t639 l639 goal solve640 solve641
theorem solve638 : AffineWireTree.Solves t638 goal := AffineWireTree.combine t638 l638 goal solve639 solve642
theorem solve637 : AffineWireTree.Solves t637 goal := N637.conclusion
theorem solve636 : AffineWireTree.Solves t636 goal := N636.conclusion
theorem solve635 : AffineWireTree.Solves t635 goal := AffineWireTree.combine t635 l635 goal solve636 solve637
theorem solve634 : AffineWireTree.Solves t634 goal := N634.conclusion
theorem solve633 : AffineWireTree.Solves t633 goal := AffineWireTree.combine t633 l633 goal solve634 solve635
theorem solve632 : AffineWireTree.Solves t632 goal := N632.conclusion
theorem solve631 : AffineWireTree.Solves t631 goal := N631.conclusion
theorem solve630 : AffineWireTree.Solves t630 goal := N630.conclusion
theorem solve629 : AffineWireTree.Solves t629 goal := AffineWireTree.combine t629 l629 goal solve630 solve631
theorem solve628 : AffineWireTree.Solves t628 goal := AffineWireTree.combine t628 l628 goal solve629 solve632
theorem solve627 : AffineWireTree.Solves t627 goal := N627.conclusion
theorem solve626 : AffineWireTree.Solves t626 goal := N626.conclusion
theorem solve625 : AffineWireTree.Solves t625 goal := AffineWireTree.combine t625 l625 goal solve626 solve627
theorem solve624 : AffineWireTree.Solves t624 goal := N624.conclusion
theorem solve623 : AffineWireTree.Solves t623 goal := AffineWireTree.combine t623 l623 goal solve624 solve625
theorem solve622 : AffineWireTree.Solves t622 goal := N622.conclusion
theorem solve621 : AffineWireTree.Solves t621 goal := AffineWireTree.combine t621 l621 goal solve622 solve623
theorem solve620 : AffineWireTree.Solves t620 goal := AffineWireTree.combine t620 l620 goal solve621 solve628
theorem solve619 : AffineWireTree.Solves t619 goal := N619.conclusion
theorem solve618 : AffineWireTree.Solves t618 goal := AffineWireTree.combine t618 l618 goal solve619 solve620
theorem solve617 : AffineWireTree.Solves t617 goal := AffineWireTree.combine t617 l617 goal solve618 solve633
theorem solve616 : AffineWireTree.Solves t616 goal := N616.conclusion
theorem solve615 : AffineWireTree.Solves t615 goal := N615.conclusion
theorem solve614 : AffineWireTree.Solves t614 goal := N614.conclusion
theorem solve613 : AffineWireTree.Solves t613 goal := N613.conclusion
theorem solve612 : AffineWireTree.Solves t612 goal := AffineWireTree.combine t612 l612 goal solve613 solve614
theorem solve611 : AffineWireTree.Solves t611 goal := AffineWireTree.combine t611 l611 goal solve612 solve615
theorem solve610 : AffineWireTree.Solves t610 goal := AffineWireTree.combine t610 l610 goal solve611 solve616
theorem solve609 : AffineWireTree.Solves t609 goal := N609.conclusion
theorem solve608 : AffineWireTree.Solves t608 goal := N608.conclusion
theorem solve607 : AffineWireTree.Solves t607 goal := AffineWireTree.combine t607 l607 goal solve608 solve609
theorem solve606 : AffineWireTree.Solves t606 goal := AffineWireTree.combine t606 l606 goal solve607 solve610
theorem solve605 : AffineWireTree.Solves t605 goal := AffineWireTree.combine t605 l605 goal solve606 solve617
theorem solve604 : AffineWireTree.Solves t604 goal := AffineWireTree.combine t604 l604 goal solve605 solve638
theorem solve603 : AffineWireTree.Solves t603 goal := N603.conclusion
theorem solve602 : AffineWireTree.Solves t602 goal := N602.conclusion
theorem solve601 : AffineWireTree.Solves t601 goal := AffineWireTree.combine t601 l601 goal solve602 solve603
theorem solve600 : AffineWireTree.Solves t600 goal := N600.conclusion
theorem solve599 : AffineWireTree.Solves t599 goal := N599.conclusion
theorem solve598 : AffineWireTree.Solves t598 goal := AffineWireTree.combine t598 l598 goal solve599 solve600
theorem solve597 : AffineWireTree.Solves t597 goal := N597.conclusion
theorem solve596 : AffineWireTree.Solves t596 goal := N596.conclusion
theorem solve595 : AffineWireTree.Solves t595 goal := N595.conclusion
theorem solve594 : AffineWireTree.Solves t594 goal := AffineWireTree.combine t594 l594 goal solve595 solve596
theorem solve593 : AffineWireTree.Solves t593 goal := AffineWireTree.combine t593 l593 goal solve594 solve597
theorem solve592 : AffineWireTree.Solves t592 goal := AffineWireTree.combine t592 l592 goal solve593 solve598
theorem solve591 : AffineWireTree.Solves t591 goal := N591.conclusion
theorem solve590 : AffineWireTree.Solves t590 goal := AffineWireTree.combine t590 l590 goal solve591 solve592
theorem solve589 : AffineWireTree.Solves t589 goal := AffineWireTree.combine t589 l589 goal solve590 solve601
theorem solve588 : AffineWireTree.Solves t588 goal := N588.conclusion
theorem solve587 : AffineWireTree.Solves t587 goal := N587.conclusion
theorem solve586 : AffineWireTree.Solves t586 goal := N586.conclusion
theorem solve585 : AffineWireTree.Solves t585 goal := AffineWireTree.combine t585 l585 goal solve586 solve587
theorem solve584 : AffineWireTree.Solves t584 goal := N584.conclusion
theorem solve583 : AffineWireTree.Solves t583 goal := N583.conclusion
theorem solve582 : AffineWireTree.Solves t582 goal := AffineWireTree.combine t582 l582 goal solve583 solve584
theorem solve581 : AffineWireTree.Solves t581 goal := N581.conclusion
theorem solve580 : AffineWireTree.Solves t580 goal := N580.conclusion
theorem solve579 : AffineWireTree.Solves t579 goal := AffineWireTree.combine t579 l579 goal solve580 solve581
theorem solve578 : AffineWireTree.Solves t578 goal := AffineWireTree.combine t578 l578 goal solve579 solve582
theorem solve577 : AffineWireTree.Solves t577 goal := AffineWireTree.combine t577 l577 goal solve578 solve585
theorem solve576 : AffineWireTree.Solves t576 goal := N576.conclusion
theorem solve575 : AffineWireTree.Solves t575 goal := N575.conclusion
theorem solve574 : AffineWireTree.Solves t574 goal := N574.conclusion
theorem solve573 : AffineWireTree.Solves t573 goal := AffineWireTree.combine t573 l573 goal solve574 solve575
theorem solve572 : AffineWireTree.Solves t572 goal := N572.conclusion
theorem solve571 : AffineWireTree.Solves t571 goal := AffineWireTree.combine t571 l571 goal solve572 solve573
theorem solve570 : AffineWireTree.Solves t570 goal := AffineWireTree.combine t570 l570 goal solve571 solve576
theorem solve569 : AffineWireTree.Solves t569 goal := AffineWireTree.combine t569 l569 goal solve570 solve577
theorem solve568 : AffineWireTree.Solves t568 goal := AffineWireTree.combine t568 l568 goal solve569 solve588
theorem solve567 : AffineWireTree.Solves t567 goal := AffineWireTree.combine t567 l567 goal solve568 solve589
theorem solve566 : AffineWireTree.Solves t566 goal := AffineWireTree.combine t566 l566 goal solve567 solve604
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v566 : Valid t566 x := by
      refine push_valid 38 t565 ⟨l565, false⟩ x v565 ?_
      change 0 ≤ evalLinear l565 x
      rw [e565]
      exact hpos 3470 (by decide)
    exact solve566 x (fun j => hw.nonneg _) (weights_mass w hw) v566
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
