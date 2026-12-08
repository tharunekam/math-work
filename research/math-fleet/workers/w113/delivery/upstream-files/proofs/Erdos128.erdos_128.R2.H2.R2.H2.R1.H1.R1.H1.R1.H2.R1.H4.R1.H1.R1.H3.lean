import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t656 := AffineClosure.negative t2 l2
def l656 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t657 := AffineClosure.positive t656 l656
def l657 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t658 := AffineClosure.positive t657 l657
def l658 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t659 := AffineClosure.positive t658 l658
def l659 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t660 := AffineClosure.positive t659 l659
def l660 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t661 := AffineClosure.positive t660 l660
def l661 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t662 := AffineClosure.positive t661 l661
def t663 := AffineClosure.negative t661 l661
def l663 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,1,-1]
def t664 := AffineClosure.positive t663 l663
def t665 := AffineClosure.negative t663 l663
def l665 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t666 := AffineClosure.positive t665 l665
def l666 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t667 := AffineClosure.positive t666 l666
def t668 := AffineClosure.negative t666 l666
def t669 := AffineClosure.negative t665 l665
def l669 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t670 := AffineClosure.positive t669 l669
def t671 := AffineClosure.negative t669 l669
def l671 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t672 := AffineClosure.positive t671 l671
def t673 := AffineClosure.negative t671 l671
def l673 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t674 := AffineClosure.positive t673 l673
def t675 := AffineClosure.negative t673 l673
def t676 := AffineClosure.negative t660 l660
def l676 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t677 := AffineClosure.positive t676 l676
def l677 : Linear 13 := ![-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t678 := AffineClosure.positive t677 l677
def t679 := AffineClosure.negative t677 l677
def l679 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,-1,1,1,1]
def t680 := AffineClosure.positive t679 l679
def l680 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t681 := AffineClosure.positive t680 l680
def t682 := AffineClosure.negative t680 l680
def t683 := AffineClosure.negative t679 l679
def l683 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t684 := AffineClosure.positive t683 l683
def t685 := AffineClosure.negative t683 l683
def l685 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t686 := AffineClosure.positive t685 l685
def t687 := AffineClosure.negative t685 l685
def l687 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t688 := AffineClosure.positive t687 l687
def t689 := AffineClosure.negative t687 l687
def l689 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t690 := AffineClosure.positive t689 l689
def t691 := AffineClosure.negative t689 l689
def l691 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t692 := AffineClosure.positive t691 l691
def t693 := AffineClosure.negative t691 l691
def l693 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t694 := AffineClosure.positive t693 l693
def t695 := AffineClosure.negative t693 l693
def t696 := AffineClosure.negative t676 l676
def t697 := AffineClosure.negative t659 l659
def l697 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t698 := AffineClosure.positive t697 l697
def l698 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t699 := AffineClosure.positive t698 l698
def t700 := AffineClosure.negative t698 l698
def t701 := AffineClosure.negative t697 l697
def l701 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t702 := AffineClosure.positive t701 l701
def t703 := AffineClosure.negative t701 l701
def t704 := AffineClosure.negative t658 l658
def l704 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t705 := AffineClosure.positive t704 l704
def l705 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,-1,1,1,1]
def t706 := AffineClosure.positive t705 l705
def t707 := AffineClosure.negative t705 l705
def l707 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t708 := AffineClosure.positive t707 l707
def t709 := AffineClosure.negative t707 l707
def t710 := AffineClosure.negative t704 l704
def l710 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t711 := AffineClosure.positive t710 l710
def l711 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t712 := AffineClosure.positive t711 l711
def l712 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t713 := AffineClosure.positive t712 l712
def t714 := AffineClosure.negative t712 l712
def l714 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t715 := AffineClosure.positive t714 l714
def t716 := AffineClosure.negative t714 l714
def l716 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t717 := AffineClosure.positive t716 l716
def l717 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,1,1,-1,1]
def t718 := AffineClosure.positive t717 l717
def l718 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t719 := AffineClosure.positive t718 l718
def t720 := AffineClosure.negative t718 l718
def t721 := AffineClosure.negative t717 l717
def t722 := AffineClosure.negative t716 l716
def l722 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t723 := AffineClosure.positive t722 l722
def l723 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t724 := AffineClosure.positive t723 l723
def t725 := AffineClosure.negative t723 l723
def t726 := AffineClosure.negative t722 l722
def t727 := AffineClosure.negative t711 l711
def l727 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t728 := AffineClosure.positive t727 l727
def t729 := AffineClosure.negative t727 l727
def t730 := AffineClosure.negative t710 l710
def l730 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t731 := AffineClosure.positive t730 l730
def t732 := AffineClosure.negative t730 l730
def t733 := AffineClosure.negative t657 l657
def l733 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t734 := AffineClosure.positive t733 l733
def l734 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t735 := AffineClosure.positive t734 l734
def l735 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t736 := AffineClosure.positive t735 l735
def l736 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t737 := AffineClosure.positive t736 l736
def l737 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t738 := AffineClosure.positive t737 l737
def l738 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t739 := AffineClosure.positive t738 l738
def t740 := AffineClosure.negative t738 l738
def t741 := AffineClosure.negative t737 l737
def t742 := AffineClosure.negative t736 l736
def t743 := AffineClosure.negative t735 l735
def l743 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t744 := AffineClosure.positive t743 l743
def t745 := AffineClosure.negative t743 l743
def t746 := AffineClosure.negative t734 l734
def l746 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t747 := AffineClosure.positive t746 l746
def t748 := AffineClosure.negative t746 l746
def l748 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t749 := AffineClosure.positive t748 l748
def t750 := AffineClosure.negative t748 l748
def t751 := AffineClosure.negative t733 l733
def l751 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t752 := AffineClosure.positive t751 l751
def t753 := AffineClosure.negative t751 l751
end W113Vega13.C04

namespace W113Vega13.C04.N662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6b21c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x38856,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,29394,0x110210000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x2cbfb,0x1110010200110,[.raw 2 0x15f7fd7 27 0x323432314b30322d012b03290227012601fa230a1001c815012802]⟩,⟨2,18629,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,98364,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t662.length) := [(6042,0,0),(11388,0,1),(12504,0,2),(12062,0,3),(11726,0,4),(13441,0,5),(11479,0,6),(12012,0,7),(11901,0,8),(12410,0,9),(12140,0,10),(12476,0,11),(11944,0,12),(5519,1,1),(12650,1,2),(12512,1,3),(12372,1,4),(13655,1,5),(10987,1,6),(11994,1,7),(11725,1,8),(11796,1,9),(11434,1,10),(12144,1,11),(12366,1,12),(5823,2,2),(12562,2,3),(12495,2,4),(11147,2,5),(12572,2,6),(12246,2,7),(12392,2,8),(12385,2,9),(12695,2,10),(12200,2,11),(11716,2,12),(5991,3,3),(11957,3,4),(12096,3,5),(12121,3,6),(12058,3,7),(12116,3,8),(0x17fa4d,3,9),(12089,3,10),(12114,3,11),(12084,3,12),(0x121947,3,34),(0xd4266,3,35),(0x1722c7,3,49),(6149,4,4),(11944,4,5),(12319,4,6),(11966,4,7),(11955,4,8),(11626,4,9),(11272,4,10),(12049,4,11),(12764,4,12),(4960,5,5),(14015,5,6),(12690,5,7),(12644,5,8),(12821,5,9),(13034,5,10),(11780,5,11),(12163,5,12),(5288,6,6),(11349,6,7),(12142,6,8),(11915,6,9),(12390,6,10),(13320,6,11),(11323,6,12),(0xee7e7,6,35),(5214,7,7),(12082,7,8),(12623,7,9),(0xceef07,7,10),(14285,7,11),(10892,7,12),(66185,7,43),(0x1ddb93,7,50),(6100,8,8),(12030,8,9),(12061,8,10),(12277,8,11),(12311,8,12),(6211,9,9),(12169,9,10),(11838,9,11),(12177,9,12),(0x4ae01,9,29),(0x84e19,9,40),(0x5d265,9,46),(5868,10,10),(0x3a5ecb,10,11),(12675,10,12),(0xcd04d,10,24),(0x38b70e,10,35),(60184,10,38),(412,10,39),(0x18dc4b,10,40),(0x660cd3,10,49),(0x2f10f2,10,51),(4850,11,11),(13893,11,12),(84733,11,29),(0x2c233,11,43),(5561,12,12),(0x30e41,13,35),(89073,13,40),(34121,13,43),(34417,14,43),(34447,15,43),(19980,16,43),(66604,18,52),(6828,20,38),(80098,20,51),(0x25101,22,25),(68,22,38),(25991,22,40),(20001,22,46),(22354,22,51),(88240,24,25),(4304,24,43),(0x1d87c,24,50),(0x64cb1,24,52),(0x1dca7,25,25),(4228,25,38),(18846,25,43),(0xa7a84,25,50),(0x28a69,28,46),(0x3e5bf,28,52),(0x200a77,29,35),(18098,29,38),(0x71978,29,40),(0x5f996,29,46),(0xcd5fb,29,49),(0x1c5c2,29,51),(17621,31,35),(0xabef8,32,35),(60528,32,50),(0x465ce,34,40),(0x3f513,34,46),(15025,35,38),(0xa9a53,35,46),(0xc02b0,35,51),(0x1b4c49,35,52),(62262,37,40),(34411,38,50),(4156,39,46),(13697,39,51),(292,39,52),(0x12814e,40,45),(0x139b73,40,52),(3748,42,43),(82821,43,45),(41039,43,49),(0x326de,43,52),(0x54c17,44,49),(90551,44,51),(34569,45,51),(72320,46,47),(0x72d21,46,51),(0xae5c8,46,52),(0xd0e60,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63,![14,4,1,0,-38,-16,40,18,0,13,-3,-15,7]),(583,![1,1,0,0,1,-3,3,1,0,0,0,-4,4]),(1279,![9,14,-3,0,14,-29,32,13,2,-4,-4,-35,40]),(172,![32,6,3,0,-40,-1,2,31,-12,40,11,-15,-15]),(1394,![14,30,-22,0,14,-40,11,-22,8,12,26,29,-22]),(1748,![16,19,-12,0,6,-23,13,40,5,0,-3,-38,10]),(1320,![6,-8,12,0,-40,10,20,9,3,9,10,-5,-10])]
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
theorem conclusion : AffineWireTree.Solves t662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N662

namespace W113Vega13.C04.N664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,442,0x110210000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,50395,0x110210001110,[.raw 2 0x35f7f57 8 0x12f020134020c04]⟩,⟨2,0x2f64f,0x110010001112,[.raw 2 0x35f7f57 8 0x133020134020c04]⟩,⟨2,59349,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x35c27,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x132022d352d34022b50230e1d041c02131012140d5a13]⟩,⟨2,15933,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0x2f447,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013402]⟩,⟨2,68975,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201330209020606]⟩,⟨2,0x3016d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t664.length) := [(206,0,0),(882,0,1),(1948,0,2),(2034,0,3),(1080,0,4),(2118,0,5),(2223,0,6),(1888,0,7),(1837,0,8),(1924,0,9),(1883,0,10),(1855,0,11),(2192,0,12),(1054,1,1),(1628,1,2),(1908,1,3),(1142,1,4),(1679,1,5),(1485,1,6),(2388,1,7),(1428,1,8),(1904,1,9),(1837,1,10),(1709,1,11),(2316,1,12),(871,2,2),(1524,2,3),(1560,2,4),(1616,2,5),(1520,2,6),(1230,2,7),(1607,2,8),(1379,2,9),(1377,2,10),(1526,2,11),(1302,2,12),(708,3,3),(1714,3,4),(1419,3,5),(1488,3,6),(1436,3,7),(1456,3,8),(1483,3,9),(1461,3,10),(0x6176dc,3,11),(1442,3,12),(0xca1b0,3,24),(0x4d9c1,3,38),(0x15823b,3,45),(0x1dda15,3,48),(0x4e0b45,3,51),(27097,3,53),(1052,4,4),(1485,4,5),(1647,4,6),(2003,4,7),(1389,4,8),(1960,4,9),(1553,4,10),(1987,4,11),(2223,4,12),(807,5,5),(1606,5,6),(1079,5,7),(1769,5,8),(1364,5,9),(1440,5,10),(1451,5,11),(992,5,12),(980,6,6),(1257,6,7),(1499,6,8),(1409,6,9),(1612,6,10),(1160,6,11),(1497,6,12),(1082,7,7),(925,7,8),(1805,7,9),(1501,7,10),(1617,7,11),(2174,7,12),(1075,8,8),(1438,8,9),(1357,8,10),(1830,8,11),(634,8,12),(740,9,9),(1803,9,10),(1331,9,11),(1607,9,12),(7190,9,25),(0x17560c,9,29),(0x265c2f,9,46),(0x1a461e,9,53),(640,10,10),(1842,10,11),(1649,10,12),(0x19e382,10,49),(0x313511,10,51),(662,11,11),(1175,11,12),(1243,12,12),(0x70931b,12,35),(0x2ea8b,12,43),(8900,13,13),(23957,13,22),(0x91bf4,13,35),(17744,13,39),(25541,13,43),(53148,13,46),(32398,13,51),(26082,14,43),(12986,15,43),(85876,18,29),(0xb00d4,18,35),(6754,20,38),(0x22eed,20,52),(0x31e73,22,51),(0x1db2e,22,53),(0xce3c7,23,35),(2003,23,43),(0x1d3b1,24,29),(0x19ccf,24,35),(22070,24,43),(79920,24,50),(33360,25,51),(52097,28,53),(1052,29,38),(3598,29,39),(0x129ba8,29,44),(0xd2931,29,46),(0x7ce95,29,47),(0x86e3f,29,49),(0x57089,29,53),(93777,32,50),(31811,34,38),(0xf042a,34,53),(23916,35,38),(8306,35,39),(0xf3e24,35,44),(0x5129e,35,45),(0x32a53f,35,49),(0x8c71f,35,53),(58712,36,43),(21991,37,43),(172,38,39),(353,38,43),(3717,38,46),(0x1ba87,38,50),(67590,39,51),(15040,39,52),(4248,39,53),(0x2d5d2,40,53),(16453,43,45),(7984,43,48),(94597,43,50),(0x1dcd2,43,53),(0x117a20,44,53),(0xb867b,46,51),(0x12d1b5,46,53),(0x1ad05d,50,51),(0x1f9b8,50,52),(0x3e766,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30444,![1,-1,1,0,-1,-1,-3,-3,-1,2,-2,4,2]),(1505,![15,1,2,0,-40,2,12,10,5,30,-9,-12,-5]),(0x189b7,![0,4,3,0,-3,-2,2,-2,-2,-3,1,4,-4]),(1128,![2,-14,6,0,27,-11,-12,-30,-16,-19,-31,40,20]),(96226,![4,0,-1,0,3,0,-2,1,1,-2,-2,-4,-1]),(900,![10,-26,13,0,-22,19,20,-40,22,-11,-9,-3,-32]),(686,![3,2,2,0,18,-1,-11,21,12,-15,35,-40,-10]),(620,![17,7,1,0,3,-8,25,7,-35,2,-1,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N664

namespace W113Vega13.C04.N667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x524ea,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x2c1e3,0x110210000110,[.raw 2 0x35f7fd7 30 0x1310219373235192c012b322801270a21141914170a162812320301c819]⟩,⟨2,37035,0x110010000112,[.raw 2 0x35f7fd7 30 0x1360219373235192c012b322801270a21141914170a162812320301c819]⟩,⟨2,87038,0x110010001112,[.raw 2 0x35f7f57 28 0x1330219375f355f34462d012b022a1e19121708150813301202ca17]⟩,⟨2,0x2d801,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201330209020606]⟩,⟨2,0x25653,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,18551,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t667.length) := [(5927,0,0),(10545,0,1),(10762,0,2),(10539,0,3),(12179,0,4),(10111,0,5),(11031,0,6),(10531,0,7),(10221,0,8),(10275,0,9),(10465,0,10),(10518,0,11),(10947,0,12),(5372,1,1),(10769,1,2),(10970,1,3),(10590,1,4),(10953,1,5),(10958,1,6),(10930,1,7),(11085,1,8),(11052,1,9),(11028,1,10),(11035,1,11),(10838,1,12),(5251,2,2),(11017,2,3),(10232,2,4),(11449,2,5),(10356,2,6),(10927,2,7),(11438,2,8),(11364,2,9),(11139,2,10),(11084,2,11),(10237,2,12),(5471,3,3),(10537,3,4),(10916,3,5),(10887,3,6),(10954,3,7),(10861,3,8),(10889,3,9),(10910,3,10),(10905,3,11),(10946,3,12),(0x4af66,3,19),(5894,4,4),(10755,4,5),(10323,4,6),(10465,4,7),(10742,4,8),(10688,4,9),(10579,4,10),(10560,4,11),(10267,4,12),(5294,5,5),(11336,5,6),(11020,5,7),(10599,5,8),(10593,5,9),(10800,5,10),(10835,5,11),(11504,5,12),(5224,6,6),(10813,6,7),(11263,6,8),(11272,6,9),(11014,6,10),(10981,6,11),(10403,6,12),(5464,7,7),(10976,7,8),(10990,7,9),(10931,7,10),(10920,7,11),(10876,7,12),(5277,8,8),(10581,8,9),(10766,8,10),(10791,8,11),(11370,8,12),(5290,9,9),(10770,9,10),(10799,9,11),(11428,9,12),(0x83497,9,35),(0xbe0b7,9,46),(0x45b643,9,47),(5425,10,10),(10859,10,11),(11103,10,12),(0x1956b9,10,25),(0xe6329,10,49),(5424,11,11),(11048,11,12),(0x3c758,11,32),(0x2405ed,11,35),(0x26f35,11,43),(0x4b4e8,11,46),(0x198575,11,55),(5175,12,12),(0x3de90,12,43),(70671,13,24),(35822,13,38),(0x88b56,13,40),(27515,13,43),(0x2d92e,13,52),(0x112a03,13,54),(0x95c44,13,55),(0x55403,17,35),(0x5f3b6,18,29),(0x1c397,18,35),(584,18,53),(0xb2b55,19,35),(0x22dd5,20,51),(0x28ffe,20,54),(86569,22,25),(0x2b49f,22,51),(0x52a46,24,25),(25608,24,47),(0xe09c1,24,55),(90419,25,25),(0x2df71,25,47),(0x7cd55,25,49),(0x2d21e,25,53),(32855,25,54),(50599,25,55),(0xbe197,27,35),(89738,28,29),(44454,28,35),(24837,29,32),(3475,29,38),(28018,29,54),(0x1be16,30,51),(0x41847,31,51),(0xb2559,32,34),(4417,32,45),(0x878a1,32,55),(39792,34,38),(0x2c08f,34,53),(35986,35,39),(4960,35,42),(79972,35,43),(770,36,43),(0x70c50,37,53),(314,38,43),(26326,38,44),(0x1d61c,38,47),(7598,38,49),(29883,38,55),(2027,39,39),(21580,39,40),(32118,39,46),(36913,39,51),(42953,39,53),(0xe673a,40,47),(0x11b2d1,40,49),(16731,41,51),(3163,43,44),(31971,43,47),(20277,43,48),(0x28621,43,49),(16106,43,55),(0xaea8d,46,54),(0x200d76,47,49),(9629,47,52),(0x21c927,47,54),(0x1ae9b5,49,52),(0xf0a49,49,53),(0x2e5dff,51,55),(0x16d398,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86917,![0,1,-1,0,-2,1,4,4,1,-1,2,-4,-2]),(0x34ddd,![1,-2,2,0,-4,0,1,0,-1,3,-1,0,1]),(603,![29,-3,-40,0,-16,30,-32,-6,27,28,10,7,-40])]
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
theorem conclusion : AffineWireTree.Solves t667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N667

namespace W113Vega13.C04.N668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18b17,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020137020a020306]⟩,⟨2,82624,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020a04]⟩,⟨2,0x20308,0x110010000112,[.raw 2 0x35f7fd7 38 0x1360202de354b2e02932c032b02de28082701962414216e195017501601dc1203c20309971b]⟩,⟨2,0x1e008,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x197cd,0x110210000110,[.raw 2 0x35f7fd7 38 0x1310202de354b2e02932c032b02de28082701962414216e195017501601dc1203c20309971b]⟩,⟨2,0x287eb,0x1010120101100,[.raw 2 0x1ddf75f 6 0x13202013702]⟩,⟨2,17464,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0264374b3619354b2e012b322802270426141b1e160a0e01c817]⟩,⟨2,0x26c3c,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,87696,0x101021010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,20895,0x111011000211,[.raw 2 0x3575ff5 28 0x64374b3619354b2e012b322802270426141b1e160a0e01c817012c02]⟩,⟨2,6400,0x111011001211,[.raw 2 0x3575f75 32 0x3237193501af33192e032b019628042704260a161e0e140d320301c819012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t668.length) := [(22480,0,0),(43003,0,1),(42751,0,2),(44439,0,3),(44600,0,4),(44391,0,5),(44306,0,6),(44434,0,7),(44321,0,8),(44282,0,9),(44335,0,10),(44292,0,11),(44374,0,12),(21981,1,1),(44778,1,2),(44451,1,3),(43716,1,4),(44438,1,5),(44224,1,6),(44511,1,7),(44319,1,8),(44297,1,9),(44282,1,10),(44191,1,11),(44473,1,12),(22681,2,2),(44219,2,3),(43287,2,4),(44217,2,5),(44088,2,6),(44209,2,7),(44234,2,8),(44200,2,9),(44202,2,10),(44282,2,11),(44256,2,12),(21958,3,3),(44280,3,4),(43931,3,5),(44002,3,6),(43918,3,7),(43970,3,8),(43981,3,9),(43974,3,10),(43969,3,11),(43923,3,12),(0x6b72b,3,13),(0x87365,3,16),(0x1f22d,3,18),(0x22ca1,3,27),(39261,3,30),(0x46df9,3,31),(23484,3,39),(22083,4,4),(44227,4,5),(44275,4,6),(44243,4,7),(44273,4,8),(44208,4,9),(44287,4,10),(44341,4,11),(44248,4,12),(21992,5,5),(43997,5,6),(43889,5,7),(43986,5,8),(44023,5,9),(43946,5,10),(44062,5,11),(43977,5,12),(22138,6,6),(44225,6,7),(44037,6,8),(44102,6,9),(44202,6,10),(43758,6,11),(43962,6,12),(22135,7,7),(43966,7,8),(43984,7,9),(44189,7,10),(43436,7,11),(43850,7,12),(0x19190,7,43),(22010,8,8),(44024,8,9),(44023,8,10),(44009,8,11),(43938,8,12),(22041,9,9),(44002,9,10),(44071,9,11),(44028,9,12),(0xe3fe6,9,46),(22083,10,10),(43786,10,11),(43910,10,12),(56602,10,39),(0x7307c,10,47),(0x135b58,10,49),(0x2e96f1,10,54),(0x4dc12,10,55),(22409,11,11),(44097,11,12),(0xcffdf,11,35),(0x34b32,11,43),(0x18f3e9,11,46),(21993,12,12),(0x3a6954,12,35),(0x47e2b,13,35),(6908,13,43),(44775,13,51),(85062,13,55),(89791,14,35),(5154,16,43),(20363,18,32),(0x702f5,18,35),(39389,20,25),(49593,22,25),(34184,24,36),(21332,24,43),(0xedcf6,24,50),(12595,25,25),(9542,25,39),(8065,25,43),(0x73419,25,54),(20,29,29),(20132,29,38),(0x9c41f,29,47),(0x3c100,29,52),(0x2e3a2,29,55),(0x8ff19,32,34),(69425,32,45),(88044,32,46),(0xba556,34,46),(0x2c1b86,35,47),(0x2fbb4c,35,55),(341,38,39),(764,38,43),(6044,38,44),(1096,38,46),(75,39,39),(9316,39,40),(2351,39,43),(31498,39,46),(11510,39,47),(44906,39,50),(424,39,51),(9172,39,53),(0x22719,40,45),(0x3496f,40,49),(1041,43,43),(19739,43,45),(80746,43,48),(6796,43,49),(0x11226e,44,46),(66502,45,46),(0xdeae6,46,46),(0x7bca3,46,49),(0xd3676,47,47),(0x111772,47,54),(0x5c1d8,50,51),(0x101e1e,50,52),(0x136317,50,54),(0x9fc8a,51,53),(0x1cf10,53,54),(0xaea16,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16899,![0,0,0,0,0,0,2,3,0,0,2,-4,-1]),(2346,![2,4,-3,0,-1,-5,17,26,0,-3,15,-40,-8]),(53876,![3,0,0,0,-4,3,-2,-2,4,1,-1,-2,-4]),(7707,![3,-1,0,0,-4,-1,4,1,1,-4,-4,0,3])]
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
theorem conclusion : AffineWireTree.Solves t668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N668

namespace W113Vega13.C04.N670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x159efdb70e3300fc8b2e8,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1360131013006012802]⟩,⟨2,0x211c4e26b00431b62a000,0x110101000210,[.raw 2 0x35ddff7 23 0x1360131012e0605350a33052e0a230219061802120a0f]⟩,⟨2,0x12c8c17b32855d81f551a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xb23212cc02434b3d6824,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013602]⟩,⟨2,0x227e11bb20b6bff2239a0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1f3f518c027cd05bf4df8,0x120010001111,[.raw 2 0x37f7f55 12 0x13302013601350131022308]⟩,⟨2,0x181667b58560b18ad0832,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201330209020606]⟩,⟨2,0x457fbc059b4a2529b086e,0x110100201100,[.raw 2 0x35dff5f 24 0x1370203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x18231fd48206149d8034,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x9696d2d3f05e8f70a1e0,0x1101110200,[.raw 2 0x3f5d5ff 15 0x1934012b0126190701360133013006]⟩,⟨2,0x54ad257a609c5f7c4cc,0x110002000111,[.raw 2 0x35fffd5 8 0x12e020136020704]⟩,⟨2,0x1bad04f72cb6781d30056,0x110100101200,[.raw 2 0x35df77f 21 0x13702192e012b022102190c180a17020e0a0d1e11]⟩,⟨2,0xecd092959d1d0d0613a2,0x1001011010211,[.raw 2 0x1f75df5 21 0x192e012b022102190c180a17020e0a0d1e11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t670.length) := [(0xa971f8b3a161e364664a,3,38),(0x83df801d33d78564e632,3,42),(0x1f7abe840aec9b906fa2c,13,14),(0x2e4f6d5ec09e669d8078,13,17),(0x1a7fb91fbe2ff0e31b9c4,13,18),(0x420b3ebfdf95004f644,13,24),(0x9d0306e6e412a1a1ac9a,13,43),(0x231d9881fa08fe133b2f8,13,44),(0x154aae2c070b9b02aa6ce,13,53),(0x17d1a41ff7823b1a23d8,14,22),(0x9b81623c3fe54fd310a,14,39),(0x269bc0cc03c8e30c787c,15,24),(0xa1ddf22191a962eea774,15,29),(0x5b2e0a6e6d97b7b0f63f0,15,44),(0x130bcb8cb3ce6e361ade,16,43),(0x4aae1cc8b741da728fc7c,16,51),(0x68f129824742a1a50c22,17,43),(0x2d570cba957042c28902,17,51),(0x2a72a2c1f719f4dd06df8,17,54),(0x7dc48eaf931063e28b4d8,17,55),(0x111a17b4df2186c598500,18,18),(0x6b6e4505d5efccc45b38,18,22),(0xe9812af0ea9ed4583524,18,29),(0x17550d12c4a9ba8614ce,18,43),(0x2efe6813836776e6ef74,18,53),(0x1cc70213e51f13d12a32c,18,55),(0x14ede3d9ac464c19c2e8,19,43),(0x170819fa0c2fe180df900,19,53),(0x33a48f3d56c875e64e8d4,20,24),(0x7c59fb0b50814b0808d8e,20,51),(0x176bb591b9e7b26b2fa6a,20,52),(0x6c1c3683e54407a112894,21,49),(0x67c32797c1ac9b7046a,22,38),(0xb103643540aea845f6b0,22,51),(0x80f9590eb672f05444818,23,25),(0x21a6c0264fea770c3edc,23,39),(0xe940d10093fed860572c,24,24),(0x163dd6d5876aeac93e9a8,24,29),(0x8e46ee1a1704cc07f7e,24,41),(0x6dc2ce5241ab608e2c0c4,24,48),(0xb0f9af64c1bc10987d6,25,39),(0xf1a08ebae18a4a7a1a38,25,43),(0x740bb0b5f0dca3ea9fc30,25,50),(0xc4f0181e40955f5dbe4a,25,52),(0xf18a338f905b8c422b9e,25,53),(0x80a7fe9d5fd9170d9bfba,25,54),(0x16c90acc7c419f2a47b06,26,53),(0x689227a3708ef219af52,27,49),(0xd107923eac11ec298a70,27,53),(0x1d54a6816c1bac4578e48,28,29),(0x1458289a6a4e7c43187c,29,33),(0x5980d4ec224bffc169da,29,55),(0x29430fc090a3e87e0442,30,43),(0x1db036ca991db3b602e1e,30,49),(0x294ee9334d08a210c465c,30,52),(0x38af92a15608c657963fa,30,53),(0x340b369ec4c01ebc32c02,31,47),(0x7405787425b980f2ccd4,31,50),(0x472b4bf45364ef849ac3e,31,53),(0x7d4b5c110d35309db8e5c,32,47),(0x92106e21495eabe7cbe4,33,51),(0x45222cc1e1e6583ad90c,34,38),(0x886b109b7c5b5c3a990d,38,47),(0xb6bc1c7561e7796bb7c9,38,53),(0xbff5d55710e9e77b7fb8,38,54),(0x727f553a0df26a77381,39,39),(0x536a45beb80f81ee5835,39,40),(0x435a230dc04dc84fa5b,39,43),(0xcadfb5ca58102d9ca50c,39,46),(0x3cfccee1107712c0c4c9,39,51),(0x11bd49972c7e5bd404a,41,43),(0xea9c8b2f10093c044ab,41,49),(0x2817f9a685d8f4fb6ebc,41,52),(0x35739a6c9b2c73c1ef4f,41,53),(0x8150bdae30bf73731b0c,42,51),(0x6f2f9e72dfdb57298746,43,45),(0x40eefa492e0b7b442fa,43,46),(0x7cdd7f73a94ce868194d,43,48),(0x3abb30dbf21a1738749c9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N670

namespace W113Vega13.C04.N672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x25950d2c51a61a36a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x5e998591b5211812e,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c0201380137012f022302090a]⟩,⟨2,0x86281e2f1abbfbcc6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013602]⟩,⟨2,0x5cd2e6ab807b7626,0x120010001111,[.raw 2 0x37f7f55 12 0x13302013601350131022308]⟩,⟨2,0x37771e21113e5e442,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13601310130022308012802]⟩,⟨2,0x1f1f7da68e12616b8,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x3d806fe3bb9347800,0x1110010001211,[.raw 2 0x15f7f75 15 0x13601330130061934012b01261907]⟩,⟨2,0x3a3c9d794cdb4ce86,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02193732347d331931642e01270426141b1e190a0e01c80901c817]⟩,⟨2,0x21ee2473c43447b2b,0x110101000120,[.raw 2 0x35ddfdf 17 0x1938012b01271907013701360133022208]⟩,⟨2,0x1eb048ab4efb4f387,0x110101001120,[.raw 2 0x35ddf5f 12 0x136012f012e060137022204]⟩,⟨2,0x1d72fa5b014c9db51,0x110100101120,[.raw 2 0x35df75f 12 0x136012f012e022208013702]⟩,⟨2,0x4fa237d79eaee28a8,0x110100121100,[.raw 2 0x35df75f 17 0x193819361933012b01263222190d013702]⟩,⟨2,0xd50fb3778ee36f68,0x111011000211,[.raw 2 0x3575ff5 29 0x193732347d331931642e01270426141b1e190a0e01c80901c817012c02]⟩,⟨2,0x19bee17f474acda71,0x110100100120,[.raw 2 0x35df7df 17 0x1938012b01273222190901370136013306]⟩,⟨2,0x5f73898f526eae4fa,0x110101020001,[.raw 2 0x35ddffd 36 0x1380206b93606b92f212b03270cc0231e200a1d03861a0a1902d4180a1002de0d0dd619]⟩,⟨2,0x3f061b1055c7c023c,0x110101021001,[.raw 2 0x35ddf7d 25 0x13801360133060d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x3492fd1796e615d66,0x1001010121110,[.raw 2 0x1f77757 36 0x6b93606b92f212b03270cc0231e200a1d03861a0a1902d4180a1002de0d0dd619013802]⟩,⟨2,0x18cd2a0bc648d6978,0x1021101110000,[.raw 2 0x1f5d5ff 12 0x13601350131022308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t672.length) := [(0xbb7adbcf289598bf8,3,17),(0xb35575b6ac221b310,9,39),(0xe8aa959787e34d9fa,11,43),(0xb42832f727c735444,13,18),(0xfc599a94fff6ebc36,14,51),(0xd092281c49d33fc2,16,43),(0x1354db958b82e02482,16,51),(0x118402bb07ca671be4,17,34),(0x49655222f442570e,17,39),(0xcea7ab6f736948daa,17,44),(0x7abce8c25e0742fa2,17,54),(0x16dc4c87a204a9a98,18,29),(0x2abc311742518a2d94,18,34),(0x282dabf1f0d1a360,18,39),(0x4294e8155ca712d08,18,53),(0x3b7ef7c3e13a4f09c,18,54),(0x4b63f1cd7f475638,19,54),(0x559db2c3d17d00510,20,23),(0x2b5b864af0a42c7e68,20,35),(0x2a4e3c2d6c6b22a592,20,49),(0x119f7483fa35044dc6,21,49),(0xe88f7683c3c148c4,22,46),(0x85f0ede038c9c6aa6,22,51),(0x1ab3e5b535d3fa45e8,23,35),(0xe50e6068aa7aadf52,23,49),(0xc7e2a3c9569f3fd6e,23,50),(0x4e4ce936841f59a5c,24,25),(0x139ba26bb9f836954,24,39),(0xaa89f31de36034e6,24,43),(0xd77807d97de186fc,25,25),(0xbe768e889f28f350,25,43),(0x34396833ca0798762,25,50),(0x16869e14ace2b75b90,25,55),(0xb2399d63246adcd36,27,49),(0x9efdd66d35651033a,28,56),(0xca8b7ef2a768b039c,29,47),(0x35f2b83f96649af04,29,49),(0x156ecd735f91956eaa,29,56),(0x76198333447ff38a4,30,49),(0x10571bf1a50f7b11e,30,50),(0xa60fff18664a42dfa,30,54),(0x1971c5e36524acb594,31,35),(0xbc01788ed621b0510,31,49),(0xd0561f43abc0b397a,31,50),(0x17e04cfa691ee077e0,32,34),(0x2d7302806452ccaae,32,47),(0xcd8b5f3b8533184b4,32,56),(0x883617887b93adc1a,33,51),(0x2cb4db0dde67b2e52,34,38),(0x57f898ae8023726e2,35,42),(0x1bf9c01dd180ac72a,35,43),(0x24afa0e1b2c0129ca,38,44),(0x2310191f226d6a9cd,38,47),(0x5dbad3d46101b98c,38,48),(0x180d36636cf03ff31,38,51),(0x14d2df151ffcaaf35,38,56),(0x2f5a075e78aa6eed,39,40),(0xaa3fbaf0c17a978,39,43),(0x551cc45e34e583320,39,46),(0xcd20a343e8d18b76,39,51),(0x5ac45ae39d3b42fa5,39,54),(0x1cfefb87c91d9aacb,39,55),(0x4a71de6f4d4b014a3,39,56),(0x2b532670ed0733c66,43,44),(0xc5828da443d1766d,43,45),(0x1d74657a40287e949,43,49),(0x7adb7a085e522538,43,55),(0x7e611449af98c0ff,44,46),(0x28d9c5dc1ca6b3acb,45,53),(0x1772eff3ae0ab86ae3,46,48),(0x91c1c89b26d06aa64,46,53),(0xa674443567a1af094,50,50),(0x20233638e50a78383,53,56),(0xd469389854fb34a21,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N672

namespace W113Vega13.C04.N674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4c1db18e6b4c5d4dee,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x114179b5e9a52cc7dc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013602]⟩,⟨2,0x31730d7f05a3287a56,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13902012b19280126320b1909]⟩,⟨2,0x212c03f5882f44e1c2,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c023238193764347d331931322e01270426141d0a191e0e019617]⟩,⟨2,0x3d70242f7656e80e40,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0x2bf20f8e6f6b8e3b22,0x1010010200110,[.raw 2 0x1df7fd7 14 0x139013601310223080128020b04]⟩,⟨2,0x3ef14951b8e3802caa,0x1000100110200,[.raw 2 0x1fdf5ff 30 0x12d021938193701af33192e022b019628032704260a1d1e0e140d01af17]⟩,⟨2,0x10a987c8b608054150,0x110101000120,[.raw 2 0x35ddfdf 16 0x1360131012e06013701360133022208]⟩,⟨2,0x7fb9e69a8544f998c,0x110101001120,[.raw 2 0x35ddf5f 12 0x136012f012e060137022204]⟩,⟨2,0x2dd690366b79e57e0,0x110100100120,[.raw 2 0x35df7df 16 0x1360131012e02220801370136013306]⟩,⟨2,0x33940d9fe307a21714,0x110100101120,[.raw 2 0x35df75f 12 0x136012f012e022208013702]⟩,⟨2,0x1af3c1c751f3762b86,0x1001011010021,[.raw 2 0x1f75dfd 12 0x137020136012f012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t674.length) := [(0xb86413545db0d2f36,9,39),(0x3e2f114a6c1ae6c52c,11,43),(0x144a30c5d2f81463a4,13,13),(0xcd239fc57b38a63b0,13,24),(0x4f926a09ac927701c,13,38),(0xf42bd9d85fe60e132,13,43),(0x7d628b45b42c7d06e,13,57),(0x7fd0f3c466896df882,15,44),(0xcac942f50399ac7b0,16,24),(0x212f504e3c7275a74a,16,51),(0xdd7c3174614cdd90c,17,56),(0x464b89caa5ef57468c,18,18),(0x41255c849b5b39e16a,18,56),(0x6c4e14c98ce576df8,20,25),(0x328f263b8fa865ce98,20,40),(0x5b9453500eec9f1c7e,20,47),(0xd502bfc8367e6b5958,20,49),(0x1595c5ba17b8797c82,20,51),(0x8d0224e24c2a8d73c4,21,49),(0x3f4dccde991f5772e,21,57),(0x9ac1d947181fd6958e,22,51),(0x2808987fa4b177801e,22,57),(0x16a245f4a745d811f4,23,34),(0x18ddf52ea70c4c626,23,50),(0x16a0948d1aa8c13bf8,24,25),(0xa0edf896f9419ea12,24,39),(0x4261ea6a6e705910,24,41),(0x18b15dc3f9f504d2bc,24,45),(0x13eefc4f496f51a1c4,24,50),(0x28ac9faaee839d8e92,25,50),(0x6144862ba1e94a6f0e,25,53),(0x14160dc80e30050bc3c,25,54),(0x12adfd5b187bf69b336,25,57),(0xa3f267ae96ab1cb828,26,35),(0x14143825b8c71f319a,26,54),(0x9e1554ace2b0389b52,26,57),(0x22ffaa4e532c9ac32a,27,57),(0x3b391cc75ad4bec44,28,30),(0x1047a11df2e7c2f074,28,32),(0xba132928611d7853a,28,52),(0x3daef1f16a9d1630a,29,38),(0x462ce438f2455ea606,29,49),(0x65ae20f598ae7d4b20,30,35),(0x2ad5d302ae6f629398,30,50),(0x416aa79f16f20d42a,31,49),(0x6039f6dd40f1976f26,31,57),(0xa4adc698a1a150db52,32,47),(0x411d17d90284d922d8,33,35),(0xbc678b814e06bd199e,33,49),(0x22b27ba6b842204346,34,38),(0xea78cbd2a11cd6c80,34,43),(0x224149b741e7712018,35,41),(0x17146da66579489e78,35,43),(0x4cb0a2343c1e10a8,38,38),(0x2d4ffc574a707f52,38,39),(0x5d7ce2500efd46d48,38,44),(0x2253d8d2a45f4c0b6,38,47),(0x32028fa2719ee78cb,38,49),(0x6d923dea8434c31b4,38,53),(0xaf70fa4a8d146e134,38,54),(0x49cfb67ca047bc1a9,38,56),(0xf57dd7830d41688f9,38,57),(0x78a783ffa345d397,39,39),(0x111fa003a55aa95c9e,39,40),(0x2e2b3e3cd07d2c9251,39,46),(0xa8667342d99540c20,39,51),(0x68569af2f0d371b63,39,52),(0x11bb11c49602b279cf,39,56),(0x20232c49cf30b88f70c,40,50),(0xa57d1652117e5063e,41,49),(0x2fdd0df90100cd33d,41,51),(0x3a8fd852bc4719fc0,42,49),(0xf9466b34ddbd183d2,42,51),(0x1a068863bfedf694e7,43,44),(0x70dc5749a4ff6852d,43,45),(0x1f29342cad79e945c9,43,48),(0x1ec2552a00424b8faa,43,54),(0xe9de5601801d03c916,51,53),(0xfd148e877376de249f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N674

namespace W113Vega13.C04.N675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x25144768b192c609b54e90,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0xd5b70aabe699166dfc264,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013402]⟩,⟨2,0x6355ffc932b3671d6cf4c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13002013902]⟩,⟨2,0x1db86a9cb5786c7c7c6048,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0xe809cd887a10c204aaffc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013602]⟩,⟨2,0x8d41c5ebe307a2534c7c8,0x1010010200111,[.raw 2 0x1df7fd5 23 0x5330f3205300a2e052d0a22021d061902161413013902]⟩,⟨2,0xd26c736cb8a636e27cd84,0x1010110201100,[.raw 2 0x1dd7f5f 12 0x1320201390137012e022208]⟩,⟨2,0x43416c9217c955fd28c78,0x111011000211,[.raw 2 0x3575ff5 28 0x3238193764347d331931322e01270426141d0a191e0e019617012c02]⟩,⟨2,0x30fe09f735de64469d71c,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c023238193764347d331931322e01270426141d0a191e0e019617]⟩,⟨2,0x28d7e7ad421fb357c69948,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c020139013701350133013102230c]⟩,⟨2,0x193a0cef656af7af2cb048,0x100100121100,[.raw 2 0x37df75f 12 0x1390133012d060137020a04]⟩,⟨2,0x11486ee0429955d2e56bc,0x110101000120,[.raw 2 0x35ddfdf 16 0x1360131012e06013701360133022208]⟩,⟨2,0xd662a46fa7a23c01c71bc,0x110101001120,[.raw 2 0x35ddf5f 12 0x136012f012e060137022204]⟩,⟨2,0xb147ec2813f8527ebb338,0x110210001110,[.raw 2 0x35f7f57 22 0x12f02323532341932192d012b012a14191e12019611]⟩,⟨2,0xece8893e3ebcb64f9b458,0x110100101120,[.raw 2 0x35df75f 12 0x136012f012e022208013702]⟩,⟨2,0x8c63b99460c2d9bafad0c,0x110100121100,[.raw 2 0x35df75f 12 0x1390133012d020a08013702]⟩,⟨2,0x62d744cb14ab58f76f34c,0x110101010201,[.raw 2 0x35dddfd 32 0x1e3923372d35373401823305314b2e4b2d042646240a1d0612020d6e1b013802]⟩,⟨2,0x109a740e4bec5644db5060,0x1001010101210,[.raw 2 0x1f77777 32 0x138021e3923372d35373401823305314b2e4b2d042646240a1d0612020d6e1b]⟩,⟨2,0x1ffa101d31971737b8866c,0x101001010211,[.raw 2 0x377ddf5 16 0x13901370133012e012d02090c013202]⟩,⟨2,0xabf880698d129605f2854,0x1001010111021,[.raw 2 0x1f7757d 16 0x1370136013302220801360131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t675.length) := [(0x2943bc6c053691f6455480,3,38),(0x48b1ca301c8fa3fb6dc00,9,39),(0x3a1032a8e4cc8313d643c8,11,43),(0x2db7e1d33396b4cda51428,13,13),(0x68d48bf450ad7cfa60f58,13,14),(0xe2a952f39bf3e8fd306f8,13,18),(0xde2f7c3f9a66f8abe604,13,43),(0x2deb91199f81023222ca4,13,51),(0xe8cf41ba52fbce6ef22ac,13,57),(0x759a82ee22d441bc99fcc,15,44),(0x126734135a466b4c11e590,15,45),(0x17d6f88187cf6498f638b4,15,51),(0x94a8314b1d1170fa0a98,16,24),(0x162bf894964ff4a8e7566,16,38),(0x47903ce9f2b00b250ee134,16,51),(0x6946348c21dbf97f8190c,17,18),(0x4f03405b42ca1ad0c91770,17,44),(0xa3ddd552b52f9ae6e7d00,17,46),(0x1d7f5dc5410261f9c369ec,17,57),(0x1a8af17042aa3ac37004e4,18,18),(0x107f89070cd5c70377f02,18,43),(0x323b487894e9eebcb3812c,18,44),(0x82fca554cf83abb7920268,18,46),(0x429cb9445d6a822ef164f4,20,49),(0x27344eefb2bbbf5b7e6008,20,52),(0x4d4288418b96f42cbbb128,21,49),(0x505e07927842cc9a2f688,22,34),(0x3dcf46c591905b0c15a818,22,51),(0x3d870d3d96b4f65670c7fc,22,56),(0xae09be81b57c97575dac0,24,34),(0xcef0a82fe78e3e6c85580,24,35),(0x1cec573a4ef8380f341858,25,25),(0x33d3ae8c194b3fc04a50,25,43),(0x1a4f190c5a276644ee8120,25,52),(0x507864344c756a90de3aa0,25,53),(0x4a47686d9f8186050c344c,25,54),(0x79b75c82b5578c5ac3d44,25,55),(0x9d190c913877cde58a1f8,27,29),(0x187110e2cc17793cb7f0,29,39),(0x23b9d51a7ffed0de7ad7a8,29,49),(0x721731a5b1a2dd9bd4944,29,51),(0x708a00fe49954f3edbddf8,29,57),(0x2d4399d304aa9b973b4c54,30,50),(0x1e95bf28afa2736cd638,30,53),(0x706d828b630934dd01141c,32,49),(0x2c6d3e58b9f049af9e21bc,33,46),(0x33ab7269e0a26b0ca95dc,33,49),(0x85186cd369fedea78bfa5c,33,51),(0x14ab4ba31df08c9bf6f3f8,34,38),(0x147f3adbfa6d60acbfa12,35,38),(0x3a9f3c008a608b6b1f890,35,42),(0x4a49befcf14f4d5b10e12,38,44),(0x9a5c428fd2fc2c7022922,38,46),(0x12b2df86fe72214708e21,38,51),(0x283227b871bc0adc44cc9,38,57),(0x293318b749fe10c27984,39,39),(0x9bf39305267d02da862c,39,43),(0x1dd3e150f98da75740fca,39,46),(0x4b0783689e5fb366c39aa,39,49),(0x45d9467d3b67d61110e60,39,55),(0x341f43ccb01bf8cbcb464,41,46),(0x145524fc9943b10e973b6a,41,51),(0x47dc054cf728d0f32f3a0,42,54),(0x17ca7140912c4400a6e8,43,43),(0xa10051ea9e5b8ba43ae50,43,45),(0x1895c6a683b6ea386c5084,43,48),(0x1d1bf9055323f761435ec,43,55),(0x37cf4bf73ed9bb0efa178,43,56),(0xd20bd8262475c675ca490c,49,53),(0x4809cda446643b32933394,50,50),(0x32b95665ee8891b43feb24,52,52),(0x4e0becc88d2c3b2c412d48,53,57)]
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
theorem conclusion : AffineWireTree.Solves t675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N675

namespace W113Vega13.C04.N678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd35f65321560,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x37a5c90f30a8,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x1af6045140d8,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1330130012f06012802]⟩,⟨2,0x32dd4d7427cc,0x110210000110,[.raw 2 0x35f7fd7 21 0x131020533052e052c021d0417021602120a030f11]⟩,⟨2,0x5ad80bb822a2,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x76c86948a89a,0x110002000111,[.raw 2 0x35fffd5 10 0x12e0201330207020306]⟩,⟨2,0x2b8422ac20e0,0x110002001111,[.raw 2 0x35fff55 10 0x12e0203040133020704]⟩,⟨2,0x14812ad60a18,0x110001001211,[.raw 2 0x35fdf75 27 0x12e0203040531232d052514230a22021c0c1b04191818080d4115]⟩,⟨2,0x6d2ca3cb4748,0x1000100210100,[.raw 2 0x1fdfddf 16 0x12d020135012e0128020b020702030c]⟩,⟨2,0x83b825fc0ac,0x110110001120,[.raw 2 0x35d7f5f 29 0x12f022d3505332d2e2d2c022b28280221021c161902161412120d6419]⟩,⟨2,0x3639d2cf25c0,0x1010010200110,[.raw 2 0x1df7fd7 14 0x135012e012c0207080128020b04]⟩,⟨2,0x63ed8e7e614,0x110001001121,[.raw 2 0x35fdf5d 21 0x12e02030405350a2f052d021d0419021802120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t678.length) := [(0x500c429b3e28,3,28),(0x3556845368d8,3,42),(0x26f7256d002e8,7,53),(0x9ead3da0978e0,9,11),(0xb895ce65d610,10,13),(0x21e423c177980,11,18),(0x3e77dea933160,11,24),(0x22e2601faa300,11,29),(0x97b6f90a8f8c,11,43),(0x47241435c130,13,22),(0xd56085bc4a50,13,25),(0x47241435c130,13,32),(0x4089f6e0b940,13,33),(0xa8bcfe12868,13,43),(0x36504c6fcc00,13,45),(0x277ec149075c,13,46),(0x101926e72b890,13,50),(0x9e114cc76c48,14,46),(0x8f5a6c22b7c,15,47),(0xbab5d59a5894,15,49),(0x25beaa6bbadc0,16,35),(0xf544ffaa318,18,29),(0x3706333a7238,18,35),(0x3075d92b58d4,20,47),(0x138590d1c3190,21,47),(0xa43433f8580c,22,47),(0xc4fdfa0fb730,24,44),(0xc56e8120587c,24,47),(0x2894155b61698,24,53),(0x458db75b7418,25,29),(0x30db87ea09028,25,36),(0x59882c89e7da,25,46),(0x1a15f8f627f8c,25,53),(0xc4e2e0b6debe,26,46),(0xcf0dd0266238,26,53),(0x7f91d988794,27,47),(0xfde1fc3425b0,27,53),(0x23c203e79760,28,28),(0x911f884e1468,28,29),(0x23d45dc9c1510,28,35),(0x819791f3b60,28,46),(0x9c63cc55bd0,29,31),(0x2069816144568,29,35),(0x279c308b7d698,29,49),(0x1d68b88eb3fc,31,47),(0x4be82b461054,31,49),(0x66ae345eba70,31,53),(0x1334d1a88b058,32,35),(0x4701b0d2444,32,47),(0x8b9432b437f8,33,35),(0x23a572d2ff934,33,47),(0xe431078844c,33,49),(0xcacbcca7928,35,39),(0x9c32855e93c8,35,44),(0x20313801fdc34,35,46),(0x43d1f321b8dc4,35,48),(0x4a5283c3eb030,35,50),(0x6acc3a2269224,36,40),(0x1e2a08b5d8e,38,43),(0xffa027deb94,38,47),(0x14b494d0a36c,38,53),(0x13b049abe313,39,46),(0x3197e7657c716,40,53),(0x2d8e7a36c9c9,42,46),(0x1871643edf6,43,43),(0x1ae2e246dd3a,43,44),(0x9e293e9968a,43,45),(0x8f080f9e5d8,43,46),(0x2f21ad9c22de,43,48),(0x221ebafb6e38,43,53),(0x3ce35abb81fc,45,45),(0x123b1e9df31c0,49,49),(0x4b238664ba7bc,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N678

namespace W113Vega13.C04.N681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x64b842ce4bd1de7d3941b0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xb2dbdd0034b42eed91292e,0x2000110101100,[.raw 2 0x3fd775f 33 0x1370202f73602f733192c102b01270a2101a01c0a160a1202ca0d05bc0306a017]⟩,⟨2,0x2fed942eedf56b725b12726,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xd0960b572480b49a3a7e98,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x6923234e52a368cea38bb4,0x1110200000110,[.raw 2 0x15fffd7 12 0x1360133012f060128020704]⟩,⟨2,0x87ccb7cb2bcf08d15f85c8,0x1110010200110,[.raw 2 0x15f7fd7 28 0x19377d36019631192d0127042602de2328193210140d02ac15012802]⟩,⟨2,0x109482ce6f9de1960b105a0,0x1110000000112,[.raw 2 0x15fffd7 8 0x136020128020704]⟩,⟨2,0x5748f280240fca4a51aefe,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040133020304]⟩,⟨2,0x818da9042600a28a6eedc,0x1110000000211,[.raw 2 0x15ffff5 13 0x13602012b1928012632071909]⟩,⟨2,0x33a0368106e51f0d6668ba,0x2110000001111,[.raw 2 0x35fff55 10 0x1360203040133020704]⟩,⟨2,0xc4162e2d5c39a316b2d7fe,0x110002000111,[.raw 2 0x35fffd5 10 0x12e0201330207020306]⟩,⟨2,0x2ed90860c17e194095304e,0x110002001111,[.raw 2 0x35fff55 10 0x12e0203040133020704]⟩,⟨2,0x6a03ee994b923541fa59e8,0x110001001211,[.raw 2 0x35fdf75 27 0x12e0203040531232d052514230a22021c0c1b04191818080d4115]⟩,⟨2,0x15b8b2ea60ab34496abb30,0x111011001211,[.raw 2 0x3575f75 12 0x12e02090207020308012d02]⟩,⟨2,0x69574ba463387fb87264e,0x111001001211,[.raw 2 0x357df75 12 0x12e0209020306012d020704]⟩,⟨2,0x2821273249ec7e100c898a,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x59b50507fa63251f09d6f8,0x2111001010011,[.raw 2 0x357ddf5 33 0x2f73602f733192c102b01270a2101a01c0a160a1202ca0d05bc0306a017013702]⟩,⟨2,0x33e007aa78b1e0f73ea238,0x1001001110021,[.raw 2 0x1f7d5fd 35 0x2f73602f733192c102b01270a2101a01c02c0190a160a120a0d05bc0306a019012f02]⟩,⟨2,0x40f0d370030a778b7366a0,0x111001010211,[.raw 2 0x357ddf5 21 0x322e012b01260a1d0a1c0a1a0a180a0d3211013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t681.length) := [(0x662afc20e971b93015ecca4,3,26),(0x20e046f38ef70f6bcbde82,3,38),(0x11796614871bfb54cacd9de,3,39),(0x5786e43b4122fe1d69d0fc,3,42),(0x5c2f6dfa65c3e76015d870,9,39),(0x5997e67097773fb17c0824,13,14),(0xd3c37997a7b4202f6d818,13,38),(0x30175372521b5500f74e8,13,39),(0x15e3c140a71ec868abf22e,13,43),(0x1074fd473c0ac40479aa12,13,46),(0x2b7393fde11cf840d6c268,14,22),(0x197cc77c0771c0944d1461e,14,46),(0x13cd9e835b846ad80733018,14,54),(0x103c91f10a101fcabde18c,15,32),(0x25b3847f398c2bdf657108,15,43),(0x18b24b58bf259ede9333770,15,47),(0xe24d0a66096a34108e2986,15,54),(0x4b12d455e9eb1f143004a4,16,53),(0xa7e6d3e975fae133d9900,17,43),(0x14382aa2897b4861c3e68d0,17,44),(0x9bcce7e4d12ad2ddaedd64,17,54),(0x12de625da5c0f5b16f2fc0,18,18),(0x5d7f25d036c68b4943324,18,32),(0xa0c2d75cd85573b298a8,19,43),(0xe6dfbc3abb15f1f1dee208,20,49),(0x2f2bf5ea1e62663b95f760,20,53),(0x22a62666352ca780e1d4ad8,20,55),(0xa7cd09933a6338a2a17054,22,31),(0x1cdbf7875762be3e3bdc410,22,35),(0x4e3caa666bb6bbb82cca4,22,39),(0xcc32c54e36ba9211e1e734,24,24),(0x8c0908c3b11cea89b5ed4,24,30),(0x3237f557dddf0d6306801c,24,32),(0x232a6d78cdb2026e206f88,24,39),(0x16f8e4e0ff35e3fec39fa,24,41),(0x257a2d2704261680a5050a,24,43),(0xf59cf32442dfb83855ec0,25,39),(0x41b246e2da7bb9077ddfc8,25,51),(0xa3716b9c75a1839e830a760,26,35),(0x287f7b846498b13146a7972,26,54),(0xa0ebcc2c46240444a9b9a0,27,29),(0xe1b5c4137be314b3bd87d8,28,28),(0x5b1398dc04a07c0f5dd5874,28,29),(0x2347cf29473c13119105e50,28,49),(0xbeddd52e957fc443a6ec36,29,40),(0xce44c328ce2baaabf5402,29,42),(0xb3d076980e132b062d1eba,29,43),(0x754778478550bd6487c9b2,30,54),(0x12eebbcb0284a11533049cc,31,47),(0x1d22b30343b0d396343853a,32,47),(0x1076fd43c50e9526a02598e,32,53),(0x1ce24e9b0c626b70fc993d8,32,54),(0xd0afb80b6afbb494044ef8c,33,35),(0x8671f273998f62c2203558,33,46),(0xebccd19f754481e04aae2a,33,53),(0x176481553af2d84b3a4a0aa,35,38),(0x292c1ad6fe18af00977180,35,39),(0x12ac0868a2fe29a0f74e5b0,35,41),(0xe8f14215dcc683ca78343e,35,42),(0x9a2a20de327eafc82f11f,38,44),(0x4522625eac6bea037590bc,38,47),(0x28d2c1514be4d5c4531fd2,39,40),(0x2f071547f90f2f82bf697,39,43),(0xa9b9efb4cfaf40f5e44ab8,39,46),(0xf8e0e1cafd023b371d20,41,43),(0x4f404c482970ed9101d807,41,55),(0x1fe5aeb931991f20ac8cd,42,43),(0x5b36af864fd007f449cf30,42,47),(0x149b139b3736446f1ee2f,43,43),(0x280e456e276167436a15c2,43,49),(0x76d675afc4203fa42756f1,43,54),(0x270f791a4622c4edd8c037e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N681

namespace W113Vega13.C04.N682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x91ed08c1c257235d3d02,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013702]⟩,⟨2,0xe3b3b2f8b2022c52dc34,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x2436106fa933131e9d70,0x1110200000110,[.raw 2 0x15fffd7 12 0x1360133012f060128020704]⟩,⟨2,0x6bb26d3a21ebf3d0fc16,0x110210001110,[.raw 2 0x35f7f57 21 0x12f020a360a33052d0528021c021b021904171411]⟩,⟨2,0x3075e8edb3a742223bba,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,0x14e80d088f5fee4cabd6,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1330130012f022308012802]⟩,⟨2,0x153a20e46769a1ee8510,0x2110000000111,[.raw 2 0x35fffd5 10 0x1360201330207020306]⟩,⟨2,0xea45c3e0b59cc11200,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020133020304]⟩,⟨2,0x7de01628c5a4fe02bc4,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0207020306013302]⟩,⟨2,0x691ef0be9448ef3b3d88,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d0201370207020306]⟩,⟨2,0x1d4280f0ec6fef4a5728,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x931a6920807cc8cfe502,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0xa189bb828841665add42,0x110002000111,[.raw 2 0x35fffd5 10 0x12e0201330207020306]⟩,⟨2,0xbd34d3dfd704a3992f8,0x110001001211,[.raw 2 0x35fdf75 27 0x12e0203040531232d052514230a22021c0c1b04191818080d4115]⟩,⟨2,0x448bbc013e3af9907464,0x111001021011,[.raw 2 0x357df75 10 0x137020304012d020704]⟩,⟨2,0x66e7b8e33b44fc87048a,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,0x1662b6dc104a012161e8,0x1001201110001,[.raw 2 0x1f7d5fd 21 0xa360a33052d0528021c021b021904171411012f02]⟩,⟨2,0x19ea2e0956988cbcbf68,0x1001001110021,[.raw 2 0x1f7d5fd 34 0x1937029336029333192c0b2b01270a216e1c01f0190a160a1203f40304d819012f02]⟩,⟨2,0x13d1e8061d7c34f47242,0x1001001110201,[.raw 2 0x1f7d5fd 21 0x53605330f2e05280a2306180217020d0a11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t682.length) := [(0x38828ba0769a6c33f82e,3,39),(0x10ca744c076f4ee796940,7,50),(0x7bbc88c6304d4f56bf68,11,43),(0x2a50c5cf4e8762e09708,13,13),(0x16dc432a784948e0cd2e,13,43),(0x4e280dcc3cc00adcfd5a,13,46),(0xcbd8c73f6b8a4ecd8a1c,14,46),(0xac6c73709613929a2034,15,35),(0xe03fddf78f7dd8237e3c,16,35),(0x82b763019e19abfe0888,16,52),(0x22e670fe92f11bf4db8a,17,51),(0x1116c93d2884bc01b07f0,17,54),(0x828661d146d6f875f678,18,28),(0x1890cd72a937f52af020,18,34),(0x2368d31e9a6268caa57c8,18,35),(0x35b7fe89be397c34cd78,18,40),(0x2c6e49a69135ae229f098,20,35),(0xd0b693d1a036ec0e0352,20,49),(0x62ea4ec9d8dfb42bff34,20,52),(0x7f755d9afe9b00c4dc2c,22,25),(0xf52cdca8b5a1a2ddee,22,39),(0xd0b124c7a7735af50396,22,46),(0x546eabef1272943c44bc,22,47),(0x5d7491e1471a354c6b6,24,43),(0xe9aae8cad71d8bdcc0b2,24,51),(0xa4b7f61ad413a013e796,24,54),(0x33349be209c5f3b1d2a,25,39),(0x9aad907d70d6dfced88,25,43),(0x342935d36e1c437a9b56,25,50),(0x1abdbe451a9944e6c37c,28,28),(0x704a4257c53e507cfcba,28,47),(0x2dcfa1fcb8a61bd21d180,28,49),(0x131edc29781bb2d8cd8e2,28,54),(0x9c9d66e5988200b3b018,29,29),(0x2b3520cdd69c52d92db3e,29,40),(0x93ea7ebe220fa5ac9d14,29,47),(0xa8e75833c1c519e8e33a,31,46),(0x135574fe546e7964ef3a4,31,47),(0x249182d80bf5ca3cf51e,31,49),(0xd1b861dc508ea0069a76,31,50),(0x1900472afc830067216c0,32,49),(0x52b10c885d936514b3e90,33,35),(0x14d101de6adee1b515bd4,33,47),(0x3256bde25a486eefc614,35,38),(0x360ea1e38527621f07f6,35,41),(0x38f33df0992e7a7af692,35,42),(0x93398d39e4f1148750fcc,35,44),(0x1068784b9aecb6afb64,38,43),(0x353a198bc07d43364d0,38,46),(0xc53b1579eb4316b8b53,38,51),(0x26fc8b918a0928568226,39,40),(0x13c6b2510dde3e7f9f5,39,43),(0x1ad4ea81479793c38f48,39,46),(0xd4446df390089dff6b2,39,52),(0x632b794bb13065c6017,39,55),(0x1b5dd010c60248b1ed5f5,40,40),(0x79ec4081cc61edbc68a,42,46),(0xc8bd3c79926b009cde4,42,49),(0x78e47bc8d198b6a40b7e,43,49),(0x2eed55cf2ac7fff69c9d,43,51),(0x37fb4193c8e5ef0c3a5e,43,52),(0x7d7fda6b76bdd62cae4,43,53),(0x69c472b1f3defea632c1,43,54),(0x2bb49257612254cda9794,44,53),(0xc16f0d9267a6769ee8dc,45,45),(0x13341ca696cb75b1cea2a,45,53),(0x1da48580723adcbafc9bb,48,50),(0x33d730c70a15ba37cb944,50,52),(0x323abf81675d6f1d02928,51,53),(0x771378134b7abf76975b,52,54),(0x24f14845d30443a67a921,53,54),(0x15bfe79629621bd22027f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N682

namespace W113Vega13.C04.N684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f547f61231886a30,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201360130012e020902030a]⟩,⟨2,0x1bafdcedb8f77b00c,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360130012e020908]⟩,⟨2,0xcf2b43c39fb84948,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x121ea2ed412d073e4,0x1110020000111,[.raw 2 0x15fffd5 6 0x13002013602]⟩,⟨2,0xe65b39dd69f346e4,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0xf2eae7f96f413654,0x110012000111,[.raw 2 0x35f7fd5 12 0x1360130012e060133020304]⟩,⟨2,0xeaecdb724760c788,0x110210001110,[.raw 2 0x35f7f57 10 0x12f0201330130012806]⟩,⟨2,0x2026f039ba8d29230,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1330130012f06012802]⟩,⟨2,0x3b32424fd3f21168c,0x110100200100,[.raw 2 0x35dffdf 33 0x1370203271e210a200a1e0a1c281a7e191e170a160a120a101e0d03e00302ed1b]⟩,⟨2,0xbd4b8c28eff8baf8,0x110002000111,[.raw 2 0x35fffd5 8 0x12e020136020c04]⟩,⟨2,0x2ae9fc357cedd8bc,0x110001010211,[.raw 2 0x35fddf5 8 0x12e020404013402]⟩,⟨2,0x11c9885f29c662dec,0x110100100200,[.raw 2 0x35df7ff 24 0x1370219354b2e062b01261e1832170a16320d01c8037d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t684.length) := [(0x2a7e1851cb2ff7a00,3,17),(0x140789c4a51d575b8,3,18),(0xe36704bd687247a80,3,24),(0x1036e2ad3a08014118,3,28),(0x12e7d4f51ee5038e0,3,42),(0x135029d8b5fea3739c,3,53),(0x83581ddb4c13ae5a4,3,55),(0x7a13c007f79ba6a48,4,45),(0x53899d29d5bb8f7c0,4,50),(0xc491edac144d3204e,7,50),(0x2a8b37ce375e29198,9,29),(0x14ed617c891308918,9,39),(0x1d61d9284115a61450,9,55),(0x196b1507a5c8703e6,11,43),(0x6df8c196b11d9cd0,13,24),(0x18a8c056e58fa3e6,13,43),(0x8fa8065d4ba32afc8,13,45),(0x6bd6baca2d9512af4,13,49),(0x1c5142ba688c4dc74,13,50),(0xd691ed0b70a53bac,13,52),(0x129eea72091449a7c,14,46),(0x22bd62444ec06532,15,43),(0x18f1d802beb9cbae,17,43),(0x779587d01552fba,18,43),(0x1bfb6634375abe314,18,46),(0xc3eace1b7e3af18,22,22),(0xd25a1a17d7c4cf8,22,27),(0xffb638760655d1b8,22,31),(0x164d0533cea226ef0,22,46),(0x43cc21b6121c01fde,22,48),(0x315abf48a59f23964,22,49),(0x1c105cfe3fc79e000,22,52),(0x1e9cb0344bb935bc,22,53),(0xee4f50f4e15fbdc8,22,55),(0x2760e2bd7871b58a8,23,25),(0x205ecc127de71cff8,24,29),(0x3996494f1078b658,24,39),(0x2b66df74dc63bdee,24,43),(0x24e3f7eebc92ef630,24,55),(0x666b97426b1a277b4,25,40),(0xe207565abd58edde,25,43),(0x1b75cfd78205bf30,25,49),(0x127b082772f1ef094,25,50),(0xf167a5030e4712f0,26,29),(0x3eb2076ba6c34c4,26,43),(0x60145fc992c59310c,26,50),(0x28b956da508c55704,28,29),(0x1f43b24b6e660110,28,55),(0x12f3e346f1ae5cb54,29,29),(0xd08becfb219ea3598,29,35),(0x266894261176f8dba,29,47),(0x2229bd275bd7e8fcc,29,49),(0x640c0c0e131c92734,29,53),(0x3b5f5e6b759b7dfda,29,54),(0x47b258cc6f6420c36,29,55),(0x2e147aa3860c99104,33,46),(0x77587f908992b6930,33,49),(0xb4c3d855171d683f0,35,44),(0xa16c5b2d924ec70d4,35,45),(0x43c1058881df67be4,35,50),(0x27583f2558a9c80,38,43),(0x460d886c15cb74e,39,43),(0x131e37602cf440cd8,39,46),(0x206a4886c4269e31,39,48),(0x66c20f0900cb6d94,41,49),(0x13bf8d4b1a7863c0c,43,47),(0x2010ad1b0e257e7d,43,53),(0x1755090ac26ae8e53e,44,44),(0x26a13a2beea0fa82c,44,48),(0x3ce6d04fa162eeba,46,46),(0x503514ae3393f9cdb,46,48),(0xe0ac9c6679b4eee3a,46,50),(0x2aeba2a59af1e0624,47,55),(0x385686b83427712ea,48,48),(0xe51a689c51b8b220,48,55),(0x177dce81f7265ae2b0,49,50),(0x280f8b3dcf6bbbf941,50,54),(0xf54d2b98998ac7238,53,55),(0x162ff46c76398abfe6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N684

namespace W113Vega13.C04.N686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xac8a4428b0d804b8c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x5585daa821577929e,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0x46b14b01cf55a8476,0x2110010001110,[.raw 2 0x35f7f57 10 0x1380201330130012806]⟩,⟨2,0x6b1de0aa1ea1e280,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13802012b012919281907]⟩,⟨2,0xd2de94a85724504a0,0x110101000120,[.raw 2 0x35ddfdf 12 0x133012f012e060137022204]⟩,⟨2,0x1f83f3bf677d697fe,0x1110020000111,[.raw 2 0x15fffd5 6 0x13002013602]⟩,⟨2,0xb6a4382e57410b90,0x1110010200110,[.raw 2 0x15f7fd7 27 0x643832311930322d012b022a0329012601fa230a1001c815012802]⟩,⟨2,0x1dceadd7dd2a300ec,0x1110002000111,[.raw 2 0x15fffd5 8 0x12e020c04013602]⟩,⟨2,0xc2df146f40b983c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x6538f450745b28a20,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360130012e020908]⟩,⟨2,0x223b3ca609299e97c,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x12d02013801360130012e012802090c]⟩,⟨2,0x12f7a567cfe28851c,0x110100100120,[.raw 2 0x35df7df 12 0x133012f012e022208013702]⟩,⟨2,0xe01975d2ccc601ce,0x110001010211,[.raw 2 0x35fddf5 8 0x12e020404013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t686.length) := [(0x3b9e54c7ec2a7a2ee,3,38),(0x211ca3fb84b2ae7194,10,25),(0x10519a8a4adc49d5ec,10,26),(0x5a54bd594965bbd18,11,29),(0x3e65375e14098bef6,11,43),(0xe6f43b1b8c92d194c,13,40),(0x18b54042dd756053a,13,43),(0xfd448e1264f37fa9a,13,50),(0x5c7d35517997c3656,13,54),(0x77487b5142ffc983c,14,29),(0x1be2a653c1cc92d34,15,34),(0xc9583b9658e477160,15,45),(0x2336119352ffbe7a94,16,46),(0x4df66de1cc972f4c,18,18),(0xc4f5a3afddaf42cc,18,43),(0x4b37f5d7e971d33fa,18,51),(0xf7b35d07c9c1b6422,20,46),(0x68c062fca773198ea,20,49),(0xb0c5b73e7754a1b84,20,54),(0x311f32b242a220d18,22,24),(0x12ffe7f6750c8be44,22,26),(0x1643d552552a3a34c2,22,48),(0x6e2d4238a1c995868,22,49),(0x777cf37852dd78c0e,22,54),(0x48dd091022faf24b6,23,45),(0x23631a2dd03cbaa60,24,29),(0x9d35f26ae177f5918,24,45),(0x872f0ed23419f99e0,24,46),(0x126824b4a7c8b56ce2,24,50),(0x1d21151292fb0f3a4,25,25),(0x91b3fabab7a21180,25,29),(0xdeddd0a1f93db1236,25,44),(0xa499ab574582d4b12,25,50),(0x100488970d45c3defe,25,54),(0xc2013acfff515d90c,25,55),(0x43aa1326601e49944,26,29),(0x9d8a382af890215e8,26,34),(0x14cb962538843be324,26,35),(0x295b82cc895a975aa6,26,56),(0xc59775c5123c7058,27,29),(0xad5beafa4f2c7caf0,27,34),(0xb70e170e534733ab0,27,46),(0x7549799c87af07b78,28,28),(0x3fae5d1b4510744210,28,34),(0x201261f02ac76c57c,28,47),(0xeb598836144f067ea,28,56),(0x50e9be8470c78d5d0,29,30),(0xd3164402944289a8,29,38),(0x27f02a2e155dbf6dfe,29,49),(0x12e7f268e302dc1190,29,53),(0xed13a5375840f3aa4,29,54),(0x24f14a5ef9ff43ce8,31,46),(0x14f7b040f8ce8ff9de,31,50),(0x12edf678e343c1acf0,32,47),(0x7a21f9929edf186b8,33,34),(0x1c2f1de7049cf8da4,33,56),(0x4ed1002e0201f2188,34,38),(0x4066165e8ea6e402,34,42),(0x8468e02767a65c744,34,43),(0x233bbd30bb9f1ef58,35,41),(0x17c5cfde5053cbbc2,38,47),(0x20c032fee20c8577c,38,56),(0xfe8f4bd68f41a26d,39,46),(0xded65e304e3bf0d7,39,52),(0x2b97151d74bdd4c2,41,54),(0x1878a0a81f1beb7b7,43,45),(0x1c2a3d85c4c81cceb,43,48),(0x1c7bcb22a206f29d5,43,49),(0x17a600dae783069dd,43,51),(0x14a7c240f115be602,43,52),(0x247cc7b8a8746bd35,43,56),(0xbcfedea733f728ebb,44,53),(0xe7beb196d86e0ded1,45,45),(0x10894851afee96f6f,45,53),(0x3d58a5b8d89692dee9,49,50),(0x1e7442ec33eb0e79b,50,53),(0x4990f741adf1c3bf60,50,54),(0x4da75e14876653cd7,51,54),(0x2436de762bc29cbe43,52,52)]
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
theorem conclusion : AffineWireTree.Solves t686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N686

namespace W113Vega13.C04.N688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9531bdc31e23bc4f9b6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x3f5d2b21c8b0a0c6ce8,0x1010010000211,[.raw 2 0x1df7ff5 31 0x139020538233614350534032b01261e23141c041b04181211500b0a09691b]⟩,⟨2,0x6348698f3c0380dadea,0x1010010000112,[.raw 2 0x1df7fd7 8 0x139020128020b04]⟩,⟨2,0x11432c7edc91f4a7e06,0x1010010001211,[.raw 2 0x1df7f75 15 0x1390203041938012b0126320b1909]⟩,⟨2,0x5e18cdff73117ce30f4,0x110012000111,[.raw 2 0x35f7fd5 12 0x1360130012e060133020304]⟩,⟨2,0x1cd3e16215b0cada682,0x1010020000111,[.raw 2 0x1dfffd5 8 0x139020136020b04]⟩,⟨2,0x96de673752e3c3ab208,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201360130012e020902030a]⟩,⟨2,0x394ceca2cbcb9b41e4a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360130012e020908]⟩,⟨2,0x15381e8cd088c1f5e2a,0x1010010201110,[.raw 2 0x1df7f57 16 0x1390133012f022302030a0138020b04]⟩,⟨2,0x24ed00d995180633cd0,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013802]⟩,⟨2,0x785e9e9e60152e289f8,0x110100100120,[.raw 2 0x35df7df 12 0x133012f012e022208013702]⟩,⟨2,0x3a14af8570ec5082a2e,0x110210000110,[.raw 2 0x35f7fd7 21 0x13102053905370a3305320a280221021606121911]⟩,⟨2,0x8684dc1171a6dd60f74,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1390133012f0223080128020b04]⟩,⟨2,0x2577394ab803750c142,0x110101000120,[.raw 2 0x35ddfdf 12 0x133012f012e060137022204]⟩,⟨2,0x7aa9af6df85dfd21b2,0x101101110200,[.raw 2 0x375d5ff 15 0x1938012b0126320b19090139020304]⟩,⟨2,0x59ab341ef8c5e21bbe,0x101101011201,[.raw 2 0x375dd7d 14 0x13502090401390133012f022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t688.length) := [(0x71772f7ca7a849645e0,9,39),(0x126346b4f083c1068a0,13,22),(0x3329fb347ab59f850,13,24),(0x17b2d7ff64ad0bdccbc,13,32),(0xc74517b22c7d74597e,13,38),(0x30a38c3ee6a10edd2ba,13,43),(0x8b2926aa2107f5b1316,13,44),(0x16893cb10a376d0edca6,13,55),(0x3fa218dcaa041e371b0,13,57),(0x455cc3ae98d3cd20e4c,15,15),(0x20a39ba63d8ea2f4690,15,32),(0x68caab578f392d9890a,15,45),(0x71df26b308b24ecede,15,49),(0x13302feed10c46829ce,16,43),(0xfe0509846bde91d23f8,18,18),(0x3851013fbdf22bb32a,18,43),(0xa50257dbec9ab8d97e,18,51),(0x35ebad4b9c95f8c98188,20,35),(0x1b546a0c10dcad333832,20,49),(0xb6911b633342da1eef8,20,54),(0x41b28a03adb7943d74,21,54),(0xaa0b9a58e58da9a3302,22,47),(0x8fa44d4c3d41b024a2a,22,57),(0xa1d9c586f2b2e1168,24,38),(0x41a5a6092d7ddcdebde,24,49),(0x5b77bc0edabfd661e22,25,44),(0x4fbdd4b748a70be90c,26,38),(0x202ffbb52da60ef645fe,26,57),(0x128a8254cd3667a6c154,27,57),(0x669367ff20761f18bfc,28,28),(0x44981ac21b7f1f83324,28,29),(0x1df6d6723a9ba387169a,28,49),(0x3cc6ee1099f52dec536,28,54),(0xf66f644db6ee6bfabb2,28,57),(0x30c7f9a4fb513865d8,29,32),(0x29454481afca3078b2,29,38),(0x124fe1b28bd4666fa3a8,29,49),(0xb894bd6f48ad147a9a2,29,54),(0xd3a0b634fa1940204a,30,57),(0x2430f761fbca5d5c3cae,31,57),(0x1e3fdc25d0e36e8233e,32,49),(0xb3544ecbaa1319a0c28,32,54),(0x297ab3f65a74deb4e7f8,33,35),(0xc9cced91111a74e9718,33,47),(0x20e3fef7a568c024a684,33,49),(0xadc0b995074714e16c,33,54),(0x163d1d58876ae1af900,34,38),(0x2162c5d5f051a0ad870,34,43),(0x893125d8738f7ff89e,35,38),(0xf70e807d32d30a451a,35,39),(0x20a48517f9af17c54c8,35,41),(0x490864f73f184a2eaa0,35,42),(0x18c219fb1b1c2f5158,38,43),(0x234f1ff41dc78a8768b,38,47),(0x4e8e8230e1d0d30c6,38,53),(0x125d22372525d3f004b,38,57),(0xf7aee8403232530fa,39,43),(0x40b655a3e3a9eceee75,39,46),(0x2536d4eee76037fa91c,39,52),(0x2564fdf2e6ee187af3b,39,53),(0x39d656b0ffdfbf3d52,39,54),(0x167bc50a6ae31d10f46,39,55),(0x1217dc2af97447f86fc,41,45),(0x109070e07116e1aa4f,41,49),(0x28c66d54e00526d9ccb,41,54),(0x23530812c3d2524703f,41,57),(0x47c668d0b7702ab81a2,42,49),(0x1f9e47a9b9bc94f0c8,42,54),(0x5807d8aaa130c172481,43,44),(0xb47d72856520a84c47,43,45),(0x124855683f0cb308c89,43,48),(0x1146c036ef12dce870b,43,49),(0x120d0c7c722bd4b332a0,45,45),(0x477e72f543b1226251b1,50,54),(0xe86239a7ad6c98094fa,51,53)]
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
theorem conclusion : AffineWireTree.Solves t688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N688

namespace W113Vega13.C04.N690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d5b9bbb01dc45eeb4,0x2001101111000,[.raw 2 0x3f5d57f 8 0x133020304013002]⟩,⟨2,0x7488f9f13efd3df84,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13302012e0207020306]⟩,⟨2,0x361031127b4f520414,0x201101111000,[.raw 2 0x3f5d57f 6 0x13902013002]⟩,⟨2,0x41c11fb188ce693658,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1330130012f022308012802]⟩,⟨2,0x1c73a2698690aa5048,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013802]⟩,⟨2,0x75d3b71afe7f20c56c,0x110100100120,[.raw 2 0x35df7df 12 0x133012f012e022208013702]⟩,⟨2,0x1739d8e176e2c95978,0x110210001110,[.raw 2 0x35f7f57 23 0x12f0205380a330530052e052d021d0417021602121413]⟩,⟨2,0x1531f52564caeeb20,0x110101000120,[.raw 2 0x35ddfdf 12 0x133012f012e060137022204]⟩,⟨2,0x83fd773b1fb3551034,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x18bba1251caa471344,0x101101211000,[.raw 2 0x375dd7f 21 0x13902053a0f320a300a2e0a22021d061902161411]⟩,⟨2,0x1da87db1678b904f9c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x43365498a8733092c4,0x100121100,[.raw 2 0x3fdf75f 26 0x13a020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x1272b4855b4229c104,0x1001210101100,[.raw 2 0x1f7775f 19 0x13402053a052e1e240a23061d040d0a03140f]⟩,⟨2,0x48c7a6edb4c4589030,0x100111200,[.raw 2 0x3fdf57f 27 0x13a02012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x2633a645f8216e4c54,0x110201010011,[.raw 2 0x35fddf5 19 0x53a052e1e240a23061d040d0a03140f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t690.length) := [(0x3a52c8680153c9ea020,3,13),(0x27f53fc08e1ce4c6230,3,16),(0x4bd6d825bca47e2698,3,18),(0x79eb550756aa5fe34,13,43),(0x90ba3ccf3d233e8f34,13,47),(0x3ab7a03602eab4711a,13,50),(0x44b6724b470ce716dc,13,55),(0x1dc754638ec65e614e,16,46),(0x13abecfc4643fee4d3c,16,58),(0x5ea45f01e6fe3f02ac,17,58),(0x1d8a35e20726343428,18,29),(0x21aebdff9f389a3fed0,18,34),(0x145c7fc123fc471426c,18,46),(0x6f1fab70b5ea4e7d5c,18,58),(0x6548b6c7dfb23b55ba,19,46),(0x1a5995de2713e98a64,19,58),(0x1e747c6e6574ceaf48,20,35),(0x20eb9adf709686bc7f0,22,35),(0x20f32268ca8adae9722,22,49),(0x7baa25b98f53636054,22,50),(0x628593934b1a5e2b20,22,54),(0x6d62b22a46286e3e7e,23,50),(0xb3e70817ec1052691e,24,46),(0xe90474b77af6a15ed8,24,58),(0x18efb97eae5383dc8,25,25),(0x736093b05009c078be,25,50),(0x190605e47683f2435e4,25,51),(0x84992093f49a2e796,26,50),(0x7c81b8e60db38bb4f2,27,50),(0xcf518e99f96b71a800,28,58),(0x2510e8e53439a04b610,29,35),(0x11571a8b3321c90fc90,29,36),(0x98b150e79519891594,29,37),(0xb4c6eef104fbe3c4c8,29,46),(0x1182ec268c2d5f1f382,29,49),(0xd0b227c875be06118c,29,57),(0x128e8af90fc1ea8b124,30,58),(0x595354ec7d46589448,31,46),(0x2a3a2f2cd5a81a2000,31,50),(0x1b97f060ba62161cbb0,32,49),(0x4ed652b82a34a92aac,32,58),(0x127838cd8125b1acf6,33,46),(0x322c04fb1bd1092dc68,34,34),(0xb23ea22eb591bf8908,34,36),(0x123febad615b8118ff0,34,56),(0x22d13cd680e70d68e8,35,43),(0x282d54ca83e8a463f8,35,49),(0x406bb320002ab5b9dc,35,52),(0x3faf85c3413d825ee28,36,36),(0x839c4050f56511a9,38,39),(0xea040384049d959a,39,39),(0x415f58b69cd8f7196,39,45),(0x1ced04a981b569b6e1,39,46),(0x2eb92ce7f1e2e433ee,39,48),(0x593554ca448fd3271,39,49),(0x178aa5faa2c40f1915,39,52),(0x108fb5c8e5b415ecf9,39,57),(0x11e1526728cc1116eb,39,58),(0xf9be4c4416a01f77,41,46),(0x2a2a89230a2337df6a,41,49),(0xae26c601ac03a0c9d,42,46),(0x7696889ea73f8a4f6,43,45),(0x2f4821cd7b74e2a026,43,48),(0x1b614e2db2588914e1,43,49),(0x513acad5682955d30,43,55),(0x1c085b90f84beb21882,44,44),(0x8bd66c9586a2768d64,44,47),(0x236cfe64ed18bce259e,44,48),(0x48aecdccc92c71bd30,47,47),(0xe9fea390b1a393b06c,47,48),(0x2af5b72afd3ae6b5b6e,48,50),(0x202d1e3b2a74ef3d4a2,50,54),(0x2767de25787b6fcb949,50,56),(0x2f8f690743572b2e9ec,51,52),(0x26ab3823550f6a0c66,51,53),(0x24728b262844153e0ac,51,57),(0xac7fdcecf77742d500,55,55)]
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
theorem conclusion : AffineWireTree.Solves t690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N690

namespace W113Vega13.C04.N692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc75f898dedb25acdb143e,0x110100120100,[.raw 2 0x35df7df 14 0x13b0131012d022302090a013702]⟩,⟨2,0x75f223b940360139e4aa2,0x101101211000,[.raw 2 0x375dd7f 23 0x13902053b0a32053105300a2e052d0a22061904161413]⟩,⟨2,0xaa8529d1521bb9b21004,0x201101111000,[.raw 2 0x3f5d57f 6 0x13902013002]⟩,⟨2,0x56655cf4a276051ee436,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x1f5682fb3615e23311dfaa,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1d6f6fef2f7009f83400c,0x1110010001211,[.raw 2 0x15f7f75 13 0x1300203041938012b01261907]⟩,⟨2,0x99e65ca09b8f4e472a0b0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13002013902]⟩,⟨2,0xd62e70fea6afd127e9ab6,0x110100100120,[.raw 2 0x35df7df 19 0x193b19331931192e012b01276422320f013702]⟩,⟨2,0x41af57f9fb2d321cd4710,0x110101000120,[.raw 2 0x35ddfdf 19 0x193b19331931192e012b0127320d0137022204]⟩,⟨2,0x2d6b22f34b9679b74cf88,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0x15fa68f5070d107a76676,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360130012e020908]⟩,⟨2,0x4eb4fcca3f791ad858d06,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1330130012f022308012802]⟩,⟨2,0x31becf4304792d7944e22,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013802]⟩,⟨2,0x7e172c5ab4f86de5482de,0x110201011001,[.raw 2 0x35fdd7d 11 0x13b021934012b01291907]⟩,⟨2,0xf97118321da7500bb248c,0x110101021001,[.raw 2 0x35ddf7d 23 0x13b020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x647c3b40053a75ead29c8,0x1001210100110,[.raw 2 0x1f777d7 11 0x1934012b01291907013b02]⟩,⟨2,0x6cba13bd62cd327241088,0x110210001110,[.raw 2 0x35f7f57 23 0x12f0205380a330530052e052d021d0417021602121413]⟩,⟨2,0x30bb77deb3574b5164214,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1330201360130012e020308]⟩,⟨2,0x1dc2f36966911253b3b9c0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x380732bf3e0e91f66e162,0x1001001210011,[.raw 2 0x1f7ddf5 18 0x1370133012e022208013b01340131022308]⟩,⟨2,0xe6352dcfc87a3cdcd7a8,0x1001001010211,[.raw 2 0x1f7ddf5 18 0x137012e012d020908013b01340131022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t692.length) := [(0x1ac4f0bc955e9ce14e922,3,39),(0x4fcb1d836c91fc7d51750,10,23),(0x46d2bc73b5b5543fc87b14,10,31),(0x35b759fec21c23af30fbc8,13,52),(0x20cf9ef673d7b62aa2504c,14,46),(0x2d32db69c0fe569f54d26a,14,58),(0x10907c268b7b409d4f3e04,16,24),(0x27cd1fefa9d39bfdbb41c,16,43),(0x595a940faca17c7c0b15a,16,44),(0x63065f2e8de845d6b6740,16,59),(0x563525a126f03baef3bcc4,18,35),(0xb0ed36d0041f3cc1f782,18,43),(0x50e66a15711639cc5efd32,18,44),(0x69e95ca427748ca05711c,18,57),(0x75af1b36296ed7622f3ecc,20,35),(0x47a8786338b87ef99e9d3e,20,49),(0x1f2d5cfdf9b821e06b7122,20,52),(0x2926c2d02766d492ddbbc0,21,49),(0x4566e43d092c984533730,22,25),(0x9309d13de13b877fb4c4c,22,35),(0x28cdef09e44b50209d8480,23,35),(0x1fa18b941847e3d608a94e,23,45),(0x22ab6b74c21301a3f3c8ca,23,49),(0x1690c38647875749b5ac38,23,50),(0x1bf0213af084f9adbe76fa,23,51),(0xb0ad2716acf0994b29964,24,34),(0x4c6b5f03e722599e62632,24,39),(0xe48311db9c35c23b1859a,24,49),(0xe9b0f75e2cc6a76cdb108,25,25),(0x17ea68ea0a03da31dc86c,25,43),(0x5ef9cb75b9d68700ae568,25,51),(0x8b66ee5de733fff9227e2,25,55),(0x4dc0b3b736e489cf9d42c8,27,35),(0x3dabb1344654c7617bfc2c,28,34),(0x328eb7a680f0b6d0bbd786,28,46),(0x2613e5713b593700f479c6,28,59),(0x11f147358aec4d6abf170c,29,35),(0x5273efef2f8654cd2c0290,29,57),(0xa97e7655afac3a2c5d9d8,31,34),(0x986a4e2444ee37effafda,31,45),(0x26527eebc537f521e6b4c2,32,49),(0x6a1f258996b172dbd1d4f8,33,49),(0x2d077fe69f079a55f3620,34,38),(0x66eb6e70a110bb285700,35,43),(0x2cf7f2b8b0abc68849ab85,37,46),(0x1956941fe4b6d9661cbca,38,46),(0xe66f966e6125c406c56,38,52),(0x45419d3539173e9a7265,39,43),(0x70aac499e53c2c1df8f4,39,44),(0x6025a9d373ddd34069ddf,39,46),(0x52e40c1988579b019f843,39,57),(0x247bb09d1d0dc068fbe87,39,59),(0x2a7d81950d8235cefb575,41,59),(0x25d1dd9a6a8e36c4641cd,42,45),(0xc09fe132db8395040970,42,46),(0x2e100cc4a9727c26c35d2,42,51),(0xb8e555db4b1c0e0a3e761,43,45),(0xc48aa582cced3036fa27e,43,48),(0x7bdbd743a9974e7325f60,43,57),(0x6c707cee6db94afa337ac,43,58),(0x8242917077afd8d567948,45,52),(0x27fa27c6f19143d2ea3379,45,53),(0x4316271159629d4cf64ebf,49,50),(0x223da7009c705a40370a3d,49,56),(0x4682e2a52f3ab705cbd096,50,50),(0x83a5883138b12ba07e08fe,50,56),(0x1c0de8dc1f96c1d21bfd67,51,53),(0x376b97edfea5d5809538be,51,54),(0x3cc028c0aa5709cfa03271,51,56),(0x64b82c5b8518956168ebe0,55,55),(0x515d2c9e4c543f661398d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N692

namespace W113Vega13.C04.N694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xeb9ea29d63037d962975152,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3a64ccf96f253fa5d673e50,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x10437a7e725c4d5d48d7d30,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x466a19373f8edcb36745dbe,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13c02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x15147c3ce58c158ed238a48,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0x2a903d46504631b9a7f287a,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d02013a012f012806]⟩,⟨2,0xb95fb6e4d135d098f5d4e2,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13002013902]⟩,⟨2,0xfd731c37539137c211186,0x1110010001211,[.raw 2 0x15f7f75 13 0x1300203041938012b01261907]⟩,⟨2,0x401be885a41964c50c91b64,0x111001010211,[.raw 2 0x357ddf5 21 0x322e012b01260a1d0a1c0a1a0a180a0d3211013c02]⟩,⟨2,0xfaca0510033d90c8cf8928,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013c02]⟩,⟨2,0x3304b8afb5fc9c03addcf4c,0x102110100,[.raw 2 0x3fdf5df 12 0x136012e012d06013a020304]⟩,⟨2,0x1bfe7fe605cfcdec8937de,0x102111100,[.raw 2 0x3fdf55f 10 0x136012e012c06013a02]⟩,⟨2,0x458e3144f3a83236078e08,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310223020c06]⟩,⟨2,0x27239e02360cb66a12e6cac,0x110001001211,[.raw 2 0x35fdf75 31 0x12e020304193b029338193101fa30192d092b09290a2601d2180a0d04a615]⟩,⟨2,0x2d778a67d46c32025d5d084,0x110001001121,[.raw 2 0x35fdf5d 14 0x12e020304013701330131022208]⟩,⟨2,0x413fe8fa018028cd36a186c,0x1001010100210,[.raw 2 0x1f777f7 8 0x13b020135020a04]⟩,⟨2,0x10b9395e7e214a50cdd9170,0x1001011011021,[.raw 2 0x1f75d7d 12 0x137020133012f012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t694.length) := [(0xec1fdba4cb8ab7151e47c2,3,39),(0xba1e6d52238595c4464808,9,39),(0x1bcb52af75eda8b3a6d425c,13,13),(0x127e7ffba5a91a723ef465c,13,18),(0x5557a1569ba32792756050,13,46),(0x7408c39f6fc230f5f2b7ec8,13,55),(0xdc6950ea2837e925255fe,14,43),(0x29a1afa651459182c68f4d4,15,15),(0x3582b3a29bb0afa8bf28628,15,34),(0x39e8f6f45496c90e491cda8,15,44),(0x6d062ce77c17f55629a4f0c,15,60),(0x1b7d700ed1d3c86befeb722,16,53),(0x6d7920602adcc594c7d5ee,17,57),(0x214818cb66678688fbe4180,18,26),(0x557f987d248540a94331e4,18,43),(0x92a50752d7cef940c18947a,18,44),(0x593af6692e4ac7e0fcd5752,20,49),(0x5695cf93ecf62b55adc10aa,20,54),(0x6d7920602adcc594c7d5ee,20,57),(0x35d920b59ec7d60c17ba488,20,59),(0x14aa89cfcf5fd826c2e29d8,20,60),(0x4a71012f2777dbfea660fc,21,49),(0x3ca9f30399ce8b85cf7eb0,22,26),(0x283e0c06676f27164b9b5b4,22,31),(0x143139269e07ae20b670f7e,22,47),(0x555cea1bfa9a3cc2baae4e,24,39),(0xbbfdc3a1a476c94534b5ba,24,41),(0x5482360eee7b2b81e4e2ca,24,43),(0x148285b10fa3c516e115354,26,26),(0x1969a5f44451c69721fa4ec,26,28),(0x1d927788114f171178708928,26,35),(0x2823ef33eef767f1abcbc78,27,29),(0x2443854210a9704a13c06dc,28,28),(0x156d91a7ff822fe2391a6d80,28,29),(0x3e6b2b5ea66152db45ca60,28,41),(0x545a07d5830ace746ca857a,28,47),(0x2ca2d15acf92a88c3ff6302,28,54),(0x2f547a34d266db8b7b64a4e,29,43),(0xad404525e9f0ae7d6e9d8,29,54),(0xa32dd7784276f815f7e77c2,29,56),(0xf00dbd25c73914db9c5326e,29,57),(0x3edc5e34ef1e7b961b8f78,31,32),(0x4078be7709b2b20d6349570,31,47),(0x57ed024b4a68ae4cc0e1e0,31,50),(0x20b485181b475d4ca623a76,32,49),(0x84d20f890b1ced734b24090,32,53),(0x2a7b0aed369a02bfdffaaf7c,33,35),(0x16d4e45d2f1f304773a606ec,33,46),(0x6a692cefd184e00f2a9636a,33,47),(0x10d97b48f787921891b8664,34,38),(0xdcf05dc48078625666df4,34,41),(0x1373dee914e9e49eb555ed4,34,42),(0x484620d0dfdb3b919993660,35,38),(0x1601a3ba56d7e44238168d4,35,41),(0x4443d6e2dc5ddf413a151ae,35,42),(0xafc0007c348510d385565,38,43),(0x74dfd1108b442ddcd20c11,38,55),(0x210963414b6ff9b76be352,38,57),(0x61f2c3f691cdc674e3ed5c,38,59),(0x12f724618eaaa481795c87e,38,60),(0x1ab0692fda4aff2f536d316,39,46),(0x379824c26afcb996ef5168b,41,46),(0x1221ef3318a986bac4ad390,41,56),(0x7136e6bc6ff99d3c867642,41,60),(0x1f00db7196a99517bb52e8,42,49),(0x73e9a43c572d3ab50c751c,42,50),(0xb033e6cd1047c8b418a2,42,60),(0xdfa1f47a062627be872f4b,43,45),(0x1e4fd07e1b146767a62f344,43,48),(0x18ab0728379e3d5f111b14,43,49),(0x2724fc77a6bbfe76038878a,43,52),(0xc57643347a1ddd69d0a5c4,43,59),(0x1ddaa2a845bbb3e5b910ad,45,45),(0x262e54bb34d860efbb807f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N694

namespace W113Vega13.C04.N695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xc44597cff2cb186fce632a,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013c02]⟩,⟨2,0xd5e991538d1f9704692b56,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013c02]⟩,⟨2,0x4f339e0f08bf97ae74e684,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13002013902]⟩,⟨2,0xd98abe4053a10f9f68ea0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040133020304]⟩,⟨2,0x1a06f0ba3aceb5498d3ae06,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0xbe9779e80f8673f97c608a,0x110210001110,[.raw 2 0x35f7f57 23 0x12f0205380a330530052e052d021d0417021602121413]⟩,⟨2,0xc24a162cdd024cd778ad2c,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d02013c0134012e020702030a]⟩,⟨2,0x9a1650db516f4825aaca70,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0x30d728b2b0e6d8f943eac,0x1000110101120,[.raw 2 0x1fd775f 10 0x13b0224020306013c02]⟩,⟨2,0xcaa0ceb6529855fde9416e,0x1001010100120,[.raw 2 0x1f777df 10 0x13b02013c0224020306]⟩,⟨2,0x51d7fc3d90479c13232e,0x1001010101120,[.raw 2 0x1f7775f 10 0x13b020304013c022404]⟩,⟨2,0xf539acc12b68289f0647aa,0x110101000120,[.raw 2 0x35ddfdf 12 0x133012f012e060137022204]⟩,⟨2,0x7b35513cc92178d53f7722,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x3d22f4762cd8bd89f62504,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩,⟨2,0xf0e33e687f8e956235e5e,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1938012b012619070130020304]⟩,⟨2,0x3651a8b4c0ce1dc23574ca,0x201101111000,[.raw 2 0x3f5d57f 6 0x13902013002]⟩,⟨2,0x38032cf9ecd956ed282672,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133020304012e020704]⟩,⟨2,0x47dc986fc8f8f2a2ec9c98,0x111001020011,[.raw 2 0x357dff5 8 0x13c02012c020704]⟩,⟨2,0x7caf718e5abd37137521d0,0x111001021011,[.raw 2 0x357df75 10 0x13c020304012d020704]⟩,⟨2,0xce9e3e059c43d2f56c2dee,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013202]⟩,⟨2,0x1e410606ad8a6d2e62e74e,0x102111100,[.raw 2 0x3fdf55f 10 0x136012e012c06013a02]⟩,⟨2,0x32c03484aae9d6b12c5a38,0x110101010021,[.raw 2 0x35dddfd 10 0x13c022404013b020304]⟩,⟨2,0x32140de8e46c873d5d1298,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0224020306013b02]⟩,⟨2,0x295a0810455d3e0129dace,0x1001011011021,[.raw 2 0x1f75d7d 12 0x137020133012f012e022208]⟩,⟨2,0x2b34b277e0676dd2784328,0x110002000111,[.raw 2 0x35fffd5 13 0x12e0201370136012c01250209]⟩,⟨2,0x53598974e4b2a84e75740,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x674a4c9a2c9b4efc7222ec,0x110001001211,[.raw 2 0x35fdf75 31 0x12e020304193b029338193101fa30192d092b09290a2601d2180a0d04a615]⟩,⟨2,0x2a2396a4edad16b6bd9dcc,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x1370133012e022208012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t695.length) := [(0x12bd420e041e64e308c94c2,13,46),(0x40a4169abc713733bfc96f6,13,55),(0x3e66325618c2ea8dfe3a032,15,48),(0x3bc1045431ae8272d2c3684,16,35),(0x978451b93c7d64813f6d00,16,53),(0x2ae1e12f39213a6fa72814,18,32),(0x51559d81ae18f4941971988,18,35),(0xf1134a43c9ade0b6f43c,18,43),(0x4eed7024024f584429e1dba,18,44),(0x1a273a47963133f61d9ade0,18,46),(0x3e71855436d3042dc846cc,18,57),(0xb93a40fc0ad69ef73c4ca6,19,46),(0x53f3b8b53571f7ee0cc3b00,20,35),(0x333956bb352982c9e281dba,20,49),(0xe9b5295fcb189db73b6256,20,54),(0x3e71855436d3042dc846cc,20,57),(0xb5af3f6878c39183487494,21,49),(0xfd00ecd3788b174032fc48,22,34),(0x9abddf57e55571eba462a8,22,35),(0x15f50b61ba5fdeb059fbe58,22,58),(0x2e68ba66c800b47890f411c,23,50),(0x1d02b1d02b9de00e6ba068,23,54),(0xe9b2c19f4c2c39e4623614,24,25),(0x38a4c988145b1b491b76764,24,45),(0x494bedf8ad3afae446d334,24,50),(0x38302e945946d1c102f644,24,51),(0x520bbfb615e48fdcfcadf2,25,52),(0x4c7f469a51b9481b8e10aa0,26,35),(0x241ebea2f8405f06d4f944,28,28),(0x118114a6cfbfcc65226780,28,29),(0x1fdfabc3351b348264e1580,28,47),(0x11f7e7fde542403db343178,29,29),(0x5f662199b639afdbd4d794e,29,57),(0x3503d7779af6a72c6cfe944,31,50),(0x3824d2297e75a382e58afe,32,47),(0x265b3dd2ff48115d725f900,32,49),(0x19fff038daa3ad3e6a5e4b8,33,46),(0x19d0753ff5f2f5b13abccaa,33,47),(0x1f46dcaf5a4efd3de6bd33c,33,49),(0xa3eb0950414ff637b5476,34,39),(0xecf01c8b5abf6e389656f4,35,38),(0x86a9d6661819dacd6cb64,35,39),(0x62c7c50553f7cdbfee6d58,35,41),(0x81e157cc169c4fd53aaa7a,36,38),(0x5c77aa96f66759ab16f9,38,43),(0x6f4c7b8748ae7e9727f85,38,44),(0x1c3a36d58fb2867d5b7d47,38,47),(0x4e89769e371fc946dcb00,39,43),(0x27b6ba2832aedbed3fbae,39,46),(0x412a508c293d95b50adc79,39,52),(0xe5c449a2cedb91994c119,39,59),(0x8d2d15f1d97b4c8a514832,41,46),(0x22f386c04ded66e5fb8d14,41,52),(0x6d1c3a8f5274528d67f3,41,54),(0x4996dccb046c2eae03f9be,41,56),(0x3b96b1eda6c1025a4f7cda,42,46),(0x1aa26ace52398dbdeca528,43,45),(0xfe4f3c9c6d8ddb5a86c9de,43,48),(0xcc7cea08b96089b7de2f0,43,49),(0xb0aad47b3840a44902113,43,52),(0x85dc81224d01bea20676f,43,57),(0x2d724f67c0981671e6d41e3,44,53),(0x5917d8d123e8a4c6edbe8cc,44,57),(0x5f68050ab79d71d10743cd,45,45)]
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
theorem conclusion : AffineWireTree.Solves t695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N695

namespace W113Vega13.C04.N696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2fc1b1ee9b049898d9a78,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x11907dd8fd009c90dd98c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040133020304]⟩,⟨2,0x4c25bd15d1f1f0f04be8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020133020304]⟩,⟨2,0xd15398884b69246d599c,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0207020306013302]⟩,⟨2,0x39dfd8e84969181128e4,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x3061cc988e06031841a0e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x15140dcc4804897311872,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x19bd5b1f0f42b6c64c9a8,0x110210001110,[.raw 2 0x35f7f57 10 0x12f0201330130012806]⟩,⟨2,0x2f669f54cbf411e2307bc,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020134020904]⟩,⟨2,0x16fd69b920edff9eef07c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1330130012f022308012802]⟩,⟨2,0x363cb6b07e5edafdf32c,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1330130012f06012802]⟩,⟨2,0x1951843b0f05c4dcb52a4,0x110002000111,[.raw 2 0x35fffd5 10 0x12e0201330207020306]⟩,⟨2,0xbbb8bd069ab0831c1b30,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0x1571dd4a8cd18761d6916,0x111001020011,[.raw 2 0x357dff5 10 0x134020904012c020704]⟩,⟨2,0xcc28ce640f361583ccd2,0x111001021011,[.raw 2 0x357df75 12 0x1340209020306012d020704]⟩,⟨2,0x396768d4c4b9cec3f610,0x121001010011,[.raw 2 0x377ddf5 8 0x134020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t696.length) := [(0xdebd85acd469e78039ce,3,39),(0x2d05e1de2da9f985810f8,7,22),(0x607f57ff018de5bd547234,7,50),(0xdbc60d026dca3d7b141c,9,39),(0xbe79b73e6cb4f78a4cc8,11,39),(0xefe6d036529dc7f12198,11,43),(0x1419677076755678b18248,11,44),(0x16d779ccf5a9f6d09db0c,11,50),(0x9ffa492424dea6caad8,13,13),(0x2533ef7a38d72a70d3438,13,35),(0x6b520b399cd26f5640ec,13,43),(0x139533a1e36b1c05a254c,13,47),(0xb3c425c56c617da24f28,14,22),(0x42c664ca22b2748c68c0,14,35),(0x29e09b035672c09054e58,15,35),(0x348bd05c3b613838ab0a,15,47),(0x7f797f5b6e3c938216078,16,35),(0x35c925d8424644f79a79c,17,52),(0x9b47ee88c8a93b5831208,18,34),(0x5bf523ab0302d8fc384,18,39),(0x5585ccb9d23c6d6935984,18,44),(0x94a3dc04ea6e09436e050,18,46),(0xc349f4e390eea4c837b68,20,35),(0x103921f3d125f66240836,21,49),(0x1d3cc4dd6368ea00c9d8,22,22),(0x1c290db8f41d2a5e17958,22,25),(0x6a564fc0ccddb94a6980,22,27),(0x11f6f4152985e9c50a918,22,31),(0x50a7bc7e9efb79afb8244,22,46),(0x6d05bd1527840c465077e,22,47),(0x123a3bc7366b205ea3010,22,49),(0x512bbc5ebbd68915d1ec,24,39),(0x3f4062a929054c7cded0,24,43),(0xb77fdf3c2d06c3ed86a0,24,45),(0x456b845524c30b342c54,24,48),(0x32994741bcd0a3f176f58,24,52),(0x1bc515946dd97442c2a28,25,25),(0x1a1cae83db077ee1dc4f0,25,52),(0x23070392d23f14c0ecee,27,49),(0x7778de9860ad0b0375700,28,34),(0xa41b498df120d03e5778a,28,49),(0x983644ada048ddcf3e77c,29,40),(0x8f29ad626c519b65329f6,29,49),(0x66cca77191ab24f4010e8,29,52),(0x8c8a173804f69824d7c8,31,47),(0x4080244c92ba0d9163a02,31,49),(0x85ae96a70a63792dc720,31,50),(0x5bfdea6d2d3e784108724,31,52),(0x44d09e00efa082f6718be,32,49),(0xfca399425ab3efae75200,33,35),(0x5a8386ed523c68ccdb522,33,47),(0x28f32e65404d57d252ac8,34,34),(0x1cace1f3bf0124a131e0,35,42),(0x101c3b1f073c6998980,35,43),(0x1195f79259dbf1f2ce6238,35,45),(0x1a9cd57cc7447a4be23210,35,48),(0x286c2d9f47fea28ebd604,35,50),(0x4717417bfa7e9a4481a,38,43),(0x9b8ef908aaa859033526,38,52),(0x45b82fc62e67e9023e2,39,39),(0xe4ef1c306f750122eab4,39,40),(0x755eee0e1d04850cf6a,39,43),(0x160a184109f946a94239e,39,46),(0x8f82c7b7c3cec0521d9ac,40,40),(0x326301e35099f48164ff2,40,52),(0x63069e8a8604d2c5871d,41,47),(0x1657f7cfb6ac6bfb9a2e,42,46),(0x6b790051f3171a2a44c2,43,45),(0xef557a1fbf0ce167f25a,43,48),(0x21aa70acd6a7955ff13ef,43,49),(0x1076a7e95d190f4ec91620,44,44),(0x26ee61f1949a2ad406572,45,45),(0x57f5dc8b05e960d96fcdc,46,46),(0xb3fc210448c00db538b70,46,48),(0xc68f1b12afa47031303d0,47,48),(0x64d0cfc9671560498f5ee,52,52)]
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
theorem conclusion : AffineWireTree.Solves t696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N696

namespace W113Vega13.C04.N699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,83692,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x291d1,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,21442,0x1110210000110,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,1843,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,92265,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x3076e,0x110210000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,18149,0x110010000211,[.raw 2 0x35f7ff5 30 0x133024b34323202c52c032b01c828052708261e1d1e150a11320e02de17]⟩,⟨2,0x27964,0x110010000112,[.raw 2 0x35f7fd7 8 0x133020128020c04]⟩,⟨2,98833,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x25c5d,0x201001010011,[.raw 2 0x3f7ddf5 12 0x132020133012c0125020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t699.length) := [(37932,0,0),(75373,0,1),(75804,0,2),(75213,0,3),(76719,0,4),(75477,0,5),(74910,0,6),(75239,0,7),(74228,0,8),(74663,0,9),(75464,0,10),(75504,0,11),(74622,0,12),(36930,1,1),(75605,1,2),(75790,1,3),(76990,1,4),(75489,1,5),(75595,1,6),(76096,1,7),(74850,1,8),(74822,1,9),(75859,1,10),(75619,1,11),(74889,1,12),(37340,2,2),(75653,2,3),(75641,2,4),(76001,2,5),(75048,2,6),(74722,2,7),(75696,2,8),(75510,2,9),(75299,2,10),(76257,2,11),(75631,2,12),(37658,3,3),(74854,3,4),(75414,3,5),(75848,3,6),(75743,3,7),(75768,3,8),(76155,3,9),(0x2d54d4,3,10),(0x64079c,3,11),(75906,3,12),(0x10ee6e,3,28),(0x18bb97,3,34),(0x1ffc1c,3,37),(0xb1059,3,44),(0x156929,3,45),(0x7c387,3,47),(37577,4,4),(74938,4,5),(75149,4,6),(74818,4,7),(75663,4,8),(75600,4,9),(74799,4,10),(74623,4,11),(75587,4,12),(37402,5,5),(76211,5,6),(76369,5,7),(76055,5,8),(75837,5,9),(75609,5,10),(74594,5,11),(75785,5,12),(37628,6,6),(75063,6,7),(75626,6,8),(75587,6,9),(75606,6,10),(76508,6,11),(75692,6,12),(0x8966a,6,22),(18824,6,39),(0x2ceff,6,51),(37317,7,7),(75813,7,8),(75864,7,9),(75412,7,10),(76512,7,11),(75885,7,12),(37424,8,8),(75393,8,9),(76047,8,10),(76286,8,11),(75261,8,12),(37419,9,9),(75902,9,10),(76458,9,11),(75167,9,12),(0x4ff81,9,25),(19914,9,43),(37723,10,10),(75564,10,11),(75913,10,12),(0x3be68,10,23),(70853,10,35),(0x2cbae9,10,37),(6754,10,38),(21342,10,39),(0x1bea85,10,40),(0xe31c0,10,50),(0x728ad5,10,51),(0x36ca4,10,52),(36976,11,11),(76145,11,12),(0x23c7bd,11,46),(37608,12,12),(0x115e75,12,35),(0x22c8d,13,46),(8053,14,43),(45761,15,46),(0xa6267,16,46),(0x89c34,18,45),(0x4fde6,18,46),(58229,19,46),(1352,20,38),(4408,22,38),(0x3729e,22,52),(4256,25,28),(40839,25,29),(39829,25,37),(0x4df9d,28,35),(0x1e20d,28,46),(0x25b6a,29,29),(74516,29,35),(18126,29,39),(0x30e06,29,40),(0x20b2d,29,46),(6092,29,50),(8339,32,39),(94209,32,46),(71357,32,48),(0x3dcff,32,51),(11943,33,46),(0x1761a8,34,46),(0x46d97,35,36),(0x12fff2,35,37),(98240,35,45),(0x2c990,35,48),(0xef2f0,35,49),(0x177e11,36,37),(0x18d75,36,38),(0x1eb684,36,51),(158,38,39),(593,38,43),(69986,38,45),(99,39,39),(2896,39,43),(3015,39,45),(11945,39,49),(60103,39,52),(22602,43,46),(98934,43,51),(0x7cffc,44,44),(0x247c0,44,51),(0x220a5,45,48),(0x1a4d1,45,50),(0x12f8af,45,51),(4079,45,52),(0x37125,46,48),(0x1c4545,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1013,![14,29,-31,2,-14,23,-24,-40,11,8,-13,26,12]),(164,![25,23,5,-15,-22,-22,11,5,24,24,-11,-40,19]),(632,![29,-10,-10,28,2,-18,0,9,37,-40,-9,8,-7]),(0x4a5da,![1,-1,-2,2,3,-1,4,-3,-1,1,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N699

namespace W113Vega13.C04.N700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x54d46fd74ff8fa514a06a,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x1f2797f12442f075154e,0x111001021011,[.raw 2 0x357df75 12 0x132020a020306012d020704]⟩,⟨2,0xcccbd158cc23c2e27e7e,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x4ebc70dbb7feaac12e502,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x5348acdecab6a94f8da8,0x210110101100,[.raw 2 0x3dd775f 12 0x13402070203060132020c04]⟩,⟨2,0x2e465595c5be2b1a37d38,0x201001010011,[.raw 2 0x3f7ddf5 17 0x1320201340130012c012502070403020d]⟩,⟨2,0x29ae16ac9a993d320e482,0x201001011011,[.raw 2 0x3f7dd75 17 0x13202030401340130012c01250207020b]⟩,⟨2,0xe5f8551206b6efba3fe0,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d020132020a0207020308]⟩,⟨2,0x30c7a4719f22d3c9ae1ba,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x458cdcd790cc5b9c4269a,0x110210000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x8fae944084b38984d878,0x1110210000110,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x12d007e4690deddd931b4,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310223020c06012802]⟩,⟨2,0x6503f59f83e5ef7868608,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x30462647c508473aa7de,0x110001001211,[.raw 2 0x35fdf75 31 0x12e02030401af3301fa2d072a03290a26461d1e1b1e1a461901f01805a315]⟩,⟨2,0x615338d0babd7b583a43a,0x110100200100,[.raw 2 0x35dffdf 33 0x1340203271e210a200a1e0a1c281a7e191e170a160a120a101e0d03e00302ed1b]⟩,⟨2,0x6b246550a7a1e42e5ea,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013302]⟩,⟨2,0x1a545907fc548f327a940,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩,⟨2,0x7cf42373886a5630b3a2,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310223020c06]⟩,⟨2,0x1c671f8647f86804a15ce,0x110100100200,[.raw 2 0x35df7ff 28 0x1340201e12e0b2b01260a210a1a5a186e170a0e640d03f403029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t700.length) := [(0x1fab470ee7ec3df1ea564,3,28),(0x122cdcb294712f4e6984c,3,42),(0x179a5a4e2eba6378768364,10,31),(0x1d12970ef58806c00ced0,10,38),(0x61de3c371e7284db4f02,12,38),(0x2b8555670e9eed104188,12,43),(0x4b0a0d08ec517934993d0,13,14),(0xb588d660d7682e16d98,13,43),(0x1d912a672775e5d98718a,13,45),(0xa4ad31b7ac2af370bb0b4,13,46),(0x6a2a43b6841c206f278,14,39),(0xe83ea805494a145c64310,15,47),(0xcb4229bc4fa7675b43348,16,46),(0x54275e8f1138a6103afa2,16,52),(0x18dff6d0a1eb9e9beda1de,18,44),(0x7c1378e412733e3852d3a,18,46),(0x33d204c06663301f3da70,18,50),(0x2a475f08ce0213c654168,20,24),(0x67c49c31045bd084becf4,20,25),(0x3580f0a4b49af3e50dec,20,27),(0x57dfcea1c033d7e5b62,20,43),(0x50551384706758acbf936,20,47),(0xb31672f61a7e309f1d72c,20,49),(0x7eb9561d7c7c305f33e94,20,50),(0x400860a54f5b2405298c0,21,46),(0x1df6208ba270667ffc1a8,22,22),(0x41a92a242a0f66a9ce1a8,22,29),(0x40483951c8144b3f0562,22,39),(0x7de5209926978b04f854c,23,25),(0x151568451747be5623654,24,24),(0x6952523c72958370e2b0,24,43),(0x2a04456ca46d2b9106820,25,27),(0xea2271d7f32bd8a4ee,25,42),(0x3dcf4c7390ea2b8a8d56,25,43),(0xb6649756d634cfcd1020,25,49),(0x7e2b443bbcb34c0f114aa,26,45),(0x1c8388dbb8322fc79f340,26,52),(0x6268629452c4f99247a6c,27,36),(0x58865947f7a8377129d60,28,29),(0x4ba80a755eb41ad7039e4,28,52),(0x14ea709208335d34d4048,29,29),(0x47845cbe2f2166697b9a,29,39),(0x30bfa59dc5eadb98f65b0,29,40),(0xd3873eab6effd2081505c,29,50),(0x9f2a9878e6ec2ae3908,30,36),(0x8b0c278b1ee7ad392cec,30,52),(0x28f24ddb8aa961951e504,31,31),(0x3a9034c85eec11bd93f8,31,36),(0x7f0a0bcf51bcc568565e,32,46),(0x455eec02a8f648cf50b78,32,48),(0xbb3c930d2079fafb6c88,32,51),(0xae67fa1fde909f268dc9c,33,46),(0x71f8f0ec3c2ee2cbbc15e,33,52),(0x4b0f1332df8df0785a48,36,38),(0x18efb22cf0bb63c8e79b8,36,41),(0x1840e34aadbeea36a32a,36,42),(0x266261a08fb762d641004,38,45),(0xd38ed2eeccaf52064751,38,47),(0x1fbd96f9bb9ae8f2da21,38,49),(0x6d2b40ebb3baffd06c3,39,39),(0x1554c4e69430dc0a44cd0,39,40),(0x148d842998db2c2009a4,39,43),(0x999843670cefbe1e1409,39,50),(0xcf5729fb47b916c5b2c4,41,46),(0x1570444bb241b68051d2,41,51),(0xa1af731d70823e2d96b5,41,52),(0x1e2e439bd9242dc4cced2,42,46),(0x254449f2350196cc38a47,43,48),(0x4551e9958abc21a84543,43,49),(0x13c1132c434f8bfce68b4,43,50),(0x55e58dcb13f3b5c77a64d,44,51),(0xe691d9d5bb2687123f87e,45,51)]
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
theorem conclusion : AffineWireTree.Solves t700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N700

namespace W113Vega13.C04.N702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3f6774e2876ea8bfe5694,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0xe0cd4b02b80834eb3ec6,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,0xadf404e9ecdd4d13c362,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013302]⟩,⟨2,0xc49ba23f835700fbd480,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x2dc39669d27b25367110c,0x110210000110,[.raw 2 0x35f7fd7 19 0x131020533052e052c021d0417021602120f0f]⟩,⟨2,0x1aabf1811748b5c7d42e0,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f340a320530052e041c041b041802170416020e1915]⟩,⟨2,0x1eade14d78b7ccf72ddf8,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x14f4279e8f7eb4f6982a,0x1010110101120,[.raw 2 0x1dd775f 23 0x534052c142402190216041402100a0a0a031413013202]⟩,⟨2,0x1b0aba46f2ad1a34a796c,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x2c89188430554a5f9d04,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d020132020a0207020308]⟩,⟨2,0x17cc7baf6859ee6f5420c,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12d0205340532021f021c02180216020e0a030a11]⟩,⟨2,0x1ef5455cf1b4420fe1ac,0x1010100120100,[.raw 2 0x1ddf7df 12 0x12d020a0401320207020306]⟩,⟨2,0x9569a3b11b7a68f002ba,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1ab561389ed1d986bd9e,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩,⟨2,0xa07dda00404d38e3e3a6,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0x1d53f4f70d47ef532d9c,0x1001001110021,[.raw 2 0x1f7d5fd 23 0xa3305320a2e052c0a22021d061902160a0c1413012f02]⟩,⟨2,0x63f93c755f88bc26cc86,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13302012e020704]⟩,⟨2,0x407afee0a13daf09c5350,0x101001010021,[.raw 2 0x377ddfd 23 0x132020534052c142402190216041402100a0a0a031413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t702.length) := [(0x3f3f24cfa1993ef3fc1e0,3,15),(0xe4ab9a140fb0c9bacf6d8,3,16),(0x3936211a080b4687839ec,3,18),(0x439be73ac06859f81960,3,42),(0x695ca1ae1a08abb51daf8,10,27),(0x2862c9284e7b60304dfe0,10,28),(0x14728f47b07297f5e89f0,10,50),(0x55ef63a03b5531af388c8,13,35),(0x2d070a676ae5095b83d7e,13,46),(0x3285719da456f33381cb6,13,50),(0x37e98434d714518a64b08,14,22),(0x7693408883ab493e0df3c,14,52),(0x8a50904e5e127b408e2ac,15,35),(0xdcbd3cf85f44a936f3298,16,34),(0xdba20a879651e89491b52,16,46),(0x1d671d406823004ce6de8,16,50),(0x464eb9dd21ba77a1a2b90,18,35),(0xc2837dad3c2f750927410,18,44),(0xd1c2629b44bd0c9a5554c,18,46),(0x23cecf18ab91d9e4f1574,19,46),(0x6ec49da26bd2fcec33d88,20,40),(0x629b896207afad0d365dc,20,49),(0x1b3fafc4500feede65684,21,52),(0x90cf794d12be4481040c,22,22),(0x2c23f1af963c2c3f2bb7c,22,23),(0x1b6a0aad6093d95d6d1ec,22,24),(0xa5dd052fd829e3cc4ca,22,38),(0x5c2b9d91d49c83165262,22,39),(0x8dcdbd24281ae1136c92,22,50),(0xd79c53bed5f330b2824,22,52),(0x1f54db4080883427e5e40,23,23),(0x57c6eba615d619233dd0,23,37),(0xa6025d1e6fb9d16e01d5a,24,45),(0x3e30d7b59546f350f237a,24,51),(0x3dcbe433c7ceb4fd71cea,24,52),(0x66dd5725ed1a37535264,25,37),(0x4730fa45320c7ca3bab6,25,48),(0x6a7166cbdb9b411d06c28,27,36),(0x18e400d2f1872eb62f944,27,52),(0x2e873ff1ed3e43d45b04c,28,29),(0x745e0ddfe1ad641d7afb4,28,34),(0x37c6e5c0a70e28735323c,28,36),(0x53700700ead2fc7158902,28,46),(0x6ec65ab69166208596864,29,35),(0x51b90efc26d9085901be,29,47),(0xaac743ac18511da72e0,29,49),(0xa8fba7f1cab4c60047610,29,50),(0xccbfbbb99ff11c09a5ba,29,52),(0x1b921a637ffeb83b07bdc,30,49),(0x2697b1c1ab3f28e020740,31,36),(0x50e99c370c2fbe395bea0,31,49),(0x241b5aee5880b2948fb8,32,34),(0x1a980322f01e4fa9dcd18,32,47),(0x7ff8195944e8ad1aa73c,32,48),(0x3de454618383f43fbaaa0,33,35),(0xaf641e930a4af83a2df8,34,41),(0xf5c2cf4461cec88f925e,35,43),(0x16643dba71026d1fd41d0,36,38),(0x2b8143ea920c5958084,36,39),(0xdee7e56f46abd295a16a,38,44),(0x6f452cc2792220e14fd3,38,52),(0x636c611458eacc99d167,39,40),(0x7d33545deb492aa5359,39,43),(0xcd109c4145e3904b5071,39,51),(0x602f3c2d9f86f75e6b01,40,49),(0x2299674d2cc59d147a17,41,46),(0x3c215f78651f19614c2f,42,52),(0x1b7f9b155480ec991a7d3,43,48),(0x93ea02b03e07b2810f00,43,49),(0x5842fa7adb1e74f5d100,43,52),(0xdbfcb4b5beb4167a10909,44,48),(0x21394ad196a559443407b0,44,50),(0x21a9d1859609b9230c79e,45,52),(0x17bc9224b69a7dcf88c1b9,50,51)]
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
theorem conclusion : AffineWireTree.Solves t702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N702

namespace W113Vega13.C04.N703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17d46ce0b40ffc5388c,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040132020a04]⟩,⟨2,0x7833f0392a05b594ede,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x357d7b7c3ce967962728,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1df10a5d26ae40482336,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13002013302]⟩,⟨2,0x3646de260daf9e5bfd42,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x314ec6a8fdfdfe29f858,0x110201000110,[.raw 2 0x35fdfd7 12 0x1330131012e060134020704]⟩,⟨2,0x2aa44611ba9617ec84c8,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x642d63d64bbff3641c,0x1110210000110,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x8e7497117ae4394b3e,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040132020704]⟩,⟨2,0x33d57ce367f35b1c663a,0x110210000110,[.raw 2 0x35f7fd7 19 0x131020a340a33052e0221041702150212190f]⟩,⟨2,0x75811a7f1134ad26a56,0x110110001120,[.raw 2 0x35d7f5f 33 0x12f0203db3403db3303db2e132b092903c2230a2001c8190a160a13640d07cf17]⟩,⟨2,0x3a35a3e44cd2cd1673be,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0xefa0569ab92ac029a92,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13302013002]⟩,⟨2,0xd42d9cb73410f6d951c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13302012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t703.length) := [(0x2a8a6bb6662f7c469a18,3,17),(0x1367f387d72106007985c,3,18),(0xf0e0acdd772c9aac638c,3,32),(0x97c9b257c8ad36b8944,3,39),(0xd37dec787b45b880e,3,42),(0x7407788aea696d5c94c4,7,22),(0x1b46ca589f46eba08060,10,13),(0x50289007f6af86236c38,10,27),(0xed3d18cc196fa35801c4,10,28),(0x1839b94930c065df23340,10,31),(0x4883762d4c6ffa81a8f0,10,37),(0x13de7bae3aeb8f79e588,10,38),(0x33a11bfe32fc1d80652,10,39),(0x22b8bd2a6a6118431957a,10,50),(0x9fe0a2a6db56500968c4,11,44),(0xb298c7c163ae1d5a588,13,13),(0x23da8f582e74b844d7d4,13,22),(0x68e06a7d8401ee6f02ac,13,35),(0x289289435b539b545ebc,13,49),(0x623805883936c797540,14,22),(0x16d99421106eabd6903c,15,35),(0x544e9f4c7a1847334a42,15,47),(0x12d0ea7382c8bd115ce6c,16,35),(0x14453311350400d06f73c,16,46),(0x2f1cc263f0c1ca192c30,16,47),(0x13eff43a7cb89a4523c0c,16,50),(0x2ccd8d823a4ce4324644,18,44),(0x35b4be0dbb94a7db03c,20,39),(0x9e02753e306770d6cca0,20,49),(0x2d8e7f26fd0baa102790,22,22),(0x48e3fea4c812a9b3728,22,38),(0x1304afbba2fac3c4cd4,22,39),(0x38d4c23f9fac6669271c,22,46),(0xf3c5c3b3ab524196a8,23,23),(0x5a64f48944b2045a27a,24,45),(0x1ab14c45dca99d28124,25,39),(0x137afa8ab8de2b860b228,28,36),(0x198a54870c362d291014,28,46),(0x219868fe1c34421d084,28,52),(0x9102760e48e249fe100,29,29),(0x174302aa0163a269f4124,29,35),(0x363d55899f1c438e6ec0,29,46),(0x1aa88f24d70d41498c9c,29,47),(0xa153c4d569219b725e56,29,50),(0x9ae8d4a6d14e98346cfc,31,49),(0x4d41829c0fc84db9b36,32,47),(0x351f764e6bed95b3cf6,32,48),(0x46079886d1fe4fec8ed4,32,52),(0x23c364a81eca17ca2e5cc,34,34),(0x1641806863ae12f998856,34,44),(0x2021250963268891cdf74,34,46),(0xdb25fd57ae5c5df6dc86,34,52),(0x1744f51cc5eada7b4ad2,35,38),(0x890f335dd30bf39d89d2,35,48),(0x1247d56b71598ed6f242,36,38),(0x62204e90e98746fcbf2,36,39),(0xe2b00e080fa6b30495d0,37,40),(0x5c423a1208fcbeb2d87,38,44),(0x1628fecf13f618b60975,38,45),(0x47b25b905a92e1cfbc5,38,48),(0x130cb50c0d1ed0c31e0,39,40),(0x7b8b04cdeb3b438c0d,39,43),(0xc3c9ed3405205c68273,39,46),(0x673a8766791bbdec572,39,51),(0x249cb3845f28d103a235,40,52),(0x484c1edef3eaccc1baf,41,46),(0x19f9175e1287f979f2e,41,49),(0x113f47548d17acc8c34a,43,50),(0x8a1cf33ab294b5060249,44,44),(0x251ea9dec1705421dabce,44,48),(0x329b7b8c7796e96a6391,45,47),(0x16007e0dd52e131bace3a,46,48),(0x35ee9517f3ce0e0b4c6e2,46,50),(0x6a2544e50b99dca05a29,46,52),(0x53ecaa549af33d24751a,49,49),(0x19278040803d580b4968e,50,51),(0x4e29a6e9f970b5706ccd,50,52),(0x8efa2420411973fbf1c1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N703

namespace W113Vega13.C04.N706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62f7dc11f8e30ceab38,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x18944ae5434e262848,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x6dc9eb712ca3d6c3e48,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x7750dd50e544b72120,0x1110000000112,[.raw 2 0x15fffd7 8 0x133020128020704]⟩,⟨2,0x2bb16484d24c979fffc,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4e20e031548c967f7a4,0x110110002110,[.raw 2 0x35d7fd7 6 0x12f02013102]⟩,⟨2,0x59ee79c9977a0a05c06,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x1630bf85c12c3776eac,0x110100020110,[.raw 2 0x35dffd7 14 0x132012f012d020a080131020704]⟩,⟨2,0x2952960923f3d989d6c,0x1001001110021,[.raw 2 0x1f7d5fd 11 0x1931012b01291907012f02]⟩,⟨2,0x338b9247ebf2cae4e2a,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t706.length) := [(0x1e7d2a4ace624032c40,9,39),(0x69f1b2a6470d0c2771c,10,22),(0xd043562ca2c9ee7b7e0,10,27),(0x1826e929c54cd108e00a,10,37),(0x41af9bb3fb7fde80f8,13,22),(0x140a0d250dbfe8b0120,13,35),(0xbc6bb127652847399b0,13,46),(0x1055a33449ca50d3ae4,13,49),(0xe4e0fdce7252db9bf4,15,47),(0x10b73447db6e3e5b2f86,15,49),(0x52dc6803570ec027af4,15,51),(0x67752a6237147cd72a4,16,35),(0x87a32b1a0fdf20f8794,16,47),(0x4bd2c7e58e0ccafe930,17,47),(0x76afd6609e8710e516c,20,46),(0xad2cb3e466cb0ff74dc,20,50),(0x3014bdd3b481d0c16ec,22,22),(0x1814e6e8ca2305f127c,22,25),(0x2001c16b67a4384992,22,37),(0x62f4e80df0f0b22e98,22,39),(0x3d553b6c089d50a73ac,23,46),(0x2ca503a5caf1fbf36d2,23,49),(0xf0a9e2749ee87a5994,24,36),(0x281dc17d360f703218,24,39),(0x85b42e98794b1d232f2,24,44),(0x41bd667a09af3f65bb2,24,45),(0x9367a0706bbd77fc7e,26,51),(0x14f5c0411da86a6060,27,39),(0x1ebf8c2c044a3540a00,28,28),(0x26531a801bb41ea0418,28,29),(0x27d6c63fe1ae75a80ac0,28,36),(0x6885e758e95b89f2678,28,49),(0x42d4c6245928c267d90,29,29),(0x22ffbd2fd791b560b48,29,34),(0x18f1d560b064c0a63f2c,29,35),(0x3a483a5779760f3184,29,46),(0xef4b32ca4761ceb5b30,29,47),(0xd2c0171588eaefe9430,29,50),(0x303d878cfb177472250,31,36),(0xc8597db49e2d06bb3ac,31,46),(0xd2b58e2d5816f781434,31,51),(0x1cb7697d8766e6a6d2ec,32,35),(0x7ded135464ccacca5fc,32,47),(0x7fdb4e5c1337a09be2e,32,51),(0x3da4a544db0b11672c8,34,35),(0x3074ec23168cffdbd9fc,34,51),(0x50542c5e2be3bae1f2,35,38),(0xfe0dbed5a3ec2315e6,35,39),(0x1fea2341167a980a69e,35,41),(0x20e4ec49241d31b38d66,35,44),(0x434924ce78a2623644e2,35,50),(0x6324bb8b5ff345eb200,35,51),(0x24f7f1cf45976afce98,36,38),(0x6879f45011d4b063cbe,36,48),(0x5010d3412d3027361ab0,36,50),(0x2d318661ac1a600303a,36,51),(0x189b96f09c12ad78f22,37,43),(0x3bc4c163781c376dcea,37,46),(0x96b7dbad937e2f3b,38,43),(0x14fd9a53226067b8841,38,44),(0x24f13400991756fd60,38,49),(0xd7631b724e91156cb2,39,40),(0x1cabda8c8acf6014804,39,46),(0x80da5068852a6bc29,39,47),(0x109c57e273ead129ac4,39,50),(0x26cdcf8d1b0d37f734,41,46),(0x2e6e20f5854e9f2f5,41,47),(0x2255a9c00d88f86c82,42,47),(0x1af3420198f6164ca4e,43,47),(0x13e31112fbb18b38b78,43,48),(0x23e274437254d6993ad,43,50),(0xb97a2d06219d7d2668,43,51),(0x20b0b2a1052db67a914,44,45),(0x18d9989ce77d16cea1fb,44,50),(0x11e093f28b58bfe94d48,44,51),(0xb8a031a5d3a30a88994,45,45),(0x184125be52cf6a74698,45,47),(0xed3bd97e03cc111c022,45,51),(0x18fbd9ce4aa4347cbe03,46,51),(0x19ca5d66ea9badba0b72,48,49),(0x49d64b03ad4749a8aa64,49,50),(0x233f1bf461351049c87f,50,51)]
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
theorem conclusion : AffineWireTree.Solves t706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N706

namespace W113Vega13.C04.N708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6a6a1959e864cd1d2ec,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x16280301beae22951c4,0x1110020000111,[.raw 2 0x15fffd5 6 0x13002013302]⟩,⟨2,0x1f0417b83fc47fe9f18,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x876db59c417ae8d21e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0xc3478f31bd0008fbb3a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x607b28bf71744624d70,0x110101021001,[.raw 2 0x35ddf7d 23 0x134020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x4b66b03a2fa7088fc02,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0x1228f9a22bd03cdc352,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x1fbca487486f20e46e4,0x110110001120,[.raw 2 0x35d7f5f 11 0x12f021931012b01291907]⟩,⟨2,0x4ec0a7e39dd8cc3c144,0x110110002110,[.raw 2 0x35d7fd7 6 0x12f02013102]⟩,⟨2,0x56485d9bf3c3915f24,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0x2313fdb8e6e08e908ba,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩,⟨2,0x1ee5ba2ab6c345432da,0x110110200110,[.raw 2 0x35d7fd7 23 0x1933322f322e192d012b01291925642232074b13013102]⟩,⟨2,0x42b302ea5f6ae31da02,0x101001020011,[.raw 2 0x377dff5 10 0x13202012c020a020706]⟩,⟨2,0x1496a9cce191de8b376,0x1001001110021,[.raw 2 0x1f7d5fd 11 0x1931012b01291907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t708.length) := [(0x7b29c8524bf5704ccb8,9,39),(0x10b8096b6e90b3296a2c,10,31),(0x1d64d46466a3e7b3982,10,42),(0x11e7b6657bda4f388f0,13,31),(0xf8312efa0d0ed4300,13,49),(0xe1ebb008c28cc9252,14,39),(0x1816e5a0f24c7618413c,15,44),(0x231706b42f10d4a8b5c,15,49),(0xf94bcd4969f461176f8,16,34),(0x1b5ccc664d7e3549a0c4,16,35),(0x8e73fbe88701e23dc50,16,44),(0xebde9d372e6994ffbba,16,50),(0xba26b8888d530178024,16,52),(0x40802667383001c654a,17,45),(0x1f9511afb662f5216644,18,35),(0xbc211441cde11ffbd6,18,43),(0xc9af5a6bc18c3eeae90,20,34),(0x159da5959e7fea28cde,20,46),(0x21785e00d78f8fb60aa0,20,51),(0x5e62796e27ef8b2567a,21,46),(0x243102eead5eec72ff8,21,51),(0x65f26623e316d440924,22,35),(0x1681726bd8c2b1b74a7c,22,48),(0x2d3dcb3a5f07a39b1e8,24,25),(0x48727922b2f34eadba,24,39),(0xe8458152075016787fc,24,45),(0x895fdfe07a7d7029402,24,49),(0x291eb311478c2842e20,25,25),(0x2870d06e0a278680450,25,51),(0x2fd5351b7f31625f402,26,49),(0x149c68a5e9d943c906,27,39),(0x104eb68552d9de16b4e4,28,34),(0xc6487db02f0c8e199a4,28,52),(0x30e35f9736613e8d6d60,29,34),(0xb25c53f3e2a5589f74,29,36),(0xbb0275f367bfb9626e,29,39),(0xac95acd75e61d7176c,29,40),(0x4157f4abb593ef65e92,29,47),(0xbdbe24770dfc2df3378,29,50),(0x18f03f1b2fe85f0d3a92,29,52),(0x40802667383001c654a,30,45),(0xbb5dc75cb0b6c888c8,31,46),(0xbcf8a79ff3aefed270,32,34),(0x5c4c151cd5d066e6a0,32,46),(0xf239daa4ea229a55d90,32,47),(0xc02189c1a12d4af8a5c,33,35),(0x5ceb0f7e0ab1a8ffb6,33,47),(0x17745645e9f1d95d958,34,39),(0x167ef5e769ee2b157c,34,43),(0xaaf5a3f6ec69b3612c,35,41),(0x4d5576891cd1a2e880e,36,38),(0xb68e2ba805eb4721b,37,43),(0x188c7198751ef909d689,37,51),(0x5fe4652fb1f65850d5,38,45),(0xf1df83b72d334bc482,38,46),(0x3679fb1fca24219d8fc,38,49),(0x155dc8b230a88acce1,39,43),(0x26e86da68bde33eebae,39,46),(0x2225f75601026960642,39,47),(0x1919c102a51860ce6ad,39,48),(0x1ca0e13417772f0844,40,41),(0x2a7a99aa226f30586b0,41,46),(0xd01d71897ca417ca46,41,49),(0x21072eac444c84451b5,41,50),(0x8e1fea51569d62636b,41,51),(0x7e96323cd988ff73a1,42,45),(0x1b6a094f63f0df2fb22,42,46),(0x17ab2d282ea5ac9fbd,43,45),(0x1b20cd4764fc71cdfa5,43,47),(0x235d4f655b48277fefe,43,48),(0x3431eaaaa04467a1e22,43,50),(0x4df94805fece72d42720,44,50),(0x1235c0f1e6914b557d6a,47,52),(0x619034044de7f0603ec,48,48),(0x27758da3d431157803f,48,49),(0x24dac8909f407f47f551,49,50)]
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
theorem conclusion : AffineWireTree.Solves t708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N708

namespace W113Vega13.C04.N709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x100be039bc8fe4e4d264,0x111001020011,[.raw 2 0x357dff5 10 0x132020a04012c020704]⟩,⟨2,0xb8de615fee100c159b0,0x101001010021,[.raw 2 0x377ddfd 12 0x1320201340224020a020308]⟩,⟨2,0x1328283cc1f6af08d858,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1de4d8ec49fdaf71eb02,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x13ac19484b178e4e4aa,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0xccafcfb75dd71f5785c,0x110110002110,[.raw 2 0x35d7fd7 6 0x12f02013102]⟩,⟨2,0x2dbb07a88c572d3bac,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x7052257f5d669d974,0x1010110101120,[.raw 2 0x1dd775f 12 0x1340224020a020308013202]⟩,⟨2,0x3b4c8bcb0e708989a6c,0x1001010100120,[.raw 2 0x1f777df 12 0x1340201320224020a020308]⟩,⟨2,0x41dfddd97de434b5abc,0x110101010021,[.raw 2 0x35dddfd 12 0x1320224020a060134020304]⟩,⟨2,0x484865c3de70c3d0530,0x1110020000111,[.raw 2 0x15fffd5 6 0x13002013302]⟩,⟨2,0x261fba5f3162997ab34,0x110101011021,[.raw 2 0x35ddd7d 12 0x1320224020a020308013402]⟩,⟨2,0x2c09a19cb9619f47328,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0xbd915ad2e49808d10f4,0x1000110101120,[.raw 2 0x1fd775f 12 0x13402240203060132020a04]⟩,⟨2,0xb398d07328b7abe2ec0,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13102012f02]⟩,⟨2,0xfd060216e582adac9e,0x110002000111,[.raw 2 0x35fffd5 8 0x12e020133020c04]⟩,⟨2,0x24122048932e258ec62,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x42d107374c24181cfe0,0x1110002000111,[.raw 2 0x15fffd5 8 0x12e020c04013302]⟩,⟨2,0x278af02e32964acec64,0x1001001110021,[.raw 2 0x1f7d5fd 11 0x1931012b01291907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t709.length) := [(0x7776e14c353dfdb0518,3,18),(0x132b233a863b55c47ab8,7,13),(0x17164302d68de15b2d0,9,39),(0x9df1ca5320ff3b9ce60,10,18),(0x557e8ef27cabb6e0a950,10,50),(0x140c7723bc357520bf77e,11,44),(0x17db5f5968da4b75eb50,13,35),(0x2b6db7af0bf708747588,13,46),(0x22737b72754f4f2ed154,13,49),(0x1fe552c172b5565ede44,13,50),(0x10d31f1d59aebb53f35c,13,51),(0x126b3084c2c725311442,14,46),(0x2a059bc59603f2352b0,14,49),(0x37e0f8c04b84bcd855f0,15,35),(0x21d51a780edb3a19fb92,15,44),(0x6e57e385db4aaf2314,15,48),(0x14bdf577877d5c56e000,16,35),(0x2326eeda94ab577965bc,16,46),(0x4659f0f0cb3d1106e83e,16,47),(0x125150e833ef59dcd638,16,50),(0x46fee60071b98f8505e8,18,35),(0x7e9750b1b31c44ece88,18,36),(0x160e8ad2b1e3fb51ba2c,18,49),(0x9bf07af08dde4bee0ac,19,46),(0x1a53d9b7b377dea5fde4,20,51),(0x8d058d8472fa5c67e80,22,22),(0x27222de6cae643039150,22,37),(0xa2cf6812ad9390883c,22,39),(0x50a194af8b064071df6,23,49),(0x12c48dc91c77b63f9bc,23,51),(0x62306187ef61f29ce360,24,36),(0x201838775d3a85c4d80,24,39),(0xcf4f4fd1f79a4ca79c6,24,45),(0x33bc1c2c397c59b8e60a,24,49),(0x2dfa6061d7b56a0d8928,26,49),(0xd2c0c0dc9d89ff74808,28,29),(0x753a8ce4f7eea94fecf8,28,36),(0x187115c008ab9597c982,28,46),(0x1899abf3843a7159e788,29,34),(0x109636878eddea02dcd8,29,35),(0x407d83ab291e2f2e44,29,39),(0x2ce3e0687a493bbda10c,29,50),(0x241347a7039e26182c,30,46),(0x5b16e6a4a0978e998b8,31,36),(0x188dde78ab6a3c1a5fbe,31,49),(0x431dca3214157f120b0,32,47),(0x496949782cfb2fecf92,33,46),(0xf368dec43ec23a13f16,33,47),(0x88930abb776acc49e5e0,34,34),(0x455d5f2f4b15f489cac,34,39),(0x2662fd7a69a9fd9c358,36,38),(0x313db244954c29ee5a14,37,51),(0xed328f84259b84b062,38,44),(0x9740c109c362fd2f46,38,45),(0x18984cf2350c0497100,38,49),(0x21b6081beb679ad78f0,39,40),(0x353dfd3ed29302176,39,43),(0xa06284aeea5c2fba00c,39,46),(0x1786479c59668122110,39,50),(0x25610f81f4841d552a0,39,52),(0x50add6cb4fa57f5a7c,41,47),(0x2fe184022edd56ca8e7,42,46),(0x3886d7218450ade17,43,46),(0x61e4626c217fea82d0c,43,48),(0x1a7322df612195091422,44,44),(0x2008cc6a93ffa01c54c4,44,45),(0x27b5a6f4008110e63b92,44,48),(0xaaa4951bb8c011ddab55,44,50),(0xa5087d1d560592489,45,47),(0x12c3dd07acc1841f886e,45,50),(0x59f08fed78e732697382,48,48),(0x556285748d3e9d9b1bd8,48,49),(0x2abf47793e55db7054a8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N709

namespace W113Vega13.C04.N713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c5b98dc294d398,0x110110002110,[.raw 2 0x35d7fd7 6 0x12f02013102]⟩,⟨2,0x33fd18d4f23a776,0x110110001120,[.raw 2 0x35d7f5f 11 0x12f021931012b01291907]⟩,⟨2,0x9fca1eea45759be,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0xb934de17e1905e,0x110010001211,[.raw 2 0x35f7f75 30 0x134024b3501e13101fa2d132b052a02271126641d0a1978171e0e03db17]⟩,⟨2,0x4151275ec1f9978,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x141112d35dfe796,0x110110001210,[.raw 2 0x35d7f77 19 0x12f0205310a2e052d021c02190418020e0a0f]⟩,⟨2,0x526b369c0aed946,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201340209020606]⟩,⟨2,0x30a3fc4ed8ac93e,0x110100200110,[.raw 2 0x35dffd7 30 0x1c835072b1928022764240196236422461d0a193c1002de150131020704]⟩,⟨2,0x1c082e80619f84c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x258348a36b33bbc,0x110100100200,[.raw 2 0x35df7ff 32 0x13502048d31162b01270126142101d21f141a01d21814170a0e01dc0d04bf17]⟩,⟨2,0x6a9c608e504bf64,0x110100201100,[.raw 2 0x35dff5f 26 0x13502030403290127022614210a1f1e1a66190a150a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t713.length) := [(0xf836f9c2b5282c,3,18),(0x7f2c1036afa6814,3,19),(0x49fa8b38a29af10,7,20),(0x1c6d00d849d24d3e,7,50),(0x2f0f1986afcd428,9,39),(0x4bf4aa9f24246450,12,24),(0x28c97ecbf74744e,12,38),(0x1cda6194435f8f4,13,43),(0x16157f4b18052ef0,13,44),(0x343222ebb88d0cc,13,45),(0x12dd6b288ac963a6,14,46),(0xae11c65cce5a288,14,52),(0x3cdd088eba9bf08,15,29),(0xc60e0e80e28e8,15,43),(0x8cfbeb59b886ea8,15,49),(0x5ca06f78abe32c,16,43),(0x1f97ca99e4e02e0,17,29),(0x191e13b99941e4,17,43),(0x17611d3887e923fc,17,49),(0x10549bdeae81ec22,17,53),(0x29478bcaffe5c4c,18,29),(0x951586c004eae2,18,43),(0x7a5a2ab6039b312,18,46),(0x128098a63763539a,18,49),(0x3e2dd94c25bbc4a,18,52),(0x3f851509d0f3ba2,18,53),(0x98c19dd84b7604,19,43),(0x16f222104435c12,19,49),(0x8379ecce4d3fcb8,20,24),(0x5be2fb8ba58212,20,38),(0x17fc42fa8f7ac9d0,20,52),(0xe930c2c8d20d8e0,22,46),(0x8ea07af87d239d6,22,53),(0xc1b259af2cf8f8,23,23),(0xe2887ebdbef8a0,24,29),(0x185f6527ea445e,24,43),(0x19e4c60942c9e7c,25,25),(0x160f6716e65d5a,25,38),(0xf8a789894de352a,25,40),(0x17cf520bed7beb2,25,43),(0xfca7be2686e4416,25,49),(0x8a76cf4fe8a64f6,25,50),(0x24e4290a107152c2,25,51),(0xae733ea8535bc0,27,29),(0xb55d2462d207a,27,39),(0x7f1f0a72f329266,27,49),(0x432517cfbd6838c,28,29),(0x188612cd16aefada,28,47),(0x4d8f927622e1c,29,30),(0xbe3e3e749ad8,29,32),(0x520a856498dff0,29,38),(0x11fdba82372a9da,29,41),(0xa84749205da0184,29,52),(0x184358e533ba7f26,29,53),(0x2ca8db46f90ba90,31,46),(0xbf4776b2dee11ea,31,49),(0xd9da37f0f2ad1fe,31,51),(0x14c402aec62e2dcc,32,44),(0x140cbab95c9fccf2,32,47),(0xe9b24e46924b3f2,33,47),(0x60d92cd7967c7c,36,38),(0x2cb8f87f52385,38,39),(0x19a563e37f99ad1,38,51),(0xe8b259ccd002,39,39),(0xb61b995014be7,39,43),(0x241ee6ecced67c9,39,46),(0x72ac6cfb809391,39,53),(0x1c773dbf695d52d3,40,51),(0x321d835b02517fe,41,49),(0x32c70a1f6e6690e,42,47),(0x28b49fd25e1d125,43,45),(0x2ab96137c7060d3,43,47),(0x15c0c782683c892a,44,45),(0x4693b560026d28cd,44,52),(0x2cef76d7048b8698,44,53),(0x197f362abea873ae,46,48),(0x1912a50997540f6c,48,53),(0xc41d8fe8e7abdff,50,52),(0x1912a50997540f6c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N713

namespace W113Vega13.C04.N715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2118ee79dc392522bb0ea,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1d26fc589846fc8bf148c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xae57383389947967ea72,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x35da7c638531024664b74,0x110100002110,[.raw 2 0x35dffd7 8 0x136020131020704]⟩,⟨2,0x3b6678661567bd4c92ca,0x111001000211,[.raw 2 0x357dff5 10 0x12e020904012c020704]⟩,⟨2,0xabe02c1576c33c37ca,0x110100001210,[.raw 2 0x35dff77 19 0x13602142e052d1423021b08180617040d0f0f]⟩,⟨2,0x3c4dd865c588f5e90988,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t715.length) := [(0x193fd584c71c5a2437748,7,22),(0x548d6a7e05e8336ae5fa,7,39),(0x52680a44926cae7da88c,9,39),(0x17ea5636946eb1b379378,11,17),(0x6bf47302a437a7dee71c,11,18),(0x2970ba8be239bc2a43ea8,11,22),(0x48e9c50cbb451bdcaddc,11,43),(0x3b59fee5fcd7522076b4,13,17),(0x2eadfdc63dab6e18ad9c,13,23),(0x88209859e3fa31122898,13,26),(0x111adafd1f8caad4f7380,13,32),(0x726b351f1c272fa01852,13,43),(0x2466b2528aea890eada38,13,49),(0x38a4c89446d0db075da0,14,14),(0x7352efdae4438c5ef9d0,14,27),(0x77a55be006fcdca3f1e,14,43),(0x175812d4c7f34f94a46f0,15,32),(0x21030cbbdd15ffc1c1c28,15,45),(0x12d8539fcdbaccd8d2fa8,15,52),(0x51b483bdc764eceaf564,16,29),(0x3fa19a6b8a21f3e82480,18,29),(0x13be7946ba6ab07ea3440,18,46),(0x95acd9ea9f7244051182,18,52),(0x322a9e7cc70fe48d203bc,19,35),(0x1b264c71ecd0659aceec,19,46),(0x95acd9ea9f7244051182,19,49),(0xa429eeb80526bf121000,20,24),(0x1b378c0466c3093291f08,20,52),(0xb81461a71332c779f1c0,22,35),(0x1492c606f04d4c213ff6,22,38),(0x3f38f78c896da89d23170,22,52),(0x2ce79eb5de6f7859e3de,23,38),(0x5611f8b1d3ca5a9fa30c,23,46),(0x101e1860d7bdcb706194,24,29),(0x10b78aa3014ecd395b44,24,38),(0x26d4c2fdb88e7e6e5862,24,39),(0x25a6c1e15b9f5ab6c988,24,41),(0x139d2206f7e94696ecc6,24,42),(0x3b91bf0e9e004a03b3a34,24,54),(0x213900102a158b2998e,25,39),(0x5fd4122381f479cc23282,25,51),(0x2cda02e70b7892732f09c,26,35),(0x2ef47c064978a3230a7ca,26,45),(0x60e13d2cd848d9e72b0,26,54),(0xa822df2916e2797c8490,27,37),(0x3bb5c099eb7c3aa439c,27,39),(0x14b85d45f11cde1521f54,27,51),(0xcff531ebf226e24f6e7c,28,28),(0x21ef0f8465fbd775e0d32,28,54),(0x11259426234cbff5ca3f8,29,30),(0x8831d23ce906bae42a0,29,39),(0x51d41bc172c2a2e63d42,29,41),(0x212c031e709be0c2d48,29,42),(0xa0e9c5d3b6cb735ae03c,30,51),(0x1d7f87cf6eb44901a29ca,30,54),(0x1b699fee94376296cc9c0,31,46),(0x105071b76d7c2f6852b9c,31,51),(0x913b551bfd2eff8a764,32,32),(0x2927d6de339adae59094,32,45),(0x37fa67c44fd37610e6fac,33,35),(0x34b5adda32803daea2e52,33,52),(0x1cef91385252649a08ec,34,38),(0xfcaf156690e6f2501526,35,39),(0x9bc07bc4dcf39bbdb7a4,35,41),(0xddf381df6c3b0d8c8114,35,43),(0x77510959daaba894205,37,43),(0x3c493e8148289a32e99,38,41),(0x210b4181ca669574c8d5,38,44),(0x75f3bee80c21164ec10,38,48),(0x3030e998e0b0dd109436,38,50),(0x2baa58711bd0b8ec6159,38,53),(0x5455afcb1f8942e0a8ac,38,54),(0x192b7e27f38e7e41f8,39,43),(0xb511817abf93066a95d9,39,46),(0x80ec597eeff05dcf098,40,41),(0x4795ebef49caaac26745,41,49),(0x1032a0e9f50ce52f2619,41,51),(0x7a792e2c4e0d1c705ed4,41,52),(0x9e836d6d783f32e6ecf4,41,54),(0x4a30b0e96d04012085a0,42,46),(0x1c9e36babdcb3c31e644,42,52),(0x6cd7cdafe640c66617b9,43,45),(0x2181d3c6e570d999585f,43,49),(0x1a0fc0437b74bf99e2e66,43,54),(0xd78e46e6c6973f713519,51,51)]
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
theorem conclusion : AffineWireTree.Solves t715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N715

namespace W113Vega13.C04.N719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1aa8f8fda25bb99bbc04,0x110110000112,[.raw 2 0x35d7fd7 33 0x193805bc3702ac2f01fa2d012b062a3224281f6e1d78172814321205bc19013102]⟩,⟨2,0x25fdabdc7b895f7f4d14,0x110120001110,[.raw 2 0x35dff57 6 0x12f02013602]⟩,⟨2,0x15984a99bf68022a2694,0x110110001120,[.raw 2 0x35d7f5f 11 0x12f021931012b01291907]⟩,⟨2,0x2f38a92c50cecad8de30,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13902192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x55c4905e33262a2ca8da,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0201af3719356431022b192803270426141d1e1b0a19019615]⟩,⟨2,0x171e4757e65f140d7d6,0x110110020110,[.raw 2 0x35d7fd7 21 0x5370a2f052d0220021d02190218020d0a11013102]⟩,⟨2,0xbc423131ca2b7654d80,0x110010000112,[.raw 2 0x35f7fd7 24 0x1370237385031012b32240c210a1d2c170c130a1201be13]⟩,⟨2,0x452d4f2fb3cfd1daf71e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0xa00490dc64360ad4b8c,0x10110200110,[.raw 2 0x3dd7fd7 13 0x1939012b012919070131020b04]⟩,⟨2,0x16a5e6e34f5c130e546c,0x1100100110200,[.raw 2 0x17df5ff 14 0x12d020b0401390135012e020908]⟩,⟨2,0x21d636ef47997be14158,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12d02193719350196346431022b192803270426141d1e1b0a19019617]⟩,⟨2,0x4a794a9bef62c75a362e,0x10110101200,[.raw 2 0x3dd777f 31 0x139020f3705360a31232e052d032b0421021d121818120611060e180d4b1b]⟩,⟨2,0x7848c410aedd8608a54,0x111011000211,[.raw 2 0x3575ff5 27 0x1af3719356431022b192803270426141d1e1b0a19019615012c02]⟩,⟨2,0x19417c86c6ace1688b36,0x1101001010211,[.raw 2 0x177ddf5 31 0xf3705360a31232e052d032b0421021d121818120611060e180d4b1b013902]⟩,⟨2,0x19ec01180da1caec72ee,0x1001001210011,[.raw 2 0x1f7ddf5 13 0x1931012b012919070139020b04]⟩,⟨2,0x1b342177251bd461bcd0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t719.length) := [(0x34a2628480d10d82349a,9,39),(0xe2fb1358d19124d5f44,10,24),(0x177368e89cdd62179694,13,22),(0x2004644b1eab76bdc6bc,13,31),(0x7afca5e920bd97badfc,13,33),(0x6a0542ef1039c611600,13,38),(0x7daa5e9abcf6804d288,13,43),(0x29d448be971985c4ec40,13,44),(0xace10cd361b498aa8dbe,13,49),(0x20b412c9e59161055486,14,52),(0x10398988b8a62fbd6c8b6,15,44),(0x3ba4af92d17a3f7e80e4,16,24),(0x53e88f3da5dd5a805f2,16,43),(0x65a8da4a2ce65c76cf26,16,52),(0x34ed5f328b0c912da8c,17,43),(0x7271e4742e24570c5378,18,18),(0x7fcb966221fecd063380,18,29),(0x161c83d3d68154d49848,18,32),(0x19e3ca42063f07d823044,18,35),(0xfc090556d861302c58a,18,43),(0x5e6c8f83c19751017e0c,18,52),(0x905be8b1a9853f44cab0,19,35),(0x641de4e382a56059312,19,43),(0x6971cd6d6726a41bd454,22,53),(0x8f6ae690186d34efc038,22,55),(0x4a4cd203221487911750,23,35),(0xd73f01b32f0e93a7d810,23,49),(0x46e9ff53e0c82fa620b4,24,29),(0xf7a81f18f8cf15996c8,24,32),(0x47b5a5c14da0688a5010,24,35),(0x14680db33709bb15868,24,39),(0x834fd1548b058789e2,24,41),(0x193607999bb02e7092c4,24,46),(0x6b5779708512cb3dde2e,24,56),(0x3778780b9e2c03f51d28,25,25),(0x803e44d223d5f6e408c,25,38),(0x8e787288381fa7a87ae,25,43),(0x2e2e748ba677e39dc9d0,26,49),(0x2c9cd45f682fe09433e,27,39),(0x7d8ad2663158ce25cf80,27,46),(0x4ff806e2e6d03a3d2296,27,56),(0x1857b9cb193687b352c4,28,29),(0x8886219a20e86e8d9888,28,45),(0xd94743e8c13ab39c5372,28,47),(0x2d01bfa9a118418398d8,29,29),(0x4df745f658edb8b20194,29,31),(0x116e4d3a412d54f5bbc0,29,32),(0x7339d059aad0b4f9ba8,29,41),(0x493377fc5f86470d8e,29,42),(0x7ad6c1fc4b0f24871980,29,45),(0x53679a852653c2f124,30,43),(0x32f5795a68eabb2d324,31,43),(0x3d0f8175507356aea666,31,49),(0x2b6f2cfb0282416d5276,31,56),(0x97dc259fb81bd8d88aa2,32,47),(0x545bddca82b47417ad1e,33,52),(0xa09d00180812b5557dc,38,44),(0x19938cab05cb15439ac,38,49),(0x17a57a4b8331f5d0778,38,53),(0x4e3e00616996135d9b,39,39),(0xf04ee4db8b1f58ccdaf,39,40),(0x39af315ed516ebb7ba,39,43),(0x1b782c9baf8601d6db1a,39,46),(0x1b056ae1c2e3d7da477,39,49),(0x17dd2e6e901248259c3,39,53),(0x1c7d06c2b4fbac76b0,39,54),(0x8617ac2bfffdc980c27,39,55),(0xa6d5cdc97e8ec002cb0,39,57),(0x122523aeda1f6bba4e6a,41,49),(0x2d8e136bd3b2ede63fd,41,57),(0x12b95a865d62e8479c3f,42,52),(0x2400cde6b7d913bccdc,42,55),(0x40abfe8f5f298b1c73,43,43),(0x138c36995c5a8d5533c3,43,45),(0x10c0dccc96c9ee5848a9,43,48)]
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
theorem conclusion : AffineWireTree.Solves t719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N719

namespace W113Vega13.C04.N720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5622b72d4309c7fd40,0x110210001110,[.raw 2 0x35f7f57 10 0x12f0201390133012806]⟩,⟨2,0x314368cbb2f5394634,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1390133012f06012802]⟩,⟨2,0x5736eb2312a18750b4,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390133012f022308012802]⟩,⟨2,0x98845c79a551b58e40,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013202]⟩,⟨2,0xa79a5564fbba1370d8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x92b813751c60007cb0,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0201af3719356431022b192803270426141d1e1b0a19019615]⟩,⟨2,0x1c83ddd2c0d24f64e0,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12d02193719350196346431022b192803270426141d1e1b0a19019617]⟩,⟨2,0x1d010090424168f7e0,0x1010210100100,[.raw 2 0x1df77df 10 0x133020139012f012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t720.length) := [(0x4042ad1d2e581096d0,10,38),(0xf8ccb5784200080bc0,13,35),(0xe18886b432677dce,13,43),(0x2b5c6ab5af16ef71e0,13,55),(0x21c2e24fc7c75bd1a0,15,35),(0xccced2c50e048ea26,15,43),(0x6dcc2d03b2580b16f0,15,47),(0x164194104131607fa20,16,35),(0x120c74c5a52b5f760,16,43),(0x2a750243593f37da20,18,32),(0xf9b0d71f3fb66b70,18,44),(0x6b2188b14a126004a0,18,46),(0xb9e3aee0d2b04bd560,18,49),(0xa7464eda6aa0dcf3d0,18,57),(0x3a959fdcaea51086a0,19,35),(0x934736d808c3ab80f0,20,40),(0xb6b845761fd12a15e0,20,47),(0x1663977dc3891b99330,20,51),(0x19ef2d6be94f14c6360,20,55),(0x84e4ec423f984791c0,21,55),(0x12323df911c03992f0,22,53),(0x1e8e4945f341b8de98,23,29),(0x5346be5beab3952b60,23,49),(0x58bd83eb2f059f89e0,24,29),(0xcc03610e341f922f0,24,43),(0x3bbd410547a5d239e0,24,46),(0xcdef6ad07237feb030,24,49),(0x2906df6860fc5e22e10,24,50),(0x70120663b2fa07e50,25,38),(0x27082c2cbd1fbbdf0,25,39),(0x9d8cb10f88b2363a0,25,46),(0xf384914d93c85a92a0,25,51),(0x66b6836db7761114d0,25,56),(0xdf88921952f612b1c0,26,49),(0x6bccc5f0cbe63c6df0,27,46),(0xa8f3a9e711e90c4300,27,49),(0xf0f8c11b82b1bdfd8,28,29),(0x4f071ff2835acf5d50,28,47),(0x11f9ff877881bde340,29,30),(0x1a56bb74963f6b8b60,29,31),(0x43437695106719e740,29,37),(0x54a54726dd5d4e370,29,38),(0xb800391017b1aaee0,29,39),(0x1a31de1fb9ddd554914,29,40),(0x5288d296ea108eccb0,29,47),(0x400e8358f55ef20cf0,29,51),(0x2d58e9951ca91e84b0,29,55),(0x8563affebcc6c80f30,30,49),(0x2e70d78618e9e14890,31,40),(0x17e54d354fdbedb0c0,32,32),(0x93f8104b19205aeb70,32,45),(0x1293e200483a9102750,32,57),(0x208cf7ea5a4edf8b200,33,35),(0x13dd8ef390231d69a20,33,47),(0x1611ec356b89ccbec20,33,55),(0xe18a5cb6c7309d540,35,41),(0x20a2e7f3ca19aea64b,37,43),(0x1521d0bd57dc6febb0,38,47),(0x18ae5fca403aed7d10,38,50),(0x385edcf80eca1618,38,53),(0x2166f6fa2dd2daba8,39,39),(0x1d20b1eca414b2d510,39,40),(0x3286fbc657ac1764c,39,43),(0x212d0a5b6fa7431988,39,49),(0x11496dbb5a12154718,39,53),(0x3a2a35343b90712f98,39,55),(0x6dca22bf00f403462,40,40),(0x18494e4aeec76e21510,40,50),(0x1da412b0ef01ef9280,41,47),(0x179c17e691840696a0,41,55),(0xff6fad6e2da2d1820,42,46),(0x1e282f2c296111c3fe,43,47),(0x316249da44e5a93ffd,43,48),(0xa6750ce3de9678da3,43,52),(0x1aa569c054ef0feeba,43,53),(0xdbf9a51fea7423097,43,55),(0x3b23c6a232b71f5ef8,43,57),(0x16e61ed2cbd08f59118,45,45),(0x1c544759e0d105c4b80,46,55),(0x3b4ad4ceb5141a6ab78,50,55),(0xbe5e24e5440320a30,51,51),(0x623f65ab8d800937310,51,53),(0x3a4dedb410f337d8300,53,53),(0x244d130d9a63eb31670,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N720

namespace W113Vega13.C04.N721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,88806,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020138020a020906]⟩,⟨2,0x31b69,0x110010000112,[.raw 2 0x35f7fd7 28 0x1370201963201c831192c062b012a0a21461d50170a144612039015]⟩,⟨2,0x388ec,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,90693,0x1010120100100,[.raw 2 0x1ddf7df 12 0x1330201380131012f020908]⟩,⟨2,0x3af0a,0x1010120101100,[.raw 2 0x1ddf75f 8 0x132020138020904]⟩,⟨2,75626,0x1000100120100,[.raw 2 0x1fdf7df 14 0x12d0201380131012f020a02090a]⟩,⟨2,12236,0x101021011011,[.raw 2 0x377dd75 12 0x1380131012f020908013302]⟩,⟨2,21928,0x111011000211,[.raw 2 0x3575ff5 27 0x1af3719356431022b192803270426141d1e1b0a19019615012c02]⟩,⟨2,34007,0x101021010011,[.raw 2 0x377ddf5 8 0x138020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t721.length) := [(974,0,0),(1429,0,1),(1474,0,2),(1590,0,3),(1985,0,4),(1562,0,5),(1655,0,6),(1525,0,7),(1478,0,8),(1749,0,9),(1788,0,10),(1685,0,11),(1553,0,12),(1503,1,1),(2918,1,2),(1318,1,3),(1495,1,4),(1198,1,5),(1184,1,6),(1021,1,7),(1114,1,8),(1427,1,9),(1513,1,10),(1168,1,11),(1103,1,12),(1404,2,2),(1286,2,3),(1423,2,4),(1309,2,5),(1212,2,6),(1264,2,7),(1326,2,8),(1133,2,9),(1073,2,10),(1122,2,11),(1274,2,12),(910,3,3),(1549,3,4),(1812,3,5),(1816,3,6),(1836,3,7),(1813,3,8),(1823,3,9),(1821,3,10),(1850,3,11),(1832,3,12),(1003,4,4),(1504,4,5),(1693,4,6),(1463,4,7),(1535,4,8),(1788,4,9),(1850,4,10),(1733,4,11),(1487,4,12),(956,5,5),(1773,5,6),(2055,5,7),(1939,5,8),(1563,5,9),(1492,5,10),(1747,5,11),(1970,5,12),(916,6,6),(1808,6,7),(1814,6,8),(1870,6,9),(1940,6,10),(1839,6,11),(1784,6,12),(1148,7,7),(2071,7,8),(1345,7,9),(1220,7,10),(1651,7,11),(2126,7,12),(983,8,8),(1593,8,9),(1509,8,10),(1774,8,11),(2016,8,12),(1195,9,9),(2594,9,10),(2075,9,11),(1505,9,12),(3777,9,35),(0x42338,9,51),(1396,10,10),(2079,10,11),(1408,10,12),(98616,10,39),(0x3fdda8,10,55),(0x2e65d9,10,56),(1014,11,11),(1749,11,12),(0x205726,11,46),(1018,12,12),(0x33081,13,24),(30621,13,39),(0x504b6,13,40),(0x2a7ec,13,49),(0x24f02,13,52),(0x755bb,13,55),(0x65db8,13,56),(31957,14,43),(26462,15,43),(0x1870b,16,24),(0x9cc4b,16,40),(15228,16,43),(0x29d81,17,35),(4133,17,43),(3119,17,49),(0x1b7c20,18,35),(0x2762d,18,44),(64203,18,47),(0x39c72,18,49),(26037,19,35),(0x35516,19,47),(82148,19,49),(0x24e1b,20,40),(4757,20,55),(0x1edd4,20,56),(65733,21,47),(0x21271,23,47),(88560,24,29),(0x95dac,24,35),(26532,24,43),(0x41018,24,49),(0xba385,24,50),(0x385f1,24,51),(0x3e1c3,25,49),(0x1aa87,26,35),(0x778d3,27,35),(0x6bae8,28,47),(10520,29,38),(0xfe690,29,40),(0x225d8,29,56),(0x28ba5,32,34),(0x380fd,32,47),(0x2ed4e,33,47),(0x1d1d6,34,40),(90236,34,43),(0x7e9fe,34,56),(3820,35,39),(0x8dd58,35,40),(0x8b4cb,35,53),(0x190989,35,56),(166,38,39),(369,39,39),(3903,39,43),(19390,39,44),(14459,39,46),(30571,39,49),(50782,39,50),(9538,39,52),(0x77e1f,40,47),(0x121da3,40,50),(0xc6878,40,51),(945,43,43),(37667,43,48),(34292,43,55),(74531,43,56),(86539,45,45),(0xd7e76,45,46),(0x50668,46,46),(0x4392c,47,51),(0xc3b5e,49,53),(0x129744,49,56),(0x1e2524,50,55),(0x612ec,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2236,![1,7,-6,0,-1,-1,13,24,-1,0,19,-40,-8]),(82261,![2,2,-2,0,-4,3,1,-1,3,1,-2,0,-2]),(1837,![8,14,-6,0,8,-14,3,-27,-14,31,40,11,-18])]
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
theorem conclusion : AffineWireTree.Solves t721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N721

namespace W113Vega13.C04.N724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20e2c24a8c0ae05e8d780,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x10f74314664345d83bbb0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x944404766a9066565680,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d0201380135012f022308]⟩,⟨2,0xd31f124d4c00425c0b80,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02193819361934012b0127190b]⟩,⟨2,0x837825b6761378d4ce00,0x110100120100,[.raw 2 0x35df7df 12 0x138012f012d022308013502]⟩,⟨2,0x1f8d5476d6a9688c28b30,0x1000010101112,[.raw 2 0x1ff7757 15 0x193919341931012b0129190b013802]⟩,⟨2,0xf0639b6a04ea6c468560,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x635a13ed7566ab111430,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x6028c5083fae2c272200,0x110102001110,[.raw 2 0x35dff57 10 0x137012f012e06013602]⟩,⟨2,0xba8947660089c15a4140,0x110100201110,[.raw 2 0x35dff57 12 0x137012f012e022208013602]⟩,⟨2,0xb13957c5271adca53270,0x1001201010011,[.raw 2 0x1f7ddf5 31 0x37390a351931052d012b1c1d0219020e060d140c281501390138012f022308]⟩,⟨2,0x710aed7b3b585ed8f910,0x111001010211,[.raw 2 0x357ddf5 24 0x64384b2e082b03260a20281c281a0a0e280d01c813013902]⟩,⟨2,0x7bbc14bca21ad5c9bb70,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013902]⟩,⟨2,0x4cd8cd75b41620106230,0x1001010110201,[.raw 2 0x1f775fd 16 0x1360134012d0209080137012f012e06]⟩,⟨2,0x620a817fd1f1d818e3e0,0x1001001210011,[.raw 2 0x1f7ddf5 17 0x1931012b0129190701390138012f022308]⟩,⟨2,0xdaa2c61eb2bc9687a560,0x110002000111,[.raw 2 0x35fffd5 10 0x12e0201370136012f06]⟩,⟨2,0xb6c22224010b8703ef0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x457240b2dedfeea676d0,0x111201010001,[.raw 2 0x357ddfd 23 0x138022d3905350f310f2f012b0528081d08190c103213]⟩,⟨2,0x361cd0d844a3ecaf8a40,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t724.length) := [(0x1ceac513ad77d92a97960,13,14),(0x1acc4dea4654557b84000,13,18),(0x5d08f94b4a085f248e0,13,42),(0x21e1536c939105cf6c630,13,49),(0x43e6609b4aa87db982a0,14,22),(0x280136c6b0d62488f3de,14,43),(0x189416cc00ef37fea7c0,14,49),(0x8211981b291332f631e0,15,17),(0x84421e8726d3cfddc300,15,18),(0xff14e4faca8f8326c6,15,43),(0xff35b2321386194b24f0,15,44),(0x6803afd17c77ca09f5f0,15,52),(0x2651a8d217f444e39070,16,38),(0x365485e2c62cc154c8b8,16,43),(0x10920976f49e485070820,16,49),(0x4f0a4f2410cf4bed6ce40,16,52),(0x491ed7f47825ce684a02,17,43),(0x25fb716a76135e402f790,17,44),(0xe3d1bec43c73ed1d4080,17,52),(0x1d6a0065a7c943e596a0,18,18),(0x1d6a0065a7c943e596a0,18,22),(0x1d6a0065a7c943e596a0,18,33),(0x19abe8585ff4d98824510,18,49),(0x7ac2770fa598bc014320,18,52),(0x1daa12142c18237c4de,19,43),(0x2303127f7fa67e8339aa0,19,49),(0x46d1a9dbda15980b60,19,52),(0x2a93694b3d330d0194480,20,35),(0x11e257baf65d4a48a4a0,20,43),(0x4928fb2f509845c34f40,20,57),(0x18d5faf0fa319a4f5bf00,21,52),(0x73e3a3840f6846a50ae0,22,25),(0x3e9d6f402f5e1b8b040,22,39),(0xb65e7431254ea9a17c0,22,43),(0x2496ec8e05dbf2ce175b0,22,48),(0x25cf09b2d7a9ff87016d0,22,57),(0xac9a165cf003e4d692e0,24,25),(0x1ae5f6406b396a7bdea0,24,41),(0x87079971c18e70a97b80,25,25),(0x17b27914d1c1786b407d0,25,53),(0x43c01557c3dcc081fe260,26,49),(0x19f3606cbfcf5808644a0,27,55),(0x96e75c273576d3abad20,28,29),(0x48c55cf0c12202f6d3940,29,29),(0x2209a0529bcda29450f0,29,42),(0x5a7440575b43c9d4660,29,43),(0x38943de154b12ca68b0,30,38),(0xf3eda8039e77a1ef5c0,31,32),(0x5f8ad142bf1cfce48410,32,47),(0x831f98e5de0949d288980,33,35),(0x1933b8bb733ff8935bf40,33,46),(0x22a9424b3f960e8222b90,33,52),(0xf92b468b9acedb65f3b0,35,38),(0xb055ecf9a0aec631a1c0,35,41),(0xa518f020f8e7583bd5a0,35,42),(0x5bf9d43fc592bf5d8a00,38,47),(0x2e0ed8299558c96f58b0,38,51),(0x4e9e903ed36e243b5160,38,57),(0x2219951e3371d9ee160,39,39),(0x813deb057e92f90dfb00,39,40),(0x46e4a954d4243ffc69d8,39,46),(0x2a4eff098b73f67d01f0,39,49),(0x17d75afd1ed45830baa0,39,53),(0x142605b5e58f50d2400,39,56),(0x19dbe5eee2df10202a9,41,43),(0x70328adb41ceface6fa8,41,46),(0x9c7aeb76307cb75c8158,41,57),(0x2eaa4de1c8feabe518c,42,43),(0x17dfe4dbafa3e7fd07d0,42,47),(0x565fb7cf8b4cfbe83d0,42,52),(0x356f60abd3e86daa5b4,43,43),(0xace54b9f76dd7664e90,43,45),(0x7cc33efa8db2b5480f25,43,48)]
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
theorem conclusion : AffineWireTree.Solves t724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N724

namespace W113Vega13.C04.N725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11b84bdfe0a4c85e054ca8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1938583701ad846dc77fbe,0x110012000111,[.raw 2 0x35f7fd5 10 0x136012f012e06013702]⟩,⟨2,0x82b3c09b97b347d97ccaa,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13002013702]⟩,⟨2,0x107c3057c895b21a43263e,0x1000110121100,[.raw 2 0x1fd775f 10 0x136012f012c06013902]⟩,⟨2,0xceed63823d222045d89e8,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x1dc033cfc093aca15caf7a,0x110102001110,[.raw 2 0x35dff57 10 0x137012f012e06013602]⟩,⟨2,0x17567b3d5756c363497528,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02193819361934012b0127190b]⟩,⟨2,0x18b65f1a91b6308c4b97f2,0x111001020011,[.raw 2 0x357dff5 10 0x139020136012f012c06]⟩,⟨2,0x15c177e085ab38cc073e,0x111001021011,[.raw 2 0x357df75 14 0x1390131012f060136012f012d06]⟩,⟨2,0x1dbc617d5d63b0668e6864,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013902]⟩,⟨2,0x52bded4925b18f6d9dd58,0x110100201110,[.raw 2 0x35dff57 12 0x137012f012e022208013602]⟩,⟨2,0x2c570e571964a680b4ebe,0x1000010121110,[.raw 2 0x1ff7757 12 0x135012f012d022308013802]⟩,⟨2,0x69dc021c07bec36a512c2,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013202]⟩,⟨2,0x3654824818ac70f995a7c,0x1001010110201,[.raw 2 0x1f775fd 16 0x1360134012d0209080137012f012e06]⟩,⟨2,0x61b08416350869ae8cc06,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13102012f02]⟩,⟨2,0xb85e5df88e8ae6b2c4f2,0x110100120100,[.raw 2 0x35df7df 12 0x138012f012d022308013502]⟩,⟨2,0x28810b91ff6510f1b30da,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020136012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t725.length) := [(0x40e4d0004317912d674da,9,39),(0x1b3e318913855c0769d4d4,11,22),(0x15fe7d3c9b42dcacd12916,11,43),(0x6993eaf09d1240154db6,13,43),(0x2de7928fb970ed24c18a2c,13,46),(0x2851cecb4854a779daa760,13,49),(0xad424b2aac227985bba48,14,25),(0x1d6e18918bd2ddeda96b4,14,39),(0x937b5ebcf90ad5c6e3ee8,14,52),(0x95c71dd2979dcd4ae3c5c,15,35),(0x232422b8e0ba68046cc95e,15,52),(0xd28ca26792414115aecd4,16,18),(0x1155472c5959714d08b38,16,38),(0x14e06fe6aa19cd1e6b1188,16,46),(0x18f081d21ab4d3cb450e68,16,52),(0x694380006138ec48679d90,17,44),(0x572d6b503e778ce485dc4,18,18),(0x103cccd176bce899f1d1f0,18,28),(0x4ea8c436042ec7bcaa408,18,32),(0x296fff1703fda8781b1580,18,34),(0x2e24a5f5078d35bbf142e4,18,35),(0x11c65133d973978b7289a,18,39),(0x13df73ebbd37912450eafe,18,44),(0xfb9b77d37e959d8c31846,18,46),(0x4825900e3506ae21c882e8,20,35),(0x22eccc674065240859aadc,20,52),(0x676ab9f4a96356840fcf4,21,47),(0x585b79fed5e888f629ddc,22,24),(0x77244fb7fe6d00df66d48,22,25),(0x2023ac33546ee423ddcb86,22,47),(0x178dcf68367ad579022394,22,52),(0x843895028e12a76d62598,23,25),(0x17ca7fe1d0c3455595d4f0,24,25),(0x2e311abff0d697d6ec08,24,43),(0x38b87823714ee70c05228e,24,51),(0x92e595dbb7c14b1b1a224,25,25),(0x22de8f305444fc0558bc94,25,51),(0x68bb59b96b8e0c236d028,27,51),(0x282a22203821915246c4a0,28,36),(0x3dfc6c8787a75d1c75c282,28,47),(0xe1253015b13cfa699c2cc,28,55),(0x30548c66ca88551bffc838,29,29),(0x90e3664d943191ff7f0ec,29,32),(0x57900fc64dd2e3b75c25aa,29,40),(0x2df8f5e20f25e3bea142,29,43),(0x4033c108df8a6340f6ea64,30,51),(0x153c8cbadca28832d69516,32,45),(0x26e50b8f5690046feb8006,32,47),(0x7bca930d6fc6f71904d2a0,33,35),(0x32c1da6b6498de78839c6,33,46),(0x7b715cad08556c8c68c700,33,52),(0x36979965dfc75ede17096,35,38),(0x12c6d48a2856cb0c08d07a,35,41),(0x4b0a1c75782d8dff97620,38,46),(0xe81bd24e2251da9143f1c,38,47),(0x2e3d86eaac5872179a95a,38,55),(0x1de3aa10bd0cbd0a4d86,39,39),(0xbc7d642dbba964087321a,39,40),(0xb37eef40c32749e8af44,39,43),(0x5d9723e8c2194164d5cfa,39,46),(0x4e8e06a1617754cb01202,39,49),(0xff4a32092f873fa8a293,39,54),(0x61cc2f2f0814c3db9fe0f,39,57),(0x217eb2978e7800f01e14,40,41),(0x3d3fe21751eb538673b7b,41,46),(0x240132e7af843da5866d6,41,49),(0x2597fa073c042381973d0,42,47),(0x572eeb2a3baf3bb96240a,42,51),(0x8e721a5f558250e8bc5cb,42,52),(0x1e1435571cf4aeec5d39,43,43),(0x46b518daa6e7ad0d314d8,43,45),(0x9de54bfb8d34403480786,43,47),(0x4612bef95c80623a58f0e,43,48),(0x6e8e785e394f998e08631,43,57)]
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
theorem conclusion : AffineWireTree.Solves t725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N725

namespace W113Vega13.C04.N726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd35f1d4ae8f0598f520,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x19fdd8d56901e670c8a0,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x116af5512b88dd85e176,0x110012000111,[.raw 2 0x35f7fd5 10 0x136012f012e06013702]⟩,⟨2,0x39555967217e17c5cf5a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c020136012f012e020908]⟩,⟨2,0x1b2958fe28bbcac2a318,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x24a10c76ce33ff876b2c,0x1000010201110,[.raw 2 0x1ff7f57 28 0x138024b361930322e4b2d022b042903266422141d6e1c1e1b02ac17]⟩,⟨2,0x5909a45299019b47e20,0x110120001110,[.raw 2 0x35dff57 6 0x12f02013602]⟩,⟨2,0x2229ebc3a8b59b955502,0x110102001110,[.raw 2 0x35dff57 10 0x137012f012e06013602]⟩,⟨2,0x845c861c343117a172a,0x111001000211,[.raw 2 0x357dff5 27 0x12e02090405380536053505340a2f0f2d022002180417020f1915]⟩,⟨2,0xc2b4f8d0be8e244d76c,0x110100201110,[.raw 2 0x35dff57 12 0x137012f012e022208013602]⟩,⟨2,0x145a7b283bda45ca17f6,0x1000010101210,[.raw 2 0x1ff7777 31 0x13802053619340a330531372e0a2d0126161d041c161806170412040e2d1b]⟩,⟨2,0x66cdc8d6bf4752feb64,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x656563aad134a817b74,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t726.length) := [(0x1f39b86aea80f7f7b0b4,3,38),(0x129f2f6e247f8f905ea2,9,39),(0x48accaffb4154206b488,11,22),(0x16125b5776be16a5dc2,11,39),(0x94f46775198d05cc990,13,13),(0x3f011a623401adff88,13,17),(0x97ab4decb7846f1e630,13,18),(0x367100c5dd189267a2a0,13,25),(0xb9348c4016b22acb75c,13,33),(0x84fc6d3ca9ea9482d44,13,43),(0x446851762e10127f07c8,13,44),(0x319f024da0fa2c7f13da,13,45),(0x2947ffe1aa676f54f0,14,14),(0x1dd1f739949025b7c8ec,14,46),(0x5fa82d216516aad71596,15,44),(0x3c2349ed1736b3b0a440,15,45),(0x3f4b18c600929f6ec788,15,52),(0x4e196d938c83143364e,16,38),(0xe88f5665737739af0e8,18,18),(0x1060da8081eedc34ce84,18,29),(0x2c0c8e4a0fbba7f92710,18,35),(0x1023c0221349ed0bcba,18,43),(0x2bb548b9c1c35fa694ca,18,46),(0x1cd939a9bb2011fae306,18,49),(0x1ef2493e098cb6b47a,20,38),(0x280b477140d080ec5e6e,20,52),(0x41bbceb7c0a86d9ee58,22,45),(0xd2ef3a6153d634e2ae2,22,48),(0x5aed6e88889c5425bc7e,22,52),(0x382c29eef5a2e7a70c4,23,25),(0x56567b6680da6956cb1c,23,51),(0x74b81c4641cdbbf0a50,24,24),(0x96d0aecc407ecc6a7de,24,39),(0x96d3d0bcc2cb028e2e9c,25,51),(0x29bff9327c190c7ee544,25,55),(0x19f5b02b1d74aa9e7b0,25,56),(0x1720257dd6073204da0a,26,56),(0x32a3df8965f7e1af26b0,27,29),(0x70464a5f8961bc79d26,27,37),(0x2f57def6ab308ef11d66,27,51),(0xc821921958a94c3b004,28,37),(0x57838012e8ddb420966,28,38),(0x7b7128ae22e7ff3676d0,28,45),(0x1e36abe499d84bc49a8a,28,48),(0xae4f3dc2aec81bb001e,28,51),(0x104d76bea21a1ee2d5c,29,29),(0x6519b0b9cf2d1a1a158,29,38),(0x5bcb63c8d6420ca7e2c,31,47),(0x75ee339e7b8bea33a86,31,51),(0x102a752fb71d7fd4abd8,31,52),(0x1bc714b042fc4923fe58,32,36),(0x1a1ae6706f3ca3318,32,44),(0xd7dc13b2f4a8f6d0390,32,45),(0x109f3809ffde61dc6712,32,47),(0x5a90593c7c6b5c082ea,33,45),(0x3ffc02e3df90fd11414,33,47),(0x933486a0eae4d489d5c6,33,52),(0x1118fc130081434fba2,35,39),(0x2e85fa08f28f84525ea,37,42),(0x66ec17d809c9d9e91,38,39),(0x454e0df94603b3ad033,38,47),(0xb2b558d3aae0675b671,38,50),(0xb2e415c10a4bd69df4,38,53),(0x3c190a120636e8562e3,38,55),(0xe04d6eb8221c4c13e,39,39),(0x956efb53e61922e2f6,39,43),(0x21b5f186f467a9d935d7,39,46),(0x9372a9e9285cd683ea1,39,54),(0x2a3de5e0ed3c4b90e90,39,56),(0x1c18a61616225345dbd,41,49),(0x35355676dcca314d377,41,51),(0x773c00e32b5007039c,42,46),(0x14e535bd11a3ef806402,42,52),(0x213bfa81dc3953f2e0ee,43,45),(0x73b4220741ddb315620,43,47),(0x1a04b2fc3e203cee76,43,48),(0x16f554461392e18cb94,43,55),(0x3c8bb815c5a8c1bc3d9,43,56),(0x105733528038a0afc3b9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N726

namespace W113Vega13.C04.N728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x554e27a605f7c180360,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13502192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x1daf209c933aab43820,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x3dc9d3c4ba6cdea000,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x293c76caa1aa2df8280,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040134020304]⟩,⟨2,0x195d6a42403eead9120,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x12d7900e0fa5e4f86c0,0x110100200110,[.raw 2 0x35dffd7 14 0x134012f012e0222080131020704]⟩,⟨2,0x27950c1fc60f652fb20,0x110102000110,[.raw 2 0x35dffd7 12 0x134012f012e060131020704]⟩,⟨2,0x13184b30830f11107d0,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0207020306013402]⟩,⟨2,0x2b80e6b97be6e571c70,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x2f0533a8f35087ee1c0,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340130012f022308012802]⟩,⟨2,0x2daa51f2a69a66af50,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013002]⟩,⟨2,0x16fa5ae3e385b6b2830,0x10110101200,[.raw 2 0x3dd777f 27 0x135025f2e052d042b0221021b041a241828120411020e2a0d6e17]⟩,⟨2,0xbea5d9e5d5d68224b0,0x1101001010211,[.raw 2 0x177ddf5 27 0x5f2e052d042b0221021b041a241828120411020e2a0d6e17013502]⟩,⟨2,0x265b51995c8946f3a0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t728.length) := [(0x10c7fa671865729cd40,3,38),(0xb902613e97df95270c0,7,22),(0x19db581dd2eac09b8a0,9,39),(0x6248fcf230edcb29e80,10,24),(0x12a9beeae1075f2acf80,11,18),(0xa97f8e3f58348d03d20,11,19),(0x1def59462ed25e10c0,11,39),(0x4aaaf1a0032d988fde0,11,43),(0x2c7415686654d1ddedc,13,13),(0x1f886e15b9cf54241e0,13,15),(0x469a8199e2eff441a0,13,22),(0x17cd70e818f48aada40,13,24),(0x1ba6dc2501ff597daa0,13,31),(0xf90d1e7413266e5d0,13,38),(0x93b3e344d9e72cc9d0,13,43),(0x473b842ac8610f8ad30,13,48),(0x2054400d51dacb03980,13,50),(0xecd69913f55fae7ccbc,13,53),(0xad9165c44acd1bd6460,15,35),(0x99c534aa6f66b2b10,15,43),(0x13bb776b396d248d6e0,15,46),(0x3195e9574fbffd0d290,15,47),(0x7e41a4e8495c2621b0,16,43),(0x8965cc0eb27a61e1980,17,35),(0x2d7178fda6ef086270,17,43),(0x12b2aaf0496dabbc0e4,18,18),(0x2ad935268bddade59e0,18,29),(0x52cb759fad620fea180,18,34),(0x572b8c8c7b41a759880,18,35),(0x14cd7553b28c3ad854,18,43),(0x36336d243c6115c3160,20,24),(0x7f4cc65705faa296aa0,20,46),(0x49e673d812df72e7b90,21,47),(0xec0177719ce72f0f20,22,27),(0x5c7693804d68ca1380,22,46),(0xe515ea9c62ea93015f0,22,47),(0x200aeee9e80f4a8fd00,22,48),(0xac0c922d115f8c2a650,23,49),(0x115847427afd2865d40,24,29),(0x39f45756b49a08c8ef0,24,45),(0x3168af2304eba3dbba0,24,51),(0x469f9aa9b549d2f1a30,24,52),(0x258f8667331d0f536e0,25,25),(0x27894d01b72de9ec0e0,25,35),(0x42abb6a9259a31ee40,25,43),(0x4a4fcba113f00914550,25,49),(0x160a322e88ba0653920,26,45),(0x5d8c684075d46df1be0,26,48),(0x5b743da419de2a46680,27,34),(0xaafb80727df90b3cac0,27,46),(0x200e655400f0a6b6560,27,53),(0x537838722244bcf4760,28,47),(0x2520138e3dc1d872060,29,29),(0x4f4b1a5015cea2beb0,29,38),(0x26d2ce6dd38c5629c70,29,44),(0x508f1303cc8cd6c9f60,29,45),(0x8a709c2f27fa1fc0f0,29,51),(0x20075f1bef20c95a20,29,53),(0x1831cad1599559acc0,30,35),(0x990283460c95efc4d0,30,46),(0x80b0adbf015ebd28a80,32,45),(0x86dfd080ca7bffb1c80,32,47),(0x5c030b610f9172d8c50,32,48),(0x55069e67ddf203f8a40,33,47),(0x7e1c56b49fef07d200,38,46),(0x12a41d670c5030e1df8,38,47),(0xfdfb4e2ad50eaced0,39,40),(0x85f5b6da0908282058,39,46),(0x7d3af2658d11d55eb8,39,49),(0x1e8ca2a377ae9c0a10,41,46),(0x2ee9db668b71580820,41,47),(0x2cd993a45006ae6610,42,46),(0x641612fbac4893c39,43,43),(0x1f76fb775dfb603580,43,47),(0x6f264d14b0ea699af0,43,48),(0x7bbae1cffeab1cc7cf0,44,44),(0x4516062ec2430336c20,49,52),(0x16c51e714bcd661ce4d7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N728

namespace W113Vega13.C04.N729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x248d4,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1340130012f022308012802]⟩,⟨2,0x224ac,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1d0b9,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040134020304]⟩,⟨2,67085,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020134020304]⟩,⟨2,10511,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020304013402]⟩,⟨2,82192,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x2cc57,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013502]⟩,⟨2,0x25a42,0x110102000110,[.raw 2 0x35dffd7 12 0x134012f012e060131020704]⟩,⟨2,18339,0x110100200110,[.raw 2 0x35dffd7 14 0x134012f012e0222080131020704]⟩,⟨2,42973,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013202]⟩,⟨2,32195,0x101201011011,[.raw 2 0x377dd75 10 0x135012f012806013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t729.length) := [(14612,0,0),(30581,0,1),(30550,0,2),(29562,0,3),(29171,0,4),(29538,0,5),(29668,0,6),(29654,0,7),(29501,0,8),(29457,0,9),(29456,0,10),(29312,0,11),(29451,0,12),(15058,1,1),(29273,1,2),(29425,1,3),(29938,1,4),(29432,1,5),(29401,1,6),(29329,1,7),(29511,1,8),(29790,1,9),(29129,1,10),(29763,1,11),(29342,1,12),(0x169694,1,35),(14697,2,2),(29454,2,3),(30597,2,4),(29481,2,5),(29381,2,6),(29431,2,7),(29472,2,8),(29337,2,9),(29644,2,10),(29540,2,11),(29620,2,12),(14902,3,3),(29567,3,4),(29804,3,5),(29779,3,6),(29811,3,7),(29817,3,8),(29905,3,9),(29786,3,10),(29822,3,11),(29794,3,12),(32351,3,43),(12373,3,45),(14793,4,4),(29595,4,5),(29326,4,6),(29413,4,7),(29504,4,8),(29486,4,9),(29737,4,10),(29783,4,11),(29767,4,12),(6748,4,51),(14895,5,5),(29760,5,6),(29786,5,7),(29807,5,8),(29904,5,9),(29744,5,10),(29851,5,11),(29815,5,12),(15142,6,6),(30432,6,7),(29774,6,8),(29723,6,9),(30289,6,10),(29001,6,11),(29715,6,12),(15305,7,7),(29790,7,8),(29440,7,9),(0x321ba4,7,10),(28633,7,11),(29663,7,12),(0xa9157,7,22),(0x204429,7,34),(0x9034f,7,35),(39745,7,51),(14908,8,8),(29910,8,9),(29792,8,10),(29889,8,11),(29845,8,12),(14992,9,9),(29137,9,10),(30359,9,11),(29703,9,12),(15267,10,10),(28902,10,11),(29751,10,12),(0x52d46,10,24),(0x167a0b,10,47),(46560,10,48),(0xc1057,10,51),(15775,11,11),(29891,11,12),(0x19299,11,43),(0x2a71e8,11,46),(0x1a2f4a,11,49),(14913,12,12),(0x17fa2a,12,35),(34047,13,24),(0xa547f,13,35),(0x514fa,13,48),(0x28369,14,35),(0x94d84,14,47),(0x31ee3,15,47),(0x7947e,17,35),(74348,17,46),(0x29c5f,20,35),(0x215f4,20,46),(0x7c039,22,47),(0x411c9,24,29),(19029,24,43),(43508,24,46),(0xaf273,24,47),(0x73fbe,24,50),(0x86fcd,24,51),(0x99d7e,24,52),(12742,26,35),(0x2df6e,27,35),(93585,27,46),(7745,29,38),(2505,29,39),(0xe5d3a,29,46),(0x95e3f,29,47),(3023,29,51),(0x5ff3d,32,34),(0xdefb4,32,47),(0x2fee1,34,46),(0x96389,34,47),(0x910f7,34,49),(0x2a505,34,50),(81928,35,43),(0x9ae37,35,45),(0x114f01,35,48),(0x19ea2,35,53),(285,38,43),(27732,38,46),(10714,38,53),(2557,39,40),(1391,39,43),(28711,39,46),(0x3e1bb,40,51),(83,43,44),(30729,43,46),(20363,43,47),(64909,43,48),(44408,43,53),(24949,44,48),(7870,45,48),(28474,45,49),(0x21b799,46,51),(0x106d11,47,48),(0x5d6da,47,51),(0x2d05f,49,49),(0x79277,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25013,![1,-1,0,0,4,-1,-1,1,-1,-2,4,-2,0]),(42708,![1,1,-1,0,-2,0,2,3,0,0,1,-4,-1]),(971,![10,11,-12,1,-25,-1,24,34,-1,5,12,-40,-8]),(16960,![3,-1,-4,-2,-1,3,-1,1,3,-1,1,2,-3]),(647,![1,24,-10,3,-13,3,-16,-22,3,29,-37,40,-3]),(922,![13,5,-4,-7,-25,-7,-7,20,-7,40,23,-11,6]),(503,![18,-39,-19,-10,-8,36,-22,-31,36,1,40,19,-28])]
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
theorem conclusion : AffineWireTree.Solves t729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N729

namespace W113Vega13.C04.N731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1ab154c33fde4bac6c8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x1f1e2d5728e72b4d650,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xe43b1bdb14d6b7643c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x15141295ca0f9ab7634,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x9b831b24437152c714,0x110110001120,[.raw 2 0x35d7f5f 11 0x12f021931012b01291907]⟩,⟨2,0x1142b15f095b00c4478,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040133020a04]⟩,⟨2,0xada3dd24f49177e8e8,0x101001010211,[.raw 2 0x377ddf5 19 0xf330a2e0a2d0a23041b0418020d0f0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t731.length) := [(0x165c605f0cf4373c6a8,7,20),(0x1cdaf4288798c1db3a8,7,22),(0x328b11f06ba859cbcec4,7,50),(0x3a88e7fc14fcc59ec4,9,39),(0x72d7b0b2a1e6be6a28,11,22),(0x871b51bcb62651d89e4,11,49),(0x18f7031794c7e9e1c88,13,25),(0x172f723f7e88a6cd4d8,13,35),(0x23b70b17275d22a0a5c,13,40),(0x106deb5f458dbad49a8,14,35),(0xf33db7de580c6d0020,15,34),(0x1c8bae4a3044222ce98,15,35),(0xe0baff77a6e7b517a0,15,45),(0x302866ace96698a3d0,16,45),(0x261b873e9ebeb7512f4,16,51),(0xa091c7d2bacb678538,17,34),(0x149e95d7386ea757a8,18,43),(0xac10cd4cf92f07fb34,18,46),(0x396bd85950f35f3514,18,51),(0x433a45dde6ba58cf978,20,47),(0x36da1f5f5bb0a5a28,21,25),(0x1fd9b337047d10a1188,22,35),(0x69aa57ad6f5647ca50,22,37),(0x698e4e3c95a5b98d0,24,25),(0x2095a94e44880776dc,24,39),(0x37b5dd257a0717bca8,24,43),(0x12d9993533e3d9e5ab4,24,45),(0x7ded6a2c4183641858,25,25),(0xa058bc4077e378f9c,25,38),(0x41f8cc5c507349aeb0,25,43),(0x525328e3a51c82d2b4,25,46),(0x1aaa1a9343f1509eb68,25,50),(0x5e866cec8a68d7185c,26,45),(0x1e69d199a80a090574,26,46),(0x123e29bc87ff9a887b8,27,29),(0x193bfcab14c23b46c8,27,46),(0x900a36beca76a0e4590,28,34),(0x1abddc3e273d9f61ea8,28,45),(0x258d68b07801db2fadc,28,46),(0x1ec46a35655bc951844,28,47),(0x3eaa77e7a71d08f540,29,29),(0xa1e7f7e56502736e40,29,32),(0x14d894d8eef23dc9d78,29,34),(0x2c07a7fdcd32baf7060,29,35),(0x1342e0e7a48ec43a8c,29,38),(0x414cbb772fcca8a7a34,29,47),(0x3c3c15c5a14a5cc23bc,29,51),(0x1b8c1d76d53ac6c15cc,30,46),(0xd6d81334ec3d51a560,30,52),(0x29300c6b825ca0920b8,31,46),(0x8f9d7d772d8a518838,32,36),(0x2d7915d4662d82f129c,32,45),(0x30f99adb4b7cfb31178,32,47),(0xf35f13f01daf5ac200,32,51),(0x311e0458d0f27e63cc,32,52),(0x45b5c8c17947c28bfe8,33,35),(0xe9fb5bcc6843e76b48,33,51),(0x6765a4c0347341c74,34,38),(0x2ac2499359d446058,34,39),(0x1fddaec8626a619720,34,42),(0x40577870ccd0757042,34,43),(0x240e7b1b2772e8eb64,35,38),(0x7c2e5e6b3fd40a2b10,35,39),(0x4b4e5a2afc7a30aad0,35,41),(0x905b68623489432d2,36,43),(0x743d7770dc864646ca6,37,40),(0x685b691dbd7eaf75a4,37,43),(0xed2eceea67a01684,39,39),(0x1e879f8e437ca409f,39,43),(0x55ad19ceace6bce2fa,39,46),(0x1150d412e58b54fed4,41,45),(0x11407823d4dda23088,41,46),(0x55b57418ba5d5548d0,42,46),(0x68c4ab83b7111e6c8c,43,45),(0x29534e03c11762c8ba,43,47),(0x13678d3b7362ed6d3ce,43,48),(0x6dbf37db050931e12b,43,52),(0x50824a2ae7370e3f10,44,45),(0x50824a2ae7370e3f10,44,47),(0x35881f6a45642eff90a,44,51),(0x1950bce5018d30a4ff4,44,52),(0x37b380a5ce72350e556,46,51),(0x4da23d904572954f186,49,51),(0x1faba3c616232bc6d6,49,52),(0xac21eb5359ef57b59c,51,52)]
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
theorem conclusion : AffineWireTree.Solves t731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N731

namespace W113Vega13.C04.N732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1804c62a1516091d1a0,0x1110010201110,[.raw 2 0x15f7f57 10 0x12f0223020c06013402]⟩,⟨2,0x2c280e9812967ae7a40,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040133020a04]⟩,⟨2,0xbd3ba0acdac3e3992,0x1110210001110,[.raw 2 0x15f7f57 8 0x12f020c04013402]⟩,⟨2,0x698c41d1e76638076cc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x50de8b52da2a1f7cec6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1bb7729039953fde6c8,0x1010110201100,[.raw 2 0x1dd7f5f 17 0x1320219341933012b01293223320b320d]⟩,⟨2,0x122f1f63a848e5d76,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13002012b192801261907]⟩,⟨2,0x353a7d69f0cba64f2e,0x111001021011,[.raw 2 0x357df75 10 0x133020a04012d020704]⟩,⟨2,0x2b6af173f29a40f7738,0x110210001110,[.raw 2 0x35f7f57 8 0x12f020134020c04]⟩,⟨2,0x2d7b59363de4aad3ae,0x110110001120,[.raw 2 0x35d7f5f 11 0x12f021931012b01291907]⟩,⟨2,0x1fa599ef5de5f177ea6,0x101001010211,[.raw 2 0x377ddf5 15 0x193419331930012b0126190b013202]⟩,⟨2,0x5533537ebef6fb0332,0x101001210011,[.raw 2 0x377ddf5 17 0x19341933012b01293223320b320d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t732.length) := [(0x234376b29471189abc,7,13),(0x2ed65d209ba979727f4,7,22),(0xa89e465b6c7ba83694c,7,25),(0x30a4b2b051cf582ca40,7,43),(0x51f05f30b7919c2c1c,7,49),(0x751bd649a5ceadc14404,7,50),(0xde92228943b92dc20,9,39),(0x1790af59de384f62efe6,10,47),(0x10a60d0a12690ca0fbe,11,46),(0xb94901e7bfd761d564e,11,49),(0xc924cba7c8686ce37e8,12,24),(0xf543bf78c0c4fb73d0,13,32),(0x98195033ee93e6e3848,13,35),(0x934fbcdf8784268d2,13,43),(0x64e5160e02d64f289ce,13,49),(0x34f0cdf48bce8816754,13,51),(0xd0fcb2566cbb3d9b67c,16,35),(0x5d5d412b56d3bc19222,16,47),(0x8e5cacfdba15ded4190,18,34),(0xe3d8d6678750400c20c,18,46),(0x34a0cf7f08a5b19922c,18,51),(0x8f8197c67351cfaace,18,52),(0x70947769b2f1bc2ffb6,19,51),(0x366b440d70e3089c884,20,35),(0x23ddbd0d9c7dcacb9e8,22,37),(0x6bfb0d2e2aa7782c794,22,47),(0x2158c929d21d772ce4c,24,25),(0x129d8787d4720457814,24,34),(0x4fd5d9ee58d14f3eb04,24,36),(0xaaef394c68777fbd18,24,39),(0x169dad8c597662dc4e,24,43),(0x38db002cd54c364e0fa,24,45),(0xbbd13d2c064e889648c,24,48),(0x153232fd30ff4c22d64,25,25),(0x2536a8096c5bc0ba46,25,46),(0x7a1879ffc68b34beea,25,49),(0xd5cda9c3f412219a234,28,34),(0x2160b3e1d710f22663c,28,45),(0x7a15a0ab9f99da996c,29,32),(0x418de9481fb6a400d7c,29,35),(0x14d489f4b3139dbd78e4,29,47),(0x2f22e75e38ad09c50cc,29,51),(0xb5a13daef787da6e134,29,52),(0x1e9c2933422fa573978,31,46),(0x624abe6b42722625c4,31,48),(0x661fb45b6665c33adca,32,45),(0xc2de5a0acf3f3ea3ebe,32,47),(0xf16c7e6cdceec7208b4,33,35),(0x337d2cf15ee427774c8,33,51),(0x896a3b7aea5db40824,34,39),(0x246aa1d2b717d798b58,34,45),(0x10cba6aca12fd336137e,34,52),(0xe1178a739c5b6ddc80,35,39),(0x147ea6f816eccccc41ae,35,44),(0x1411d240389861cd38c6,35,48),(0x4fa70334f634eaeb16,36,38),(0xd67198f9bee2284a52,37,43),(0x122a823fb9d9dd2f3e0,37,46),(0xd51286b81cc25964,38,43),(0x392aabaea6bc4a26a5,38,46),(0x35ddc547bf281256fd,38,49),(0x1ad1b71be03fd7af3a,38,50),(0x51103cad0629785d9,39,39),(0x7dc650c5a3015c324,39,43),(0x19e25e98bd9a249208a,39,46),(0xc6183cc96f81019eb2,39,51),(0xf06c4fdf5159b901b8,39,52),(0xcccaa253b0bc229e3a,41,46),(0x1da1b77b52827d0156,41,51),(0x8384b05e26b5b2cb07,42,46),(0x8506a6911cbaa2249,43,43),(0x16d0fc7fa9b15a65c2,43,45),(0x33f7a82503baf65f75f,43,48),(0xf7392de9db33a01b173,44,45),(0x1edfe18f8f5a89a64969,44,51),(0xd1e43d4924c83cd5da2,45,45),(0x64e04c6a332672df60c,45,51),(0x1a2ad48e75f82fa6b4a5,46,48),(0x582ae1efde48dc05935,47,47),(0x361bcccc50622e2b1b2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N732

namespace W113Vega13.C04.N739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x21742050b1e68d6013ff178,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x143bc6a54af977b93dd45e4,0x2000110101100,[.raw 2 0x3fd775f 27 0x136020187355532552e032b141c14120a100a0f0a0e400d028e15]⟩,⟨2,0x1353beee89c061296914846,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13602482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x4cd8e6ad8c8618b12717e4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x5fe544868deb2f9d2c0aa,0x1110012000111,[.raw 2 0x15f7fd5 27 0x19360535232e052c061f061902120210060f080e0a0d3217013002]⟩,⟨2,0x42aa4cc2091678d8626d1e,0x1010010200111,[.raw 2 0x1df7fd5 16 0x1360135012e022202070a0130020b04]⟩,⟨2,0x38a9869f452d2f722b6d1e,0x110012000111,[.raw 2 0x35f7fd5 25 0x12e02070423361e3505323c30052e192c01270a120c0d5513]⟩,⟨2,0xde4341860c0e774b9c0966,0x1110010200110,[.raw 2 0x15f7fd7 35 0x1c83601e13301c83201c82f01c82e092b0429058a230a1001820d320b03c217012802]⟩,⟨2,0xce3d9b891778b902ba9e2,0x1110002000111,[.raw 2 0x15fffd5 25 0xf360a3505321e2e052c02120210020e040d19130130020704]⟩,⟨2,0xfe0cf2f2b4f1a574e72b90,0x210001000111,[.raw 2 0x3dfdfd5 8 0x12e020132020704]⟩,⟨2,0x244ceaadc8242ce38dd1ae,0x110002000111,[.raw 2 0x35fffd5 23 0x12e020a362330192f192c012701260a1914170e0d5513]⟩,⟨2,0x888367e0d59269e3810f06,0x110001001211,[.raw 2 0x35fdf75 27 0x12e0203041e2d052514230a22021d0a1b02191418060d0a073715]⟩,⟨2,0x6a14aea3cb251b961e3822,0x1102111000,[.raw 2 0x3f5f57f 27 0x1300219360535232e052c061f061902120210060f080e0a0d3217]⟩,⟨2,0x328233051c998516d41cd0,0x112101100,[.raw 2 0x3fd775f 33 0x1360130012e0207080187355532552e032b141c14120a100a0f0a0e400d028e15]⟩,⟨2,0x1a577aa103c9bfefc0ad46,0x111001001211,[.raw 2 0x357df75 12 0x12e0209020306012d020704]⟩,⟨2,0x1560abb194c777064eb374,0x1010000200111,[.raw 2 0x1dfffd5 16 0x1360135012e0222080130020b020706]⟩,⟨2,0x7645fb79a66a6d9c5a7c5a,0x110001001121,[.raw 2 0x35fdf5d 31 0x12e020304283605350f3314321430192f012b28220e1d101904180e0d3219]⟩,⟨2,0x76d55750cc93d7c8407384,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x351dcfe1741d2af3a9b330,0x2011001010011,[.raw 2 0x3d7ddf5 8 0x135020136020b04]⟩,⟨2,0x4a66d3a393500874572852,0x2111001010011,[.raw 2 0x357ddf5 27 0x187355532552e032b141c14120a100a0f0a0e400d028e15013602]⟩,⟨2,0x2a226a1f665cf6e478771e,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013602]⟩,⟨2,0x2e6b2e62f5d28c8c5faaa8,0x1001001110021,[.raw 2 0x1f7d5fd 31 0x53623350f300f2e052d012b142314221219021604130c120210501b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t739.length) := [(0x3a22d4bb9a430a27dc1120,3,39),(0x8dcc79b97aa97817848dc,13,13),(0x27eda5fd7130b068a753924,13,14),(0x38eb9647a5f470cd43d14d4,13,35),(0x1a82d0f1db32c48e93273e,13,46),(0x247870c35fda82e1b79f73c,14,35),(0x2ce70d62f1984588768e2e,14,43),(0x6fd2993d31804e9e627fe8,15,15),(0xb1495516ed5d6b6670ccbc,15,26),(0x127c9939c28c4db8ca3e7d4,15,47),(0x4e6b6d4343efe99c2dc250,16,26),(0x1bb3ed0cc66d5da03214d20,17,50),(0xa7713c53ee7af000817d8,18,18),(0x308a4e200683bb9a117106,18,44),(0x308a4e200683bb9a117106,20,54),(0x5e8e295fef1f62a36d0a6c,22,22),(0x1187232aaf65447f5a2fa8,22,30),(0xee5f2d006030f709b8a008,22,31),(0x793cbd79e9f88a6ad56d98,22,47),(0x3ee0dc84facfb2a271974c,23,35),(0x21924cca76a194578b4ea2a,23,48),(0x23e833b044ac8dea9414d0,24,32),(0x17a308a4799ebec981dbb8,24,38),(0x3416cf1b7e42033c914e68,24,43),(0x16d80f7a6e2f926339ea7d2,24,48),(0x1619c4dec261f64c49cb88,25,25),(0xd1280b7c0c465dec552058,25,53),(0x4e3a6a64f15ba9cd21665c,26,26),(0x809f16be4fc6709c284d25c,26,35),(0xcf0cde0bb42d98aca7947c,26,50),(0x55c26fc113707d1453bfc,27,43),(0x194764b1acb0765520e010e,27,48),(0x42c73b8860223fdbf6903a0,28,29),(0x108cd9789460de762efc,28,33),(0xec6d9811e68115aabbcac,28,40),(0x4cd0f2ffda0353963dfb30,29,32),(0x725f1fd4f202181779e75a,29,43),(0x7ea827f1a30527b906e978,29,48),(0x1c508468fa1ad1bdc6e76c,30,44),(0x624a49157608e83c0485b8,30,47),(0x9933576304e22edee3e2e,30,53),(0x15f48140e9fa81d041a930,31,47),(0x35650d60e6cb4e2c4fb552,32,50),(0x87df4a26620f1e5578e9194,33,35),(0x42cc0c09c56aa610b3ecaf4,33,46),(0x22c1b6d90caf785adacd234,33,47),(0xf248b1aad6bd4192543db4,33,50),(0xd2ccde6a482d0997b5102c,34,42),(0xff44db7cde10dc0f8a833e,35,38),(0x7af5992bf0781e86be26d2,35,39),(0xb8631bdc82f091fc9bb868,35,41),(0x4ffef769796fc917a2917f,38,47),(0x535201342a985f30b8001,38,48),(0x2b2496768c10dc5c88d11e,38,54),(0x738b1b0e4d2a9f9b481a86,39,46),(0x9699c738c045d758003e6,39,53),(0xe75f17dad61c193a69c79,39,54),(0xfaa8be2fd930625592b4,41,43),(0x53cbaee698995cd040d44,41,45),(0x65ea4d417d05dbab20f533,41,46),(0x25a4f80f0ffd2253aa1424,41,54),(0xce5a550df0a114073f08,42,43),(0x4b1e57517538195e18ef98,42,47),(0x425c052952c4482ee3fed6,42,48),(0x1a9298153257eeda0c2990,42,53),(0x1c53c0aff19c1d4fa7093,43,43),(0x34f27b49578ae2bd789358,43,47),(0x5515f48ca7d4a60bd3fe22,43,50),(0x34fa39ed677c0ea0cc379f,43,51)]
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
theorem conclusion : AffineWireTree.Solves t739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N739

namespace W113Vega13.C04.N740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc19de75120cc7618b0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013602]⟩,⟨2,0x355c8e2ff978fdacf5a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013602]⟩,⟨2,0x170c90dfbac71b34d22,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,0x538ecf47ddc8d21dd2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x185fe65d7490b2f9432,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1819af47ac3ea7052e0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x19e63e2dc712b3b5da6,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd1535d4e6faab92464,0x110002000111,[.raw 2 0x35fffd5 10 0x12e020130020c020706]⟩,⟨2,0x97030b35eb349143ca,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013002]⟩,⟨2,0x33e80c686aa147c0d28,0x1102111000,[.raw 2 0x3f5f57f 10 0x13002012e020c020706]⟩,⟨2,0x49c0705aa096627e44,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13002012e0222020c020708]⟩,⟨2,0x200abd77ef87480c9be,0x110110001120,[.raw 2 0x35d7f5f 31 0x12f02233505321430192e0a2d012b0a2314221819041602130e1204105a1b]⟩,⟨2,0x814979f6a9f72f0776,0x121001010011,[.raw 2 0x377ddf5 6 0x13602013102]⟩,⟨2,0x20c5d703c1aab0176d8,0x111001020011,[.raw 2 0x357dff5 8 0x13602012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t740.length) := [(0x3c4da1ba080021b039c,3,15),(0x5e97b693b2b7fc45f04,3,18),(0xc4d94fad97e44d3225c,3,28),(0x99d4f8fd5ba521abf4,3,41),(0x31055f8ee1746ef8b2c,7,22),(0x5b195808422842eb9c,11,22),(0x106168063f09d327afc8,11,44),(0x23ff53decc811f02bf8,13,13),(0xe03ff9a1eb3dd454e0,13,14),(0x539b374af3f8c5844,13,25),(0x35d4c6d517e8d9720,14,43),(0x3d81d7d0f3a6760cda0,14,46),(0x1b46ec2a8e003c6bc90,15,35),(0x4e2283987ace303e598,15,44),(0x6a39ea36ae555331be8,17,35),(0x2d8cac0421142175ce,17,50),(0x7fbc5db94a0e7eb292e,18,44),(0x41fff7822bf02fb7e74,19,34),(0x1c98a116f14d9b266be,19,46),(0x10fdf8d76f6d325080,20,34),(0xce83364ae52fd3a6688,20,35),(0x15b27d8c1fb2fceb596,20,47),(0xf458a7fc5814bd2700,22,25),(0x3f58a2d7e29d5bf880c,22,47),(0xebadb5753642d1825c8,23,35),(0x15b27d8c1fb2fceb596,23,47),(0x1f4b990866ac9cccca2,23,48),(0x640e8623a800a86c8c,24,25),(0x43a60e6e6921bb7b0f0,24,35),(0x6b5e1cde470379e48,24,39),(0x6e3856c9398d7d5f1a,24,43),(0x4e9ad577932f5e120c8,24,51),(0xe653a2a3a106d0c528,25,53),(0x2226acc9358276ce1c0,26,34),(0xb08258ca3cf921a2334,28,34),(0x670be5f48b1009416e4,28,36),(0x6ad87af1bb392819ba0,28,47),(0x104a1120e50bb1efa1e,28,50),(0x133a9f1fab74a4357e8,29,29),(0x3d4bbdb274048452d0,29,34),(0x4b1b9ba7de36c1d59c8,29,40),(0x360ad0cdcd88ee48390,29,46),(0x6f2c420109b44bdb44c,29,48),(0x15586f56dc4e3f34650,31,34),(0x59725c2d4e6b007ba48,31,36),(0xce645062ee7b399af4,31,44),(0x2d188f3000135e9a58,31,47),(0x2080695f3fcfe1ca6de,31,49),(0x3d08363ca4ae0672ce8,32,36),(0x16288eedbe4e001438,32,50),(0x119f3cc834d02384c50,33,34),(0x31210018e62a325c8fc,33,35),(0x39850682f8086b7a50e,33,46),(0x8f3714c8b63c8270ed6,33,47),(0xdea0de7ce671b8f150,34,41),(0x725d476d7ad5bc246c,34,42),(0x504e07d6ccf0151028,35,43),(0x44a7c674e880c587054,35,44),(0x1f733e9ceea125a334,38,45),(0x3afe46889f1212b18c,38,46),(0x31bc04df30f2e3a6ad,38,50),(0x28f497bf20c08851a8,39,46),(0xb1198697074827122,39,48),(0x3eef3637e4c814e634,39,52),(0x77488723a557aba381,41,46),(0xa89aa0e92c4c04c29,41,48),(0x107f0f77ddd1d9b56b1,42,46),(0x3338b01ebab2f262ae,42,47),(0x3234f480a913313a22,42,48),(0x174d32521041351ad,43,43),(0x869a5764f5b7c09735,43,46),(0x868b5948f228c395ab,43,47),(0xc68a8774dec5f44c45,43,50),(0x24689ea03965e2f9e5,43,51),(0xa84ef334ad5ec25b7,43,52),(0x9ebdc49a1c79c187da8,46,53),(0x739ce268aa9d6e1d32d,48,48),(0x3fefe101f79ad51dfef,51,52)]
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
theorem conclusion : AffineWireTree.Solves t740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N740

namespace W113Vega13.C04.N741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b0e8,0x200110101100,[.raw 2 0x3fd775f 21 0x13502053205300a2e052c021d0216060d0a0c0f11]⟩,⟨2,0x1b80b,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x12d02053505300a2e021b02180216040d14030a11]⟩,⟨2,0x2cb76,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053505300a2e021b02180216040d0a0f]⟩,⟨2,387,0x1010110200100,[.raw 2 0x1dd7fdf 30 0x13302233523320f30322e012b1e230c1d0a1c061a1619080d018c034619]⟩,⟨2,70862,0x1110010200111,[.raw 2 0x15f7fd5 29 0xf350533192e0a2d14220419061602120610020f0a0d14002319013002]⟩,⟨2,0x30206,0x1110012000111,[.raw 2 0x15f7fd5 23 0x53505310a2e052c021f0219020e040d0a0c0f13013002]⟩,⟨2,0x23fb7,0x110110001120,[.raw 2 0x35d7f5f 21 0x12f02053205300a2e052c021d061902160a0c0f11]⟩,⟨2,44955,0x101001210011,[.raw 2 0x377ddf5 27 0x233523320f30322e012b1e230c1d0a1c061a1619080d4617013102]⟩,⟨2,1582,0x101001211011,[.raw 2 0x377dd75 30 0x233523320f30322e012b1e230c1d0a1c061a1619080d018c034619013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t741.length) := [(10719,0,0),(21358,0,1),(21518,0,2),(21639,0,3),(21374,0,4),(21594,0,5),(21510,0,6),(21627,0,7),(21694,0,8),(21738,0,9),(21512,0,10),(21525,0,11),(21566,0,12),(21077,0,43),(11352,1,1),(22432,1,2),(21155,1,3),(21526,1,4),(20962,1,5),(21360,1,6),(21005,1,7),(21032,1,8),(21268,1,9),(21022,1,10),(21645,1,11),(21578,1,12),(11033,2,2),(21213,2,3),(21847,2,4),(21259,2,5),(21424,2,6),(21213,2,7),(21073,2,8),(21036,2,9),(21374,2,10),(21408,2,11),(21352,2,12),(10806,3,3),(21622,3,4),(21652,3,5),(21622,3,6),(21640,3,7),(21607,3,8),(21581,3,9),(21590,3,10),(21620,3,11),(21637,3,12),(0x37723,3,16),(0x11af87,3,22),(0x10b192,3,27),(0x2d95f,3,28),(0x1affd,3,34),(0x3c503,3,47),(0x4aca0c,3,50),(11001,4,4),(20841,4,5),(21300,4,6),(20876,4,7),(21110,4,8),(21785,4,9),(20143,4,10),(22528,4,11),(22907,4,12),(10735,5,5),(21676,5,6),(21694,5,7),(21911,5,8),(22334,5,9),(21524,5,10),(21770,5,11),(21673,5,12),(10795,6,6),(21687,6,7),(21727,6,8),(21660,6,9),(21763,6,10),(21422,6,11),(21362,6,12),(10923,7,7),(21948,7,8),(22149,7,9),(21883,7,10),(21471,7,11),(21321,7,12),(10977,8,8),(21806,8,9),(22208,8,10),(21213,8,11),(21041,8,12),(10461,9,9),(22653,9,10),(20669,9,11),(20564,9,12),(0x1a95c,9,43),(10983,10,10),(21516,10,11),(21156,10,12),(0x408a4,10,44),(0x1bd59,10,45),(10722,11,11),(21650,11,12),(11025,12,12),(0x6cbe3,13,22),(30141,13,43),(0x26389,13,44),(61221,14,22),(9409,14,43),(74356,15,46),(0x74cc7,16,46),(0xc35b0,20,46),(39779,22,22),(0x1c6cb,22,24),(0x2bc83,22,25),(0xdc0d0,22,35),(1987,22,43),(0xa1d70,22,53),(0xf93d6,24,36),(15018,24,39),(3434,24,43),(0x2fcf4,24,47),(0x3e37e,24,49),(0xeeeb1,24,50),(0x8fecb,24,51),(1046,25,45),(0x7698f,25,53),(0x6d1f1,26,36),(0x9baf3,26,49),(0x18e6f,27,46),(0x247be,28,46),(2361,29,29),(0x12f3c7,29,34),(214,29,43),(26625,29,44),(0x3fc9f,29,46),(0x46e0d,29,47),(0xc42e4,29,50),(0xaf870,31,46),(65545,32,46),(0x323a5,33,46),(0x41e44c,34,36),(0x1a84c0,34,48),(0x118645,34,50),(0x21e636,34,52),(0x8769e,34,53),(42169,35,40),(0x3dda5,35,44),(0x2690c2,35,45),(85396,35,48),(0x28b36b,35,53),(38445,36,40),(0x49e0e,36,48),(4258,39,53),(9918,40,43),(0xec3c1,40,47),(52993,42,46),(1644,43,43),(0x6cae0,44,47),(50141,45,48),(0x3142c5,46,50),(0x95a3f,46,51),(0x82416,46,53),(0x492b0,47,47),(0x5cf6c,47,48),(0x23bf2b,47,49),(0x167404,47,53),(0x132eae,48,48),(83934,48,51),(0x41921,48,53),(0x1aa02,50,53),(45530,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(829,![4,5,-9,0,33,22,-1,10,-6,-40,24,-24,-21]),(37040,![2,1,-1,0,2,-1,-3,-4,3,1,3,0,1]),(1968,![4,-13,-9,0,-40,12,9,20,23,23,33,-18,-32])]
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
theorem conclusion : AffineWireTree.Solves t741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N741

namespace W113Vega13.C04.N742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9fb4e8840876b32acf1322,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020904]⟩,⟨2,0x37254fd2af5817c1861c12,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0xfa35c85920c1f92771ad36,0x1102111000,[.raw 2 0x3f5f57f 10 0x13002012e020c020706]⟩,⟨2,0x94f9e880ecf7b44b3788e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x8fd333b066377e39f11c1e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x6a60c388ab6078af532d70,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13002012e0222020c020708]⟩,⟨2,0xa9033a26123c24cb912a4e,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x946226a73c247fd407cec4,0x110002000111,[.raw 2 0x35fffd5 10 0x12e020130020c020706]⟩,⟨2,0x4494b2dab65572ed809648,0x210001000111,[.raw 2 0x3dfdfd5 8 0x12e020132020704]⟩,⟨2,0x97364a658ed1b387f70b16,0x1020110101100,[.raw 2 0x1fd775f 8 0x131020134020904]⟩,⟨2,0x8063de06509b8d25883ea4,0x110110001120,[.raw 2 0x35d7f5f 38 0x12f0201af34643201fa3001c82e01962d062b0127321d01c8196e1646120a0e03c20c058a1b]⟩,⟨2,0x2d2d41e224ff3791010174,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013002]⟩,⟨2,0x132aed2d6c04d0d380f508,0x110001021011,[.raw 2 0x35fdf75 25 0x1340203040534142d05250a230a22081b02191018040d2813]⟩,⟨2,0x494c7a1b6a22e7af2c03d6,0x111001020011,[.raw 2 0x357dff5 10 0x134020904012c020704]⟩,⟨2,0x52f0a419b3602ba98aab62,0x121001010011,[.raw 2 0x377ddf5 8 0x134020904013102]⟩,⟨2,0xf2f224a1465e838a1ccce,0x121001011011,[.raw 2 0x377dd75 10 0x1340209020306013302]⟩,⟨2,0x362c649579d67a61d6ed12,0x1001001110021,[.raw 2 0x1f7d5fd 38 0x1af34643201fa3001c82e01962d062b0127321d01c8196e1646120a0e03c20c058a1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t742.length) := [(0x884f594c5d0b4fce638234,11,22),(0x7def6dd6778484ae3d70d0,13,13),(0xfac8ae53b910a9a51b10a0,13,14),(0x270e538c81e7c99dd62ac8,13,22),(0xf6c156cda221aa8ccecb6,13,52),(0x14341559bb702514e2f1a2,14,43),(0x9b2972a02fb0c5694f1d84,14,51),(0x628c5732409f41d81537dc,14,52),(0x17070e173c215ad3377d4,15,34),(0x15042ee8189b32286ef42f2,15,44),(0xfb3bebdd6e3b882b4c3ef8,15,50),(0x20e814f3e0a27277931560,16,18),(0x308ba8f692b4972e7dd594,16,34),(0x1b4311dc129bdcc2e0b3a4,18,18),(0x20b2d8f40f2d954a54bb6c8,18,34),(0x1f5ee651135d29bd0027f8,18,36),(0x1632f2897e3ba3f968c4fac,18,52),(0x20aa5eb069fed480cdd0984,20,34),(0x259593c03ab2e05608818b8,20,35),(0x1087d78179bc3466fae2696,21,52),(0x178c7b49dcbdccf7f88d98,22,28),(0x8c100db0865a3e36429d98,22,34),(0xb11927e573fbc7fa1db80c,22,35),(0x88096ee4f4b765ce9ceae,22,41),(0xc3943eddd794e5a0203b24,22,47),(0xe85097a5dab30a2900a7ca,23,48),(0x18f21b4dc517f6bf521c85a,23,52),(0x3a0e7451c2c9d8a6de2a1f4,24,35),(0x5639566c5990ea8ca4438,24,38),(0xaab84dd519b05d2947218,24,39),(0x2442ae79edcffefdf6a444,24,43),(0xacd6e056457fcd32ac4084,24,51),(0x10281b1d507acbf7f60460,25,25),(0x7c75c06b0ad8a325d9580e,25,48),(0x1b875ebadb95bb1b1c16b64,26,34),(0x2278fe465bd3105496cb52,26,49),(0xc884a19b91e452da816f68,26,50),(0x49fe20d39bf5f1e5f5816,27,43),(0x32de94d8bd75b2f4d64120,27,51),(0x4dd81b3dda40af8961cb6e,28,40),(0xbd7d2697406b81e6251630,28,47),(0x4367b06d919537b66cb32,28,48),(0x5c6ef9effc21e829a39852,28,50),(0x1d416e974f91300d2cd3f0,29,29),(0x1f63a893f33d8c18f604a,29,43),(0x2f2026fb67ea74b11abe4b6,29,46),(0x2d1b6491478cb92ed20ec14,29,48),(0x4c85851650cef88ac1afec,30,44),(0x8ed0869d0551ff82538dd6,30,48),(0x3119563dbdfcfdbf28aedc,31,31),(0x9f3060641035c7685b7fc0,31,36),(0xa1590ff334094d0d48c606,31,47),(0x2f8ce01a4c6a865f4f2ce5a,31,49),(0xaca05d78e0905a4aa021be,32,50),(0x2bf50fb778e4823db4950c4,33,34),(0x20379750cd7e1bc184da9b6,33,47),(0x1798e1989fdba6deef5d2e4,33,50),(0x31874fbe29bd2453a0b02dc,33,52),(0x7776e53b884f02b507cb98,34,41),(0x3f3c64a6760d27904e806,34,42),(0x1b931c5d9dcdbbab1a0e3c,35,38),(0xe733b1e3862c6ed4dc7,38,43),(0x108170a9685248b5a3abe2,38,45),(0xd1b9d2755e74113e2bac,38,51),(0x1b3f370acfc76356fc7e6a,39,46),(0x18081b558c4da83c8e6fd0,39,48),(0x14f3d8f44c2a6bd238f650,41,46),(0x169031fbc98418029ea9ee,41,48),(0x4bd0b50f1fa02d6563c4ea,42,46),(0x1341c4b91050bec6b69e4c,42,47),(0x12db0fe330532d4dd8f69c,42,50),(0x3b9f0a0af83cd792b00066,43,46),(0xc935b821752ba7673531c,43,47),(0x1c5184266254f319ba9fd3,43,50),(0xd2f3d01e1c2642925d7100,48,48)]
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
theorem conclusion : AffineWireTree.Solves t742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N742

namespace W113Vega13.C04.N744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34ebd,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,47386,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x372a5,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013002]⟩,⟨2,11213,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013002]⟩,⟨2,0x21e1a,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040133020a04]⟩,⟨2,0x18d3c,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x131020a330a300a2e052d0a231422021d021b06191e0b1915]⟩,⟨2,59043,0x1001102111000,[.raw 2 0x1f5f57f 10 0x130020c04012e020704]⟩,⟨2,0x1dd56,0x110110001120,[.raw 2 0x35d7f5f 21 0x12f02053205300a2e052c021d061902160a0c0f11]⟩,⟨2,76969,0x101001010211,[.raw 2 0x377ddf5 19 0xf330a2e0a2d0a23041b0418020d0f0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t744.length) := [(14926,0,0),(29895,0,1),(29725,0,2),(29664,0,3),(29632,0,4),(29736,0,5),(29754,0,6),(29769,0,7),(29803,0,8),(29859,0,9),(29709,0,10),(29907,0,11),(29770,0,12),(0xf8ca2,0,35),(14981,1,1),(29588,1,2),(29855,1,3),(29885,1,4),(29600,1,5),(29387,1,6),(29672,1,7),(30229,1,8),(29712,1,9),(29938,1,10),(29942,1,11),(29467,1,12),(14908,2,2),(29871,2,3),(29956,2,4),(29832,2,5),(29606,2,6),(29795,2,7),(29898,2,8),(29656,2,9),(29849,2,10),(29591,2,11),(29716,2,12),(14967,3,3),(29607,3,4),(29725,3,5),(29417,3,6),(29750,3,7),(30199,3,8),(29873,3,9),(29624,3,10),(29882,3,11),(29661,3,12),(28655,3,47),(14434,4,4),(29914,4,5),(29914,4,6),(29715,4,7),(29942,4,8),(30289,4,9),(29140,4,10),(30050,4,11),(29834,4,12),(14946,5,5),(30070,5,6),(29809,5,7),(29368,5,8),(29677,5,9),(29846,5,10),(29560,5,11),(29931,5,12),(15266,6,6),(29907,6,7),(29122,6,8),(29788,6,9),(29929,6,10),(29481,6,11),(30100,6,12),(14911,7,7),(29597,7,8),(29750,7,9),(29773,7,10),(29715,7,11),(29839,7,12),(0x4c9e0,7,25),(0x315a8,7,43),(0x315693,7,49),(15056,8,8),(29583,8,9),(29675,8,10),(30052,8,11),(29539,8,12),(0x18ef3e,8,46),(14748,9,9),(30135,9,10),(29628,9,11),(29729,9,12),(14590,10,10),(29988,10,11),(30042,10,12),(79679,10,36),(0x603db,10,47),(0x11b748,10,50),(14945,11,11),(29590,11,12),(3281,11,43),(0x111ce1,11,46),(14889,12,12),(83510,13,23),(0x9c241,13,34),(0x6982a,13,35),(0x5a767,13,36),(0x35654,13,51),(70757,13,52),(15662,14,34),(0x1ab17,14,35),(37703,14,43),(0x29d1b,15,36),(83526,15,45),(0x3b962,15,48),(35955,15,49),(59632,17,46),(0xab353,18,35),(0x8dbc8,19,46),(0x13de51,22,35),(0x25e00,22,47),(0x2c089,22,50),(67803,23,35),(0x1d3a7,24,25),(0x43845,24,36),(11491,24,39),(9408,24,41),(0x3cfd9,24,47),(0x9f147,24,50),(94893,25,46),(0x430bc,27,34),(8215,28,35),(0x58f25,28,47),(0x6b9c4,29,34),(0x19d4f,29,46),(3681,30,46),(0x5e3ae1,34,36),(0x85f3e,34,37),(38936,34,39),(31825,34,43),(0x28515f,34,45),(0x1cf1d0,34,47),(0x23ba3,34,48),(0x273588,34,51),(0x76f4a,35,35),(0xdad3f,35,37),(0x283165,35,45),(0xc72b8,36,45),(0x50b46,36,46),(0x2dd2f5,36,51),(0x332a6,36,52),(36711,38,48),(21214,39,46),(46513,41,51),(0x5590a,44,47),(0x6f172,45,45),(0x12503d,45,49),(0x60306,45,50),(0x2aae48,46,47),(0x9af51,46,48),(0x15af89,46,50),(0xb566b,46,51),(0x10db54,47,48),(0x24669e,47,49),(0x18fef,47,50),(0x133e8a,48,50),(0xf3368,49,51),(0x3642c,50,50),(0x1d7b02,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7583,![1,-1,-1,1,4,-1,-1,0,-1,-2,3,-1,-1]),(496,![6,-6,-8,7,40,-6,-5,0,-5,-23,31,-12,-7]),(1953,![2,-26,-13,-18,-18,14,12,3,40,13,31,-3,-33]),(1107,![4,24,1,18,1,-20,-40,-8,35,-2,-4,19,-18]),(0x2a85a,![4,1,-1,0,-3,1,-3,4,-2,0,3,1,3])]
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
theorem conclusion : AffineWireTree.Solves t744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N744

namespace W113Vega13.C04.N745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4c07019766b4d73750,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040133020a04]⟩,⟨2,0xb8c4c2076a06a2c788,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x3bd62363e69bddaae4,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020133020a020706]⟩,⟨2,0x166a62a99430079bb6,0x1110210001111,[.raw 2 0x15f7f55 10 0x12f020c020006013402]⟩,⟨2,0x62d0f7571649f37e78,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0xf6534ce9540349d9c,0x1110210001110,[.raw 2 0x15f7f57 10 0x12f020c040134020004]⟩,⟨2,0x711d572dee037093d4,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x1310214341433142e012b28220a1c12195a0b4111]⟩,⟨2,0x68f8ae7885288011c0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402012e020c0207020308]⟩,⟨2,0x1b917994c8ce8a9070,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012f0223020c020008]⟩,⟨2,0x52de9876f906cd4524,0x110210001110,[.raw 2 0x35f7f57 10 0x12f020134020c020006]⟩,⟨2,0x613698f91181aadc,0x110110001120,[.raw 2 0x35d7f5f 21 0x12f02053205300a2e052c021d061902160a0c0f11]⟩,⟨2,0x104dc0cb8fc7ff0fc,0x1110010201110,[.raw 2 0x15f7f57 12 0x12f0223020c060134020004]⟩,⟨2,0x37f59814e90250b6aa,0x1110010201111,[.raw 2 0x15f7f55 12 0x12f0223020c020008013402]⟩,⟨2,0x273c9567df2c374e30,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5305790b4c61659c4,0x210001000111,[.raw 2 0x3dfdfd5 8 0x12e020132020704]⟩,⟨2,0x5906031fa4a42efb60,0x101001010211,[.raw 2 0x377ddf5 23 0x5340a330f2e052d021b021a0418020d0a0b0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t745.length) := [(0x23735a59c61361b9160,7,25),(0x34e4dd7a610e46792c,7,43),(0x5ebefdb8a0d1bcd180,10,15),(0x4934186c46e57b0c28,11,43),(0x14e8493ff22d3020f8,13,13),(0x4c8f3736224004dff8,13,15),(0x216fed19cdba1cead8,13,44),(0x252ce40bb4307f21e30,13,49),(0x3a7064be2f41a3adda4,13,51),(0x10feeb4c226e09e8e0,14,14),(0x3dcf1521f3d7078388,14,25),(0x190c269bc8414fcb9e0,14,35),(0xe9aa4c61b1575bc78,14,43),(0x23be3e787cd16c66c58,15,36),(0xb545a5172038689c40,15,45),(0x17e21b9b8aa3fb10948,15,49),(0x7edaea05afcf88fa8,16,24),(0x2c1d0eb58532747f718,18,46),(0x29570523d59f7305e88,18,51),(0x75b1f4b2f148647e14,18,52),(0xde21c95ef5ff905e48,19,46),(0x3c5294fe555148d618,20,35),(0xceb1e82e4d798c1258,22,35),(0x95b2377e3fb921c720,22,47),(0x8329718d94ea208188,22,50),(0x11da02088ca0c42dbf8,23,34),(0x5a8ed6ca2436cf41b4,23,46),(0x83ccbcedd94886f570,24,34),(0x9338ee6d4fd06455a8,24,35),(0xc3bd0401b6666ec6c,24,39),(0x760442dd093923b9f0,24,46),(0xdabda91e1457fa7cbc,24,50),(0x16c0a975b8b4b36a7e0,26,34),(0xad4d8255f5ca0f3bcc,27,46),(0x3c59a3bf193263b3e8,28,28),(0xe3085cfb0d94b39080,28,34),(0x217565f858901b9d140,28,47),(0x133d35e1513774c7dd0,29,34),(0x3facbfa89e269dc880,29,36),(0x9a3b35703f5f2005c0,29,46),(0x6d7e5a8548367bd168,29,51),(0x71698380d670c8f174,29,52),(0x394d6a16290e6fd9028,31,34),(0x15cb6883ea41b973994,31,47),(0x4bea74ab95d919b318,31,52),(0x228e2bc175de185050,32,45),(0x45ae3f38ad9cb645f8,32,47),(0xaada7702e1c7cbf68,33,34),(0x5e5954bd74512be274,34,41),(0x1224956ced00b90054,34,42),(0x53fbf8e0695a9ab5310,34,45),(0x3d0db5271df9dee4a8,35,43),(0x20abf189a3726752bd8,35,44),(0xc3ccfeb364f485f24,35,45),(0x73051eb6f27372d3b0,35,49),(0x7d8892293dcc4a0d9c4,35,50),(0x1e0e69aff2676156684,36,51),(0x179518397aba357c854,36,52),(0x39d1da889174e6930,38,50),(0x28152851f7d0fbd34a,39,46),(0x2069dc17dff63637ad9,40,52),(0x133d46b27cc084ee06,41,46),(0x2fe85d3dc7604ce2a0,41,51),(0x85270660b8c72dd8,43,43),(0x4b15bf40df637a4aec,43,47),(0xee1ff8f9e7e542341,43,52),(0x61ebab6e234c289c640,44,51),(0x3b4f3cf399e8e7a77d6,45,45),(0x2c347cc0028f56ead96,45,51),(0xb7635d4e75728067be,45,52),(0x1a853d002cf58207176,48,50),(0x182747af6211a0bf4b0,48,52),(0x16a18d1b2d4139d75fc,49,51),(0x1e100fd55998a72ae84,49,52),(0x1c25661b9869df50556,50,50),(0x1e2c875e85bd303cca0,52,52)]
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
theorem conclusion : AffineWireTree.Solves t745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N745

namespace W113Vega13.C04.N747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x23798f8cb4e6fb50,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13302192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x103ea6f3f77e0b90,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xf1788abe624d650,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x74d7abef63a1310,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013002]⟩,⟨2,0x1862698faffb630,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040132020904]⟩,⟨2,0x9ea518e5e728300,0x1102111000,[.raw 2 0x3f5f57f 10 0x13002012e020c020706]⟩,⟨2,0x1973e441834e490,0x1001102111000,[.raw 2 0x1f5f57f 10 0x130020c04012e020704]⟩,⟨2,0x1d97a2a46675cd0,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t747.length) := [(0x8137c3e8320405a0,0,13),(0x11213c2ea5ccb720,0,16),(0x280b777cd29aa660,0,25),(0xc0430aa9a35de480,0,34),(0x6268a80f65c5ce60,3,13),(0x13c25bd70fe9b9d0,3,16),(0x5e1ed12be0944850,3,23),(0x34a7c9531e181a20,3,32),(0x487c4e11dcd0d350,3,33),(0x118d6976a2a207c10,3,36),(0x511d587b4097540,3,41),(0x54e05bfa365e9770,3,49),(0xf90ae377d81eef50,4,45),(0x25a74d62afa29a0,7,13),(0xe104f0b1f19f5e0,9,14),(0x720ecd316b2aea0,9,22),(0x349bf0d2d0e240,9,39),(0x11db24c8a81334fe0,11,11),(0x6eb79316a0abb60,11,13),(0x39a40a881d38c7e0,11,25),(0xc2d45e972500020,11,43),(0x9a409fcf705e67c,13,13),(0x16226770daef0ac0,13,24),(0x246270e314f0d40,13,26),(0x341f58b097cdd748,13,47),(0x1b10249adbc046b0,13,50),(0x412312c91be2eb6c,13,51),(0x1e5ee68e969f74e0,14,46),(0x3af1a2fc977f680,14,47),(0xb8ab74cb6848f0,15,46),(0x12ba93845d4d4030,15,47),(0x1033e9fe462e1aa4,18,18),(0xa25fa300f7f0a80,18,25),(0x9833a1bfb319880,18,29),(0x73ce56f9a891f920,18,34),(0x26ebceafedc9d64,18,43),(0x20372df8a5a9a290,18,48),(0xdde6aeee876c900,22,24),(0x28af3e8ac034da30,22,47),(0xc0c8eda46b20800,22,50),(0xda36ea9e7ed5200,22,51),(0x19a1871265917760,23,34),(0x1642cdc83da3da50,23,46),(0x3bc31e8fc4d2aa20,24,35),(0x1b5da1af75a39f0,24,39),(0xf4651689700ddd0,24,46),(0x30091f04ae9b518,24,47),(0x136c68cac75f1110,24,51),(0x923c31a878b5740,25,25),(0xe28063e9def0c0,25,26),(0x2a5033ea04dc9f0,25,43),(0x12923eeca3807140,26,34),(0xf444bbedda61f40,26,35),(0x1105a830c975540,26,36),(0x1b4ce3479f864868,26,47),(0x1b46914150025010,27,46),(0x3d058c01add1f358,28,47),(0x4fd629516d79b40,29,29),(0x19b468663f373800,29,36),(0xcbc4ae511d5c0,29,39),(0xfcd8eef9762ebf0,29,45),(0xd3e242b80a41738,29,47),(0xab3a6b8dcffd120,29,48),(0x1def18aa579c1ef0,29,49),(0x2482a21ea2abbd00,29,51),(0x275527617c87ec00,31,34),(0x372092f9a737600,34,43),(0xa06334382de4730,34,45),(0x180a966f3a7bf4,38,47),(0x1344907102e828,42,43),(0x3d055ef605e54d8,42,46),(0x3acad295300f1,43,43),(0x8a16b7efc2cf32c,43,47),(0x382c92510017cf8,43,48),(0x4ea55128d541aea4,44,44),(0x539eb044dc5fdcc8,44,47),(0x2a932720f3ef9fe0,44,50),(0xb8118391b81b610,44,51),(0xd009575776bfdfc,45,45),(0x353535b935e6ea68,45,47),(0xa0cafb4c838f6b78,46,47),(0x217cf248acce42c8,46,49),(0x1400ed00d09de798,48,48),(0xce867efc89cbe9ef,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N747

namespace W113Vega13.C04.N749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f94a,0x10110101120,[.raw 2 0x3dd775f 25 0xf3205310f300f2f052c1422021d0219021604101915013302]⟩,⟨2,0x22a63,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013302]⟩,⟨2,0x281e0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x19d73,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x2a022,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013002]⟩,⟨2,93656,0x1110012000111,[.raw 2 0x15f7fd5 35 0x1af344b334b3201962e322d0127042632250196241e190a17140e640702ac1b013002]⟩,⟨2,58724,0x1101001010021,[.raw 2 0x177ddfd 25 0x133020f3205310f300f2f052c1422021d0219021604101915]⟩,⟨2,39410,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,11778,0x110110001120,[.raw 2 0x35d7f5f 23 0x12f0205330a300a2e052c0a22021d06190216140c1413]⟩,⟨2,32147,0x1102111000,[.raw 2 0x3f5f57f 35 0x1300201af344b334b3201962e322d0127042632250196241e190a17140e640702ac1b]⟩,⟨2,50781,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13002013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t749.length) := [(23698,0,0),(46458,0,1),(46483,0,2),(47404,0,3),(47653,0,4),(47375,0,5),(47902,0,6),(47324,0,7),(47629,0,8),(47493,0,9),(0x2ecc37,0,10),(47051,0,11),(46795,0,12),(0x319cb2,0,34),(0x324ea9,0,35),(24197,1,1),(47562,1,2),(47315,1,3),(46869,1,4),(47292,1,5),(47519,1,6),(47411,1,7),(47233,1,8),(46898,1,9),(46729,1,10),(47417,1,11),(47180,1,12),(23824,2,2),(47394,2,3),(46526,2,4),(47367,2,5),(47578,2,6),(47295,2,7),(47483,2,8),(47435,2,9),(47557,2,10),(47281,2,11),(47091,2,12),(23628,3,3),(47357,3,4),(47208,3,5),(47008,3,6),(47195,3,7),(47205,3,8),(47181,3,9),(47172,3,10),(47244,3,11),(47329,3,12),(0xbb65d,3,37),(23538,4,4),(47476,4,5),(47403,4,6),(47394,4,7),(47425,4,8),(47618,4,9),(46938,4,10),(47436,4,11),(47697,4,12),(23590,5,5),(47164,5,6),(47184,5,7),(47205,5,8),(47146,5,9),(47203,5,10),(47142,5,11),(47125,5,12),(23106,6,6),(47299,6,7),(46659,6,8),(47030,6,9),(47218,6,10),(47759,6,11),(48257,6,12),(23588,7,7),(47241,7,8),(47177,7,9),(47034,7,10),(47066,7,11),(47006,7,12),(0xb572e,7,52),(23490,8,8),(47102,8,9),(47393,8,10),(47449,8,11),(47672,8,12),(23596,9,9),(47696,9,10),(47186,9,11),(47226,9,12),(0xf82b9,9,35),(23912,10,10),(46954,10,11),(47107,10,12),(23390,11,11),(46467,11,12),(0x18918,11,34),(0x1e66f,11,43),(0x4394f2,11,46),(0x3f0eb4,11,48),(22883,12,12),(0x74fa9,13,24),(0x874f9,13,46),(0x3917a,13,52),(63279,14,46),(23324,15,46),(0x2a526,16,24),(0x1f76e,16,46),(0x7ee37,18,34),(0x27afb,20,47),(0x3e50e,22,47),(0x6c981,22,50),(58263,23,29),(0x1051a9,24,35),(34398,24,43),(57243,24,46),(0x434f9,24,47),(0xe34ff,24,49),(0x3f983,25,52),(0x1b130,27,47),(99076,28,34),(0x23b71,28,36),(0xda625,28,47),(0xa539e,28,48),(1709,29,31),(56646,29,34),(0x47be6,29,47),(0x35e02,29,50),(0x2ccf8,32,47),(0x655ff,34,34),(0x34eebb,34,36),(0x1df77e,34,37),(6527,34,41),(38315,34,42),(0xa39c0,34,45),(0x1331f5,34,47),(0x23b54d,34,52),(52424,35,43),(0x8b47b,35,51),(0x28ad0,36,44),(0xd61c2,36,45),(0x1ef3eb,36,50),(0x3230fd,36,52),(0x2f367,37,46),(0x3ae06,37,48),(0xc72ca,37,50),(581,39,43),(26715,39,46),(35004,39,50),(0xf63e9,40,49),(14647,41,50),(446,43,43),(26590,43,47),(20171,44,45),(0x313fd,44,47),(23141,45,45),(0xdd8f6,45,46),(0x11738e,45,48),(0x17315b,46,47),(29472,47,47),(0x2208df,47,49),(0x135349,48,49),(0x97b99,50,50),(0x9e4c1,50,52),(0x5a8f0,51,52),(0xd12a8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1278,![3,-11,-3,2,40,-5,-4,4,-8,-21,15,4,-8]),(883,![3,-36,8,0,-12,1,-2,-5,5,20,40,-4,0]),(14912,![4,0,-2,1,-1,1,-1,0,3,-2,1,-1,0]),(70192,![1,1,-2,2,-1,4,0,2,-4,1,1,1,-2]),(722,![17,3,7,-4,-4,1,-33,5,-16,-3,4,21,40])]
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
theorem conclusion : AffineWireTree.Solves t749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N749

namespace W113Vega13.C04.N750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30561,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,31421,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02070203060134020c04]⟩,⟨2,19841,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013002]⟩,⟨2,12781,0x1110010201111,[.raw 2 0x15f7f55 12 0x12f0223020c020008013402]⟩,⟨2,62756,0x1110012001111,[.raw 2 0x15f7f55 12 0x12e020c0207020308013402]⟩,⟨2,66561,0x1110010201110,[.raw 2 0x15f7f57 12 0x12f0223020c060134020004]⟩,⟨2,0x33359,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1b965,0x10110101120,[.raw 2 0x3dd775f 25 0xf3205310f300f2f052c1422021d0219021604101915013302]⟩,⟨2,0x18d08,0x2010110101100,[.raw 2 0x3dd775f 6 0x13102013302]⟩,⟨2,68875,0x101101210000,[.raw 2 0x375ddff 14 0x134020b0401320222020c020308]⟩,⟨2,195,0x10110100120,[.raw 2 0x3dd77df 21 0x193419321931192f012b01293222320f0133020304]⟩,⟨2,0x1c1fc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t750.length) := [(15773,0,0),(32459,0,1),(32710,0,2),(32118,0,3),(32231,0,4),(31708,0,5),(32011,0,6),(32438,0,7),(31317,0,8),(32505,0,9),(32139,0,10),(32323,0,11),(32849,0,12),(0x599ee,0,13),(0x29c490,0,35),(0x5a965,0,50),(15616,1,1),(31488,1,2),(32333,1,3),(31950,1,4),(32417,1,5),(32359,1,6),(32194,1,7),(32578,1,8),(32748,1,9),(32818,1,10),(32294,1,11),(32081,1,12),(15615,2,2),(32363,2,3),(32254,2,4),(32587,2,5),(32405,2,6),(32207,2,7),(32832,2,8),(32039,2,9),(32310,2,10),(32269,2,11),(31887,2,12),(16049,3,3),(32133,3,4),(32099,3,5),(32094,3,6),(32101,3,7),(32082,3,8),(32097,3,9),(32112,3,10),(32097,3,11),(32087,3,12),(0x18ec3f,3,15),(0x51df8,3,18),(0x46489,3,23),(0x1b846,3,28),(0x19ed09,3,37),(0x11df73,3,49),(15920,4,4),(32294,4,5),(32107,4,6),(31841,4,7),(32485,4,8),(32477,4,9),(32470,4,10),(31890,4,11),(31764,4,12),(15884,5,5),(32072,5,6),(32378,5,7),(31443,5,8),(32368,5,9),(32081,5,10),(32293,5,11),(32731,5,12),(16055,6,6),(32117,6,7),(32069,6,8),(32115,6,9),(32059,6,10),(32118,6,11),(32157,6,12),(15881,7,7),(32641,7,8),(32124,7,9),(32294,7,10),(31823,7,11),(31488,7,12),(0x41bc54,7,34),(0xf8708,7,46),(0x1f4879,7,50),(15436,8,8),(32471,8,9),(31978,8,10),(32532,8,11),(33250,8,12),(15509,9,9),(31370,9,10),(32028,9,11),(31851,9,12),(15778,10,10),(32220,10,11),(32265,10,12),(0x167da6,10,47),(15986,11,11),(31640,11,12),(0x196c42,11,35),(64719,11,43),(0x4289e0,11,46),(15467,12,12),(0x246a5,13,24),(0x2604d,13,45),(0x24e26,13,50),(0x8db27,14,35),(17044,14,43),(6320,15,44),(18036,15,47),(0x1f93b,16,46),(0x1ff9f,18,29),(0x56e4d,18,34),(65451,18,48),(70873,21,47),(93713,22,22),(0x6e199,22,47),(0x5ca97,22,50),(0x38816,23,34),(0x26868,23,50),(0x465bd,24,34),(0xc972e,24,35),(0x6bc47,24,36),(0x94438,24,49),(0x4a261,26,47),(0x6f0eb,27,47),(5123,28,48),(0x1a6a4,28,50),(77774,29,36),(0x6bb44,29,49),(0x9b780,32,47),(77055,33,47),(0x7dd9d,34,34),(0x2b12ec,34,35),(0x2fe89c,34,36),(0x9bdb2,34,40),(0x17ef15,34,47),(0x376a04,34,49),(0x27a405,34,52),(0x128a97,35,44),(0xbc465,35,46),(0x2d1bce,35,51),(0x139995,36,46),(0x35235,37,46),(0x49d00,37,50),(4963,38,46),(4108,39,46),(0x1d4a2,40,52),(503,43,43),(8661,43,47),(0x56628,44,44),(0x4e3cf,45,45),(82637,45,46),(0x7ea47,45,47),(0x1d79b,46,47),(0x8030d,46,48),(0x13108e,46,52),(0x34b60,47,50),(0xaec64,48,48),(0x8b5ae,48,49),(0x144ff5,49,50),(0x4147e,50,50),(0xbbfa1,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86579,![0,2,0,0,-4,1,1,0,0,2,-3,0,0]),(609,![6,20,-8,0,21,2,0,9,0,-40,-31,5,5]),(640,![26,-8,-16,0,-11,21,2,-18,40,-13,3,-14,-38])]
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
theorem conclusion : AffineWireTree.Solves t750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N750

namespace W113Vega13.C04.N752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x44775fed55ba39c0,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x42e406cc20e15e56,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13202013002]⟩,⟨2,0xac82bc8982400d4,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013002]⟩,⟨2,0x55a9a64cc14f2a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x3197069365614f34,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x2b74eebbe1ac46,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040131020a04]⟩,⟨2,0x430d4352eddfa206,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x43ed0785b7d291c0,0x110110001120,[.raw 2 0x35d7f5f 23 0x12f0205310a300a2e052c0a22021d061902161e0c1413]⟩,⟨2,0x24f15a5709627bce,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩,⟨2,0x1be288cbd1c09a6e,0x1102111000,[.raw 2 0x3f5f57f 10 0x13002012e020c020706]⟩,⟨2,0x28915d97df620742,0x1101211000,[.raw 2 0x3f5dd7f 27 0x130027d32642e192d042a0129322301c8221e191e0f320701e115]⟩,⟨2,0x1ebbf85091faa7f2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x130020c04012e020704]⟩,⟨2,0x39d250fe779c634,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040131020704]⟩,⟨2,0x8275528e2d05f8c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t752.length) := [(0x3b7bc5d9972b1c78c,3,34),(0xe2e0f7184be54010,7,22),(0x91fa4d3a9412a504,7,37),(0x733edb61e2a205cc,10,13),(0xe5423f28f5a934c4,10,28),(0x196535ce48adccd94,10,37),(0xc7816fbe2334ed20,11,44),(0x4a1aafa3888cc7ea8,12,35),(0x875b73ba935f688b8,12,49),(0x128cb24ad89e4e04,13,13),(0xc6da02fa935a710,13,22),(0x2a5362d815f2aee4,13,25),(0x157194f5941dd40e,13,46),(0x577a2610a6dc2e44,14,22),(0x22a8fa5465c95494,15,36),(0xaefe6c096c268ff6,15,50),(0xc4caeeeb826d3fc,16,34),(0x3decdcf89a884ef2,16,46),(0x65bf19cb22590688,16,49),(0x3efd09f237308b3e,16,50),(0x162c527654ecb1d04,18,35),(0x6f852c100df4ec80,18,45),(0x42841996a4d81ce0,18,47),(0x54f40cf3a79680ac,18,50),(0x13b2da7feaf0d7f4,22,22),(0x96c451e57ffa638,22,25),(0xd5859db428de91f0,22,35),(0x2c057d290bc74d12,22,37),(0x622d8f43131952c4,22,47),(0x42d938e032714b5e,22,49),(0x4f262199640bcd56,23,45),(0x1739d2552ff30e754,24,36),(0x5ff3c12ffe8a03c,24,39),(0xcc2aba8920d0e75a,24,45),(0x28f48bb06a04ccc,24,46),(0x1cc851e29b91ee5c,25,37),(0xa524cdd881e82c8,27,36),(0x2167041f39b88b7fc,28,36),(0x6723f3e36a7f557c,28,47),(0xa9a80d7a0f57725c,28,48),(0x9dad5ab648419ad4,28,50),(0x1d68e8682071add78,29,34),(0x11f99a0f14e45b5b0,29,35),(0x137d13976e45a9eb8,29,36),(0xf92e0ac269380f8c,29,46),(0x1db18bbabb967a3c,29,47),(0x89b2f6a6bcaec9e6,29,49),(0xab1d7e040ebc62f0,31,36),(0x5a2982b5083bb9ce,32,50),(0x3af4e67574fb72870,34,34),(0x388df68f1bc13c630,34,35),(0xa68c0c7d1c1cd4e,34,43),(0x63ab0c838e64b22,34,44),(0x31a759284c7d68da2,34,48),(0xbe4d0d13a6b3c374,34,49),(0x13670d7062522ec,35,39),(0x331f975838c9df7fc,35,45),(0x1f1547c0ba5b8ef4c,36,47),(0x4ddc5f523c83cb61,37,48),(0x11b62acbd0e6641f,38,45),(0xb43957371d4d184,38,46),(0x41908e1f0abc93f3,38,48),(0x4931a827ebc4bc,39,43),(0x7982418335c6e3c,39,45),(0x189ac321b5866dea,39,46),(0x77daf9e16a3f361,39,47),(0x89ff5ae57bac142,41,46),(0xcb322f3b22a86ea,42,46),(0x59a89024fdf0b,43,46),(0x225ea805de91d0883,44,50),(0xd9adfaa6dfa8ff5d,45,45),(0x18481de6f02e163fe,45,46),(0x83d4c07b111f8597,45,50),(0x138bc73097450f78f,46,47),(0x1ddd2d2bb4e019e4a,46,49),(0x3a2bbfb779bc8a71,47,47),(0x21da371355e8b7be0,48,49),(0x592d87d7cf2c2440,49,49)]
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
theorem conclusion : AffineWireTree.Solves t752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N752

namespace W113Vega13.C04.N753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27bb09c1bc,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013002]⟩,⟨2,0x14a592e530,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013002]⟩,⟨2,0x7155810b0,0x1110012001111,[.raw 2 0x15f7f55 12 0x12e020c0207020308013202]⟩,⟨2,0x17d279fa38,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040130020c04]⟩,⟨2,0x822deaaea0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205320531052f0a2e021c02180216040e14070f13]⟩,⟨2,0x9e02dc4ac,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020131020a020706]⟩,⟨2,0x2bc3d966e2,0x110210001110,[.raw 2 0x35f7f57 10 0x12f020132020c020006]⟩,⟨2,0x2353a3ed96,0x110110001120,[.raw 2 0x35d7f5f 23 0x12f0205310a300a2e052c0a22021d061902161e0c1413]⟩,⟨2,0x43455407b0,0x111001020011,[.raw 2 0x357dff5 10 0x131020a04012c020704]⟩,⟨2,0x3b97807084,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13202012e020c0207020308]⟩,⟨2,0x3c0ce61108,0x1102111000,[.raw 2 0x3f5f57f 10 0x13002012e020c020706]⟩,⟨2,0x7777aa478,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040131020704]⟩,⟨2,0x27fee8f3c8,0x101001020011,[.raw 2 0x377dff5 10 0x13102012c020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t753.length) := [(0x6ba3ba00ae0,0,36),(0x1c27845bb90,3,28),(0x6af5b0c73d8,3,34),(0x3871d4aae0,3,38),(0x128fdfc7700,3,44),(0x35a8c36380c,3,49),(0x13918e7ddb0,7,22),(0xbb305a3ac0,7,37),(0x10cb96ee3f0,7,45),(0x6a215f3cfd8,9,35),(0x7db7d4e8d0,10,13),(0x97de92ba00,10,18),(0xe24f7caf10,10,28),(0x6fc30508c4,10,37),(0x242f1da9b8,11,44),(0x2e06ffe9de8,11,45),(0x6f1ed63fe8,12,13),(0x61ec4bd40f0,12,35),(0x1d8a7d544f0,12,45),(0x89619e2268,12,46),(0x904bb4f1960,12,49),(0x30e1601ca0,13,13),(0x29b8196948,13,22),(0x1ee93635c58,13,36),(0x16d25e7bb0,13,46),(0x16b57876e0,13,47),(0x807d83c2a8,14,22),(0x4c2eb6de2c,14,45),(0x28d762f868,14,46),(0x120e3bd18,15,15),(0x21ab203830,15,36),(0xbc8a232a34,15,44),(0x346516a104,15,45),(0xe6c042ae58,16,46),(0x3fd61621c6,16,47),(0x5755ff64a8,16,49),(0x2818651040,18,35),(0x30681dc688,18,46),(0x703b7de1a4,20,47),(0xcd2d59d28,22,22),(0x543000f9b8,22,35),(0x22e14f61a0,22,37),(0x2ac1aaff00,22,47),(0x6610501c18,22,50),(0x17bd8e0d030,24,36),(0xd28de80c0,24,37),(0x54cc5e898,24,39),(0x47d0e61488,25,34),(0x3fd61621c6,25,47),(0x21ac5edccb8,28,36),(0x19d3e48d258,29,34),(0x126dcac7430,29,35),(0x150c2025f8,29,36),(0x104884b0540,29,46),(0x34f2911366,29,47),(0x618de4cafc,29,49),(0x2ac1aaff00,30,47),(0xb01194036a,31,47),(0x7b33b3fa778,34,34),(0x36a6ce1e338,34,35),(0x18895b7ef70,34,36),(0x3df7cc277e8,34,48),(0x1b88b8d8bb0,34,49),(0x15bfc209b18,35,45),(0x12d547a59b8,36,47),(0x1764c4340b8,37,46),(0xb37ec7683e,37,50),(0x86dff7328,39,46),(0x613a68014,39,49),(0xc9647a7d7,41,47),(0xf5efa8240,42,46),(0x1c7048dc2,43,49),(0xc3cfc1873c,44,44),(0xbb9618b2a6,45,46),(0x1ca68df87ff,46,47),(0x1b6e86e1054,46,49),(0x1324ca7561e,48,49),(0xcb05fd5a22,49,49),(0x246491b8398,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N753

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve753 : AffineWireTree.Solves t753 goal := N753.conclusion
theorem solve752 : AffineWireTree.Solves t752 goal := N752.conclusion
theorem solve751 : AffineWireTree.Solves t751 goal := AffineWireTree.combine t751 l751 goal solve752 solve753
theorem solve750 : AffineWireTree.Solves t750 goal := N750.conclusion
theorem solve749 : AffineWireTree.Solves t749 goal := N749.conclusion
theorem solve748 : AffineWireTree.Solves t748 goal := AffineWireTree.combine t748 l748 goal solve749 solve750
theorem solve747 : AffineWireTree.Solves t747 goal := N747.conclusion
theorem solve746 : AffineWireTree.Solves t746 goal := AffineWireTree.combine t746 l746 goal solve747 solve748
theorem solve745 : AffineWireTree.Solves t745 goal := N745.conclusion
theorem solve744 : AffineWireTree.Solves t744 goal := N744.conclusion
theorem solve743 : AffineWireTree.Solves t743 goal := AffineWireTree.combine t743 l743 goal solve744 solve745
theorem solve742 : AffineWireTree.Solves t742 goal := N742.conclusion
theorem solve741 : AffineWireTree.Solves t741 goal := N741.conclusion
theorem solve740 : AffineWireTree.Solves t740 goal := N740.conclusion
theorem solve739 : AffineWireTree.Solves t739 goal := N739.conclusion
theorem solve738 : AffineWireTree.Solves t738 goal := AffineWireTree.combine t738 l738 goal solve739 solve740
theorem solve737 : AffineWireTree.Solves t737 goal := AffineWireTree.combine t737 l737 goal solve738 solve741
theorem solve736 : AffineWireTree.Solves t736 goal := AffineWireTree.combine t736 l736 goal solve737 solve742
theorem solve735 : AffineWireTree.Solves t735 goal := AffineWireTree.combine t735 l735 goal solve736 solve743
theorem solve734 : AffineWireTree.Solves t734 goal := AffineWireTree.combine t734 l734 goal solve735 solve746
theorem solve733 : AffineWireTree.Solves t733 goal := AffineWireTree.combine t733 l733 goal solve734 solve751
theorem solve732 : AffineWireTree.Solves t732 goal := N732.conclusion
theorem solve731 : AffineWireTree.Solves t731 goal := N731.conclusion
theorem solve730 : AffineWireTree.Solves t730 goal := AffineWireTree.combine t730 l730 goal solve731 solve732
theorem solve729 : AffineWireTree.Solves t729 goal := N729.conclusion
theorem solve728 : AffineWireTree.Solves t728 goal := N728.conclusion
theorem solve727 : AffineWireTree.Solves t727 goal := AffineWireTree.combine t727 l727 goal solve728 solve729
theorem solve726 : AffineWireTree.Solves t726 goal := N726.conclusion
theorem solve725 : AffineWireTree.Solves t725 goal := N725.conclusion
theorem solve724 : AffineWireTree.Solves t724 goal := N724.conclusion
theorem solve723 : AffineWireTree.Solves t723 goal := AffineWireTree.combine t723 l723 goal solve724 solve725
theorem solve722 : AffineWireTree.Solves t722 goal := AffineWireTree.combine t722 l722 goal solve723 solve726
theorem solve721 : AffineWireTree.Solves t721 goal := N721.conclusion
theorem solve720 : AffineWireTree.Solves t720 goal := N720.conclusion
theorem solve719 : AffineWireTree.Solves t719 goal := N719.conclusion
theorem solve718 : AffineWireTree.Solves t718 goal := AffineWireTree.combine t718 l718 goal solve719 solve720
theorem solve717 : AffineWireTree.Solves t717 goal := AffineWireTree.combine t717 l717 goal solve718 solve721
theorem solve716 : AffineWireTree.Solves t716 goal := AffineWireTree.combine t716 l716 goal solve717 solve722
theorem solve715 : AffineWireTree.Solves t715 goal := N715.conclusion
theorem solve714 : AffineWireTree.Solves t714 goal := AffineWireTree.combine t714 l714 goal solve715 solve716
theorem solve713 : AffineWireTree.Solves t713 goal := N713.conclusion
theorem solve712 : AffineWireTree.Solves t712 goal := AffineWireTree.combine t712 l712 goal solve713 solve714
theorem solve711 : AffineWireTree.Solves t711 goal := AffineWireTree.combine t711 l711 goal solve712 solve727
theorem solve710 : AffineWireTree.Solves t710 goal := AffineWireTree.combine t710 l710 goal solve711 solve730
theorem solve709 : AffineWireTree.Solves t709 goal := N709.conclusion
theorem solve708 : AffineWireTree.Solves t708 goal := N708.conclusion
theorem solve707 : AffineWireTree.Solves t707 goal := AffineWireTree.combine t707 l707 goal solve708 solve709
theorem solve706 : AffineWireTree.Solves t706 goal := N706.conclusion
theorem solve705 : AffineWireTree.Solves t705 goal := AffineWireTree.combine t705 l705 goal solve706 solve707
theorem solve704 : AffineWireTree.Solves t704 goal := AffineWireTree.combine t704 l704 goal solve705 solve710
theorem solve703 : AffineWireTree.Solves t703 goal := N703.conclusion
theorem solve702 : AffineWireTree.Solves t702 goal := N702.conclusion
theorem solve701 : AffineWireTree.Solves t701 goal := AffineWireTree.combine t701 l701 goal solve702 solve703
theorem solve700 : AffineWireTree.Solves t700 goal := N700.conclusion
theorem solve699 : AffineWireTree.Solves t699 goal := N699.conclusion
theorem solve698 : AffineWireTree.Solves t698 goal := AffineWireTree.combine t698 l698 goal solve699 solve700
theorem solve697 : AffineWireTree.Solves t697 goal := AffineWireTree.combine t697 l697 goal solve698 solve701
theorem solve696 : AffineWireTree.Solves t696 goal := N696.conclusion
theorem solve695 : AffineWireTree.Solves t695 goal := N695.conclusion
theorem solve694 : AffineWireTree.Solves t694 goal := N694.conclusion
theorem solve693 : AffineWireTree.Solves t693 goal := AffineWireTree.combine t693 l693 goal solve694 solve695
theorem solve692 : AffineWireTree.Solves t692 goal := N692.conclusion
theorem solve691 : AffineWireTree.Solves t691 goal := AffineWireTree.combine t691 l691 goal solve692 solve693
theorem solve690 : AffineWireTree.Solves t690 goal := N690.conclusion
theorem solve689 : AffineWireTree.Solves t689 goal := AffineWireTree.combine t689 l689 goal solve690 solve691
theorem solve688 : AffineWireTree.Solves t688 goal := N688.conclusion
theorem solve687 : AffineWireTree.Solves t687 goal := AffineWireTree.combine t687 l687 goal solve688 solve689
theorem solve686 : AffineWireTree.Solves t686 goal := N686.conclusion
theorem solve685 : AffineWireTree.Solves t685 goal := AffineWireTree.combine t685 l685 goal solve686 solve687
theorem solve684 : AffineWireTree.Solves t684 goal := N684.conclusion
theorem solve683 : AffineWireTree.Solves t683 goal := AffineWireTree.combine t683 l683 goal solve684 solve685
theorem solve682 : AffineWireTree.Solves t682 goal := N682.conclusion
theorem solve681 : AffineWireTree.Solves t681 goal := N681.conclusion
theorem solve680 : AffineWireTree.Solves t680 goal := AffineWireTree.combine t680 l680 goal solve681 solve682
theorem solve679 : AffineWireTree.Solves t679 goal := AffineWireTree.combine t679 l679 goal solve680 solve683
theorem solve678 : AffineWireTree.Solves t678 goal := N678.conclusion
theorem solve677 : AffineWireTree.Solves t677 goal := AffineWireTree.combine t677 l677 goal solve678 solve679
theorem solve676 : AffineWireTree.Solves t676 goal := AffineWireTree.combine t676 l676 goal solve677 solve696
theorem solve675 : AffineWireTree.Solves t675 goal := N675.conclusion
theorem solve674 : AffineWireTree.Solves t674 goal := N674.conclusion
theorem solve673 : AffineWireTree.Solves t673 goal := AffineWireTree.combine t673 l673 goal solve674 solve675
theorem solve672 : AffineWireTree.Solves t672 goal := N672.conclusion
theorem solve671 : AffineWireTree.Solves t671 goal := AffineWireTree.combine t671 l671 goal solve672 solve673
theorem solve670 : AffineWireTree.Solves t670 goal := N670.conclusion
theorem solve669 : AffineWireTree.Solves t669 goal := AffineWireTree.combine t669 l669 goal solve670 solve671
theorem solve668 : AffineWireTree.Solves t668 goal := N668.conclusion
theorem solve667 : AffineWireTree.Solves t667 goal := N667.conclusion
theorem solve666 : AffineWireTree.Solves t666 goal := AffineWireTree.combine t666 l666 goal solve667 solve668
theorem solve665 : AffineWireTree.Solves t665 goal := AffineWireTree.combine t665 l665 goal solve666 solve669
theorem solve664 : AffineWireTree.Solves t664 goal := N664.conclusion
theorem solve663 : AffineWireTree.Solves t663 goal := AffineWireTree.combine t663 l663 goal solve664 solve665
theorem solve662 : AffineWireTree.Solves t662 goal := N662.conclusion
theorem solve661 : AffineWireTree.Solves t661 goal := AffineWireTree.combine t661 l661 goal solve662 solve663
theorem solve660 : AffineWireTree.Solves t660 goal := AffineWireTree.combine t660 l660 goal solve661 solve676
theorem solve659 : AffineWireTree.Solves t659 goal := AffineWireTree.combine t659 l659 goal solve660 solve697
theorem solve658 : AffineWireTree.Solves t658 goal := AffineWireTree.combine t658 l658 goal solve659 solve704
theorem solve657 : AffineWireTree.Solves t657 goal := AffineWireTree.combine t657 l657 goal solve658 solve733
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v656 : Valid t656 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 5048 (by decide))
    have e656 : evalLinear l656 x = signedMass w 3470 := eval_mask w 3470 l656 (by decide +kernel)
    have v657 : Valid t657 x := by
      refine push_valid 38 t656 ⟨l656, false⟩ x v656 ?_
      change 0 ≤ evalLinear l656 x
      rw [e656]
      exact hpos 3470 (by decide)
    exact solve657 x (fun j => hw.nonneg _) (weights_mass w hw) v657
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
