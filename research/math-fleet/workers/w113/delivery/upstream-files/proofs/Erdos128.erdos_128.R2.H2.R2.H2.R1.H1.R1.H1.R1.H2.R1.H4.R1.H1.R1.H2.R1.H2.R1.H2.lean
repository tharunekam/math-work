import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t299 := AffineClosure.negative t3 l3
def l299 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t397 := AffineClosure.negative t299 l299
def l397 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t398 := AffineClosure.positive t397 l397
def l398 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t500 := AffineClosure.negative t398 l398
def l500 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t501 := AffineClosure.positive t500 l500
def l501 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t502 := AffineClosure.positive t501 l501
def l502 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t503 := AffineClosure.positive t502 l502
def l503 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t504 := AffineClosure.positive t503 l503
def l504 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t505 := AffineClosure.positive t504 l504
def t506 := AffineClosure.negative t504 l504
def l506 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t507 := AffineClosure.positive t506 l506
def t508 := AffineClosure.negative t506 l506
def l508 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t509 := AffineClosure.positive t508 l508
def t510 := AffineClosure.negative t508 l508
def t511 := AffineClosure.negative t503 l503
def l511 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t512 := AffineClosure.positive t511 l511
def l512 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t513 := AffineClosure.positive t512 l512
def l513 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t514 := AffineClosure.positive t513 l513
def t515 := AffineClosure.negative t513 l513
def t516 := AffineClosure.negative t512 l512
def l516 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t517 := AffineClosure.positive t516 l516
def l517 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t518 := AffineClosure.positive t517 l517
def t519 := AffineClosure.negative t517 l517
def t520 := AffineClosure.negative t516 l516
def t521 := AffineClosure.negative t511 l511
def t522 := AffineClosure.negative t502 l502
def l522 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t523 := AffineClosure.positive t522 l522
def l523 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t524 := AffineClosure.positive t523 l523
def l524 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t525 := AffineClosure.positive t524 l524
def l525 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t526 := AffineClosure.positive t525 l525
def t527 := AffineClosure.negative t525 l525
def t528 := AffineClosure.negative t524 l524
def l528 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t529 := AffineClosure.positive t528 l528
def l529 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t530 := AffineClosure.positive t529 l529
def t531 := AffineClosure.negative t529 l529
def t532 := AffineClosure.negative t528 l528
def t533 := AffineClosure.negative t523 l523
def l533 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t534 := AffineClosure.positive t533 l533
def l534 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t535 := AffineClosure.positive t534 l534
def t536 := AffineClosure.negative t534 l534
def t537 := AffineClosure.negative t533 l533
def l537 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t538 := AffineClosure.positive t537 l537
def t539 := AffineClosure.negative t537 l537
def l539 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t540 := AffineClosure.positive t539 l539
def t541 := AffineClosure.negative t539 l539
def t542 := AffineClosure.negative t522 l522
def l542 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t543 := AffineClosure.positive t542 l542
def t544 := AffineClosure.negative t542 l542
def t545 := AffineClosure.negative t501 l501
def l545 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t546 := AffineClosure.positive t545 l545
def t547 := AffineClosure.negative t545 l545
def t548 := AffineClosure.negative t500 l500
def l548 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t549 := AffineClosure.positive t548 l548
def l549 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t550 := AffineClosure.positive t549 l549
def l550 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,-1,1,-1,1]
def t551 := AffineClosure.positive t550 l550
def l551 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t552 := AffineClosure.positive t551 l551
def t553 := AffineClosure.negative t551 l551
def l553 : Linear 13 := ![-1,1,-1,1,-1,-1,1,1,-1,1,1,1,1]
def t554 := AffineClosure.positive t553 l553
def t555 := AffineClosure.negative t553 l553
def l555 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t556 := AffineClosure.positive t555 l555
def t557 := AffineClosure.negative t555 l555
def t558 := AffineClosure.negative t550 l550
def l558 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t559 := AffineClosure.positive t558 l558
def l559 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t560 := AffineClosure.positive t559 l559
def t561 := AffineClosure.negative t559 l559
def t562 := AffineClosure.negative t558 l558
def l562 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t563 := AffineClosure.positive t562 l562
def t564 := AffineClosure.negative t562 l562
def l564 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t565 := AffineClosure.positive t564 l564
def l565 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t566 := AffineClosure.positive t565 l565
def t567 := AffineClosure.negative t565 l565
def l567 : Linear 13 := ![-1,-1,1,-1,-1,1,1,-1,1,-1,-1,1,-1]
def t568 := AffineClosure.positive t567 l567
def t569 := AffineClosure.negative t567 l567
def t570 := AffineClosure.negative t564 l564
def t571 := AffineClosure.negative t549 l549
def l571 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t572 := AffineClosure.positive t571 l571
def l572 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t573 := AffineClosure.positive t572 l572
def t574 := AffineClosure.negative t572 l572
def t575 := AffineClosure.negative t571 l571
def l575 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t576 := AffineClosure.positive t575 l575
def t577 := AffineClosure.negative t575 l575
def t578 := AffineClosure.negative t548 l548
def l578 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t579 := AffineClosure.positive t578 l578
def t580 := AffineClosure.negative t578 l578
def l580 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t581 := AffineClosure.positive t580 l580
def t582 := AffineClosure.negative t580 l580
end W113Vega13.C04

namespace W113Vega13.C04.N505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4e51e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x4ec11,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370207020006]⟩,⟨2,0x2c177,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,35838,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020004]⟩,⟨2,26699,0x1001010101120,[.raw 2 0x1f7775f 12 0x13302220401370224020006]⟩,⟨2,53956,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,59532,0x110101010021,[.raw 2 0x35dddfd 12 0x13702240200060133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t505.length) := [(25347,0,0),(50710,0,1),(50922,0,2),(50781,0,3),(50558,0,4),(50717,0,5),(50697,0,6),(0x4a44f,0,7),(50585,0,8),(50625,0,9),(0x7a318,0,10),(50635,0,11),(50771,0,12),(82089,0,15),(0x58b25,0,31),(0x21669c,0,50),(0x239548,0,54),(0xf2a75,0,55),(25360,1,1),(51128,1,2),(50849,1,3),(50468,1,4),(50716,1,5),(50687,1,6),(50682,1,7),(50454,1,8),(50522,1,9),(50806,1,10),(50591,1,11),(50907,1,12),(25736,2,2),(50871,2,3),(49867,2,4),(51200,2,5),(50886,2,6),(51614,2,7),(50130,2,8),(50251,2,9),(51507,2,10),(49558,2,11),(50467,2,12),(25338,3,3),(50341,3,4),(51014,3,5),(50694,3,6),(51210,3,7),(50632,3,8),(50640,3,9),(50904,3,10),(0x269470,3,11),(50393,3,12),(0x4c129,3,14),(0x59465,3,15),(0x1e83b,3,22),(0x4a1de0,3,35),(0x3233e7,3,44),(0x169d83,3,49),(25646,4,4),(50519,4,5),(50519,4,6),(50298,4,7),(51345,4,8),(51165,4,9),(50047,4,10),(51336,4,11),(50457,4,12),(25310,5,5),(50758,5,6),(50614,5,7),(50297,5,8),(50426,5,9),(50912,5,10),(50621,5,11),(51080,5,12),(25283,6,6),(50785,6,7),(50705,6,8),(50737,6,9),(50596,6,10),(50735,6,11),(50654,6,12),(25289,7,7),(50025,7,8),(50263,7,9),(51048,7,10),(50643,7,11),(51367,7,12),(0x4e1f5,7,36),(0x1ee403,7,50),(25463,8,8),(50915,8,9),(50335,8,10),(51344,8,11),(51029,8,12),(0x28713a,8,35),(25425,9,9),(50461,9,10),(51162,9,11),(50848,9,12),(25449,10,10),(50413,10,11),(50737,10,12),(0x1cb53e,10,53),(25453,11,11),(50256,11,12),(24980,12,12),(0x6386f0,12,35),(0x4fe37,13,53),(0x5faa9,14,49),(0xcb2eb,14,50),(0x1aab6,15,35),(79,15,43),(97915,16,35),(0x245dc,18,54),(0x217f3,19,35),(0x3217d,20,35),(0x5a93e,22,53),(0x3caa0,22,54),(0x41f51,23,35),(0x37aa2,23,53),(0x25665,25,28),(79686,25,31),(31077,25,50),(2211,25,53),(0x325e1,25,55),(6678,27,50),(5913,31,31),(0x1c5fb3,31,36),(11648,31,43),(0xc1e77,31,50),(0x7ef91,31,53),(0x5fe8a,31,54),(0x5baa7,32,50),(0xbe34e,34,40),(50729,34,43),(0xa9fd5,34,47),(0x8006f,34,54),(0x57ef5,35,36),(3254,35,41),(0x1b2df4,35,49),(0x23ab8e,35,53),(0x1ca101,36,40),(0x1a809f,36,47),(0xbf9d5,36,52),(0x32ba70,36,53),(0x1f2505,36,54),(0x14877e,36,55),(30395,37,53),(0xc8816,37,54),(2373,40,50),(48968,42,54),(33938,43,45),(12606,43,52),(0x5e056,44,44),(20187,44,52),(0x78005,45,45),(0xc5217,45,50),(0xbad8c,45,52),(33020,45,54),(0x14916d,48,49),(0x2b294,48,50),(0x7615d,49,49),(0x18b305,49,52),(0x14a243,49,55),(0xb0a5a,50,50),(0x11c43a,50,55),(0x51604,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1044,![3,10,-22,-19,-6,19,-1,33,20,11,2,-24,-40]),(508,![4,6,-34,6,30,-12,31,-1,-13,-10,40,-26,14]),(42927,![0,0,1,-1,-1,0,0,-4,0,3,1,-3,0]),(2357,![6,11,40,13,-32,12,2,23,-25,-18,23,-28,4]),(0x211bb,![3,1,-1,-4,-2,0,2,2,-3,2,-4,0,4])]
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
theorem conclusion : AffineWireTree.Solves t505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N505

namespace W113Vega13.C04.N507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xf75bcb7d3c4489e7dc8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x5fa9efd407f71f1ba08,0x1001010121001,[.raw 2 0x1f7777d 23 0x138020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0xd6eabf5b15fa06f4694,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x88b448d8016fe52c25e,0x10100121100,[.raw 2 0x3ddf75f 28 0x13602783519333232193001260a21121f26190811140e120d01d717]⟩,⟨2,0x8ec20dcda0751c1756c,0x10100111200,[.raw 2 0x3ddf57f 35 0x1360201af387d377d35643302c5324b300d2b032a321b0a190a18141201f00e04bf1b]⟩,⟨2,0x16e9a58efcde00841e2,0x1001100211000,[.raw 2 0x1f5fd7f 17 0x13102052d0a242823041f041b020d0f0d]⟩,⟨2,0x374c3bd6b90944bc6b4,0x1001010211001,[.raw 2 0x1f77d7d 13 0x138021932012b012a320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t507.length) := [(0x3cca467945317e2f2298,3,13),(0x301214e824cfd2f0fc48,3,16),(0x7bd5250169222807a00,7,29),(0x16f02727cd743febb00,7,42),(0x571fc20976de549ea700,7,55),(0x26e0c070b693a984d10,13,31),(0x77b42dc3e99bfe6d118,13,36),(0x3684b5cddceb37165f24,13,49),(0x25afb5b216ae814fd91c,13,50),(0x28798adabf8632337a,14,45),(0xda72b7f528aabfdffd8,14,49),(0x133872eadc02032952,15,43),(0x7a3ddedb8e86fe8eb4,16,43),(0x122fc43f5ef118104e8,16,50),(0x1156086009d5243721c,16,51),(0x1081f43dabc602c3f0cc,17,50),(0x82a51c7c310c7808a6,18,43),(0x57fb238112399926eb2,18,45),(0x1129fcf770264e6287d4,18,50),(0xaeb825d75f559c831d4,18,53),(0x48acf6b96494bd78ed6,19,53),(0x111b7b68b4f5003ec0,21,45),(0x21e83deecb2c1d81ae2a,22,49),(0x9058f8b48d182f56cf0,22,53),(0x4cf15e19e82ab57567e,22,54),(0x118a6a13dae34109c2c,23,50),(0xcfaae5a8c45387a7d5c,24,34),(0x1d46ef8c809b0a45e038,24,35),(0x10405b3c37f71dcc64,24,43),(0x1272d35590195b1830,25,27),(0x380cc59333c88346ec,25,34),(0xc7cd5778bb34530523c,25,36),(0x83ee19b2b2443bdcce,25,43),(0x139baa160b395e2d3d92,25,47),(0x5c90a830f88fff81bc,25,50),(0x102d74fccff2a646f07e,25,53),(0xbc28cbd870e1474ccc,25,55),(0x2884388253fc342de164,26,36),(0x6b93b73de69884ed3e,26,43),(0x4b889a0fa96f72502b8,26,50),(0x147a77f0b1534f9ac54,27,27),(0x10eafa5406e848ad5a8,27,29),(0xf3e2929c83f9b75e264,27,34),(0x121900f608de15a1cd72,27,47),(0x17ed45c97df5d3d28952,28,45),(0x39ef7fdc0c8df04ad52,28,53),(0x11d5040d1117f985128,29,29),(0x5a16cb34cbe0b6f0798,29,45),(0x7155d580c352c728730,29,53),(0x349abe66090ecea1a84,29,54),(0x3d50804f44777e96a2c,31,31),(0x1ae37e7433e9ffdf10c0,31,35),(0x39ad1fd5d9ffb4d2633c,31,36),(0x25225e90bd88b99b674e,31,50),(0xba4a17aac0307d8fe46,31,53),(0x1c1e643f641e439daa82,31,54),(0x39de9066848688d8be,32,43),(0x152efdcfc79f14f359d0,32,49),(0x1326e39556fa268e5268,33,54),(0x350060de61a33e6f934,34,43),(0x62628fb7df8268409076,34,46),(0x21062bc528d6a96cd822,34,47),(0xe3312c63bb8e62d0af6,34,56),(0x22c4ac03d290bb8025e,35,43),(0x1a256636dd5fe96074a,38,49),(0x1385d4156e96aa2d6c2,39,45),(0x17de6cd88a50c21b27d,39,50),(0x67e6e1e3f3cda9ed7,41,43),(0xe3707944812e76afd6,41,56),(0x5e6754c07ebf7d6946,42,45),(0x10b08d609e641cc5161,42,47),(0xd099f6eed0c89b63e4,43,45),(0xe0f441aadaeaaf12d9,43,49),(0x202de3da959e3a02a6a5,44,44),(0x45f0f1a9be6e4ae7e322,44,49),(0x240590ab1d70f82ac6e6,45,47),(0xaeb126979c49143614c,47,47),(0x2d6e5af05c2cce593920,49,49),(0x64c3bb3870a44bcb0706,50,50),(0xc1732c62da7f2f5adb9,50,51),(0x253c85317ac0fa62f423,50,53),(0x21eb81503268530bcda,53,55),(0x186686aac43f2c671d8c,54,54),(0xe8e8cc0dbfb302b58e9,55,56),(0x1bfcc53b9ab856078330,56,56)]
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
theorem conclusion : AffineWireTree.Solves t507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N507

namespace W113Vega13.C04.N509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x385a2,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020539052d041f021d0219020e0a0d]⟩,⟨2,19706,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020138020004]⟩,⟨2,0x1f397,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,68288,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004013802]⟩,⟨2,0x2cc76,0x10100121100,[.raw 2 0x3ddf75f 28 0x13602783519333232193001260a21121f26190811140e120d01d717]⟩,⟨2,75304,0x10100111200,[.raw 2 0x3ddf57f 27 0x136022d372d35053405333232232f022b041b02190412380e6917]⟩,⟨2,61830,0x1001010111021,[.raw 2 0x1f7757d 21 0x5360a3505320531021f041904160a030f11013802]⟩,⟨2,0x316a6,0x110101000120,[.raw 2 0x35ddfdf 21 0x1380205360a3505320531021f041904160a030f11]⟩,⟨2,25519,0x1110010200111,[.raw 2 0x15f7fd5 14 0x138013701350223020a0a012f02]⟩,⟨2,4820,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13801370135020a08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t509.length) := [(4310,0,0),(9010,0,1),(8765,0,2),(8417,0,3),(8133,0,4),(8503,0,5),(8557,0,6),(8077,0,7),(6621,0,8),(7298,0,9),(8380,0,10),(7888,0,11),(8281,0,12),(0x5f5ed,0,55),(0x1c97d,0,57),(3819,1,1),(7583,1,2),(7739,1,3),(8167,1,4),(9017,1,5),(8621,1,6),(8281,1,7),(8053,1,8),(8212,1,9),(8020,1,10),(8286,1,11),(7801,1,12),(3757,2,2),(8180,2,3),(8386,2,4),(8704,2,5),(8454,2,6),(8226,2,7),(8034,2,8),(8177,2,9),(8309,2,10),(8345,2,11),(8232,2,12),(0x11068e,3,3),(8174,3,4),(8357,3,5),(8204,3,6),(8650,3,7),(8956,3,8),(8964,3,9),(7857,3,10),(7765,3,11),(7074,3,12),(0x1000719,3,35),(0xc6714d,3,36),(0x42f9d6,3,53),(0x57e5fd,3,54),(0x79547,3,55),(4137,4,4),(8299,4,5),(8140,4,6),(8460,4,7),(7769,4,8),(8299,4,9),(8421,4,10),(7861,4,11),(8018,4,12),(3836,5,5),(8469,5,6),(7676,5,7),(7645,5,8),(7129,5,9),(8171,5,10),(8024,5,11),(8496,5,12),(4333,6,6),(8350,6,7),(7241,6,8),(7649,6,9),(8203,6,10),(7873,6,11),(8072,6,12),(4109,7,7),(8008,7,8),(7811,7,9),(8471,7,10),(8079,7,11),(8608,7,12),(0xca07e,7,35),(0x19d077,7,50),(4473,8,8),(8871,8,9),(8235,8,10),(8886,8,11),(8912,8,12),(4066,9,9),(8384,9,10),(8500,9,11),(9077,9,12),(4152,10,10),(7806,10,11),(7753,10,12),(0x1786f2,10,54),(4137,11,11),(7831,11,12),(3528,12,12),(0x32d44,13,34),(0x3ac1a,13,49),(8899,13,50),(58655,13,54),(0x55cee,13,55),(0xac94d,14,49),(29200,14,50),(19812,14,55),(63447,14,57),(58381,18,53),(0x3cd9d,22,35),(0x3046b,22,53),(0x368c5,22,57),(18944,23,53),(64616,23,54),(0x336cd,25,53),(0x89332,28,49),(0x7fc5a,28,53),(97615,28,57),(0x198db,29,49),(19684,31,50),(0x4536a,31,53),(39874,31,55),(0x6f1f2,31,57),(0x590c63,34,45),(0x531fc,34,52),(0xf3ada,35,35),(0x4a8d60,35,47),(0x739ff,35,51),(0x3e7395,35,53),(0x10ddf8,35,57),(39406,36,43),(0x23bc57,36,47),(0xb7bb0,36,50),(0x2c3f6,37,50),(0x228d6,37,53),(0x29fb7,40,57),(352,43,43),(3404,43,45),(22652,43,57),(22733,45,45),(4572,45,47),(0x70fa6,47,54),(0x81eef,48,49),(0x1616a3,48,50),(0xee5e8,48,54),(0x18981,48,55),(0x52a96,49,49),(0x1b0145,49,51),(0x17e800,49,52),(62593,49,54),(0x6cdde,50,50),(0x4b92a,50,51),(0xd47c7,50,53),(0xe0c43,50,56),(0x83ef8,51,53),(75264,51,54),(14192,52,54),(0x67678,52,55),(0xec26e,53,53),(0xae386,54,57),(35145,55,55),(0x3d9f7,55,57),(0xa7864,56,57),(89664,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(861,![15,-15,-2,-39,-3,19,3,15,18,25,-13,-12,-40]),(13,![13,-40,-22,20,37,-4,23,39,-13,7,37,-23,7]),(1582,![4,0,24,-4,20,-3,-40,-17,-6,11,22,-19,-5]),(828,![30,20,14,-9,2,16,20,-2,-40,-27,-1,-14,-10]),(550,![25,2,1,-12,23,-40,14,-17,39,-28,-6,-10,0])]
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
theorem conclusion : AffineWireTree.Solves t509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N509

namespace W113Vega13.C04.N510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x162584353e029c9fc,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004013802]⟩,⟨2,0xe744d434b5863f0ec,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x158c9e4311ad59ede,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020138020004]⟩,⟨2,0xbee23af766e8df286,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x2c46b65907aa06b0c,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020138020004]⟩,⟨2,0x628d24c93c2db8756,0x110100121100,[.raw 2 0x35df75f 10 0x136020b040139020704]⟩,⟨2,0x6306c2c7b273411dc,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13902013802220207020308]⟩,⟨2,0x432d6e80c56d21580,0x10100111200,[.raw 2 0x3ddf57f 27 0x136022d372d35053405333232232f022b041b02190412380e6917]⟩,⟨2,0x1586736355d1456d8,0x110110101120,[.raw 2 0x35d775f 12 0x13802220207020308013902]⟩,⟨2,0x34e6e08cfbdb35c20,0x110201000110,[.raw 2 0x35fdfd7 21 0x138020a3705360a350a2e021d021c041702161911]⟩,⟨2,0x386b315a67339ae2a,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t510.length) := [(0x90a7f1cb65e634352c,3,3),(0x36ee9cf70dfbf7eb90,3,15),(0x1305fc99f7dfd564a8,3,16),(0x26052756798e877430,3,44),(0xdfb0fd3f1fd21a418,3,57),(0x3cca85d77e4c512a0,7,29),(0xb8741d2a6ae043e4e,7,40),(0x4ce9a04ebe9d6d512e,7,47),(0x4f3380f0b980dae2,10,43),(0x18d7f2bdd32173254,12,53),(0x65255194d2c58652a,13,49),(0x207a28aa24cca48b4e,13,53),(0xc0100ae1b7f5f8ec,13,54),(0x45afcf390ed6bf558a,14,49),(0x1f53c557cce146ee0,14,50),(0x3441388f6a828ca3a,15,49),(0x3336e594b484fdc88,15,50),(0x12c72b49f1a421c02,15,53),(0x181b481454a13afa2c,15,54),(0x5d2417ef7fec8b4a,16,43),(0x1d7bb5977b8ac182d4,18,53),(0x15d35b820b8429c736,18,54),(0x1303acff46f14aaa6,22,49),(0x1438f04e5c182a7ccc,22,53),(0x1e0cf01e31d0bceba8,22,54),(0x1400b92ddd1bda8cd6,22,55),(0x66202b1324af224c8,22,57),(0x4cb8988b4c196b588,23,53),(0x1f952cb3a5c51e4c4,24,34),(0x19c110b8cb42f124d8,25,34),(0x1de362d56ef444c446,25,47),(0x2727b119f193c0898,25,55),(0x4b2ce32f180e2e67a,27,47),(0x353ba7c18075f20ba,28,45),(0x3eb726a25d48b2f02,28,54),(0x1252301ec0a70937e,28,55),(0x1973b76510f7584268,29,54),(0x242c59afafe88c180,29,55),(0xbaf1aebc308462e4,31,31),(0x28f73687313f0dabd0,31,35),(0x3b138e768f82b02600,31,36),(0x37d47680d0d244a,31,43),(0x10480c6defd4b4a8a2,31,50),(0xfc860f4f129d54e2,31,53),(0x15cb617ecc4739f7e,31,55),(0xdd288c4f2bbee65a2,32,50),(0x84aa43337057c2aca,32,53),(0x47933f633001a2b62,34,43),(0x3e43fb4cc93ff3db62,34,46),(0x17a900dd534dbe83b0,34,47),(0x5e097222fa8bdc9ea2,35,49),(0x2b6d6769e45b499d4c,35,51),(0x1676b324a4f1ecf036,35,57),(0x1dae8d816cce44ff0,36,43),(0x1d81799bef65a13188,36,57),(0x3b9b15e0d3c075dda,37,47),(0xe849ac083705555,38,52),(0x3895c1e5b060aeb7,38,53),(0x48bb9c1275dc6b84,39,53),(0x179323cdc6366962,41,47),(0x1adc6ea6c8299f58a,41,55),(0xcd4d322f336ec3a5,43,56),(0x66187ab47b869fdc6,44,50),(0x7e4e93538737be8da,45,47),(0x9d4401233374a075a,45,49),(0x143f62d4adb39182a5,45,50),(0x31b08afa7d1e8f01da,45,52),(0x3341b971ec35e799d,45,54),(0x64b941a5f38bf0bbf6,48,50),(0x830252d4e88a2da17,48,52),(0x842a9e1fd1b34a950b,49,49),(0x557a7322d2544d4cc,49,54),(0x30c45a3cc71c653271,50,50),(0x30eb90dc7b1f20d43c,50,51),(0x159987e4a4b77185cd,51,53),(0x1bc8495b7d76b8ae21,53,55),(0x2229e1dc23856b723d,53,57),(0x1a136fdd9953d10576,54,55),(0x31e61b540d7f0e0f74,54,57),(0xcfafd745a5a21cef5,55,55),(0x221e811310b7113d10,57,57)]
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
theorem conclusion : AffineWireTree.Solves t510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N510

namespace W113Vega13.C04.N514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xdab315046de5e125ee,0x1001200111000,[.raw 2 0x1f7f57f 23 0x131021937012b012a64243223141f141b0a0d32077d13]⟩,⟨2,0x2242062439728e18b1e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0xce2331744fd8a06454,0x1001010121001,[.raw 2 0x1f7777d 23 0x139020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x53e7345130dba3ac1a,0x1001010200111,[.raw 2 0x1f77fd5 13 0x1939012b012a19070132020a04]⟩,⟨2,0x23a0bae751fdc68120,0x1001100211000,[.raw 2 0x1f5fd7f 24 0x131021937012b012a642402ac23141f141b0a0d32077d13]⟩,⟨2,0xb57e3663c91a9d054c,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x274d14921c00ee71fe,0x110101211000,[.raw 2 0x35ddd7f 13 0x132020a041939012b012a1907]⟩,⟨2,0x12e5470aac3d7b82ba,0x1001010211001,[.raw 2 0x1f77d7d 13 0x139021932012b012a320a1909]⟩,⟨2,0x8088dcb5fb3fe9e22,0x1011010211001,[.raw 2 0x1d77d7d 13 0x139020a041932012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t514.length) := [(0x762204128a1c2e276e0,3,13),(0x4d5d28a67844dc8df00,3,16),(0x4e739fcb6574133efd4,7,31),(0x8f6cfbd67098f45b85c,10,13),(0x14a1f699f4fd088f70,10,15),(0xa9c364ecdc073730f0,10,22),(0x354fdb5958133c0c8bc,10,33),(0xb719b84ce0de7bc10,10,41),(0x49a414b42e4ff136f8,13,29),(0x6b68278ef7d1842d9ec,13,35),(0x38b6e4480f046db351e,13,49),(0xcdb9f5e551d71be964,13,50),(0x3e23685476532d1fe40,13,54),(0x3d5c03e6a784ad3770,15,22),(0x53819471eafd324484,15,29),(0x10db5567394abe73d30,15,36),(0xfe888685ba4de667c,16,43),(0xa3b7050d9d4a355250,16,50),(0x8a14c796cec4466398,16,57),(0x282ac4f8de83f916aa,18,50),(0x2b35b82c532e5a3557c,20,34),(0x8ff224e63e4b485884,20,35),(0x3402672fbe25978c12,22,43),(0x13f547e1b6112589f2a,22,46),(0x1684e4c509715f16cf0,22,57),(0x4a3c5550dc2ca05de0,23,36),(0x2ea61466a0ec0ab3790,24,34),(0x3a60813b21b8c4b5c5c,24,36),(0xde2e78a81fa5fb9184,25,34),(0x34b5170e3db54930c,25,43),(0x14f4b38676cb7daf3e,25,49),(0x51c8923b6780db3fa4c,26,36),(0x199fc797a6f611c7670,26,49),(0x1c4baea4ce4a1efcf84,27,34),(0x1757ed1204fb1c099a4,27,47),(0x13731fdc39d2e227f8,28,45),(0x5b02dadc987a037334,29,29),(0x1a223b843dbedd2adc,29,32),(0x1083773464e703e0a40,29,34),(0x2a6c954c799b6ea86,29,41),(0x2628d7d74423daa6dc,29,43),(0x2077ce68b2f5d677c24,29,45),(0x161e04f03611d959fc,30,36),(0x1382df0a1191d3ac968,31,36),(0x7ba27b874960c0ce0,31,43),(0x109cf783fdbb2122ecc,31,45),(0x43bc99fcd95db5301c8,32,36),(0x2ca1bebbd0c2c69202,32,39),(0xfee95a8b0212df68a2,32,49),(0x13b74391049ceb75f40,33,36),(0x6f69d15927229f4a,33,43),(0x332ec485710bcfbe4e0,33,50),(0xe7142db71c1c7e4fa,34,41),(0x795887dd9ee07f8288,35,38),(0x206a8f123f3d616388,35,39),(0x229fdc5dbc81d202a0,36,41),(0x42e2a6125f395440fe,36,43),(0x4a3c068f91846e5bbd,38,49),(0x22aed61be6b722964a,38,54),(0x1e0519aab5f344bac,38,56),(0x16755995f4f6b1964,39,43),(0x2b3c3c1fd0cff0137f,39,45),(0x28c7bc8eac33c4cbe,39,50),(0x2665fef007fc674fe7,41,47),(0x4ace637a151ae1f93a,41,57),(0x58f50c00fe3888603,42,45),(0x4b6169b1f5f70d2d1,42,47),(0x302f7aa3552f77f7,43,43),(0x1f7e014ea5d790bcd9,43,49),(0x9998d115118eb538e,43,50),(0x4d85df44c36c9a17f4,43,54),(0x344b88cbd95619b14f,43,56),(0x68ce46b3dc36b624ccf,44,49),(0xf829b5cb9df6204c01,45,47),(0x4345ef54e27f1b3a99,45,56),(0x38214d3807708ff137a,46,47),(0x115ba16d2278f7a75e5,47,47),(0x55125ce06ffaad5bec,49,49),(0x2f5acabfc98818aca39,50,50),(0x2840b8da57689fb1f61,50,53),(0x1b2965a4426a30ecff6,50,54),(0x4196fa6a71ea63b94b8,52,54),(0xdc26d5d10915110b7a,53,54)]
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
theorem conclusion : AffineWireTree.Solves t514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N514

namespace W113Vega13.C04.N515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x10b89341,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0x7718a47,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004013902]⟩,⟨2,0x5f61ed9,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020139020004]⟩,⟨2,0x41f41,0x1001012111001,[.raw 2 0x1f7757d 10 0x1380207020306013902]⟩,⟨2,0x4f947cf,0x1001200111000,[.raw 2 0x1f7f57f 23 0x131021937012b012a64243223141f141b0a0d32077d13]⟩,⟨2,0x1bd24b6,0x110102000110,[.raw 2 0x35dffd7 10 0x1390201380207020306]⟩,⟨2,0x4d4a9d1,0x110102001110,[.raw 2 0x35dff57 10 0x1390203040138020704]⟩,⟨2,0x3adbc81,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x1380201390207020306]⟩,⟨2,0x4779472,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380207040139020304]⟩,⟨2,0x26e31aa,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x49d7f8e,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020a04012c02]⟩,⟨2,0x2ba55dd,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t515.length) := [(0x252cc,0,0),(0x4aac8,0,1),(0x4a97a,0,2),(0x4a835,0,3),(0x4aac4,0,4),(0x4aab2,0,5),(0x4ace4,0,6),(0x4ac29,0,7),(0x4aac4,0,8),(0x4ab24,0,9),(0x4a620,0,10),(0x4ac30,0,11),(0x4a6f5,0,12),(0x2f7fbbb8,0,53),(0x255b2,1,1),(0x4aa48,1,2),(0x4aa9d,1,3),(0x4aa88,1,4),(0x4aaa2,1,5),(0x4aa6c,1,6),(0x4aa19,1,7),(0x4aa87,1,8),(0x4aa2b,1,9),(0x4aa6c,1,10),(0x4a9dc,1,11),(0x4aa87,1,12),(0x25351,2,2),(0x4a9a3,2,3),(0x4add2,2,4),(0x4a9cb,2,5),(0x4ab32,2,6),(0x4ab67,2,7),(0x4a968,2,8),(0x4a9c7,2,9),(0x4a78b,2,10),(0x4b026,2,11),(0x4aa4f,2,12),(0x1502b3731,3,3),(0x4aad5,3,4),(0x4abdc,3,5),(0x4aa99,3,6),(0x4ab56,3,7),(0x4aba8,3,8),(0x4aa1b,3,9),(0x12b36784e,3,10),(0x4abf3,3,11),(0x4a818,3,12),(0x5c86dfcd,3,53),(0x253d1,4,4),(0x4ab3e,4,5),(0x4aa0e,4,6),(0x4a9e9,4,7),(0x4ab82,4,8),(0x4ab20,4,9),(0x4ac72,4,10),(0x4a5a6,4,11),(0x4aa53,4,12),(0x4a0c6a32,4,49),(0x254c2,5,5),(0x4aade,5,6),(0x4aa89,5,7),(0x4a9a9,5,8),(0x4aa62,5,9),(0x4aa82,5,10),(0x4abbc,5,11),(0x4aafe,5,12),(0x25488,6,6),(0x4a9a0,6,7),(0x4aaea,6,8),(0x4aa1a,6,9),(0x4ac7c,6,10),(0x4a96c,6,11),(0x4abdf,6,12),(0x25526,7,7),(0x4aa91,7,8),(0x4aad6,7,9),(0xacebc86f,7,10),(0x4a943,7,11),(0x4ab9c,7,12),(0x357f585a,7,22),(0x934d7d23,7,34),(0x384867ee,7,49),(0x254d7,8,8),(0x4aa84,8,9),(0x4aa89,8,10),(0x4abd2,8,11),(0x4ab33,8,12),(0x2554a,9,9),(0x4aa80,9,10),(0x4ab8c,9,11),(0x4aab6,9,12),(0x79640be,9,35),(0x9facadf1,10,10),(0x4af49,10,11),(0x4a737,10,12),(0xe996868,10,22),(0xe40d689,10,25),(0x3170511e,10,35),(0x8859d97,10,47),(0x258e5493,10,52),(0xd0839ae6,10,53),(0x83db0b04,10,56),(0x2515f,11,11),(0x4ab6b,11,12),(0x253da,12,12),(0x48f96750,13,35),(0x3dc81e6,15,34),(0xa52d40a,15,47),(0xb7d4df4,15,50),(0x7678cb6,16,34),(0xfc051f6,22,34),(0x15b707b4,22,45),(0xa105592,22,52),(0x68f9759,22,53),(0xd6278ba,24,49),(0xd548329,25,49),(0x16faf6ac,28,35),(0xce0017f,28,36),(0x6c86de3,28,46),(0x3409b851,29,35),(0x24d72929,29,49),(0x1890541,29,53),(0x1b7e6722,31,45),(0xb2883e6,32,49),(0x1cfef28c,34,35),(0x512c7561,34,44),(0x3845ebb9,34,45),(0x2c16e95a,34,46),(0xed28228,34,51),(0x6726f6f1,34,52),(0xe1385e,35,38),(0x6753efb,35,39),(0x28768a,35,41),(0x4462ee2,35,43),(0x42d1c1e,35,47),(0x5bc6851d,35,56),(0x3da4bf60,36,47),(0x42287d01,36,52),(0x2b3b5089,36,53),(0x24e76b4e,36,55),(0x26d79e,36,56),(0x1776485,43,49),(0x5009aa8c,45,49),(0x1b7e3a2d,45,54),(0x46b09ef0,46,56),(0x16aec97a,47,49),(0x1b764f2c,47,54),(0x71b74645,49,52),(0xd831a27,49,53),(0x1f53961e,49,55),(0x739251d,50,50),(0x6682c8e,50,51),(0x26b287c,50,54),(0x6d48a05,50,57),(0x606166ed,52,54),(0x11fb4a87,53,53),(0x2c6d83e5,53,54),(0x45eaeff0,53,56),(0x5d32052,54,56),(0x2c1f85c5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d465,![27,40,-22,17,18,-8,-7,-26,-8,-27,0,-6,14]),(0xe7123,![29,9,-34,-6,19,-4,-3,38,-4,40,0,-9,-15]),(0x288bb,![19,0,2,-40,-3,20,-26,-5,20,-11,0,-4,-1]),(0x2480a0c,![4,-3,-1,0,0,1,0,4,1,2,-1,0,-1]),(0x84a51,![40,8,-32,24,32,-16,-13,-11,-16,-15,15,35,32]),(0x89b3e,![26,0,26,20,-20,2,-12,-12,2,2,37,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N515

namespace W113Vega13.C04.N518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x61383,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0x22d2c,0x1001200111000,[.raw 2 0x1f7f57f 23 0x131021937012b012964243223141f141b0a0e32077d13]⟩,⟨2,0x18e97,0x1112010000111,[.raw 2 0x15f7fd5 12 0x13a01390136022208012f02]⟩,⟨2,29655,0x1110012000111,[.raw 2 0x15f7fd5 14 0x13a01390136022402230a012f02]⟩,⟨2,46926,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,36730,0x1110210000111,[.raw 2 0x15f7fd5 21 0x13a013801370236012d02240222020a0211012f02]⟩,⟨2,67805,0x110101010201,[.raw 2 0x35dddfd 35 0x1370201af3801c8366433193264314b2f192e4b2d062b012703902332185a1603c21b]⟩,⟨2,17453,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1380136012d0223020a0a012802]⟩,⟨2,77497,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,81049,0x1001010101210,[.raw 2 0x1f77777 35 0x1af3801c8366433193264314b2f192e4b2d062b012703902332185a1603c21b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t518.length) := [(610,0,0),(1320,0,1),(2055,0,2),(1147,0,3),(1691,0,4),(2029,0,5),(1639,0,6),(945,0,7),(2005,0,8),(1440,0,9),(0x35efc,0,10),(743,0,11),(1265,0,12),(0x19215,0,49),(612,1,1),(2067,1,2),(1519,1,3),(1245,1,4),(1659,1,5),(1895,1,6),(1489,1,7),(1675,1,8),(1754,1,9),(1540,1,10),(1283,1,11),(1255,1,12),(361,2,2),(2046,2,3),(1740,2,4),(1150,2,5),(1334,2,6),(2416,2,7),(1190,2,8),(1649,2,9),(1139,2,10),(2388,2,11),(1942,2,12),(653,3,3),(1364,3,4),(1335,3,5),(1878,3,6),(1464,3,7),(1383,3,8),(1595,3,9),(1441,3,10),(1580,3,11),(1496,3,12),(832,4,4),(2388,4,5),(1410,4,6),(1115,4,7),(2426,4,8),(1509,4,9),(2143,4,10),(602,4,11),(1060,4,12),(1236,5,5),(578,5,6),(712,5,7),(2439,5,8),(1011,5,9),(2425,5,10),(884,5,11),(1723,5,12),(817,6,6),(2125,6,7),(592,6,8),(1795,6,9),(741,6,10),(2948,6,11),(2214,6,12),(655,7,7),(689,7,8),(1645,7,9),(1101,7,10),(2317,7,11),(1956,7,12),(49637,7,22),(1213,8,8),(977,8,9),(2403,8,10),(886,8,11),(1715,8,12),(711,9,9),(1228,9,10),(2261,9,11),(1947,9,12),(1070,10,10),(1079,10,11),(1539,10,12),(0x1bdb2a,10,40),(7422,10,43),(0x57aa4,10,44),(0x26c9d9,10,50),(0x3e568,10,52),(0x34d48e,10,53),(0xad078,10,55),(0x2f0ff2,10,58),(830,11,11),(1088,11,12),(498,12,12),(0x58146,12,56),(0xd9273,15,35),(0x1e846,16,56),(0x2561b,19,35),(0x33383,20,56),(0x3d779,21,35),(0x80bd1,22,45),(0x78fb1,22,56),(0x9ddce,28,35),(0x242ce,28,56),(0x22f5b,29,45),(0x36ab9,29,53),(0x5e0d4,31,34),(0x7e924,31,56),(0x4fff8,32,56),(0x21d9d,33,56),(43252,34,43),(0x5e69e,34,47),(5869,34,50),(0x3f140,34,58),(33881,35,41),(62637,35,42),(0x19781,35,44),(0x10dde7,35,45),(0x123ca1,35,48),(0xaf2eb,35,55),(0x69508,35,57),(0x3c8827,35,58),(0x1d7e62,36,40),(49157,36,43),(0x189cac,36,44),(0x136d14,36,45),(0x261aa5,36,47),(0x27fc51,36,52),(0x158dd2,36,53),(0x55654c,36,55),(0x9498d,36,56),(0x19d713,36,58),(19591,37,43),(19774,39,45),(0x1eb82a,40,49),(10700,43,49),(42406,43,54),(0x1ec050,44,54),(71104,44,56),(55213,45,47),(0x24b947,45,49),(0x245c9f,45,56),(0x1474ad,49,52),(54903,49,53),(4638,49,55),(0xa7058,49,56),(0xa920f,50,50),(0x167586,50,54),(0x58186,50,57),(0xd6749,52,54),(0xae5b9,53,54),(75768,54,55),(84095,54,57),(0x1593c8,54,58),(0x3c770,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(271,![40,3,-39,23,-5,3,-23,38,3,16,-27,32,3]),(0x1f8b7,![1,2,-4,0,1,1,0,4,1,0,1,-1,-1]),(111,![10,17,-38,5,13,7,0,40,7,4,7,-13,-9]),(413,![14,26,-23,1,28,-18,-34,-13,-18,-22,-5,40,39]),(87442,![2,0,2,0,-1,0,0,2,0,-3,2,-4,4]),(2103,![12,0,-4,-15,2,10,25,-3,10,-40,-4,12,-13]),(13057,![3,-4,2,0,-2,1,-2,-2,1,1,0,3,0]),(738,![35,8,-33,40,11,-6,0,8,-6,-11,9,16,15]),(4,![16,-2,-13,-9,27,40,-31,-28,40,-18,34,-38,-6])]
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
theorem conclusion : AffineWireTree.Solves t518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N518

namespace W113Vega13.C04.N519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x66e20,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0x26f64,0x1001010201110,[.raw 2 0x1f77f57 35 0x4b3a64387d36643319326431192e062b012701fa2332185a1602f719013a020a020006]⟩,⟨2,7819,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,81863,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,93594,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13102053a0a2d0a220a1f041b0215040d190f]⟩,⟨2,89214,0x110101010201,[.raw 2 0x35dddfd 31 0x137024b3a64387d36643319326431192e062b012701fa2332185a1602f719]⟩,⟨2,72533,0x1110210000111,[.raw 2 0x15f7fd5 14 0x1380136012d020a02000a012f02]⟩,⟨2,53837,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x136012d0128020a08013802]⟩,⟨2,20143,0x110100110200,[.raw 2 0x35df5ff 10 0x1390222040133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t519.length) := [(8241,0,0),(15353,0,1),(13934,0,2),(16037,0,3),(16232,0,4),(15570,0,5),(14728,0,6),(16291,0,7),(15041,0,8),(14745,0,9),(0x1339f2,0,10),(16666,0,11),(15837,0,12),(0x1cdc99,0,50),(7530,1,1),(15669,1,2),(15374,1,3),(15023,1,4),(15528,1,5),(15515,1,6),(15442,1,7),(15751,1,8),(15812,1,9),(15309,1,10),(14879,1,11),(14666,1,12),(8440,2,2),(14664,2,3),(14596,2,4),(14859,2,5),(15910,2,6),(14010,2,7),(15330,2,8),(15603,2,9),(15290,2,10),(14320,2,11),(15607,2,12),(8005,3,3),(15956,3,4),(15296,3,5),(14949,3,6),(15454,3,7),(14789,3,8),(14640,3,9),(0x2f0b62,3,10),(16620,3,11),(16215,3,12),(0x54ae9,3,15),(0x4d948c,3,36),(0xc8e6c,3,37),(7858,4,4),(15641,4,5),(15052,4,6),(15985,4,7),(15325,4,8),(15184,4,9),(15406,4,10),(16096,4,11),(15277,4,12),(0x199ff,4,36),(0xbfcac,4,49),(0x35a00,4,54),(7702,5,5),(15219,5,6),(15755,5,7),(15340,5,8),(15249,5,9),(15396,5,10),(15497,5,11),(15438,5,12),(7803,6,6),(14911,6,7),(15406,6,8),(15531,6,9),(15334,6,10),(14808,6,11),(15387,6,12),(8393,7,7),(15633,7,8),(15412,7,9),(15397,7,10),(15649,7,11),(14855,7,12),(0x7aebf,7,29),(0x3bf17c,7,35),(0x5331ae,7,36),(7798,8,8),(15610,8,9),(15353,8,10),(14720,8,11),(15061,8,12),(7812,9,9),(15361,9,10),(14515,9,11),(15080,9,12),(0x1247fc,10,10),(15420,10,11),(15341,10,12),(0x44b31c,10,35),(0x1842c0,10,40),(0x1afef7,10,52),(0x189212,10,53),(0x31b6b,10,55),(0x247e3,10,56),(8630,11,11),(16221,11,12),(7785,12,12),(0x213c8,13,34),(0x1c0ba,13,53),(36833,15,47),(12015,16,56),(0xda27f,22,35),(0x1f894,22,44),(0x2361e7,22,45),(50752,22,47),(0x1716f0,22,56),(0xa0063,28,35),(0x5cf2e,29,34),(0x24938,31,44),(78023,31,45),(26284,34,43),(0x126070,34,47),(0xbc780,34,49),(0x233f9,35,35),(0x2a6c6,35,46),(0xf1720,35,47),(0x59a74d,35,54),(0x15f0cb,36,40),(72183,36,43),(0x168593,36,44),(0x1ef31e,36,52),(0x1339be,36,53),(0x302a2e,36,55),(0x1ad38,36,56),(0xce2ec,36,57),(0x65054,40,49),(0x4c5c7,40,58),(5411,42,56),(23289,43,49),(37742,43,54),(42923,43,56),(7867,43,58),(0x5bbc2,44,49),(0x1103f4,44,54),(0xff9d8,44,58),(0x14e3d7,45,49),(0xcd7bb,45,54),(0xc3248,45,56),(0x2bac4f,45,58),(0x848df,46,56),(0x13f3da,47,49),(0x104e80,47,54),(0xbba1d,47,58),(0xa024f,49,52),(0xaa78e,49,53),(0x2e0e6,49,56),(0xaa3b6,49,57),(0x8925b,50,56),(0xcc227,51,56),(0x6c2a7,52,54),(0x65541,52,58),(0x10284e,53,54),(0xa5e8f,56,56),(0x2f73c0,56,58),(0x220c0d,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![6,12,-25,-19,7,9,-5,40,19,15,1,-23,-28]),(961,![36,-8,-35,26,21,7,-16,22,-9,-16,2,40,11]),(41651,![2,-4,2,3,-2,2,1,0,1,2,0,0,-3]),(342,![21,-40,17,27,-18,16,8,-3,13,18,-3,2,-34]),(31335,![1,1,1,0,-1,0,0,1,-3,1,4,0,0])]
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
theorem conclusion : AffineWireTree.Solves t519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N519

namespace W113Vega13.C04.N520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x652bf,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0x2efb1,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x1c721,0x210100111100,[.raw 2 0x3ddf55f 12 0x13801370131022308013602]⟩,⟨2,0x2fd12,0x1001200111000,[.raw 2 0x1f7f57f 23 0x131021937012b012a64243223141f141b0a0d32077d13]⟩,⟨2,80797,0x110101010201,[.raw 2 0x35dddfd 13 0x1370219391934012b01273209]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t520.length) := [(8123,0,0),(17416,0,1),(17403,0,2),(16789,0,3),(16810,0,4),(16573,0,5),(16450,0,6),(16730,0,7),(17025,0,8),(17527,0,9),(0x318bc9,0,10),(16620,0,11),(16616,0,12),(0x178eaa,0,57),(8363,1,1),(16237,1,2),(16433,1,3),(17774,1,4),(16115,1,5),(16646,1,6),(16912,1,7),(16979,1,8),(17539,1,9),(16439,1,10),(17024,1,11),(16716,1,12),(8099,2,2),(17158,2,3),(17681,2,4),(17024,2,5),(16677,2,6),(16965,2,7),(16656,2,8),(16616,2,9),(17048,2,10),(17281,2,11),(16919,2,12),(8297,3,3),(16501,3,4),(17845,3,5),(17079,3,6),(17745,3,7),(16872,3,8),(16375,3,9),(16832,3,10),(16947,3,11),(16683,3,12),(0x3ebeb9,3,36),(0x1569d7,3,37),(30945,3,39),(8246,4,4),(16486,4,5),(16932,4,6),(16594,4,7),(16802,4,8),(16731,4,9),(16479,4,10),(16560,4,11),(16798,4,12),(0x438a3e,4,36),(0x38c392,4,57),(9190,5,5),(16983,5,6),(17129,5,7),(16647,5,8),(15894,5,9),(17766,5,10),(17049,5,11),(17068,5,12),(8333,6,6),(17066,6,7),(17059,6,8),(17453,6,9),(17093,6,10),(16988,6,11),(16868,6,12),(8090,7,7),(16871,7,8),(16717,7,9),(0x1da895,7,10),(16610,7,11),(17232,7,12),(0x2290a,7,29),(0x119a3a,7,36),(8460,8,8),(16964,8,9),(16860,8,10),(17079,8,11),(17124,8,12),(8442,9,9),(16326,9,10),(17101,9,11),(17295,9,12),(0x15c00e,9,57),(8518,10,10),(16997,10,11),(16813,10,12),(0x574094,10,35),(0x759ba,10,40),(56710,10,43),(0x1bba26,10,52),(0x288b28,10,53),(0xa8fd8,10,55),(8117,11,11),(16766,11,12),(8364,12,12),(13000,13,13),(69894,13,53),(0x265ac,14,45),(0x2fe17,14,57),(0x23988,15,57),(8347,18,57),(0x31965,22,56),(0x60cdc,22,57),(0x22519,24,45),(61829,27,35),(0x50f46,27,45),(0x7a690,28,47),(15542,29,35),(48065,29,52),(0x3bae1,29,53),(0x141226,31,35),(0xaea01,31,56),(0x4e5e7,32,45),(0xcaec8,34,45),(0x145ba5,34,47),(92581,34,50),(0x8d8dd,34,56),(0x681e4,35,37),(83297,35,42),(0x7c5b3,35,48),(0xa4258,35,49),(0x5f125,35,55),(0x1313f4,35,56),(0x319bfa,36,40),(0x138bf5,36,47),(0x325f73,36,55),(0x19ae7f,36,56),(22570,37,43),(0x5d898,37,47),(23275,37,55),(32038,37,56),(102,39,43),(46096,39,44),(523,39,55),(28335,42,56),(13143,43,49),(21443,43,50),(24289,43,54),(28804,43,57),(0x8ee48,44,57),(0xfcc9b,45,45),(30633,45,47),(0xc46e2,45,49),(0xf55e5,45,50),(0x1bbc80,45,56),(0x15bcec,45,57),(0x41c5f,47,49),(0xf0bea,47,50),(0x12e012,47,56),(0xf3a88,49,52),(0x36e46,49,53),(0x24263,50,50),(0x2283cd,50,52),(0xe9ae5,50,53),(0x185a0a,50,54),(0x87b03,50,55),(0x1d15df,52,54),(0xb29f8,53,57),(0xaf90f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47345,![0,2,-2,0,4,0,0,2,0,-2,2,-3,-1]),(679,![12,18,5,24,-8,-11,12,-40,-7,-18,13,-12,17]),(1647,![11,-7,-29,12,11,-10,0,8,-9,-11,6,40,18]),(996,![8,19,-9,-18,9,-40,1,-9,7,26,-19,0,2]),(289,![30,12,12,-32,-17,1,25,18,-7,-40,-26,4,2])]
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
theorem conclusion : AffineWireTree.Solves t520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N520

namespace W113Vega13.C04.N521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x32ff09c105459c6e6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020a04]⟩,⟨2,0x26d2a6ac5e349c87c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x1415078b36a0d994c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x2ee6519f80e37ede,0x110101210100,[.raw 2 0x35ddddf 25 0x1e2d05250a2428231420041d0a1b060d0a0737130137020004]⟩,⟨2,0xb64f14ab51a65404,0x2111011000011,[.raw 2 0x3575ff5 8 0x136020a04012c02]⟩,⟨2,0x488a5e4fe6c15958,0x110101210101,[.raw 2 0x35ddddd 21 0x52d05230120011f011c011b010d05000511013702]⟩,⟨2,0xa848a116cc21975e,0x110101010120,[.raw 2 0x35ddddf 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t521.length) := [(0xc4e3841c310deb26c,0,13),(0xd5263e29581688b04,0,22),(0x2fb6fb059b38950a0,0,29),(0x2a8c784716b1b8cc,0,41),(0x1276053cc9a5cbf5a,0,48),(0x6f34a7732cb7c1fdc,0,49),(0x40db80b498616faf4,3,14),(0x3176b47192408bb32,3,48),(0x6f008c8e8a1fc7658,3,54),(0xe44e4353e5b8c51f8,4,36),(0xc28e9fdfd53cf903c,7,7),(0x10acbf7bc7772d94c0,7,10),(0x5d7d7972438d5ac0c,7,29),(0x546aef5eaf88841a8,7,36),(0xcc2b404981504eebe,7,47),(0x3ece03cff0960f9864,10,10),(0x893ede6bdb08d2794,10,25),(0xecc79c3fa74970644,10,31),(0x1b0baa69301b7b8d6c,10,35),(0x130d45ef0e29fde288,10,36),(0x53d6066f62dd3eb4,10,43),(0x1556d79f93b3d0aa0a,10,53),(0x2f314cbf1e7ee382e,13,53),(0x1b6c3cb9218583832,13,55),(0x9a0b28d2f006dc590,14,35),(0x358c39ccf4b79a50,14,43),(0x667be603296556a4,14,55),(0x1d05599172ae77f8c,15,35),(0xcfedae3359c739a,16,43),(0x228defd1de341d0e,21,55),(0x22e4d8d7b99aca2e,22,45),(0x3032ed23ec3267826,22,55),(0x3df6a92e228233724,24,34),(0x258d00db1261a42a2,24,45),(0x1a71de12d23b413cc,24,49),(0x2f1a376bc7a6ea3e4,24,50),(0x5d5e2c886ff675964,26,36),(0x2d5b9d839021fa612,26,55),(0xd928750589b990d2,27,45),(0x552636efe019832c,27,50),(0x11e74f1e953642a54,28,45),(0x2d6c04077ba855f82,28,55),(0x30fcc9439d099c1c2,29,40),(0x1e718a0af0074608,29,43),(0x12d47495c3dc97d24,29,53),(0x31ea0d7fc4d0bce28,31,31),(0xb8a7ae774c73b2bc4,31,34),(0x17071381368e4be,31,43),(0xee8e99c3fd340fe8,31,44),(0x74e189c6799a65436,31,45),(0x228ad6ad2bf24d3c4,31,52),(0x1e9905c493e78212a,33,55),(0x6dfcb196b8821e7ec,34,34),(0x7b0911f5a5fd43ce0,34,35),(0x1149effd93a0a9f250,34,45),(0x3b0a662c251e4ca20,34,47),(0x4d59fc6dec1e3ff4,35,37),(0x8ae63d7b889b03e6e,35,54),(0x5d4a7d9c9d4d0301e,36,40),(0xdfb03746ea8504e6,36,43),(0x14d622ae089f84b8b4,36,52),(0x20e3ec3ae9baad28,37,43),(0xb1cdb832b8b82f4,37,52),(0x5c728ba58a31c452,38,50),(0x99385fc3e1cd79d2,40,49),(0x2d5d598ebeb2ff076,40,55),(0x7ba27543bcf4b75,42,45),(0x324ce39cb54ea970,43,45),(0x385e744e6872ec34,43,49),(0x93a5e2916848c540,43,55),(0x74fb9b54e56a51161,44,48),(0x19e6335f2115cfdf0,44,54),(0x88d939606f1f922a4,45,49),(0x2dddfba989b20789,47,47),(0xd7d90a342c81c74,47,53),(0x5d2a96cb694fcaace,48,50),(0x43d4e29b9b300af07,48,52),(0x2fbfbf49829753e7d,48,54),(0x4b1a3e594110d9fff,48,55),(0x6f0a4b48e0397221e,50,50),(0x521cbe29465e8b97f,50,54),(0x3d18e0478dcff4959,52,54),(0x13734db406b19a2528,52,55),(0x46b671a06258cf412,54,54)]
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
theorem conclusion : AffineWireTree.Solves t521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N521

namespace W113Vega13.C04.N526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5bb82238fcdee4dddc73c,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x10a743ab537ca9e62cde2,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x763bde8e6313917afa7c,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1310219371932322d012b01293223321f1e1b140d3200019615]⟩,⟨2,0x15b4eafd2240a5d577e08,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x81b2184818df330a4aaa,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x1a024586d6007ae42526,0x111001010211,[.raw 2 0x357ddf5 17 0x53805360a230221041d040e0a0d013902]⟩,⟨2,0x6070f8da2edfd4b5ae00,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013902]⟩,⟨2,0x328ed5fcd7876045835c,0x110211000111,[.raw 2 0x35f5fd5 26 0x19371932322d012b01293223321f1e1b140d3200019615013102]⟩,⟨2,0x36be1ea532e8b1888f94,0x1001000121100,[.raw 2 0x1f7f75f 25 0x136020f38053705321e240a230a22081f081d02190c0d2315]⟩,⟨2,0xa6419955c75799157cb6,0x1001000211100,[.raw 2 0x1f7fd5f 15 0x136020f391423021f061d020d050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t526.length) := [(0x28e8b053e259815aa118,0,39),(0xb50124c426ec5d454312,0,41),(0x47f8f586f872db0c1d28,0,42),(0x64d7ef7a2c2ebadc80a28,3,15),(0x2ddf2e9be3940ccbbb1f8,3,18),(0x7b945fdb40ab19e589c2,3,42),(0x1b6d0bfbe5e6113a11f10,13,14),(0x12874bd52e15ffe0a878,13,15),(0x15a84d489be102a6a478,13,32),(0x319d32a3b55ac6e2e62cc,13,50),(0xca1724a160e7f39625c4,13,54),(0xd49ee2766e3d5241a2ec,14,44),(0x14e93977359bb90f02358,14,50),(0x84469c4ab3570cd1a0d8,14,53),(0x6e46047a8a26916cdfd4,15,31),(0x996ef6714fdfbd9381d8,15,33),(0x47072cd1d8b81011614,15,43),(0x23fb4a5a19b8403ddff80,15,54),(0x93d022c1833a3d27fc0c,16,31),(0xb59afdc351dcc5c60ba,17,43),(0x2d434c50487c4e28bde78,17,50),(0x15789ca15af205885bc56,17,54),(0x7b01177542bd797b4d3c,18,31),(0x1e817cf151d1cc7298858,18,50),(0x1d36794aa2d4e6edb18b0,19,54),(0x7adc8036e5703045eae0,20,34),(0xba9fdcfd86c10e452d48,20,35),(0x1bc83a1b8d6c8d339d2e4,22,22),(0xd17cb4b89ce8e54f767c,22,26),(0x25e42dc7a2b1b44f54266,22,45),(0x1970ead49ee520a02d15c,23,35),(0x29a8efcbb31ff238cbbde,23,54),(0x11640b5a8064b51842878,24,35),(0x6410a3a8aa18d2c9990,24,43),(0xb26376ea9501232ca098,25,31),(0x36d67e341e4eb95cb062,25,56),(0x393ee09cca02f90dacd0,26,26),(0x1da9da61ac7c1a1c851bc,26,31),(0x4ba6bed8b419736a2a910,26,35),(0x7519171572ed17fb4b2c,26,50),(0x12fbc8cefd0c84edd330c,26,54),(0x1307fd543ffa46bc000a6,26,57),(0x134722d3070a060beb47a,27,50),(0x153dc6d35901385269a6a,27,53),(0x109663f23dbe4ade52fe,27,56),(0x8e90dc313535d0ab7b890,28,29),(0x158d2ec46aaaf627c3ac8,28,34),(0x5f409895830c0287596,28,43),(0x2d5ec9afa727303fd71c,28,56),(0x591c3f5f93d71fb0a042,28,57),(0x2e59ff5402fa36045f9e8,29,29),(0xd9d33e40836079fdfc26,29,43),(0x2e4e0b814e9582b004c20,29,53),(0x78d8ed2a1088577fc16,29,56),(0x819365de13e155afd284,31,31),(0x1033b268e7042cc3e28bc,31,32),(0x22d30767d18bcaebe44d0,31,33),(0x143d927b5a55be578816,31,41),(0x870418e231d5cdf59df2,31,50),(0x107acacef79d7aacc5b4e0,33,35),(0xbbf50db12e013be6d27a,33,44),(0x3f3f2789e0de524115bf8,33,54),(0x3463e63f1fbc647efadbc,33,57),(0x4851ffa17beb86b4004,34,42),(0x13198cfce68098eaa3e76,35,38),(0x504c8797768ab1a8c186,35,39),(0x183f3fe43fd56ed09627e,35,41),(0x7a182c5678ec6a2a5b,38,43),(0xc42671d896939a30fb4d,38,57),(0xb72b146d112fb2f37b,39,43),(0x146ef6a864852e9d356b,39,50),(0x5afad1127ed939a2ca59,41,54),(0x35af2c286fd8bea97ed3,41,56),(0x70814dfe8ef385aa1707,41,57),(0x31e58b75c0f834ef093,42,43),(0x154b6b50e35b3085f3af,42,57),(0xb2b070beffb8061b80,43,43),(0x27f1f6adb2d0b0bf1d90,43,49),(0x10580a4cb0b6bddc7f191,45,53),(0x9993a0449ecc3c576598,53,55)]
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
theorem conclusion : AffineWireTree.Solves t526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N526

namespace W113Vega13.C04.N527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6b16a8e1fd5c6e9cdd78,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020c04013902]⟩,⟨2,0x159a608c8db39552eeb1a,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1310219371932322d012b01293223321f1e1b140d3200019615]⟩,⟨2,0x13f05707e4336a6efba3e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x28502b8ee94d243570bc,0x110121100,[.raw 2 0x3fd775f 8 0x138020139020c04]⟩,⟨2,0x2d6f037df6d989a01532,0x100101211000,[.raw 2 0x37ddd7f 25 0x132021e391e37052d012a0a22021b0a1a02191016020e4615]⟩,⟨2,0xc0b5a23175ff689e60ae,0x100102111000,[.raw 2 0x37df57f 12 0x13202013901370133020008]⟩,⟨2,0x765f5ee94204162b27a8,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020304013902]⟩,⟨2,0x39e515511f776117797a,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330222040139022404]⟩,⟨2,0x245071641c8baf537af8,0x1020110100100,[.raw 2 0x1fd77df 8 0x137020139020304]⟩,⟨2,0x613b4a9d2f2c78748250,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040133022204]⟩,⟨2,0x149cdc20b455800e5488,0x100101211001,[.raw 2 0x37ddd7d 14 0x132020004013901370133022208]⟩,⟨2,0x2bdf40ef4362e0ebbf32,0x100102111001,[.raw 2 0x37df57d 12 0x13202000401390137013306]⟩,⟨2,0x1553d5752fccb643e388,0x121001010011,[.raw 2 0x377ddf5 8 0x139020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t527.length) := [(0x41a8f6caa2784540d970,0,21),(0x71a6b23bac886d4dde30,0,31),(0x8cf0779c45ca48f7cbfc,0,32),(0x440b06e223b9b36b40220,0,33),(0xee187215fa65e33c118,0,43),(0x1f0fe57ea5e24d59b1ac8,3,13),(0x4dc62b5491304d59fe1e0,3,15),(0x2cf5b9a49bd921cda32d4,3,16),(0x174ac909bb874e32995f0,3,26),(0x868ab10ccda7f242050c,13,13),(0x6fd729ba7a2e7bca8ec0,14,44),(0x1931caceac26b939fc680,14,45),(0xbf39b83c45d763c20434,15,35),(0x7e23d1ad32b73986850,15,36),(0x4ea45c116d339b2b2c3b8,16,35),(0xcac2aacd82f38ff1a408,16,54),(0xc98a205d13dc04f637d4,18,35),(0x9cb2d5a7af5a8ba483fc,18,50),(0x224ed8888e68eba029b4e,18,54),(0xab8ee9beff5d9ccea0e,18,56),(0x896ffac7fb9f56dd6398,19,56),(0x119681a18aea904463fdc,20,34),(0x66c38a2de8d47c79bf28,22,45),(0x593f50b4435ccaa05fc0,22,54),(0x73ecf322e2e30c682e37c,23,35),(0x20d47b65513c22a06cb8,23,50),(0xab1ad1ecb0105da03708,24,34),(0xd1fccb2c2240d468a260,24,45),(0xffc30a2d2cfb50ac626e,24,50),(0x4fb3bf109d866646f5c0,25,49),(0x36b986a41796d54df977c,26,36),(0x3ef67d8bb5ab286df7a,26,50),(0x361a3a70fb313e7e3df6,27,49),(0x10d4ceddf9830506bedce,27,53),(0x2278db33cf6d9435c1344,28,34),(0x19437be099a5b235f1c2c,28,49),(0xdf61468ff708dcb49710,28,55),(0x9174b07f7b81be0a0888,28,56),(0xd29d032117c68bb220ac,29,29),(0x93c6747f158cb20f21f0,29,34),(0x2f6994714bbe133aca8,29,43),(0x19a85c729aefd112b46d2,29,47),(0x4e0f00d6bf10583a8638,30,50),(0x19f5189735e4f0a59a20,31,31),(0x16263d1928a1e07ae314,31,33),(0x3bdd75c42bbfa73bfce88,31,36),(0x79b5148e4cf2490d958,31,43),(0x10d39da6f80ca82b09302,31,50),(0x1e7abdafee45194ea4a14,31,56),(0x49016e5baf7bc7c569650,32,36),(0x9956c390969c6f24a414,33,34),(0x9d100c02392d0d22ebf4,33,36),(0x34599a5d0c4c0d7f61ffc,33,50),(0x53694a1ac8d86b6ed312,34,43),(0x7a66208af18e9d918e90,35,51),(0xbd7ab6f896af2dab2a6,36,38),(0xd4c16846df2d0d5f682,38,49),(0x1659f86d64f184b0ddb9,39,50),(0xae5a523045ca2240a63d,40,56),(0x2c6dd8a4c064be6da7d4,41,49),(0xca149fb44553d887463,41,50),(0x232c218b6a6eb48d706c,41,56),(0x354419cb808b40086765,42,56),(0xdc87bf5471d15dba50,43,43),(0x3ca100e351f83062700,43,48),(0x1d37971612f59aee47a6,43,49),(0x24dfd1556ad6341571d3,43,53),(0x1dbf0640195695e00b8c,43,55),(0x2820b5b732aac84651148,44,52),(0x5e6664d536246ed8eb087,44,54),(0x19622368f4b124e3f06f8,45,55),(0xc91107d0ed0968650cd1,47,49),(0x86d31df8af7fcf7907b0,48,53),(0x3335bcc6de34a9b9b17f3,51,54),(0x238a87314d4e96b61e74f,53,55),(0xb03802d247bf531d4d0a,54,54),(0xb1b85ac19d9a8ac0c3a0,54,55),(0x379d3c53323731d449aab,56,56)]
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
theorem conclusion : AffineWireTree.Solves t527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N527

namespace W113Vega13.C04.N530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe3442430db46181bec898,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x7d968d98bac93b1f0c558,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x3e8f739ff5703981e3556,0x1001010110200,[.raw 2 0x1f775ff 27 0x139022d3805350530282c022b0421261f121c0216021202106917]⟩,⟨2,0x4ec5b3d1b3e5e1cda8146,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0xe4859d664d3b107af8da,0x111001010211,[.raw 2 0x357ddf5 19 0x53905360a230221021f041d020e0a0f013a02]⟩,⟨2,0x11f6effc2f80fee17942,0x110101001211,[.raw 2 0x35ddf75 27 0x2d3805350530282c022b0421261f121c0216021202106917013902]⟩,⟨2,0x3899663dbabea6da52eac,0x1011010200111,[.raw 2 0x1d77fd5 21 0x19391937022b02290a1c1e160a0e32006411013202]⟩,⟨2,0x1631bf4c13e73d0e92088,0x110211000111,[.raw 2 0x35f5fd5 26 0x19371932322d012b01293223321f1e1b140d3200019615013102]⟩,⟨2,0x173877b7937a5fb6bff02,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0x3b7bf79cf8291dc0b9528,0x100101211000,[.raw 2 0x37ddd7f 21 0x1320219391937022b02290a1c1e160a0e32006411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t530.length) := [(0x18c4a38ae07a0452b56e6,0,39),(0x1808984e9eb22daf87a16,0,41),(0x1ef1151682f1c98457aa0,0,42),(0x41e48834e370727ed0c,3,38),(0x2aa5349d62e41411bb9b4,3,42),(0xa096b3917e16aff7c2584,13,14),(0x1290542392235bc8169d30,13,35),(0xff75137c0541f010a0694,13,50),(0x5c2fb2800f089aee3483c,13,51),(0x33715a64282c4518e3dd6,13,54),(0xa5a56da78d9478a2d82f0,14,35),(0xbc1b07e6305ab82112a0,14,51),(0x6ccdb58b97c386a34f140,16,31),(0xa2e569849f5e3404d77d8,16,54),(0x137666953ba4decba83846,17,50),(0x58a6eb5fa5ed26ca99fb0,18,31),(0x13005956a41f4c7338342,18,50),(0x44dff8ce6b1c5b874ead8,18,54),(0x1bf92b928fc72377ede08,19,50),(0x9b593d9780b71b6d18c92,19,54),(0x1338f63de024f22457eae,20,57),(0x4c7be251ead88bddc9d0,21,31),(0x21ebcdfe3c259f03d865c,22,22),(0x7fcd7ecc5ca2d7084e990,22,26),(0xd3327cbb8cf66c529db4,22,31),(0x1c378d63a34371bcf76d0,22,32),(0x2f9e28abd5c7ffaccac74,22,33),(0x68dd6ac5292a9c9b57fba,22,55),(0x8f22d36d4288ec674e1d0,23,35),(0x205ff947d0c9d03c9e9f4,23,50),(0x49bac2df95f492349a9dc,24,34),(0x60a3185048aeea80861f4,24,47),(0x29d7fe772f4e194b51460,24,49),(0x6b39fcd4f31a9dff9ff02,24,50),(0x24961692a0a34ef391d04,26,26),(0x147a3563553dc42b08f08,26,35),(0x340221987299e2ea0a5fe,26,54),(0x640b7f36fb1f31b52798,27,43),(0x6d1cdc585c0a9c936e348,27,47),(0x15ef5f198fc48acab9afc4,28,29),(0x4682de620d52071a4f198,29,29),(0x2c37e8bbfd67a3bdc13c6,29,43),(0x533f23aab5994554fc168,29,47),(0x6ee52d975d808d0d7715a,29,53),(0x264b91d26925b5a5270dc,29,55),(0x46175b11e530b550a194c,30,31),(0x200aaba19f6c59e0e5070,31,32),(0x28c73cc8038d8d104437c,31,33),(0x4fd29782c37d911771edc,31,35),(0x42d99127267829faa04c8,31,56),(0x129fb87dd01ff3b8ea202,32,56),(0x72af5c659cd4d85ead660,33,34),(0x221532910be7fb2c07de18,33,35),(0x7de6f5eb43117199173ae,33,44),(0xe4029c0bdb89b6375c08,33,56),(0x247b44adeb31cbdc2e552,33,58),(0x679984190285cd8ec864,34,38),(0x306499d11025800532d74,34,41),(0x2064884ba0631e1202ed6,35,38),(0x2f366c739a2eb7eba29ca,35,39),(0x323c9193c9c9fb1bfe48c,35,41),(0x83c1b7bbdd9305dfcd05,38,49),(0x2461205f7f7b8a25cb854,38,58),(0x9e222e245e8ec1e0b69,39,43),(0xd68f4b99c914c85b28a3,39,54),(0x7b68ed37246b30f4272f,39,57),(0xacaf99f5c04286cf6a0,40,41),(0x49258452442f848b3818,41,53),(0x4cc17840498187f458b7,41,54),(0x7bc696e643d087ce396,42,43),(0x55ceb567dc0ba2776278,42,53),(0x10a9c46ad6838624892db,42,58),(0x7741fb5f4b3dca0a37,43,43),(0x3c95bd4e1e47f514712d,43,48),(0xe76887f92222fdbbf7c4,43,50),(0xd1ca8de352292b50aad2,43,55),(0xb9812f5bc82439182f63,43,56),(0x2077995d4ef513c297a15,43,58),(0x1de06467ffbc96a2a2d54,45,53),(0x50efef3389f888978c8e2,53,55)]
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
theorem conclusion : AffineWireTree.Solves t530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N530

namespace W113Vega13.C04.N531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4d0c1730ba7ad579670,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x350a61174df64158250,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x2dc7ef1f9a13c285560,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,0x1bcdb60598a490b8c78,0x1001010110200,[.raw 2 0x1f775ff 27 0x139022d3805350530282c022b0421261f121c0216021202106917]⟩,⟨2,0x9178f03650e63d6248,0x1001010201110,[.raw 2 0x1f77f57 14 0x133022204013a01370132020008]⟩,⟨2,0x435193ba07eff3c6c40,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1310219371932322d012b01293223321f1e1b140d3200019615]⟩,⟨2,0x4a170ff82aab4112f0,0x1001010201111,[.raw 2 0x1f77f55 14 0x1330222020006013a0137013206]⟩,⟨2,0x1fbb45c7de494875700,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040133022204]⟩,⟨2,0x104b8a45fead5065768,0x110211000111,[.raw 2 0x35f5fd5 26 0x19371932322d012b01293223321f1e1b140d3200019615013102]⟩,⟨2,0x2a0b7c958270e56a900,0x110101001211,[.raw 2 0x35ddf75 27 0x2d3805350530282c022b0421261f121c0216021202106917013902]⟩,⟨2,0x1dc00a3144eb25c0010,0x100102111000,[.raw 2 0x37df57f 12 0x13202013a01370133020008]⟩,⟨2,0x4ad9355d959059e638,0x100101211001,[.raw 2 0x37ddd7d 14 0x132020004013a01370133022208]⟩,⟨2,0x15c2b87007824e45488,0x121001010011,[.raw 2 0x377ddf5 8 0x13a020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t531.length) := [(0x6e7b181b0bec58b3a20,0,15),(0x1514c446af7e9636260,0,22),(0x15502ed0dfea8bbbe1c0,0,33),(0x12b102c87938907f4fb0,3,15),(0x728f219a495e19081a0,3,16),(0x300633396fff8b23df0,3,18),(0xce04cebd0158cf65490,10,56),(0x40e8f03b4b079c0eff0,13,13),(0x1e2392509b510c5a7e0,13,36),(0x6270963176b80b05f80,13,50),(0x2dd79f886197fa663c0,13,56),(0x1c31d345b286e429930,15,36),(0x95d8e65bb729dbbdc0,15,49),(0x14d0d7afce0217bfb770,16,35),(0x599b768c08d8489b818,16,54),(0x2b31f5005adfd654fe8,17,50),(0xbe0315c7a186222e250,18,35),(0x828ca9b0bdb2878e8d0,22,35),(0x85b29cf6fcfbe8887e0,23,35),(0x52e4c921f463c9c30c0,23,50),(0x3e7fa35decf95fffcee,23,55),(0xb8f99135028ee31d630,24,34),(0x5e87933ceb67e813848,24,50),(0x1be65f0ed34ea21b60,24,55),(0x1b4bf5301b16fde1870,25,31),(0x4b8a371586d19289320,25,34),(0xed9806258924a48fb20,25,35),(0x4860aaed02ee4497088,25,58),(0x1cf1a97dc8582300a0,27,43),(0x2c05245d9edb89fc510,27,50),(0x11056cd58303d33220,27,55),(0xcd3a1c8aa3fe9160350,28,36),(0x1ff6fe8e77b160c455e,28,55),(0x112a03752b8acea3b30,29,29),(0xde58260173a0afdd690,29,34),(0xbdde2a15e172520fa50,29,47),(0x45f6654ecb6990d3040,31,31),(0x1284d8f8b64ba15cf380,31,35),(0x65e19165a929179398,31,43),(0x17864b03768cb657620,31,44),(0xf225b4fec19c19b340,31,45),(0x60612b984c49ce4dd98,31,50),(0x1d1eaaabcc26addfa70,31,53),(0x9a27cf8ede7fc29eb10,31,55),(0x14c9e60d341cf77cd6b0,32,34),(0x5cf0d7c77b0644e09e0,32,49),(0xc58194947f0b697328,32,55),(0x8d860f6c280729d6f0,33,34),(0x13ab5f742dc91ef89128,33,50),(0x3658c3f739cda272c60,33,55),(0x78a6b3cfcd717aee488,33,56),(0x1eb40101f5f00b2268,34,38),(0x4d6b6c52ff9f929170,34,43),(0x1f220d04d9b8bd1badf8,34,57),(0x2abb480be6c950bf88,35,42),(0x243f5e983c74cfa9ac10,35,56),(0xa350d85a37f0a42aa0,38,50),(0x1531bf6bebe0220af68,38,55),(0x8c4461b1cf650a684,39,50),(0x64801139d8e0da00b95,40,55),(0x32b1f3f0d6ccacfde0,41,50),(0xafcf476ca6ca95200,42,53),(0x6965f0835e72f240c,43,43),(0x5345708b148e218dec,43,48),(0xc3620b91e7345a8f8c,43,50),(0x1cbf3b87c435d2ad00,43,51),(0x21c634b77db8b4d9887,43,55),(0x1d1dfe26c480c3ffc4,43,57),(0x6d437b9006f075c8cac,46,57),(0x5e6cc4dae885f72b7e8,47,47),(0x7a88be8519c6dd8d3b0,48,53),(0xd3653f206b7ec4dd65c,48,54),(0x95c90263c575ea7a9a0,49,54),(0x1877288061edb0c1d418,49,57),(0xcaf81b673d6b8544114,49,58),(0x1704d34f178a4c7bddc0,51,54),(0x49058bb553700bf49a8,53,55),(0x1575f5c2021058788798,54,56),(0x84079e4933ee8eae050,56,58)]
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
theorem conclusion : AffineWireTree.Solves t531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N531

namespace W113Vega13.C04.N532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1352ba7c5580d0ce5af18c9c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020138020704]⟩,⟨2,0x5a0a0ee5c1caa848c81edea,0x2000110111100,[.raw 2 0x3fd755f 8 0x12c020704013802]⟩,⟨2,0xa053069bc4d2a0c61a76436,0x1001200111000,[.raw 2 0x1f7f57f 26 0x1310219371932322d012b01293223321f1e1b140d3200019615]⟩,⟨2,0x58abf9a8220b981145dcbb4,0x110101001021,[.raw 2 0x35ddf7d 11 0x139021934012b01291907]⟩,⟨2,0x3744e6e4a7d793e3cfec14a,0x1001010110120,[.raw 2 0x1f775df 11 0x1934012b01291907013902]⟩,⟨2,0x3c8bd01ac96b5b86ff9fdd4,0x110211000111,[.raw 2 0x35f5fd5 26 0x19371932322d012b01293223321f1e1b140d3200019615013102]⟩,⟨2,0x20000a36821243fbc4180da,0x2111001000011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x21c96795c3a3ad447c13d68,0x1011000200111,[.raw 2 0x1d7ffd5 43 0x3c23802f73702933601962d122b032a642802de2301c822018c1d1e1c01c81604a60006eb1b0132020704]⟩,⟨2,0xa3773f4f09853a2e578d20,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x1eea8225246c489e663652c,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t532.length) := [(0x18c36ae2c9af8400c7942c,0,39),(0xa3fb5618728fb1aba3466c,0,42),(0xe510eba213a895ff88cbe18,10,25),(0xd4f5b4ff6882c913882365c,13,13),(0x13dbbd9e65536a0ab101fc0,13,22),(0x496fd24fc73b72d48ce19428,13,35),(0x24490ea64e73f8a009cd60,13,43),(0xf959516609580fbb1fd9f3e,13,54),(0x163c16bbb44039b95655b740,13,57),(0x2fc700f04701d069f0df38,14,14),(0x28a1032b3ad2a712cc486c,14,43),(0x4ce540b350abc144e4a3c2,14,56),(0x6e0fbdd477799d0e7418c,15,43),(0x1ccdd3e13e32f5633907ab0,15,46),(0x32061675a48b5d0665a5d4,15,51),(0xe9983a5515c51558905e174,15,57),(0x77a25f78b56df2c212fe178,16,35),(0x9e6c6621fa0846e7f4cd5b0,16,54),(0x12490cf9fabad3974b3b9782,17,50),(0x42e5df05c726d2dec9c62e8,20,34),(0x98cd4742eb674009d8924e,20,55),(0x126e29d5ce9efd4efa68db0,21,55),(0xd644744aaca1f548506430,22,22),(0x14925459e74d76854e93c8c,22,55),(0x6383b023f4dfdedf59ebb48,23,50),(0x13d17b945df8b468c90b9514,24,34),(0x3e6e5c894ebe6ab4243ccc0,24,45),(0x1b6fadf7a2a4ba55be78c9a4,24,49),(0x7add3dd2661e81a086f9354,24,50),(0x17080aba3fb12f8dd166a900,24,55),(0x14026f6241d15868f57588,25,25),(0x1a0d60339eee9d94318d56c,25,29),(0x3ef02eebf65cfcd72c5272c,25,33),(0x2e142f8fb92cf89ea1cb4,25,43),(0x3332602ba07caec4a3e2bce,25,49),(0x7ab28899ef7a267a694790,25,57),(0x310249b212f5c8ea6cf9a4f0,26,35),(0x11535349f4f46391ca22c54a,26,49),(0xa4cd87f21b4706b0878538,27,43),(0x20fe2836a870f302a70d17c,27,50),(0xcc360eab61b721f61a3040,27,55),(0x55a5c39de8e3369d6d8e0c0,28,34),(0xc72ae8cc658e5eb10a7a9a8,28,55),(0x151270d7cd50b02a64cb620,29,29),(0xfa9b15e4e219750aae9df0c,29,47),(0x8262cedc8e95f5f8de8abe2,29,50),(0xbd720d8349bc7f3f69a1358,31,31),(0x22dea0dc6610c96be161298c,31,35),(0x396735c2d0df9a3a585d9a,31,42),(0x12f1a769d49e2a2fa97e15e,31,43),(0x517a4bfae8bab3400b2c07e,31,55),(0x5c37556abae770431d8e4ba,32,46),(0x6d98515c5fdbfa6efee0bc6,32,55),(0x3f72d8b58a561f5efabf3094,33,34),(0x1d973568531c09a6413cefee,33,49),(0x44bc4d0cb85415f5a26b480,33,50),(0x47ff8a5091564477dccd94,33,51),(0xed3c545b93ae3363c7896f0,33,55),(0x2e3635c097de8364ebe159c,33,56),(0x29c4f59f34b2288a063a84f0,33,57),(0x13470fbf521e3b6963e9de4,34,38),(0x1b2c58b55c0014df132e3f2,34,41),(0xcba0f94497e037a8269410,35,39),(0x179635a7edb2708ba52624c,35,41),(0x66a00395f8d7efbee8d3254,35,42),(0xf4491e0bca0176a0272249,38,50),(0x2099fbf9095328854ecabd1,38,57),(0x2c3f856f32d15a4a1fb707,39,45),(0x1fed97e5bfdf784da6763d6,39,54),(0xab26038392b50724c53cd,41,43),(0x5cbc208f465583be1c176c,41,47),(0xe79fc032f9d093ab19a693,41,55),(0x47b9d356623d3ca6bb5cd5,42,53),(0x7ec9d155f4267ae54586,43,43),(0x14fcbbc1cd2c1ab95a23a17,43,45),(0xa8fc9aa29ce5659a6e0702,43,50),(0x13926d48fd33f121c261037,43,55),(0x40bbbc75c50c89ec6749e98,44,46),(0x43ee70a04f5213c5483c2c5,44,49),(0xe4633fb7334f679a9c37f22,45,47),(0x27adcf30ac8d94bdae12993,51,54),(0x5e4ea36d515daa2b229a8dd2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N532

namespace W113Vega13.C04.N535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xfc66e303cb2d6baa9c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020538052d041f021d0219020e0a0d]⟩,⟨2,0x57ca460dd0b42ffab2,0x100111200,[.raw 2 0x3fdf57f 26 0x13902042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x1ac4d8b3310a7f53284,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x366fc6223835adbb9a,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d0205380a3705350534021f021b0216020e020d0f13]⟩,⟨2,0x24b3de4f0c8c40ae04,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040137020a04]⟩,⟨2,0x1fc200521d17a1afdb6,0x100121100,[.raw 2 0x3fdf75f 27 0x13902012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0xd2d42c57aec35af2c4,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x131020538052d1423041f021d0219020e0a0f]⟩,⟨2,0xce3379ee7e58888b0,0x110011200111,[.raw 2 0x35f5fd5 19 0x538052d1423041f021d0219020e0a0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t535.length) := [(0x159d8e0f7aed10e2b8,0,22),(0xb40dfcea41c55f842a,7,41),(0x1a9ae54c8a7748f98a4,13,13),(0x344ff2f63c9f73b5d8,13,16),(0x1de1bbdeb779d5b4370,13,22),(0x521defa2665d1be5ac,13,29),(0x16c00fbba7f458291a8,13,31),(0x387c0f2310ccbd37c,13,41),(0x5f8b24d1513956e9e46,13,49),(0x4ddbe8d9fe37af0de5e,13,50),(0x66c870c302bd5c5a3a,14,49),(0xe54f6c2be4268dca0c,15,22),(0x3f32e7d0a2cdb3c2e4,15,31),(0x32811d065d252b1af5c,15,36),(0x190d8ff7380170d92cc,15,49),(0x27666a32e65f43dc308,15,50),(0x3868715bc69eaec04,15,56),(0xfdc7c43493cdb6e8ae,16,55),(0x186adf536d7b06df44,18,49),(0x1ce373f00771c1aa246,18,50),(0xeb77ee7734b5f0277a,18,55),(0x23a35cb884d9dc8ae14,20,34),(0xebd1537d320a60fa98,20,57),(0x1c2d6486c625c6f4790,22,22),(0xdb4802fd70cdf79d08,22,29),(0x8eb38e5bc33d05028,22,34),(0x3509551040ec34d726c,22,36),(0x61692b62b666f0300,22,41),(0xd4751417ffa3600d9c,22,45),(0x14ed32a75cebab5e644,22,49),(0x1824b201a21470a2320,22,57),(0x202e6ffeb3bf60ee08,23,25),(0xf066903985d64395f4,23,34),(0x100e71dc89b79c3b3cc,23,35),(0x113d5ca99b4a049770a,23,57),(0x2ba8d5add3a3de8bcc4,24,35),(0x58bd55d6319232c9da,24,53),(0xe7d106a820de837f4,25,25),(0xb1f959f24bbba20b6c,25,29),(0xef3662f1a5a75f4f0c,25,31),(0x10a9a889e0aca10512,25,41),(0x38ff65a2676e281d8,25,43),(0x159bb80d520ca29d9a0,26,34),(0x3520591fa78ba9149c4,26,36),(0x17d372d5a71a8924634,26,49),(0x28cddcd02de741dfd96,26,57),(0xbf4de04c22673962,27,42),(0xeb71d6b548d50f66a,27,53),(0x141ae2a7a9717d324fa,27,56),(0x31eba4afff2238a6b3c,27,57),(0x11177ba051d4524030,28,29),(0x30d5bea6daf60dbe88,28,36),(0x1a264017a030b1ee6a,28,57),(0x883185dc70890c612c,29,29),(0xb094f731ab64051e0,29,41),(0xd94cc9804139e7da20,29,53),(0x398fc0632288ee0fd8,30,57),(0x16e5d5bb52e2019b9ec,31,31),(0x9ac472c0870dbb7b8,31,41),(0x67c17ecfdd87dc4ca4,31,50),(0xecb4b295c14384de76,31,57),(0x31c9b485df272f2c810,32,36),(0x421b1323a704db649b8,33,34),(0x2e890f6da766103ac94,33,36),(0x2cfdc3a7ff6ad8510d0,33,50),(0x685dc1e3db23b801d6,33,56),(0x1779e0bf7853eb2ffb0,33,57),(0xac2958ee39c5c9baa,35,39),(0x3d343a5ee7c99e28a,38,49),(0x1644c019a1bf05b9d3,38,50),(0x1f33d533daca3e99c2,38,57),(0x80e02c350ef75556e,39,48),(0x30716e361d896d5785,39,50),(0x14ee00fbc889788d0d,41,53),(0xc8ad98969d7abd935,41,56),(0x1c5a06b8d6f1315b8e,42,47),(0x21e6dfaae0405df3be,42,57),(0x80e02c350ef75556e,43,51),(0xf52830684dd2ee6ed,43,53),(0x59cec6e2c6327d8b4,43,56),(0x4f89ff4f702791317d5,45,47),(0x355a58db922dee40b1,48,53),(0x129ee27d24d78b6f6f6,50,50),(0x2234446b70099ddc989,50,55)]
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
theorem conclusion : AffineWireTree.Solves t535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N535

namespace W113Vega13.C04.N536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19bbb7ff6b2f49664c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0xf75499a050ea73732,0x210110101100,[.raw 2 0x3dd775f 10 0x1380201390137012d06]⟩,⟨2,0x332cf788332c7da52,0x110110201100,[.raw 2 0x35d7f5f 32 0x1380250396937413514317d2d012b28245a231c1d36191a160a123c0c01c81b]⟩,⟨2,0x11d8c8cf3665e46d58,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d0205380a3705350534021f021b0216020e020d0f13]⟩,⟨2,0x744dae46c05b27150,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1390137012d06013802]⟩,⟨2,0x100a0b27406d3ca7fe,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131020538052d041f021d0219020e0a0d]⟩,⟨2,0x333433c32c6f15974,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x50396937413514317d2d012b28245a231c1d36191a160a123c0c01c81b013802]⟩,⟨2,0x8089d3575f3ccc7ce,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x1c01b5f5895521c8a,0x110211000111,[.raw 2 0x35f5fd5 17 0x538052d041f021d0219020e0a0d013102]⟩,⟨2,0xa5f5fd2ce13bc430,0x110011200111,[.raw 2 0x35f5fd5 19 0x538052d1423041f021d0219020e0a0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t536.length) := [(0x281d7341b1d2ffc73c,0,15),(0x121cd05f75c24d9874,0,16),(0x358f99f7281fd7f1c0,0,18),(0x2c8a4fa2c63bc1f4e4,0,24),(0xfab8b8ecbff68cb94,0,33),(0x18e58eb5daf0a2f7e8,0,43),(0x1bbd6ee90adf09ca52,0,45),(0x1b0507443286b08be28,3,3),(0x10e2fd9a4b2b71f4d8,3,13),(0x1519b05793215c14e0,3,22),(0x622a98c02be975f774,3,36),(0x4412a65d1fb2676318,7,25),(0x7e1470cb48df844aee,7,46),(0xcb7d4b81f59b7899a,7,53),(0x5b631cd346cef80fc0,10,10),(0x30fbd537bc2a04134ec,10,36),(0x1c7bd7e1a92bcac3b4,13,49),(0x3d5d69e30146ddcdc,14,49),(0x2c87e1aae455a93a88,14,53),(0x19fa0fc261022a6b44,15,35),(0xc6b93e774a48bb738,15,49),(0xb5ad45158f71705f8,16,35),(0x223813de56498f9814,20,34),(0x1b521cdc7dd174224,22,22),(0x2ee16ad5bebaeca29c,22,35),(0x8630d42c04a9d3198,22,36),(0x7fcdd59db486915004,23,34),(0xbd9596aeb9722b394,23,36),(0xedad2dbaf64b8012c,24,34),(0x1be485c43458bfebb4,24,53),(0x2671217d70a5a0e9e2,25,53),(0x1ab117e30dba1335c4,27,34),(0x1acb6a71f99f047b48,27,53),(0x1456720c32ebc8e7c,28,34),(0x13ee809c7b2432c332,28,49),(0x2532f5cbcf419dfb0,29,29),(0x22af533c9e471ac290,29,34),(0x15e47b715727c5594e,29,49),(0x2b38add0a550a4b014,31,34),(0x7dec3a22b20efa03c,31,35),(0x6327395ad879268c0,31,50),(0x1dd773b389bc725a62,31,53),(0xbb68914e90d0763d0,32,49),(0x597aab71b9bc89a3c,32,56),(0xecd41f75252802c1c,33,36),(0xc4aff2da9b114b16a,33,49),(0x126913f13474baa6a2,33,50),(0x208a597bd55f176f6,34,38),(0x9f554374decb0c56,34,42),(0x6f9184294bc18bd452,36,40),(0x86ad564292a4cafbe4,36,46),(0x8b03f3e081a15e1574,36,55),(0x3f0d4c44bb5d094bba,40,40),(0x10f4e11a097465616,40,43),(0x4170b8b7c9fe9844b,40,45),(0x39c62e5ec0695c5470,40,56),(0x1ab1d1c76223f468,42,43),(0x21245b37c36e4d931,42,55),(0x547444c1a52f5171,43,43),(0xa5297913a4946f394,43,49),(0x571be5b798f158e22,43,50),(0xf7568a07b77e60c0,43,51),(0x12ac7d1f6dae37be6,43,53),(0x67837a45311fd0bc9,43,56),(0x401c55cafb5156472a,44,50),(0x135c07852cbdd8b7a2,45,48),(0x5a0db747a01014ac37,45,49),(0x1f187f5ed5f0e5cc4e,45,50),(0x35aa85591159af90,45,55),(0x8499aa2a8b2129334,45,56),(0xd502b124e8f55408d,46,53),(0x34023dcd64100d26f8,47,47),(0x291c851f53404f1a5a,48,53),(0x5117181824b164f406,48,55),(0x1261f32590900befc00,49,54),(0x3f2971f17be3eb8c39,50,50),(0x30e24a55688f0c9784,50,56),(0x243d3248fdc71105a7,53,55),(0x18dd4dd0c549cb421f,53,56),(0x10bb7fe8ff3dd3d019d,54,57),(0xc5aadaa13b33ee7d24,55,57),(0x6f36533bd101bf8658,56,56)]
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
theorem conclusion : AffineWireTree.Solves t536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N536

namespace W113Vega13.C04.N538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x63b68,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020139020a020706]⟩,⟨2,0x36d0e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,84361,0x110101010021,[.raw 2 0x35dddfd 12 0x1390224020a060133022204]⟩,⟨2,0x19953,0x1010110101120,[.raw 2 0x1dd775f 33 0x50354b2e052c032b01a0240221021f0419201606142210020f200d01af1b013902]⟩,⟨2,94171,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,79110,0x101001010021,[.raw 2 0x377ddfd 33 0x1390250354b2e052c032b01a0240221021f0419201606142210020f200d01af1b]⟩,⟨2,4621,0x101001020011,[.raw 2 0x377dff5 10 0x1390201340224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t538.length) := [(17703,0,0),(35592,0,1),(35587,0,2),(35578,0,3),(35502,0,4),(35701,0,5),(35631,0,6),(0x2a998e,0,7),(35616,0,8),(35508,0,9),(0x7ac38b,0,10),(35349,0,11),(35688,0,12),(0xb310b,0,34),(0x2c508e,0,35),(19162,0,43),(0x3b8ba,0,45),(0x16c092,0,46),(0xdc9af,0,47),(0x3c471,0,50),(0x5f1a9,0,57),(17834,1,1),(35811,1,2),(35614,1,3),(35476,1,4),(35570,1,5),(35544,1,6),(35592,1,7),(35553,1,8),(35431,1,9),(35533,1,10),(35597,1,11),(35534,1,12),(17251,2,2),(35488,2,3),(35453,2,4),(35773,2,5),(35767,2,6),(36071,2,7),(35832,2,8),(36014,2,9),(36578,2,10),(35628,2,11),(35119,2,12),(0x152f1a,3,3),(35635,3,4),(35535,3,5),(35606,3,6),(35449,3,7),(35583,3,8),(35634,3,9),(35628,3,10),(35622,3,11),(0x122e49,3,12),(0x1f06cc,3,14),(0x36249,3,15),(0xb33c6,3,31),(0x4e5b06,3,35),(0xac832,3,51),(17811,4,4),(35605,4,5),(35699,4,6),(35806,4,7),(35670,4,8),(35598,4,9),(35490,4,10),(35503,4,11),(35638,4,12),(17782,5,5),(35431,5,6),(35293,5,7),(35434,5,8),(35605,5,9),(35556,5,10),(35641,5,11),(35641,5,12),(17792,6,6),(35232,6,7),(35564,6,8),(35531,6,9),(35451,6,10),(35677,6,11),(35591,6,12),(17031,7,7),(35290,7,8),(35661,7,9),(35757,7,10),(36099,7,11),(35504,7,12),(9914,7,22),(0x76078,7,31),(0xd0019,7,35),(0x1a9a4f,7,50),(17757,8,8),(35482,8,9),(35367,8,10),(35650,8,11),(35657,8,12),(17682,9,9),(35056,9,10),(35450,9,11),(35861,9,12),(17297,10,10),(35326,10,11),(35994,10,12),(0x99b21,10,31),(0x83ba7,10,49),(0x33fd91,10,50),(17678,11,11),(35675,11,12),(0x1dca3c,11,35),(0x22c4c9,11,36),(0xcdefb,11,45),(17757,12,12),(0xb7ed66,12,35),(0xd1df8,12,54),(0x98f08,14,34),(0x6480f,14,54),(0x79eca,15,49),(0x22e52,16,35),(0x23508,16,54),(0x18984,21,50),(6959,22,52),(0x22a50,23,57),(0x194a06,24,34),(0x59455,24,53),(52449,25,50),(0x60dbb,28,36),(0x66e28,28,50),(35525,29,50),(5956,29,57),(0x1f53e3,31,34),(0x228d00,31,36),(10676,31,43),(0x838e8,31,44),(0xaa0d4,31,53),(0xaccaa,34,35),(0x1c2b34,34,45),(0x206b21,34,50),(0x73b7d,34,51),(0x481d2c,34,53),(0x288f31,34,57),(0x542ce,35,36),(68974,35,46),(84741,35,50),(0xea7d4,35,51),(0x168938,36,52),(0x176915,36,54),(0x1f3fb4,36,57),(16834,37,43),(10263,41,50),(4066,43,48),(40969,43,50),(95674,45,50),(0xca7d0,45,53),(0x58bdd,45,54),(0xae024,48,53),(0x64427,48,54),(0x272953,49,54),(0x51a97,49,57),(0xdf31d,51,53),(0x4d514,51,54),(0x8adab,53,53),(0x6bd39,53,54),(0x64c24,53,57),(0x5b8aa,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18890,![2,1,-4,-1,1,1,1,1,1,2,2,-3,-3]),(3375,![1,5,-40,-4,-1,6,6,13,9,19,34,1,-13]),(816,![15,0,2,-3,7,-7,-7,-40,-5,7,14,16,-6]),(0x1a17e,![4,1,-2,1,2,0,0,2,-3,-1,-1,3,1]),(2987,![12,19,20,-19,-22,29,-40,12,-26,7,20,-10,4])]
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
theorem conclusion : AffineWireTree.Solves t538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N538

namespace W113Vega13.C04.N540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x213c84cac537cbd8327fb4,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xd4aed1fedead52398d9a2,0x2000110101100,[.raw 2 0x3fd775f 10 0x13a020138020b020a06]⟩,⟨2,0x48c1de160acba27794b08,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020137020a020706]⟩,⟨2,0x13713549443cbc474f1ab4,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x14a2a7c5da44b4b766da,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x138020139020b04]⟩,⟨2,0xa4ced81d88483e017a78c,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x138020135020b020706]⟩,⟨2,0x4d71e7ad88cdf498d6492,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13602052d0a240a23041f041b020d0f0d]⟩,⟨2,0xa4557be8e9c7817ddaaa2,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x78a153272137c16d4a6de,0x111001012011,[.raw 2 0x357ddf5 8 0x137020a04013a02]⟩,⟨2,0x719bffa8078d66c7c489c,0x110102101100,[.raw 2 0x35df75f 10 0x135020b040138020704]⟩,⟨2,0xf347b443b136feb1d01bc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x8e5adc0020130a96a6344,0x100101211000,[.raw 2 0x37ddd7f 17 0x13202052d0a22021b04160215020d0f0d]⟩,⟨2,0x211f9fe044e697a254ca6,0x1001010210011,[.raw 2 0x1f77df5 12 0x13802220207060135020b04]⟩,⟨2,0x8a8ec234a5123aba91c1e,0x1001000211100,[.raw 2 0x1f7fd5f 15 0x136020f3a1423021f061d020d050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t540.length) := [(0x13a2a4186004935cfae06c,0,16),(0x36004a36338c551eacea24,0,33),(0xb1e7ebc2e872df6528760,0,41),(0x15959c4ab4835d5c91c02,11,43),(0x25ad71bccc3046906a483c,13,14),(0xa433b62d96cdbdf90af0,14,16),(0x4c827b23633a0b243a43c,14,25),(0x1ae020e5328f228b3943e,14,43),(0x469f1b6c01c78678cf2da,14,57),(0x29454f8bb489696ecdb4,15,15),(0x1c8fc3f64e2196db305dfc,15,31),(0x458fc667d488fa8092be0,15,32),(0x1e6fb0befc96139da9f60,15,33),(0x2a296c340153a7dc5971e0,15,54),(0x4d0a80007a8b28094e336,15,55),(0xb8230b85157969a9216c,16,43),(0x4dab3a7b7eefbd9e0e690,16,55),(0x16cd240899b0fadefb2a0,18,33),(0x1044bf493319d2fea65bdc,18,44),(0x14bee0b041c78813b0436c,18,54),(0xa65153fd67a40be79b24c,18,55),(0x7d94c71c61295e2b33b4e,19,54),(0x316df897439e014c35fae4,19,55),(0x721802dbffae5aa2c338e,19,58),(0x1b65b5589755fa34c41698,20,34),(0x191cf9508d563041db59c8,22,22),(0x273460655a4c29d0aef44,22,25),(0x4ea0c802529d1e36587fc,22,26),(0x11e4dcf6c38f37750a9adc,22,33),(0x9fa9c57eebbf52459ecc,22,41),(0xe923821ed277a1d72da0c,22,45),(0x2ea21203318c1c9f010324,23,35),(0x135d4cdc682efe62abdbc8,26,35),(0x1b1cc1be4b93f833e160a,26,58),(0x1c2d12e4cd6fde596523d0,27,29),(0x21289030cd0d52ce5f3e5c,27,34),(0x198caeb87086b3a94cc58c,27,47),(0x225cf0def883d05037f7c6,27,50),(0x165e471f0208dece31675c,27,53),(0x1d59b45569c3c8d4c08ab4,28,29),(0x30586bd89444dee99b956,28,45),(0x12b86f4f689d491ffae98c,29,29),(0x25b5eac330489906f1a76,29,43),(0x3552549a4b0e46a6e0be76,29,53),(0x17329255e9e0645ab38020,31,31),(0x27ad325eae6b83c520ad0,31,32),(0x7704fd8ad855c2969b7dc4,31,35),(0x44ee5998a696642f263e,31,41),(0x9dc4c429dadcb97a021c,31,42),(0xb434f423f046e7bae1304,32,33),(0x51788def77d552176ef2a,32,48),(0x4f1e7ef9dfed25ecb51ce0,33,35),(0x105750c944ad2b4b7f8b1a,33,54),(0x252b2802012e4c0a2a2826,33,58),(0x4b58ecf6b24066dcc95a0,34,41),(0x69f0a18af9beb9c88ecd0,34,42),(0x52a25bd90c938f128cc9c,34,43),(0x145974748150640c52533a,35,38),(0xf52e565216182a0956a8,35,39),(0xba46aa66c7d21fae3753a,35,41),(0x594500cf411847e062062,38,50),(0xb0b47f0a33ac467329c6,38,54),(0xc20ceddfa83c5a2dc897,38,56),(0x98d649a4e59ff4354dff0,38,58),(0x15472ca9ca02426c9ac24,39,45),(0x2a6240651557815dfcdd2,39,55),(0xb957944af9b5bd7e1c17,41,53),(0x569741738110825aecdc7,41,54),(0x38d4496173112759095d,41,55),(0x98c0797928585fb12bd8,41,58),(0xf1043f48aa6c8d052e7,42,43),(0x2068b851e858f892b00fe,42,53),(0x63ac0463dda3a9c6c08fa,42,58),(0x1304acc5b2ffabe150b0,43,43),(0x2ac777ae3306cbfb4c31f,43,48),(0x5a71d08a81cee70e1bfd6,43,53),(0x6eab778815c1138bccf8,43,58),(0x53db81c39157b75b5b39a,48,53)]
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
theorem conclusion : AffineWireTree.Solves t540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N540

namespace W113Vega13.C04.N541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x21a24477f2dc90,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0xded01439166b6,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,0x21affdb01e7630,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13102052d0a240a23041f041b020d0f0d]⟩,⟨2,0x5f79b53875da2,0x2110110101100,[.raw 2 0x35d775f 8 0x139020b04013802]⟩,⟨2,0xb02ec757d992c,0x2010110101100,[.raw 2 0x3dd775f 8 0x139020138020b04]⟩,⟨2,0x6ec1bf3c46986,0x1001010101120,[.raw 2 0x1f7775f 10 0x133022204013a022404]⟩,⟨2,0x9733352392b34,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0224040133022204]⟩,⟨2,0x7ad8d1e250fe8,0x110211000111,[.raw 2 0x35f5fd5 17 0x52d0a240a23041f041b020d0f0d013102]⟩,⟨2,0x1bfab81f19c60,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x138020139020b04]⟩,⟨2,0x7b108fe6ddcbc,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020b04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t541.length) := [(0x2621d6c5bcbab8,0,4),(0x1458228725ea0d4,0,7),(0xf7a408a927cc4,0,15),(0x1492ea0cb667f8,0,25),(0x1120a66307fb58,0,26),(0x3b9139075c3b9c,0,31),(0x1412c356c5309c,0,32),(0x20a49590dc1f564,0,35),(0xefeee8163209a,0,43),(0x854da23a12eef4,0,45),(0x2fda0e173b6ae4,0,52),(0x3548e302a3e07c0,3,35),(0x3b5511e8e7978c,7,23),(0x299e348b2338b8,7,25),(0x2cc4c9cbd354b0,7,31),(0xe197a89512414a,11,55),(0x2cfdd29fa7a8ab8,12,35),(0xc80da99ee5026,13,50),(0x4173cb2ca5a7ce,13,55),(0x403d4a97fd52a0,13,57),(0xc348a32c80300,14,49),(0xf1ae24be3b676,14,50),(0x2f86e9bd39b72,14,57),(0xc09ae472e38c,15,34),(0x1828a3031db168,15,50),(0x43f36ecff03816,15,57),(0x12becaf0e7142c,16,35),(0x56e80af892510c,18,35),(0x1f221e5c4a64d6,22,57),(0x3a51474a0c890c,24,34),(0x2b8ef4487230c,25,50),(0x319a358fae9d64,26,35),(0x1706ca95ede012,26,50),(0xb909d8be504ee8,27,34),(0x2a9c15fd1fd14c,27,50),(0x4240767582df34,27,53),(0x86f92c18129ea8,28,36),(0x26a6bdbc79867c,28,49),(0x1c56e3dfdfa558,28,58),(0x23a470d7883ed4,31,31),(0xb9667e8aa44394,31,36),(0x4ab7179910a452,31,45),(0xaa90fe1cf7f20,31,50),(0x152abc87471e62,31,53),(0x40268970a98e94,31,57),(0x48356f74d59330,32,34),(0x1e59d931c8cae8,32,50),(0x1a2aa7efe53f4,33,57),(0x7d05a604d96a48,34,34),(0x5739c19e6174c,34,43),(0x220a91d0cf06fa,34,45),(0x815fd3ae66e226,34,54),(0xf736e5e257ca78,35,35),(0x251993bc305000,35,44),(0x3787ab0f307e50,35,50),(0xed3ae7a292d800,35,51),(0x6565e401d11090,35,55),(0x223a57e9bf03e,36,38),(0x1d2f3aa5431792,36,52),(0xd4b94d76550c06,36,54),(0x13e068d1c46930,40,53),(0x1f675f66163a,43,43),(0x97f15571b2d9,43,45),(0x6bc2453c6c5dd,43,50),(0x46e5eefb964a3,43,51),(0x9211a91d11728,43,54),(0x10bef0c501c22,43,57),(0x1338a71f9f7691,45,48),(0x7e2337b61338a7,45,50),(0x198149b373bd00,46,53),(0x2c60617bddd4e8,47,47),(0x16cc5acabc4c53a,48,54),(0xa2159ccc5afc73,48,55),(0x1062e970ed6184,48,56),(0x66dd50714e8d,49,49),(0x582bba97b6f3f7,49,53),(0x18592a02570894,49,54),(0x5a96575218babf,51,54),(0x219f8ca41c61fea,54,57),(0xec657fb623b7ab,55,55),(0x16352c08ac28f06,55,57),(0x28a87bf509f32,58,58)]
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
theorem conclusion : AffineWireTree.Solves t541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N541

namespace W113Vega13.C04.N543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b1f2907823bc5d8c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020b04]⟩,⟨2,0x65342c9bc9a5a46c,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201360209020306]⟩,⟨2,0x9dc3b831e284f5fc,0x1001200111000,[.raw 2 0x1f7f57f 35 0x1310204a63602932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119]⟩,⟨2,0x46cdd5b7cbdaa530,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13402013602]⟩,⟨2,0x240268652e2b9766,0x1011010200111,[.raw 2 0x1d77fd5 29 0x6437642d012b062a0196220a1c0a1a5a160a0f1e0e0a0d02c517013202]⟩,⟨2,0x1357e739b0ce398e,0x1011012000111,[.raw 2 0x1d77fd5 25 0xf3705360a350a330a300f2d021f0816080e020d2315013202]⟩,⟨2,0x1724a7b13399e6c6,0x100102111000,[.raw 2 0x37df57f 25 0x132020f3705360a350a330a300f2d021f0816080e020d2315]⟩,⟨2,0x2407a4fef4e04822,0x100101211000,[.raw 2 0x37ddd7f 29 0x132026437642d012b062a0196220a1c0a1a5a160a0f1e0e0a0d02c517]⟩,⟨2,0x4484854b0278cc4c,0x110211000111,[.raw 2 0x35f5fd5 35 0x4a63602932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t543.length) := [(0x59d4ea44a00f89f0,0,16),(0x4b4a384c275ebd318,0,22),(0x24b448ccd14792ad4,0,44),(0x24c718ae31f86608,0,51),(0x1c5ce47ebda4a125a,0,53),(0xbe0f83df89ed9db18,3,13),(0x15c4cbd0d3e91d1bc,3,15),(0xfab498237c6a5918,3,33),(0x641117cd768485d54,3,45),(0x93aaab94a53e63b7a,11,49),(0x504ebb733ad4e060,13,13),(0x394f8cdd31f13c4f4,13,35),(0x9ca2c9fc50889edc,13,55),(0xdb963ee1d17d0d20,14,44),(0xb0060e75c0415a1e,14,45),(0x186d889d30cd7b26,14,53),(0x1b33c094e6be2a320,15,35),(0x12befddb163f68f10,15,44),(0x1e20a4386be0da48c,16,35),(0x221c6a2c59b404064,18,35),(0x4d46bf736fb5770,18,43),(0xa0ef01f0e0a0671c,18,50),(0xe5da520aae3ab64,20,43),(0xba65fc37165f39fc,21,35),(0x10b7ac22df267ca64,22,35),(0x2dfce7713dfd706,22,43),(0x1a81852fd2b70d1f8,22,52),(0x4957d8bba66bdb2,23,43),(0x7ed7b8b06b7dbe5c,23,50),(0x4209105442904538,24,31),(0x1e61c6950d45a1e40,24,34),(0x1c6ce530ef32b9c,24,43),(0xd20d40fa4cb5ef20,25,35),(0x6354cdabf23f3e7c,25,52),(0x64d1aede020377ce,26,50),(0x1d3431ec897537ec4,27,34),(0xf9bf34b284952502,27,50),(0x453d7534437fcbcc,27,53),(0x4d580c4a4ba84aa70,28,49),(0x4453d731cc56c288,28,53),(0x1d9739dc5e0321580,28,54),(0xb8fc8c5d7aba2d1c,29,34),(0x34725dc3b4ff1b284,29,54),(0x1b44e6b4cf04f4924,30,34),(0x1b74edf6fa094ddb4,31,31),(0x465ae0f4b7908a8b8,31,34),(0x9a197249529b458,31,43),(0x4acc603cfa915cea,31,45),(0xb35fe62f41b318d8,31,49),(0x1e1b03dfb4a9a57f6,31,50),(0x12bd91878c394e60c,31,53),(0x11f9ca0651ed2d792,31,54),(0xfc6dd88158b14744,32,49),(0x5289b5ffe30d1b350,33,35),(0x45bdf98033d256e,33,43),(0x7c58a9e6f5005dce,33,44),(0x47d825c75167c916,33,49),(0x82aea1cb166ca66,34,41),(0x39f829e5a52c1be0,34,46),(0x627f6d6f3601e892c,34,54),(0x31fde7c98bf027120,34,55),(0x218d9b2c87a0352c,35,39),(0x1f18062076e877f8,35,41),(0x1a4b9eff3dfb06224,35,44),(0x2489ac952c140,38,43),(0x52d3f09352c6dcaa,40,50),(0x103ca82122033346,43,44),(0x85188465c5399f7,43,48),(0x4b99423de9c16319,43,49),(0x12a590aa4ec6b42,43,51),(0x1557c5e0830b70f7,43,53),(0x1c6768ddf34655ea7,44,44),(0x5431e62858731fcb,45,52),(0x82adb12ce10f9f70,46,52),(0x753f7c661b8a991a,46,55),(0x9cf5b11e0c5eecf19,49,52),(0x625cb8c6e04ac0daa,49,55),(0x6238e43d25022fce,50,50),(0x379049622f2bf1793,52,53),(0x8ab0df79cc886de22,52,54),(0x1533148cbb5387599,53,53),(0x912e461dacaf211a9,54,55),(0x3cbdf580aa48c2f7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N543

namespace W113Vega13.C04.N544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6ae8b,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,0x28d1c,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201360209020306]⟩,⟨2,28499,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩,⟨2,0x22155,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13402013602]⟩,⟨2,0x31c68,0x1001200111000,[.raw 2 0x1f7f57f 35 0x1310204a63602932d0b2b012a0a216e2001e61f01e61b7819780f6e0e04a6000b9119]⟩,⟨2,22921,0x110211000110,[.raw 2 0x35f5fd7 13 0x1936012b012619070131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t544.length) := [(3741,0,0),(8502,0,1),(7656,0,2),(7360,0,3),(7168,0,4),(7053,0,5),(8036,0,6),(7882,0,7),(7032,0,8),(7124,0,9),(0x300e5,0,10),(7647,0,11),(6779,0,12),(0x46323,0,15),(0xad61a,0,22),(0x5d918,0,46),(0x1176d3,0,49),(0x273ce,0,51),(0x63705,0,53),(0xc3aa6,0,54),(0xb3af4,0,55),(4637,1,1),(6933,1,2),(7197,1,3),(7143,1,4),(6633,1,5),(8494,1,6),(8121,1,7),(6696,1,8),(6658,1,9),(7844,1,10),(7824,1,11),(6090,1,12),(3806,2,2),(7343,2,3),(7728,2,4),(7720,2,5),(6547,2,6),(6698,2,7),(7785,2,8),(7577,2,9),(6887,2,10),(7031,2,11),(7997,2,12),(3779,3,3),(7496,3,4),(7560,3,5),(7550,3,6),(7567,3,7),(7542,3,8),(7567,3,9),(7567,3,10),(7541,3,11),(7566,3,12),(0xdbfec,3,13),(0x18de9,3,14),(0x5a025,3,15),(0x2428c,3,22),(0x5e63d,3,26),(0x11b778,3,33),(0x1bf463,3,45),(0x52eef,3,48),(0x18e886,3,52),(0xf8cf3,3,55),(3749,4,4),(7628,4,5),(7207,4,6),(7294,4,7),(7623,4,8),(7647,4,9),(7355,4,10),(7367,4,11),(7751,4,12),(0x46bf8f,4,49),(3924,5,5),(6902,5,6),(7082,5,7),(7832,5,8),(7821,5,9),(7227,5,10),(7253,5,11),(8123,5,12),(4488,6,6),(8635,6,7),(6885,6,8),(7018,6,9),(8314,6,10),(8184,6,11),(6326,6,12),(4195,7,7),(7059,7,8),(7177,7,9),(8139,7,10),(8029,7,11),(6659,7,12),(3906,8,8),(7776,8,9),(7204,8,10),(7236,8,11),(8100,8,12),(3907,9,9),(7294,9,10),(7300,9,11),(8108,9,12),(3987,10,10),(7884,10,11),(6922,10,12),(0xc6a635,10,35),(17414,10,43),(0x27e427,10,49),(3905,11,11),(7004,11,12),(4303,12,12),(0x813ac,13,35),(0xa4d64,13,44),(0x766e7,13,49),(24071,13,50),(9680,14,43),(0x5bef7,15,35),(0xd27d6,17,35),(0x3a61c,19,35),(69701,20,35),(24888,22,43),(45461,22,44),(0x2753a,22,50),(0xa4e52,22,52),(0x3be79,22,53),(0x1d718,24,53),(0x17fc90,26,35),(78640,27,53),(0x9847a,28,54),(0x5a378,29,34),(0xd5e8d,29,35),(0x19fd0,29,46),(0x7f670,29,49),(0xaf52f,29,54),(0x3f104,31,53),(0x10bfe5,31,54),(0x8dd84,32,54),(0x3efff,33,49),(0x14c79a,34,47),(0xd1d56,34,51),(0x6e949a,34,54),(0x206b9e,35,44),(0x1cd268,35,48),(0x264ec,35,49),(0x2c303a,35,52),(0x2ac331,35,55),(168,38,43),(95,39,43),(82496,40,53),(0xea650,40,54),(16787,43,49),(3477,43,51),(8105,43,53),(0x19c7a,43,54),(16001,43,55),(0x177bcc,44,49),(0x2b32d4,44,55),(0x977ef,45,51),(0x80374,47,47),(42138,49,49),(0x2b80e3,49,52),(0xd5161,50,51),(0x4a3d2,50,54),(0x523b0,51,52),(32829,51,53),(11530,51,55),(0x4a9ab5,52,54),(0x9278d,52,55),(0x28b3a,53,53),(0x7088b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1083,![23,10,-4,0,10,-4,18,-18,-4,-40,-4,-24,39]),(0x236f7,![1,0,0,0,-2,1,0,-2,1,4,-2,1,-4]),(2165,![19,35,-23,0,-8,-18,40,30,-18,-15,21,18,-34])]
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
theorem conclusion : AffineWireTree.Solves t544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N544

namespace W113Vega13.C04.N546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28fdb261998bf,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201340209020706]⟩,⟨2,0x338edd00cdde9,0x1001200111100,[.raw 2 0x1f7f55f 27 0x193119301e2c022b0126021d0a1c0c180c16021155150134020704]⟩,⟨2,0x59bc4ae1bf21a5,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040134020904]⟩,⟨2,0x737b2e13f4e45,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x1484557bf2a44a,0x1001010111120,[.raw 2 0x1f7755f 24 0x7d32192f7d2e0b2b0626461a32160a103c0d02ac13013402]⟩,⟨2,0xa7b48660737c4,0x1000210110100,[.raw 2 0x1ff75df 12 0x12d02070401340209020306]⟩,⟨2,0x5dd177a5970e04,0x2000100111000,[.raw 2 0x3fdf57f 27 0x13502012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x167513b97f8868,0x1102111000,[.raw 2 0x3f5f57f 17 0x12f020535052d0a23041f040e020d0a0d]⟩,⟨2,0x3089bf9c7494ea,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330222040134020404]⟩,⟨2,0x260c535a2c0076,0x110101010021,[.raw 2 0x35dddfd 10 0x1340204040133022204]⟩,⟨2,0x4ba15326e6da96,0x2111011000111,[.raw 2 0x3575fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,0x7ec7f1558336e,0x2111001000111,[.raw 2 0x357dfd5 23 0x1935012b0220021d081c02160212160e1e110135020704]⟩,⟨2,0x4485ba4a29a36e,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩,⟨2,0x7a4f4d2b726a4,0x110201001011,[.raw 2 0x35fdf75 27 0x1340203041e2d052514230a22021d0a1b02191418060d0a073715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t546.length) := [(0x88329689a4b2dc,0,15),(0xffdedfa359dff0,0,16),(0x1a31943461724,0,39),(0x25a846065a40dc,3,14),(0x4bd3b2f9b41a38,3,21),(0x4194f4e70e470c,3,23),(0x11f20560b190040,3,31),(0x265a02f0a1ef26c,3,51),(0x25b4d16ec68d3e8,7,22),(0x17c87176234113c,7,24),(0x30804dbcedd356,7,38),(0x130a78e8c03ea64,11,33),(0x554e1fcf4a8274,13,13),(0x60f5631333b69e,13,14),(0xfb3e974dfa77a,13,15),(0x20935ef65a8942,13,18),(0x3d23f6ca786672,13,22),(0x1eb09d451dc930,13,28),(0x8ba09a230ef6b6,13,34),(0xf02af9fae5f4b0,13,35),(0x5da8984916c59,13,43),(0x7dad208e21b8b5,13,45),(0x933d2e8bfec330,13,48),(0x6a4d26619814e6,13,53),(0x1f28bbd37b2c68,14,15),(0xf2a56febd9ed8,14,22),(0x5cf88bdf85283c,14,31),(0x9b8a4b2361bbd0,14,32),(0x5eb2f25af031c,14,43),(0x758f5175b08594,14,51),(0x58dd32a9406476,14,53),(0xbe60b917ef9f8,15,31),(0x38279a9b4d25d4,15,32),(0x2dacb93f35054,15,43),(0x1dbf1cebbd70ec,15,45),(0x112a323e246980,16,24),(0x164249d418f788,16,32),(0x3183a34cc2ca8,16,43),(0x21df64efaa36880,17,35),(0x559e661df8b37c,19,35),(0xf6c08da5541858,20,35),(0x4d6facf030d9dc,21,35),(0x1e99a1b81f2464,22,31),(0xe390c789630f90,22,35),(0x1cebeccec05148,22,53),(0x513642a3c18064,23,35),(0x17c8bdc1f882c,24,24),(0x21079700230c20,24,25),(0x80814e54a3cd4,24,39),(0x6171ad199dc4a,24,42),(0x4bd3b2f9b41a38,24,50),(0x31839b14cb62d24,24,53),(0x22632e338857480,26,35),(0xecd85d0a810858,26,53),(0x2f4d2a7bcc14ca,28,47),(0x34d5d51c059d2,28,53),(0x27c55db728529c,29,29),(0x154b8d3c5b1c05e,29,47),(0x43c665371e874,31,38),(0x53d1da4137d4,32,39),(0xc8cf8d162ffdaa,32,52),(0x1c95a8591da8e1e,33,53),(0x3c37665cab515e,35,38),(0x16ecd692459cc,35,39),(0x68abaad008e32,35,42),(0x82d76c9723e5,38,43),(0x179a1e17c06412,38,53),(0x3c2a3c6475ca,43,43),(0x11fca1b61968fe,43,52),(0x338edd00cdde9,43,53),(0x484dd004e0cb34,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N546

namespace W113Vega13.C04.N547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc9d9704,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350134012e06]⟩,⟨2,0x157a339,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d0201350134012e020308]⟩,⟨2,0x25186fd,0x1000210110100,[.raw 2 0x1ff75df 14 0x12d020704013501340131020308]⟩,⟨2,0x61274bb,0x111011000211,[.raw 2 0x3575ff5 6 0x13502012c02]⟩,⟨2,0x1f402b8,0x112011000111,[.raw 2 0x35f5fd5 6 0x13502013102]⟩,⟨2,0x72c45ee,0x1000100111200,[.raw 2 0x1fdf57f 6 0x12c02013502]⟩,⟨2,0x62444c0,0x110101010021,[.raw 2 0x35dddfd 10 0x1340204040133022204]⟩,⟨2,0x1c8f20b,0x110201000110,[.raw 2 0x35fdfd7 13 0x1934012b01261907012e020004]⟩,⟨2,0x796889f,0x1001010111120,[.raw 2 0x1f7755f 24 0x7d32192f7d2e0b2b0626461a32160a103c0d02ac13013402]⟩,⟨2,0x303f30a,0x1001200111000,[.raw 2 0x1f7f57f 17 0x131021e3505341e2d0129161f0a073c0d]⟩,⟨2,0x3b9cbb7,0x1001210111000,[.raw 2 0x1f7757f 24 0x12e0201963401962d062b012a0a213c1f3c1c3c0e02c511]⟩,⟨2,0x28fc4ae,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩,⟨2,0x350088b,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52d0a22021b04160215020d0f0d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t547.length) := [(0x9950d,0,0),(0x132a38,0,1),(0x1326ac,0,2),(0x66917f2f,0,3),(0x132832,0,4),(0x132982,0,5),(0x132986,0,6),(0x132880,0,7),(0x132988,0,8),(0x132bbb,0,9),(0x6ecf365,0,10),(0x1326f8,0,11),(0x132643,0,12),(0x202454e9,0,13),(0x3a56b0f9,0,34),(0xd1e4db,0,38),(0x96ce49,0,39),(0x11cdd786,0,52),(0x99580,1,1),(0x132905,1,2),(0x13293a,1,3),(0x1328a6,1,4),(0x13288b,1,5),(0x1327af,1,6),(0x1329d6,1,7),(0x13286e,1,8),(0x132845,1,9),(0x132951,1,10),(0x1327b6,1,11),(0x132909,1,12),(0x994d6,2,2),(0x1328e2,2,3),(0x132be5,2,4),(0x13277e,2,5),(0x1328d8,2,6),(0x13269b,2,7),(0x13275c,2,8),(0x132513,2,9),(0x132638,2,10),(0x132c14,2,11),(0x132e06,2,12),(0x994bd,3,3),(0x132852,3,4),(0x1328d9,3,5),(0x132874,3,6),(0x132986,3,7),(0x1328f6,3,8),(0x132906,3,9),(0x1329ef,3,10),(0x125371fe,3,11),(0x13292d,3,12),(0x40623c4f,3,13),(0x3912ad01,3,14),(0x5f328f5a,3,31),(0x5b1776d6,3,35),(0x5daa52,3,43),(0x72df0d8f,3,44),(0x4b07db4e,3,45),(0x2e133bad,3,50),(0x1a17d2ab,3,51),(0x993fe,4,4),(0x132838,4,5),(0x132978,4,6),(0x1327a4,4,7),(0x13285c,4,8),(0x132888,4,9),(0x132880,4,10),(0x4c3ca65,4,11),(0x132ac5,4,12),(0x16f5e5569,4,49),(0x9905e6ef,4,52),(0x994f9,5,5),(0x132993,5,6),(0x132969,5,7),(0x1329f7,5,8),(0x132b05,5,9),(0x13288d,5,10),(0x132801,5,11),(0x132623,5,12),(0x99455,6,6),(0x132b27,6,7),(0x132994,6,8),(0x1328f6,6,9),(0x132ca8,6,10),(0x13291e,6,11),(0x132768,6,12),(0x992d1,7,7),(0x132974,7,8),(0x132ca9,7,9),(0x139e70df7,7,10),(0x1327aa,7,11),(0x13277b,7,12),(0x77778c1,7,15),(0x622d5f23,7,24),(0x3ff7b28a,7,28),(0x3d2271b,7,43),(0xe32e986b,7,53),(0x99503,8,8),(0x132b1a,8,9),(0x132882,8,10),(0x13280a,8,11),(0x13263e,8,12),(0x99626,9,9),(0x132d63,9,10),(0x13269a,9,11),(0x132231,9,12),(0x99101,10,10),(0x132880,10,11),(0x1329a1,10,12),(0x234108ad,10,51),(0x99590,11,11),(0x132d12,11,12),(0x2f30b22e,11,24),(0x3d057d1,11,32),(0x24d18230,11,47),(0x99900,12,12),(0x422bfc4,13,13),(0x1f30a34,13,23),(0x1340f45,13,25),(0x1d172736,13,35),(0x3323546,13,40),(0xaa00ea,13,44),(0x951cd59,13,48),(0x127fa80e,13,49),(0x65e5628,13,50),(0xa5ce5,14,22),(0x45217159,14,35),(0xdc4d99,14,43),(0x16a65dd,15,24),(0x21fbc0ef,15,35),(0x83c43e,15,43),(0x22b6cdd2,15,44),(0x2c997586,17,35),(0x1dff6d9c,20,35),(0x68891eb,21,35),(0x19d1799,22,22),(0xf4a8ee2,23,35),(0x2270829b,24,51),(0x1c89cdd7,24,52),(0x6bbd4314,26,35),(0x183e23c,28,50),(0x26e7700,28,51),(0x7219855,30,35),(0x5808901,32,49),(0x46e719b,32,50),(0x29e08944,32,52),(0x24d9b5bd,33,35),(0x68936b8,35,38),(0x1e659053,35,51),(41227,38,43),(0x1a05f422,40,49),(0x1049d71,43,49),(0x127a340,43,51),(0x32c1e76,43,52),(0x19a4447a,47,49),(0xd0287720,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x73ad499,![0,1,0,1,2,-1,0,0,-1,-4,0,0,3]),(0x1f745,![33,27,1,26,-33,-7,-27,31,-7,2,40,-33,13]),(0x11c0f35,![1,1,-3,0,0,1,0,1,1,2,-1,-2,-4]),(0x124131,![15,7,-27,0,0,13,-2,14,13,17,-7,-17,-40]),(0x67604,![2,15,-32,0,40,-8,7,-32,-8,-8,-4,7,3]),(0x75c40,![10,0,-8,0,24,3,-24,36,3,-34,40,8,-1]),(0x5db22,![6,-9,-14,0,-16,7,18,-7,7,40,7,-14,-29]),(0x32d00,![10,-6,38,0,-35,0,-13,32,0,0,40,-12,4])]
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
theorem conclusion : AffineWireTree.Solves t547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N547

namespace W113Vega13.C04.N552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x10c2466986e53430df6a8b7e8,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0xbc5cee51aa553e6443774036,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x3f797c703112601bdc366db6,0x1101211000,[.raw 2 0x3f5dd7f 34 0x12f0205365a346433192d032b5024019623121f0c1922160a10460e01960701b91b]⟩,⟨2,0x8131aa80108e0e55cda7ef92,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x4c23096b4b297aa1b1c6cf02,0x1001000111200,[.raw 2 0x1f7f57f 28 0x135024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0xeecc88a357a1076e7c16300,0x1010110101120,[.raw 2 0x1dd775f 17 0x5360a24021f0219041402100f0d013702]⟩,⟨2,0x8251bad5c6ad4719ff8957e,0x1110010200111,[.raw 2 0x15f7fd5 34 0x5365a346433192d032b5024019623121f0c1922160a10460e01960701b91b012f02]⟩,⟨2,0x18fc8ff62c708739e9ba4374,0x110111000211,[.raw 2 0x35d5ff5 28 0x4b334b2d032b012a022619256e1f1e1b1e190a0e140d029317013502]⟩,⟨2,0x4ceeb7f1c7e31f0ab6895772,0x110211000111,[.raw 2 0x35f5fd5 28 0x4b334b2d032b012a022619256e1f1e1b1e190a0e140d029317013102]⟩,⟨2,0x255aa73b5a1a7aa267a31a3c,0x110001020111,[.raw 2 0x35fdfd5 34 0x1cd3701cd364b33412d032b04211e20521f1a1b1e190218200e1c0d029d1b012e02]⟩,⟨2,0x5f923eef5c204f3494654fdc,0x101001010021,[.raw 2 0x377ddfd 17 0x1370205360a24021f0219041402100f0d]⟩,⟨2,0x19bc0f8a5ba83e135c54c844,0x101011020011,[.raw 2 0x3775ff5 33 0x13702070401a03619330a311930232d412c01290126221f141d0a171e1401d219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t552.length) := [(0x789a14bd4ce15228b6d3b640,13,13),(0x64ef9d22b259d654580d903c,13,22),(0x16be0d00df36388d8a476b14,13,28),(0xdec6248da51080b55ce684ae,13,50),(0x4260a07260d0c1535364937c,13,52),(0x1f2fad76dcd166e13313afaa,13,54),(0xba469a0e5fa09fe08c4f7ba,14,39),(0xc217d47b03c30f50366d06c4,14,52),(0x22a1658118a9a51e44061660,15,31),(0xc5c83b8673a2b0ed2a2c6346,15,51),(0xdbb6236aa2ad96beaa0f26,15,52),(0xa38ba01616d7d4a393694922,15,54),(0x18ba10cbb57b4d0c0cb4fc40,16,31),(0xbe52679238264b08ba7e370,16,35),(0x4f95e009b593f4c49a3de7c8,17,50),(0x5e4386412e3cc4f8a5f677d2,17,52),(0x1b0dd870a2aa29b3479ac0,18,43),(0x1c9c9919894991fcd5d350e44,18,52),(0x25a0b9d25047d6768e728b9ec,18,54),(0x7a78e34dc535ceb8fc51e73c,18,55),(0x7064f598c84f068beab44b1c,20,51),(0xc59008fb3d74cf8753e20778,22,22),(0x51e71f63b5e96e4c7f1c3000,22,24),(0x10e25ee25c63433ec191de98,22,41),(0xcdea6dce152411c1e40266,22,43),(0xbbc874aab39b41aeded9b72a,22,45),(0x4a303af04e4fb5e645aa4658,22,51),(0xffb7c180d11316280522214,23,25),(0x778050adc481acc943474866,23,47),(0xcac7fd5e00020146fe0dbaa6,23,55),(0xdf2d94bd79989ae628172f8,24,24),(0x1ed108014f1d8bbe8886eb50,24,25),(0x1137e62a18c74b122bbd934ac,24,35),(0x36fd3fd1d69a1fdfdb00562c,24,51),(0x91997838d00f150a5b8cd08,25,27),(0xd96f489ae525f6a62eafe94,25,28),(0x299af7751270d3d6231bbfbc,25,29),(0x13cef1cab6b435252276e4f8c,25,31),(0x31243fdcce1e962e8b08b06,25,38),(0xfb7a69ec85d115bb7e234e,25,39),(0x9291c1fa4aa61f4d6435992a,25,46),(0x17d3ea5faee7edf6701ef584,26,26),(0x10b211e4b9bf468a5934e433c,26,52),(0x6c91fc3a7a5d6fbdc0bc68a8,26,54),(0x12c670cafa00e4b2c25be087a,27,45),(0xadee2c555f754dcc66a6d1dc,27,51),(0xe78a1b77ccf47b2854222978,28,36),(0xfbc4c432050e0685fdbbc4ee,29,47),(0x13ade3e5aed82c1e42571084c,30,31),(0x1c5ff5d859b837ea24789e8c,30,36),(0xbf38ab8113098b47cdaa80e8,30,45),(0xd2375a30577f88b154640a1a,30,52),(0x167225fc9a6d5bd8cba154584,31,31),(0x7377d7d090f044764e134d6,31,43),(0x24ed9eae1c2372d469ee9910e,31,51),(0x11b37479256400ac7a1b538f8,31,52),(0x15b06313b8c0097a9876f3ec4,33,35),(0x8f91651d4eeb5acbed28c66,33,51),(0xfa02902d695fd262f6ed3adc,33,54),(0x162ae224927868e3f0df99e66,33,55),(0x6dd383b74fa0ec83612c4ffa,35,41),(0xdde94741d2c4fcecaeef710,35,43),(0x6d5fa9ef21883c88dc591440,35,48),(0xd24d75601e28ba70dc9f80,38,45),(0x1a12bb9a6182441d73b88a40,38,47),(0x4095652577f9736c5d76e3aa,38,49),(0x5389ac691bf45b0449fb9f4,38,54),(0xf5e820be341d04c551d03d,39,43),(0x39bcc917ed569b0769b7814,39,50),(0x20b9b180b343987431153137,39,54),(0xf95476bba9cb526618cde17,39,55),(0xe883eacf635fd9b9dd1c00b,41,47),(0xbded6581f685a03ae187a34,41,51),(0x3b1d243d6b2eb6860fecc463,41,55),(0x7649b8d5d2a8dfb028b946,42,43),(0x36671e7c8b16149ef18e121d,42,47),(0x2ab5d10769a92f72dae71a6,43,50),(0xc82bcd2ff11de9aa085185f,43,51),(0x3e5dd84982e89fa7be72685,43,52),(0x370a5dde440a19957eb96470,43,53)]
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
theorem conclusion : AffineWireTree.Solves t552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N552

namespace W113Vega13.C04.N554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1e755faf517e0680372a0,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x1f6fd84485cd56be50500,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020138020004]⟩,⟨2,0x8ac2bb7eb3981a9fda10,0x1001000111200,[.raw 2 0x1f7f57f 28 0x135024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x91ab90eaac37390d00e0,0x110211000111,[.raw 2 0x35f5fd5 28 0x4b334b2d032b012a022619256e1f1e1b1e190a0e140d029317013102]⟩,⟨2,0x16f1a8e3c6682c3c96010,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x91734811312e291900,0x1110010200111,[.raw 2 0x15f7fd5 29 0xf3719341e33012b1e23061f021a061904160210120e14072d19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t554.length) := [(0x2be10d7826bb9ac986be0,7,16),(0x151518aeef53251ff7da0,7,20),(0xd951bed6bd8399606d00,7,30),(0x5455cd769d0bec08ec780,7,31),(0x599631d285d30749d820,7,41),(0x86e54d6f5503e4e223c0,13,25),(0x2e598921979754be27be0,13,35),(0xed5768ebd270d691fd80,13,49),(0x52ef0162ae7b0e523ae0,13,50),(0x1f9c252a0be50591e41f0,13,52),(0x341d3e8a4bf3e5e430ab0,13,56),(0x213aee8da3529338cd20,14,35),(0x7eb94cf55799f83cdde,16,43),(0x7ad9b719a9c16f151080,17,52),(0x3a221b4a30ba9bef62920,18,35),(0x4ee7a150535a518f5da,18,43),(0x1ca9a03ea67379c1d0260,18,52),(0x214df3da24a950ab2420,18,53),(0xa8e3034d6c2dc1a9a78,19,43),(0x239ec75564bc5815a650,20,25),(0x245b4b57f8d07952eba2,20,43),(0x28db0e393953747127660,20,51),(0x32427c07f63761fb9550,21,47),(0x8644efede29683d1f2e0,22,22),(0x1cc4c490ed5e6faab30,22,25),(0x285382c598ebb224d8440,22,46),(0x2f2bd3f6877abb5f8c9a0,22,54),(0x31d612e4e72d5674d62c0,23,46),(0x12b6dc014d66cb75e7130,23,51),(0x46cfb3cafb16ced78f50,23,54),(0x1a2422e8d454eaff02f0,24,43),(0x28ea1dbe0050db2e20960,24,51),(0x526fcb544abb2312a9c0,24,55),(0x17db411a937a133da1c0,25,25),(0x9a58f333cb632cd1ac70,25,26),(0x459eec61aedd90096560,25,29),(0x11d8147cebd1f9c8a9e20,25,31),(0xdde6e127ba9f4829a020,25,33),(0x59eecf69a2f9b3e3f658,25,46),(0x1cdea3dc4f42b5eace1a0,26,51),(0xb3695982115755160420,26,54),(0x15eef89b91ada4d0607f0,26,56),(0x9d2a95492a24f56488,27,43),(0x137ae1f6d96c75ceee2f0,27,51),(0x42cc3780b02addf79c0,28,43),(0x39ace4635eed0b9c5d80,29,47),(0xc998bf7363684da2fea0,29,54),(0x2d4fe5aec2bd46db60a,30,43),(0x1c0bba051863fbbfc7920,31,31),(0x236750ef630b6e1adea0,31,43),(0x56bb2fb7f33a396aedfb0,31,50),(0x128fbdcd5178d4756dd80,31,51),(0x3e14c999b0f08210e7f10,31,54),(0x1a8c5a7b5a967ef718f40,32,50),(0x7d26b51ec50e52074660,32,52),(0x94309b6f02545363b810,32,56),(0x2f745166bd2e4492a3980,33,51),(0x206784df0b665cdf6d9e0,33,52),(0x655112832a873735a8b0,33,54),(0xc3ae9f516c81e736dbf0,33,56),(0x2b3f757d0877176fd260,38,47),(0x5efc24f61dd01ec454a0,38,49),(0x1e26e2846eab8b6828,38,51),(0x67bbe06ba0f1f0c6c7,39,43),(0x2635ede5cdab4bd52250,39,45),(0x45b5ce29260a2d7c358f,40,43),(0x6edba131b2a9843ccaa0,41,47),(0x46f829f9eac17601d198,41,51),(0x30986da9bf2d199a9f58,41,54),(0x96c450c9dfc0de8b58,42,43),(0x1c0ae5dea3a160b38e00,42,47),(0x3b9df88a6877720c978,42,51),(0x34879f20e674bea56bf4,43,46),(0x1f5a6e3375657c513cc30,45,45),(0x415ba480eeb6fd594e278,45,47),(0x3d6a47c151b66fa9525b8,47,48),(0x10132d53619a5660a5d60,48,53),(0x993773ff58ae11cbb1800,49,53),(0xaf8c0e3489381fb65468,50,50),(0x31910122455709c3bb4f0,50,56),(0x1e0ebf43eedb11e37ab40,52,52),(0x459d93a56e3fec83e378,52,53),(0x14f25392fa2f5305f10f8,52,54),(0x810a476d915bbb6a77da0,53,56),(0x997630d4b16eb9147230,54,56),(0x57cfdb110fa5e6faece0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N554

namespace W113Vega13.C04.N556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ddd633296659aa89b8,0x1001200111000,[.raw 2 0x1f7f57f 22 0x1310219393238022b032a02290226501f1e0d01c811]⟩,⟨2,0x301c16c5dd7f9a9ee6,0x1101211000,[.raw 2 0x3f5dd7f 37 0x12f021438553701d23401dc33082b01e623321f3619321610100c0f018e0e01aa0702ed1b]⟩,⟨2,0x19cc43571162d47ceac,0x100101211000,[.raw 2 0x37ddd7f 22 0x1320219393238022b032a0229022650161e0d01c811]⟩,⟨2,0xafaefb654e5d739d60,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x131020a3805331e23041f061e0219060e020d1911]⟩,⟨2,0x14bb3a74e0b616538e6,0x100121100,[.raw 2 0x3fdf75f 29 0x139020304012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0xa1805456a1643dc2d2,0x100110200,[.raw 2 0x3fdf5ff 27 0x13902019635042701260a21641f0a1a28162812280e460d029315]⟩,⟨2,0xa58df3212a2bcc4dc,0x1101121000,[.raw 2 0x3f5d77f 19 0x12f020f3905350a34061f0416020e080d0a0f]⟩,⟨2,0xaf26433079ca47a3fa,0x100101121000,[.raw 2 0x37dd77f 19 0x132020f3905350a31061f0416020e080d0a0f]⟩,⟨2,0x1421e23e43cb871b8cc,0x200110100,[.raw 2 0x3fff5df 25 0x1390205340532193105250c1f021d02190416060e040d1415]⟩,⟨2,0x113fe8828c1a2b0a18,0x110111020011,[.raw 2 0x35d5ff5 32 0x4b391936323319324b2e012b01293224501f0a1e141d1419460d01c81b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t556.length) := [(0x6ed12bbf9b51549b70,3,33),(0xfc6aca5ed2e5b4677c,3,41),(0x79510794e002fb92dc,13,16),(0xdb63ffd170f197e28,13,25),(0x2267fe613c549307e0,13,29),(0x9e90600d50fa5199a0,13,30),(0x16c04fc3e7a7d0485e,13,39),(0x4c503d9666eb4ebdb2,13,41),(0xfa7c1f1d9835b3ae2,13,43),(0x16a6d4a26a5fb1fed6c,13,50),(0x237f8ef865379586e0,14,39),(0x4b4000ca92358c2e40,15,22),(0x131b1bbf29dbc30088,15,25),(0xa359af8bbdb2cc137c,15,31),(0xe53ddc83dc567b34b2,15,46),(0xbe0d8db107c8fd66ca,15,47),(0x65edd91a5456a3fc68,15,49),(0x12050373b3c236c9bd2,15,51),(0xcc287c9ec99126c134,20,22),(0x16c3283e9e11b00190,20,25),(0x928dd6c4aad7a074c,20,43),(0xe4fd9f934af0eab66c,20,51),(0x10d52ade59e696c04f2,20,54),(0x4ec8f598ed6fef2f6,21,43),(0xe74733957a06a58fd4,21,57),(0x19cf0602eb6c3320c20,22,22),(0x1305d6d1f85274d9064,22,24),(0x3c66873ecf35f9b4e8,22,29),(0x301dc8c9a7767afc58,22,33),(0x37e0c8f7f4b31f53e8,22,41),(0x201f3e65e2e5c7dc5a,22,43),(0xd7b1feea94c4e872fa,22,56),(0x35c35f2e276236f1d6,23,54),(0x7a4195ef11d1d653ac,24,25),(0x3d496ad103fcb6ba8,24,43),(0x1634997ea5bedfde9da,24,50),(0xefef01dec377d3cd90,24,51),(0x15815945a95a7c60bc,25,29),(0x15815945a95a7c60bc,25,31),(0x10bbbf34a04a9c3054c,25,33),(0x129379058a04b3a896,25,41),(0x2d4c236eb892112dc,25,43),(0x16fdc549b723bb59db2,25,46),(0x138d467639c33a050fc,26,31),(0x1f783aadc326ac9130,26,46),(0x2c24db8328529800a88,26,49),(0xc86fc47d50acaa641a,26,51),(0x3165cca33155dc97896,26,52),(0x6ee3a4bd0335958de0,26,54),(0x97e806f3a06a01e2a,27,43),(0x14ebfeb8a346205406c,27,57),(0x2dae3d3664fd23ee5b4,30,31),(0x3d731ae2c970e3dfc8e,30,57),(0xb742f8112b91d3b268,31,31),(0x7429c9ed5d34b280a4,31,32),(0xc8c8d1cc0b5db6cea0,31,33),(0x1ed267b1551089dfc2,31,41),(0x108a4fb6f412f7c8c86,31,56),(0x2b2453aa24c5da889a2,32,49),(0x25a295c02ee057e266,33,49),(0x13f65be175f0a7c08b4,33,50),(0x20ffefc296e35afeb1c,33,51),(0x31aca52307fc995db62,33,52),(0x5f27876621a23f4548,33,54),(0x1bcec494ae984d93f76,35,48),(0x4634319e42dab33497,38,47),(0x2c1848a8172d0a07e3,38,49),(0xf62e280bf25fc69a8,38,50),(0x95d00710e625c5896d,39,52),(0x226da0a8bd508787a0,41,46),(0x8fcfd70f7851527668,41,47),(0x3fb8bab94f776d5866,41,51),(0x2cd03a1afede61c2d9,41,57),(0x4d19e4f1eea4625e5f,42,47),(0x4b2e90b8bedecc517c,42,57),(0xd591d5c8702c2f821,43,46),(0x7e2af4e3f589bfbfac,43,47),(0x1dc814220a5647145f,43,57),(0xb825da0d9828117f2f,47,48),(0x9a48a30893a8cf06c3,48,50),(0x1db21e23a93767980f9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N556

namespace W113Vega13.C04.N557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x54f343d14cb107be606,0x1001200111000,[.raw 2 0x1f7f57f 22 0x131024b38032b012a012901263225461f1e0d01af11]⟩,⟨2,0x5a8f2f2e7c4c1c0ba28,0x2000100110100,[.raw 2 0x3fdf5df 6 0x12d02013902]⟩,⟨2,0x18655e3e38dfdb99832,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x131020a3805331e23041f061e0219060e020d1911]⟩,⟨2,0x3df8bbaafba06813168,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x160c6210e7fb849e118,0x1001000111200,[.raw 2 0x1f7f57f 22 0x135024b38032b012a012901263225461f1e0d01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t557.length) := [(0x82246732f6981ae3938,3,22),(0x15bb3e2410d8c5ee890,3,25),(0x23826bb35bb28cb0e03c,7,31),(0xe59f2828392e096464,7,39),(0x3c0af02ab92fdce9ae4,7,41),(0xd614b60fd8eb648,7,42),(0x1f3f5e8592f65b2dc90,13,13),(0xf448519a27a32bfcaac,13,35),(0x8780e97140739c6eec,13,47),(0x65302b7a097fce1d37a,13,49),(0x408e1c8d15488e27038,13,52),(0x4c0ca9041dcb2ba2520,13,54),(0x1af365ffd46179c508,13,57),(0x56ccbf5eb5d4fc8fb9c,14,35),(0xbf9924e5ad1b8a51ac,15,50),(0x2104f4f3b0d34cfa710,16,54),(0x8cfd3c3a3bfffff5604,18,35),(0x69a20dafd71b313578,20,43),(0x7a19915d2a9dea5f7a0,20,51),(0x56a4b713de3bfa327a0,20,54),(0x332bb25ab93857b388,22,22),(0xef4ee94c15a89ae46c,22,25),(0xa71b6a706b87ca7c2,22,43),(0xa99ff2d79298b3dc8be,22,46),(0x2e121ecc593ee74eb1a,22,51),(0x4631609610ebdcc9634,22,54),(0xfbcd9a296a5cd3738,23,43),(0x4856f47fb5ba66f235c,23,51),(0x15f935ea27a50054136,24,49),(0x1359421a7b4afeb6ac0,25,26),(0x23f8fd06f95f7fbac7c,25,31),(0x354e257d1e1841ccfe0,25,33),(0x29d881dca750644d7d0,25,46),(0x1dbda9a1d1b0f63fe04,25,49),(0x207d3373ad7c05dc640,25,52),(0x1a43187eb8dd0057b40,25,53),(0x66e777f5ecea85b018,25,54),(0x313f55e655e9c02fdbc,26,35),(0x4cd89b2b6218ed8ebe4,26,49),(0xbd879629dbf857a13c,26,51),(0x2b6f879639d563209d8,26,52),(0x125c316e9136c178194,27,51),(0x86df7bad7385b10fd4,28,51),(0x1dc766f252b32226820,29,35),(0x19ccfbc05b98cc0f68,29,43),(0x242b3b3b9f42f11d88c,29,51),(0x4ce30d7199a844aa458,31,31),(0x761f74849d6eee96be,31,43),(0xef108d88905b492adc8,31,50),(0x2da4b6f256d86e207ce,31,51),(0xb922f86e35d60e0c1e0,31,54),(0x28f8a70f53577eb828,31,56),(0x4838db150b049dae0f6,33,50),(0x5a87de1f0bf3462ee44,33,51),(0x71c7457c0bc348c8f70,33,52),(0xa2eec0539c3b1156a2,35,39),(0x51fb149d14ece98888,36,43),(0x601057e0832a3e9281c,37,45),(0x13e63c9609c1ad91a01,38,49),(0xe61eb767168a0481d3,38,50),(0x6b778c8d0f24515e2,38,52),(0x1d5293f45e5522d124,39,53),(0x14ccf24a7a9ff90be0,39,56),(0x7125beed46b82d5680,40,43),(0x42b447568395ea66c,41,43),(0x188d3b01dea6237b8a6,41,47),(0x5da5bbf35d0a6daa82,41,51),(0x4766c432065b3695c,42,43),(0x93fe8abfffe6e4a2,42,47),(0x6323cfc957930976c,42,56),(0x52d50ba900ea853eb0,43,49),(0x247473d4c7c4652954,43,51),(0x192f05f01cde44779c,43,55),(0x6f1653737c8d346330,43,56),(0x75fbd8446103a59748,45,45),(0x15ffe85c5f8288ad00f6,45,47),(0x3aaa4c0b125116d862,46,54),(0xa7402e3c6177e684,46,55),(0x52357e248b4920f784a,47,48),(0x6ec8f09d6481d5d56c,47,56),(0x408a9d5ddcd50e9253c,49,53),(0x61ba10fac2eedbf8ca0,50,50),(0x2c46829c8208d3984a,50,52),(0xc00055cacf3a9232cbc,51,56),(0x1061263e078081004806,52,52),(0x13287eb972bb66c49c00,54,57),(0x17381a5e59b9c4fdfecc,55,56)]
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
theorem conclusion : AffineWireTree.Solves t557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N557

namespace W113Vega13.C04.N560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1fb02b7154191ceb84288,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x186b4c82e670c34398070,0x100121100,[.raw 2 0x3fdf75f 26 0x138020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x25ed1bc66e3c40037410c,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0xfead159f2afbf9f02d92,0x1001100211000,[.raw 2 0x1f5fd7f 32 0x13102643701a533042b02b6232c20541f1a1e041a42192815460e120d02f719]⟩,⟨2,0x1c0c9cfff4586e6ec67c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x19371e342d33232d012b1e245023101f0819161608101c0e100d641b012f02]⟩,⟨2,0x1e0c79f0176a19a10697a,0x200111100,[.raw 2 0x3fff55f 27 0x138020a36053414310a251e24061f041d04160215080e060d2317]⟩,⟨2,0x270092458213946df7b2,0x10200111100,[.raw 2 0x3dff55f 10 0x138020a040136020c04]⟩,⟨2,0x1532a0372e47cc4fb6fc,0x110111020011,[.raw 2 0x35d5ff5 23 0xa3805331424041f021e041d0219080d14071913013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t560.length) := [(0x560ddc626486afff4c6c,10,41),(0x1bb78b9161647cd86bfe8,13,13),(0x40cecaaeed40afdccb0,13,16),(0x9cab8391e8f728a16f88,13,20),(0x2221a9bc4421722d4b86c,13,22),(0x6a50cd852a5081183d64,13,25),(0xfeab54f2bf3ca945896c,13,29),(0x22af139a33fb1880092d0,13,31),(0x2a6a85dc8e1d5dc4e488,13,39),(0x2d84d66df6103f4d0dc2,13,41),(0x1087b7821c0ffee6f6e54,13,46),(0x454adceb737b381d0dfc4,13,50),(0x472e3afd090c57253d5b0,13,52),(0x61e284d469cb14e36d2,14,39),(0x91225c284a356472c1a0,15,31),(0x20df87fcb9753d3f200a0,15,47),(0x199536ac8ea9e59d48cf4,15,50),(0x21b99547a26e7c1438366,16,52),(0xb0c36e156d6246249f56,17,47),(0x5010aeea41df8ac71f9ba,18,50),(0xf97534ce691a34468b54,20,22),(0x1eef48d1bac7ec0ed8c48,20,51),(0x161759ae1a30ab447746,21,43),(0x1c3c37e241f3d872d92e0,22,22),(0xcd384b8c609a5474cbd8,22,24),(0x715a750fd3654aeeaa88,22,26),(0x3ea9b752c21eae7c9a94,22,29),(0x153001f019fc3c837175c,22,33),(0xb67eb453a1f3c6b87da,22,41),(0x3a0d19b7c8970892af376,22,45),(0x28eb68f8801ad30bc459c,22,46),(0x11534c411f7a51405e4bc,22,51),(0x32a5b1ba15a8e4568bdc,23,25),(0x4cd637baa1236c79b350,23,35),(0x223b6c19733fb9ece4110,24,35),(0x2e1754e5de346bbed93c,25,26),(0xb86f9400ec88adb380,25,28),(0xa30287ef901f9b40eb48,25,29),(0x4bd7da27acdef82494c,25,30),(0x1d679f8b41557cd350c1c,25,31),(0x36d5eae136a102c3758c,25,33),(0x1ed6bf3703fdac505760,25,41),(0x149fe10c3eda415860dd4,25,46),(0x537be86530dd995f07c0,26,31),(0x1b3492e39538a601a4e1c,26,36),(0x4d65861ce40b07e346a2,26,46),(0x181a9e77bd664537c7fa4,26,49),(0xebf77dae3da6a4a76f78,26,51),(0x305c89e8b679124a24dca,26,52),(0x1b495142609c634779280,27,51),(0x1b41a95d1f27daa3058c,28,36),(0x21dde9270dc3631d33868,30,31),(0x2028c1c28037d043cbaa0,31,31),(0x86c568d4de6cb2d331c8,31,33),(0x1aa21ad0f4b72cf22ad0,31,41),(0x15d826dae5bd3751486a,31,43),(0x2ef7593b25e982352c304,31,51),(0x6a29c3a78d2c489831c88,31,56),(0x8e5d2bc80936cd965e78,33,49),(0x154233e3a88f5c6d989d4,33,50),(0x85258c397d7f1fc5d118,33,51),(0x3ed0e0a56a0ea4200f79e,33,52),(0x15bd05d16ee2e0a143c6,35,41),(0x68f7f812032003272220,36,38),(0x6b29518445874fb6f5a9,38,47),(0x81e4466c2efc9999d8a,38,49),(0x2a597caa8f078f2c2515,38,52),(0x16ffe23f5e43d824c6f3,38,54),(0xa5c18c56710505dadf2,38,55),(0x9b6eb223c05e75a752,39,43),(0x23103941691bf28b47f8,39,45),(0x2b1618b9f23bd51a4bc4,39,52),(0x19d2341e04093fbfe4c6,39,55),(0x65e0a462360356fb4b4f,41,47),(0x215d8bb36db26296a15a,41,51),(0xd62b514f134269c7249e,41,56),(0x8944c0cdc93bb083bd,42,43),(0x3996039a2b94b90153a1,42,47),(0x2b5d7a265320869e7e1,42,51),(0x78022dfe6ba51662651,42,55),(0x15f66dc4e9a400214a2,43,43),(0xad77d067ab6818d950ce,43,47),(0xefdd2bd9a57c706b3e,43,54),(0x2cad244914209091b1c4,43,55)]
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
theorem conclusion : AffineWireTree.Solves t560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N560

namespace W113Vega13.C04.N561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xbc78f9e,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x20c78b88,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xf0baeda,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t561.length) := [(43264,0,0),(85707,0,1),(86673,0,2),(86292,0,3),(85991,0,4),(86231,0,5),(86494,0,6),(85762,0,7),(86326,0,8),(86265,0,9),(86231,0,10),(86301,0,11),(86530,0,12),(43902,1,1),(85490,1,2),(86419,1,3),(86954,1,4),(86240,1,5),(85663,1,6),(87473,1,7),(86335,1,8),(86310,1,9),(86476,1,10),(86324,1,11),(85783,1,12),(43637,2,2),(86111,2,3),(85578,2,4),(86133,2,5),(86643,2,6),(85305,2,7),(86145,2,8),(86149,2,9),(86108,2,10),(86262,2,11),(86761,2,12),(0x854050f63,3,3),(86695,3,4),(85041,3,5),(84950,3,6),(0x1f002b92,3,7),(87575,3,8),(86450,3,9),(86327,3,10),(86449,3,11),(86898,3,12),(0x76f3dc8,3,25),(0x8ad41f0,3,43),(0x3ccb99f0,3,46),(0x201afbde6,3,51),(0x73793f8d,3,55),(0x4b45e9f63,3,56),(43414,4,4),(86144,4,5),(85761,4,6),(86911,4,7),(86622,4,8),(86421,4,9),(86462,4,10),(86354,4,11),(86105,4,12),(43771,5,5),(87505,5,6),(86966,5,7),(85161,5,8),(86226,5,9),(86304,5,10),(86168,5,11),(85648,5,12),(43873,6,6),(86401,6,7),(85115,6,8),(86162,6,9),(86205,6,10),(86141,6,11),(85888,6,12),(43859,7,7),(85829,7,8),(86336,7,9),(86487,7,10),(86250,7,11),(85459,7,12),(0x4491c25d,7,22),(0x15882dff,7,31),(0xc05d05b8,7,36),(0x15c2fe406,7,49),(0x16053b9f7,7,56),(43725,8,8),(86443,8,9),(86336,8,10),(86448,8,11),(86857,8,12),(43168,9,9),(86317,9,10),(86309,9,11),(86313,9,12),(43157,10,10),(86300,10,11),(86197,10,12),(0x2d9592a,10,25),(0x2455f6ce,10,35),(0xaad3522,10,40),(0xc427609f,10,49),(0x1229eff7,10,52),(43151,11,11),(86321,11,12),(43408,12,12),(0x64d2dff9,13,35),(0xa5016efe,13,36),(0x2154a3ab,13,50),(0x15e9959,13,52),(0x70d5db7,14,35),(0xc2fc275,14,50),(0x50aeef5,15,47),(0x275f24df,16,51),(0x5a90f8c,17,47),(0x2ce500,18,43),(0x25b2fa,19,43),(0x5c9e821,19,47),(0x1160d606,21,35),(0x1ff8e4,21,43),(0x25e6a8d,22,43),(0x5ec76916,22,45),(0xb99b86,22,47),(0x14902622,22,51),(0xdba7e00,22,53),(0x755da6,23,43),(0x2453f960,23,51),(0x1563048,25,25),(0x77ed56,25,46),(0x2a3dbd47,25,49),(0x836b72,25,51),(0x15ca14a5,26,47),(0x18b607b0,27,47),(0x45d180,28,43),(0x15548d6,29,50),(0x1c6ab8c9,29,51),(0x5d9042,30,43),(0x58d6a2a7,31,35),(0xd7fa07a6,31,36),(0x308fca2,31,43),(0x56eecce4,31,45),(0x1e29fa5b,31,46),(0x7b9e554,31,50),(0x27ff5115,31,55),(0x48099c5,32,36),(0x1952febe,32,47),(0x4fcd467,33,47),(0x49f293a7,36,45),(0x105e1a1e3,36,47),(0x258a1309,36,51),(0x146d17846,36,53),(0xcc2b22,37,43),(0x134b4b20,37,50),(0x5c665d1,40,55),(0xabce74,43,44),(0x58c9284,43,49),(0x195241d,43,52),(0xc2fc72ad,44,47),(0x2bc4ce26,44,55),(0x83e45b,45,50),(0xfde84fdc,45,52),(0x1f1d5dd3,47,47),(0x46a9ca84,47,52),(0x4bc2558,49,51),(0xc4766166,49,53),(0x1fc8cd4f,50,54),(0x52ef5ae4,50,55),(0x1d086965,51,52),(0xc22700d,51,54),(0xacd5e2a,51,56),(0x603e43b8,53,55),(0xce7055f8,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54278,![16,-40,31,-5,-26,-2,17,-39,-3,-3,-5,-1,17]),(0x5125a,![1,2,2,40,7,-38,-38,-19,36,3,0,4,19]),(0xbc1fa,![8,-32,22,-2,-33,-1,15,-40,-2,-2,4,-1,15]),(0x91df949,![2,-1,2,3,-3,3,-3,3,2,1,2,-4,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N561

namespace W113Vega13.C04.N563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f3a66c671e33c16b74ca,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x13e258ee5c88be09ebbec,0x100100121100,[.raw 2 0x37df75f 10 0x138020b040137020704]⟩,⟨2,0xe8f5ab0d050f09a1162,0x100111200,[.raw 2 0x3fdf57f 27 0x13802012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x5607769315caadd80bcc,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f023c344133142d022b3c246e230c1f0619181606102e0e020d64077d1b]⟩,⟨2,0x1e305c7a4fe3badd5137e,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x93d1f1445d2b02da9abe,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13102053805330a23021f021e0219040e0a0f]⟩,⟨2,0x278e861406d4bea68517a,0x200111100,[.raw 2 0x3fff55f 29 0x138020a370f3605332d3101290a251424101f02160210120e040d3c19]⟩,⟨2,0x1d81a70513c218f558d2,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d020136020a020306]⟩,⟨2,0x4b1e1058c6d62726b02e,0x1001010121100,[.raw 2 0x1f7775f 32 0x135020704019637019633019632062b012902ac240a213c1f3c1d3c0d03db15]⟩,⟨2,0x85015c93b9fcf1cad752,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3c344133142d022b3c246e230c1f0619181606102e0e020d64077d1b012f02]⟩,⟨2,0x4d3917d92b13ef3fa016,0x1101011020011,[.raw 2 0x1775ff5 23 0x538053605350534021f0219020e040d0a110138020a04]⟩,⟨2,0x389eaac1510c6f6f9f72,0x1111001020011,[.raw 2 0x157dff5 26 0x5f375534042b261c04120210020f240e280d01be130138020704]⟩,⟨2,0x1c61a535df64b1aece52,0x1011001020011,[.raw 2 0x1d7dff5 10 0x137020138020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t563.length) := [(0x83b0f032ae9a5bbc9bba,3,41),(0xc01c7b3267756b1a0a04,13,13),(0xe09dba2a338c63b7ca60,13,22),(0x78eac375f49109f8a58,13,28),(0x419e050b00edd93fd290,13,29),(0xccae363522c2c9174310,13,31),(0x17df9c2edafc453ca302,13,39),(0x34df1973977d5765d504,13,41),(0x34f1d1c782781468d2618,13,52),(0x1425335e0a6df14a8394,14,14),(0x38864fbcfe91d5a5fa88,14,29),(0x24204c6390356de26cc2,14,39),(0x1411282d541f799da0ae6,14,54),(0xdfe7fd5914239e74a3ac,15,22),(0x5424e2ac25d142b7f534,15,51),(0x2192ce573e28aa9bec9ec,16,46),(0x12f9d2932e47e4c5230f4,18,52),(0xb8d9a871da4ae0d64a4,20,25),(0x1318933442b0b13598d38,20,51),(0x231efd2aa094bdfbc869c,22,22),(0x1fc07d9cb60e6e5887dcc,22,24),(0x8539927cd1f309b0de38,22,33),(0x2b52f77937d6ec5f22be,22,41),(0x180a54f64f513750d030,22,43),(0x17a0df6a784f1a260a7e4,22,45),(0xc69f1bc2b18e36eacd0a,22,51),(0x2bd082550f59b651f2b7c,22,55),(0xf1e649162baaf3772ffc,23,25),(0x7ac354957de08f565534,23,50),(0x86629a79853851fad29e,23,56),(0x17305efb68491ba06194,25,25),(0x104c79835a424dd2bee68,25,29),(0x121fed6f3af6fd9a8e528,25,31),(0xde4311ab2df85ff9d52,25,41),(0x3130141914603aef8bcae,25,46),(0xc8c655d0946838f0d260,25,47),(0x1737e56f15c545dafbee8,26,31),(0x40f3b9b23f429671bd0e,26,49),(0xbc457dfe38c5b123806,26,51),(0x49be31ec4d3a23c985594,26,52),(0x149cea3e4f0d34fba2b78,27,51),(0x246df90d32eb0addb164,28,31),(0x3b54efe71f8b8cbf02,28,43),(0x1532440a08d37689c97ea,28,55),(0xbd87052005fd12be6354,29,35),(0x251b259b54c83d5b7bf50,30,31),(0x6f17ae66ad24fdbfa908,30,36),(0xac9b453e214a54cff036,30,55),(0x16133571d6e9bb084a9f8,31,31),(0xc0fa6b7b0a77136cd310,31,33),(0x10e30eb56f5618878cd8,31,41),(0xed7fd0041542b66f872,31,43),(0x4008f3012b42a72b9a330,31,51),(0x2120dc50274932c0efec6,33,50),(0x3d8e86d5e4935c4781b2,33,51),(0x5a924b3bb5fa1fa17474a,33,52),(0x24b714b42e90444c2d2,35,41),(0x5222b936af9cbf81946a,35,42),(0x9473e454c4f8a6c8762a,35,43),(0x5594c33dff9c13841fda,38,47),(0x1024d6a276728256b161,38,49),(0x67eca386bc8ff315d2e5,38,50),(0x3f6243629d93d8428b3b,38,54),(0x142694459428ae51fc0a,38,56),(0x13ecd4e88f2d097a619,39,43),(0x5a824c03958e1413881e,39,45),(0x3179f5c4895122d21ede,39,52),(0x52016241f9c9fe793713,41,47),(0x45e34c7d9e644d880b2e,41,51),(0x4de3e9b5e5c27e5903d8,41,55),(0x3b3e8f50be00411de0a8,41,56),(0xb16c2079f272e57fd70,42,47),(0x2956be2cf3113dd20238,42,54),(0xb2c66507cb447b7ee6bf,42,56),(0x31a02dbc022578176b5e,43,47),(0x1221c05e66a81dbadff,43,50),(0x598a313a1439e8498d7b,43,54),(0x500f3027fba3a4228ef9,43,55),(0x170d4a7bf76fa37fad641,52,52)]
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
theorem conclusion : AffineWireTree.Solves t563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N563

namespace W113Vega13.C04.N566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1aceec08d0718caaa4437f262,0x1001200111000,[.raw 2 0x1f7f57f 30 0x13102193a32334b2d022b022919250a20641f1e1b14191e0e0a0d029319]⟩,⟨2,0x241d64043b144a3b4ce296052,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x1f42e4893d5336833b989806,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d020136020a020306]⟩,⟨2,0x1a607c435809dee936cad0902,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b01290a1814160a150a0e4b0f]⟩,⟨2,0xbf4a5c564b1e766f2a868518,0x1001100211000,[.raw 2 0x1f5fd7f 26 0x13102193a3233012b012a0196230a201e1f0a1e14191e0e7d15]⟩,⟨2,0xbf82e009b448e1ebe76148e,0x1001010121100,[.raw 2 0x1f7775f 32 0x135020704019637019633019632062b012902ac240a213c1f3c1d3c0d03db15]⟩,⟨2,0x6c40da3ee249be4ef7d65136,0x100110121100,[.raw 2 0x37d775f 8 0x13a020b04013702]⟩,⟨2,0x91f6b643a39329b553d8bad0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x1e383c344133322d022b6e23181f061918160610220e020d64077d1b012f02]⟩,⟨2,0x341a60f80324c562bdd6c4e6,0x1011001020011,[.raw 2 0x1d7dff5 8 0x13702013a020b04]⟩,⟨2,0x425398435ed40974cfc2d5c,0x110101020011,[.raw 2 0x35ddff5 32 0x19637019633019632062b012902ac240a213c1f3c1d3c0d03db150135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t566.length) := [(0x6f1b6a63c1f4b0c80ffc7334,3,41),(0x1777a8a688a88e00ae77b6044,13,13),(0x2727ddd725d84e1950ccb2cd8,13,22),(0x2fe92f6b4d65855815a2165c,13,31),(0x4c4db2d280276c008944997ea,13,50),(0x93928333237c98f9b798302,13,54),(0x10bd655bbfba133222a4083b2,14,54),(0xba84e22ca509cf04c3085b6c,15,22),(0x1997bb501bafcda494574ad04,16,52),(0x32646cf22cbfd1425f717384,17,50),(0x1ab3a791f26fb177dbf2f7d30,18,52),(0x1761431fca115c2c9c29d616,20,43),(0x3f86b656cd0bc1ebcc0c95b0,20,45),(0x29d482d2387cb28ed13438082,20,51),(0x2fd237329969218c2475f725a,20,58),(0xf612fd049dca11e540660bc,21,43),(0x15283c708a75cc775cad078ae,21,49),(0x19621826100f7baff6e76b8cc,22,22),(0x5bf8f37fb979e13c6c3e3278,22,24),(0x995fe9b099f294239b3605b0,22,31),(0xe58d28ff4eba291e38f904e,22,43),(0xb3d5bd49450e3c686a370666,22,44),(0xf33ca71809737892831c66c8,22,46),(0x36db80ddfbca7479021c946d6,22,55),(0x18c1c11a40add0778a39b1526,22,57),(0x11bf119334c5e8160a2602ae,23,43),(0x2040e4c955cd037d85c78279e,23,47),(0x13525e53c15c65deac7a53ac,23,51),(0x10eafd971adc91ce8f36738e,23,57),(0x216bee0ccbea31e7e080eb326,23,58),(0x9e10d2a6a9ca46744eb3498,25,29),(0x1c23c429c52e04620358bda64,25,31),(0x61086332de93c3dc704c448,25,43),(0xb06613f12490dbb85236dae6,25,52),(0x23a11768e2edda120f1ea79c,25,57),(0x32c87427e31b0b583df6e204,26,31),(0x34c25305eb0a28be85984599e,26,52),(0x1a8a8a2e04a7bf772d7b13054,27,35),(0x1139391f31acb7e0294e6dbe,27,43),(0x1a9e51a36d72bfab46866dd92,27,51),(0x4896f77a32d2913125fe8c90,27,58),(0x22927f82767c0a4b4d716294,29,29),(0x1500591794d659429e724e90,29,43),(0x1daa6f00f8684c4b7dc3e134,29,47),(0xac3022fc33f758ee842977da,29,51),(0xee25b9312ad66513d60af06,29,55),(0xd089d4eec55e2ae892b310a4,30,31),(0x2131d8fb8f533fe08cfc307d8,31,31),(0x1a2b3e04c5cf789b14c6a7290,31,32),(0x23ac773e69ae82cbcefba868,31,43),(0x310830eacce0c42cc58eb108e,31,51),(0x233e0a059c340a5f19533b580,31,58),(0x2ecb27d106784ab32fefb7a0,32,54),(0x17cd2883dc8cbef2b38571da6,33,50),(0x4f57d0c7aa826880057d40704,33,52),(0xa4ebb69735fff020c31e766e,33,55),(0x7569b7b87562de9f1c69d518,35,41),(0x418f3d7fa1751546bdb5bd42,35,42),(0x2088ba08c08666d393abcad7e,35,48),(0x2860a2254f99f7f84f1235c1,38,47),(0x43af46a37674c259a756993e,38,50),(0xc6ea2eae937bd60b2b13a5b,38,54),(0xc75b14fed1c46fab0c2cba,39,43),(0xdb6e181fb907abf5447efcc,39,45),(0x4904512dbb2c4c524db9796e,39,53),(0x386a145693c54def8aa4bbb7,41,47),(0x96fd19e178e616c5321b0fb,41,50),(0x164c68c65b2ddd8b63ab59eb,41,51),(0x77273b3113057e25cac03726,41,55),(0x15a36c6007bbc90d2f192b27,41,57),(0x755315196c22eb98c06c5893,41,58),(0xe4dd00506c2d0fa30d82084,42,47),(0x17e8315997f3aef2dde2a05f,42,58),(0x2e633f702f4aebb47ae979bc,43,47),(0x1f33dccaa497b0b5f8a1537,43,54),(0xa37cf16203c4e37b06847212,44,49),(0x39b2ece42a673f762231e9f5e,45,47),(0x162d7b19aaedf128c5a6edd77,47,48),(0x1bf60fbfdbfbce37c7cf5462c,51,57),(0x153f91931b69a4e5d08353002,53,54),(0x1286b97fb5c242b7fdf513a0a,57,57),(0x240b6fdbe3b82a1fde77b9620,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N566

namespace W113Vega13.C04.N568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x10d30cd9ae784fbf1e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xb962de84312772088,0x1001200111000,[.raw 2 0x1f7f57f 28 0x13102193b1933322d012b0129461f1e1b0a190a150a0f140d01c817]⟩,⟨2,0x6730cdd24c2d99ee2,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x2a01ef25534c59e04,0x110101020011,[.raw 2 0x35ddff5 32 0x19637019633019632062b012902ac240a213c1f3c1d3c0d03db150135020704]⟩,⟨2,0x33a2fc6ac43924190,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3c344133142d022b3c246e230c1f0619181606102e0e020d64077d1b012f02]⟩,⟨2,0x2e9cf1221df805042,0x1011002010011,[.raw 2 0x1d7fdf5 10 0x13702013b0207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t568.length) := [(0x5c5ae6e5bd37834ec4,3,25),(0x343fe62d84de9657cc,3,31),(0x982db2709e495b5ec,3,54),(0xb72b0977570b9a4d8e,3,58),(0x1984e2ba2b840f6960,7,30),(0x6d8981366412c32510,7,31),(0x14ede27b4d3b1fcfa,7,42),(0x124599c89910d65534,7,54),(0x37e774f2ea341ec4a4,10,22),(0x4ff4bad6fda5272e40,10,31),(0x27ee27212c1737c8e,10,43),(0x395fb541615b23b58,13,25),(0x1d0caefaf50d3214d4,13,35),(0x1d290ec476ed2faee,13,51),(0x7a158dcbc5641fb4a,13,52),(0x230e835dda2396962c,14,35),(0x102e03a851d988968,15,22),(0xca6877718333df782,15,49),(0xa6d6fbfd20782d824,15,52),(0x415e6f819a05e938,20,43),(0x4a7b601a67c4762c0,20,51),(0xe7ded32ce68aaf90,20,57),(0x15ebbb83e53d95602,22,43),(0x6f8a7cd2b0f66d57e,22,44),(0x10902c1c7006df8b08,22,46),(0xb92cf0b4650f88be4,22,51),(0x46c235ce5a295cce8,22,52),(0x15c17e2ba4bfc4fa88,22,53),(0x110f18f035a7571b00,22,57),(0x16033083a9d8042500,24,47),(0x331c74db73de49c04,24,49),(0x2a89f3a4a4617013c,25,25),(0xe318619b545d9cee6,25,46),(0x135ec47083c0493e7e,25,51),(0x6875680a4b2996338,25,55),(0x10f1485e31bf785dcc,26,52),(0x826bcafa10d69548,27,35),(0x4aff4425cd3861468,28,50),(0x3cb667bbf535654dc,28,52),(0xb44f74dcac3385ae,29,47),(0xa01ff3a950c3b2162,29,50),(0xc07deb52a2429adf6,29,51),(0x2bd29f3254b074c8c,30,50),(0x49be4e2eb0bb9223e,30,51),(0x87cd3a8d9b5a9c488,31,35),(0x107393a93f87d8358,31,43),(0x183d1bfc9bc8f26da,31,46),(0x210ac93701027e174a,31,50),(0x14c15e62ab93f8fc70,31,51),(0x16ffba88a285747378,31,57),(0x29e2b9498a8ea1cfc,32,47),(0x8b928c79a25986e5a,32,50),(0x117b5bd5057b95a3e2,33,52),(0x97e100b3c3d99266,35,39),(0x222a1bbb4d84d40ae,35,42),(0x178333c09eef9004a8,36,36),(0x53a137fe5fc260e80,36,43),(0x855ebbb03dea4f614,36,45),(0x67f4995d6440ab5c,36,46),(0x201a3cee155d75f79c,36,57),(0x7ee7d45b2393ec3e,38,47),(0x150d125d07b11e763,38,49),(0x6ffa8a3cfdfd1e1e,38,52),(0xbbb9c7734ab55a5e,39,50),(0x92f7eca7adab1527,39,57),(0x117dc384265756a2d,41,47),(0x352a433c51d43b1,43,43),(0x13a40241e0f47e9b6,43,47),(0x191450d73aac44a75,43,54),(0x153bb6529b5ab7788,43,56),(0xf503875b966a0528,43,58),(0x13b76a120959b7e13,43,59),(0x742264ea555c0afa9,44,49),(0x2a7178cf060efe255c,45,47),(0x2fc73ad4af9d7a893,45,59),(0xc767bad326d97329,46,46),(0xa3b62ecc3eeadb30c,46,51),(0x1c737be026a0c3836f,46,57),(0xc8d0190e6a6660a40,47,59),(0x588d64b48357f6e30,50,50),(0xfb4954c33b32d60e5,51,51),(0xe0dd83305f2d792c1,52,52),(0x245f5ecf44e429bd7a,52,53),(0x36644ce802611f5aad,53,54),(0x1aab454dd3ce2b6b14,57,59),(0x234788696b0994b8f,59,59)]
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
theorem conclusion : AffineWireTree.Solves t568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N568

namespace W113Vega13.C04.N569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x176164156c9617268a51d2f24,0x1001200111000,[.raw 2 0x1f7f57f 28 0x131024b334b2d032b012a022619256e1f1e1b1e190a0e140d029317]⟩,⟨2,0x61a0a417f3f3f35cc7388cc8,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e02193a143305300f2f142d012b0220121f021b0215040e3217]⟩,⟨2,0x19bb713f6cc3324b63a8b1aaa,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x1bc9bee8e4e3ab14d16ef2d6e,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x2152d22c4df4de3c34010e24,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020a04]⟩,⟨2,0x366d04f69f9072369c61d578,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d020136020a020306]⟩,⟨2,0x6679c90832200430073d844,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x4427068dc653b681f3ed88a8,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3c344133142d022b3c246e230c1f0619181606102e0e020d64077d1b012f02]⟩,⟨2,0x137f73bc2daba1355872b576,0x111211000011,[.raw 2 0x3575ff5 8 0x136020a04012c02]⟩,⟨2,0x327dcfbd0468bc6f01759352,0x110201000111,[.raw 2 0x35fdfd5 27 0x193a143305300f2f142d012b0220121f021b0215040e3217012e02]⟩,⟨2,0x1c92a2f2a26a173fcce045ce,0x110101020011,[.raw 2 0x35ddff5 32 0x19637019633019632062b012902ac240a213c1f3c1d3c0d03db150135020704]⟩,⟨2,0x3d713417db4f7b3ba60fcf8,0x1011010011021,[.raw 2 0x1d77d7d 11 0x13b021932012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t569.length) := [(0x73c32da275105482d2940fb2,7,39),(0x409aac5640c186ec38dc4f20,7,42),(0x7a9c860635037b8d50bcbc10,13,13),(0x375f6a3ecbb8ed0de4426fdc0,13,50),(0x714b69b4eaa6445c3796bfa6,13,52),(0x7ebd6398c06596cc8d6ce5ae,13,58),(0xe1eb1a9f95d8c6f2c2d01c0,14,35),(0x7b2cc4977652c8bc23a7f920,14,59),(0x151075df833f7988d8a2f9ef6,15,52),(0x9d90d70e19a7b7ce446b8934,15,59),(0xabcb361b34e00773098fc864,17,52),(0xf6958f2e477f136df1cc5c9e,18,52),(0x1469a82e2e63c4bc0a10100d2,19,50),(0x124c70c05c8eda2d6ded1ee0,20,43),(0x2675b53a16fe1febd3bf11604,20,45),(0x1fb3587696bfe7fe79d735676,20,51),(0x5aba3cb3bac47fd03a550046,20,57),(0xc182c8fe2bd4e0d1febd0aa2,21,45),(0xb16955028303da94c06a9fa4,21,51),(0x4ea23c0c11d30e85104252b8,22,22),(0x94dbd592769f3391f2614ae4,22,24),(0xfdb6fb652a4f29dcf4e5bc0,22,43),(0x4b38707bd839c9b6c79fc2ba,22,45),(0x113829f66050a4645d6ff9c96,22,51),(0x44c55b2adc94b990233ca4290,22,59),(0x9120afa13ba88b068453ca8,23,43),(0x5ba8414ae4a9c5dd17441988,23,45),(0xaf40d86ce62837f47a5d9ff4,23,57),(0x230a4fbad9210000af9683e0,24,25),(0xf59401b879551130d0855ff0,24,46),(0x2689fd07ab1ca7fed46ff70f0,24,47),(0x46188d9c4aac705f5938ace0,25,31),(0x1f8e642c0e2aa71c07b03331e,26,52),(0x18fbee822165c14629fe39896,26,59),(0x1ed1888d82510f7d519e8e20,27,47),(0x2243131c9f9d97eab9d70b3c0,27,51),(0x3583e7352c30daf4c6ffd412,28,51),(0x9dfa3a655a82912f198d1640,29,35),(0x176a78af82db454278bcbd50,29,43),(0x1943ef61e30b396b0fc6fbf6,29,47),(0x224650d27db72dec587f9a4cc,30,31),(0x10328802008913933a46f92e,31,43),(0x1524f23f440246ca9116423aa,31,51),(0x148447c68bda9357b41500048,32,36),(0x4ff268664b39669d53182e4,32,41),(0x194c27d013a86ba4f1c0873b2,32,52),(0x111440c9bd1440ba19fe9ef48,33,36),(0x362c244ba79f2fb00da66430a,33,50),(0xce493b98eb6fcd297cb6c794,33,51),(0x605b7fc865563bf3a7550aa0,33,52),(0x10f48cec3da52b8efb9670d2a,33,59),(0x84600b2e1f328eb9282b036,35,38),(0xcab9a5903faaf867d41a2f0,35,39),(0x51c285a545ed92774a85d61e,35,41),(0x6b84483302ef8fc10c2c9902,35,42),(0x3a5b215c4e6219f57800b0cc,38,47),(0x74300f613a38d8040ad3897,38,49),(0x180943f08559169dc2fcb7a0,38,54),(0x2df5cc5c4400f49c0a03a71,38,58),(0x17b272bba11ad33f94685fcd,38,59),(0x6e81f8da1de19ecb9bb2c311,39,53),(0x1861681397c2e0e33b25ca5c,40,43),(0x5a23899576af0cea8b8be206,41,47),(0x4900d860e55bf9761cdb434,41,50),(0x778f1f2b63841d64daccd81,41,51),(0x5c8d8fdffcf52a3f57062838,41,59),(0x23cad457bf7ab22adce2a16,42,43),(0x12e006d1311db4d081468375,42,45),(0x3386c942ed0fbe07f646b791,42,47),(0x2bba648b9a62997c7294dad,42,51),(0x157ba3fce6b241d08196324c,42,59),(0x8c851c9bfc77e3d765d9af,43,43),(0x4b35d1d320f2a48eeff3a0,43,49),(0x4f6469ff8794b7872f0e054,43,54),(0xd45b063940664d741e9174e,43,58),(0xdf04c42dd0a044e112fe6b6b,51,57),(0x165cf1121d492190f317912c3,52,52),(0x442671daae1f520e2976f763c,53,58),(0x5f0daa642022f55b3f339b24,55,55),(0x185971d2e1939e90d6a985f6d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N569

namespace W113Vega13.C04.N570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2af95ca66ec8d64ffee,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x10f12553c8e602eb1a,0x1000200110100,[.raw 2 0x1fff5df 21 0x12d0205390536052e041f021d021c02160a030f11]⟩,⟨2,0x187ad8d47d0f5d4a702,0x1001200111000,[.raw 2 0x1f7f57f 31 0x13102193901af3301af2d062b052a062602841f461b46190a0e320d058a17]⟩,⟨2,0x6ac13588440edffa48,0x110211000111,[.raw 2 0x35f5fd5 31 0x193901af3301af2d062b052a062602841f461b46190a0e320d058a17013102]⟩,⟨2,0x2d633c6834e0902a5a,0x2111011001011,[.raw 2 0x3575f75 8 0x138020304012d02]⟩,⟨2,0xc26084d50460ef07c2,0x1110010200111,[.raw 2 0x15f7fd5 36 0x2339019134019b335a2d042b01c8233a1f1a193a160810040f580e01b40702891b012f02]⟩,⟨2,0xb2f2a78a47f34313aa,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x1b8f849829a60d2b08,0x110101020011,[.raw 2 0x35ddff5 32 0x19637019633019632062b012902ac240a213c1f3c1d3c0d03db150135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t570.length) := [(0x69a219d82ba875620c4,3,13),(0xc139065829af33c2a28,3,25),(0x902a5f1b70621494be4,3,31),(0x44d93b34bcebafd4590,3,33),(0x124e2a27cdad959feda,3,41),(0x43f80f106e135ba7b74,7,20),(0x5fe43e5ab1053537c1c,7,25),(0x48e7153b2436126704c,10,31),(0x1f7b0b7c97237007a24,13,35),(0x18067329e5370f251b6,13,51),(0x406f63e33d5b10a99d0,13,57),(0x63fae461384057204d0,14,35),(0x1639a7e252b343af910,14,52),(0x169e6a3211584c0d58c,15,22),(0xf010e78550e3565e44,15,31),(0x29b49587f6fb39b9de4,15,36),(0x1e21bcf8dfa2b770ae2,15,51),(0x2c7883b9902eabebcc,17,35),(0x386f5c3f7a52d44b764,18,35),(0x8e6c7da68fa6d249c,20,43),(0x922e81e6755c5473ba,20,47),(0x918a5a8a9900f96af6,20,51),(0x12dac7cf372a7e8660,21,43),(0xa0c34654cab3f40a10,22,22),(0x2f6f31231b639bc4d8,22,24),(0x12e5a4078411917bc1c,22,31),(0x1281cada4b8fde5d0,22,43),(0xeb6aa261f6c9cf5bfa,22,51),(0x5754313336f90d6bba0,22,53),(0x9bfadd42c5abe57392,22,55),(0x52f4f96d9e2369af12,23,49),(0x3b6fdcf69a4f42a7ecc,24,36),(0x126261024fc42d4d972,24,47),(0x568ce2418edfb70bb8,24,51),(0x961c83205c259b3408,25,25),(0x2f29fd7c89de8018c0c,25,36),(0x1556ff0538f971cdfa,25,46),(0x2c27b4f49cdee774abc,25,51),(0x1a852f8b26216211b8a,25,55),(0xc1f8dba47a56ac50c4,25,57),(0x1a53376cfaa5788f1b8,26,36),(0x12ddda90201de4ff78,26,43),(0x1dba479ba56e5301b7c,26,51),(0x18811d26ef94c5737a4,26,57),(0xb33b9939ccf08e920,27,43),(0xf6b837b15ad1c9c75e,27,47),(0x193ad094001cc6bd8f8,29,35),(0x22e9220adc87d7819ce,29,51),(0x18cf2a74952e0bb7ed0,30,36),(0x1d0278c0384642690,30,43),(0x1b99b0680e61562390e,30,51),(0x2e05c06736e2c3fa22,31,43),(0x343a9b4e216a51da54,31,46),(0x3e3c5dd759e31228146,31,50),(0x1af012e7b32c9e90a1e,31,51),(0x3abe202321a15017da,32,49),(0x8a90c78729d4ba9d58,32,52),(0xd2c366428d44ff8654,32,57),(0x136d14964f3cb3388,33,35),(0x70cd0832b3bc577d6,33,43),(0x38a80e17d36cb89de96,33,52),(0x36ff66eda6fff559a2,33,57),(0x29ac3151a4adec9f8c,35,39),(0xd5a2812b7ff3ec1d,38,43),(0x560ad5ca2c89ce39b9,38,47),(0x107c3898d9c091e06,39,43),(0xf2132dad494fba427,39,45),(0x222faf28ea9680a2e6,39,50),(0x2c9caa1d13da8f407,39,53),(0x32c6d0052c41642eb,41,43),(0x4198414555d35b362b,41,51),(0x16fced0d44861d958,42,43),(0x3f2e207975116c86,43,43),(0x1f25e1e957bea1a746e,44,54),(0x6c4676321f6888bbf24,45,47),(0x5a8fb345c2b3a867a9b,45,49),(0x10f33317aa716e857cc,46,46),(0x1b3b60fc290225bab9f,47,47),(0xb93fdccaa49d22d8374,49,53),(0x11e3402d61f6fdf8b0c,50,52),(0x22bed8ab182de740af0,52,52),(0xbdc0eec3531a1f5cb53,52,53),(0x42868839757ad0d0502,53,54),(0xa432646a3bfd65b3157,53,57)]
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
theorem conclusion : AffineWireTree.Solves t570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N570

namespace W113Vega13.C04.N573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5a3d3cec33e5c77cc193dc,0x1001200111000,[.raw 2 0x1f7f57f 32 0x131024b3719354b3301962d032b082a1e2001c81f3c1b1e190a0e500d04d819]⟩,⟨2,0x809524d74361eaf0fae50,0x1000200110100,[.raw 2 0x1fff5df 21 0x12d02053605350531052f041f021c0216020d0a11]⟩,⟨2,0xd7535d7582fb82251f21c8,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c0205360f35052f052e021d021c021b0216020e1413]⟩,⟨2,0x1ca6a7c0800113b0c2defc,0x2101111000,[.raw 2 0x3fdd57f 10 0x12f020136020a020006]⟩,⟨2,0x1311c71034f10f818048c,0x1001200111001,[.raw 2 0x1f7f57d 13 0x1310200041935012b01261907]⟩,⟨2,0xd10fbcfc0f66bd07fefcc,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020a020006012f02]⟩,⟨2,0x36a181d89d909a8627e3dc,0x1101211000,[.raw 2 0x3f5dd7f 33 0x12f02193628354b345533322d022b019623221f181928160410140f360e01b91b]⟩,⟨2,0x3755bbd46c77a0804e3410,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12d02053605350532052f0a23021f021c0416020d0a13]⟩,⟨2,0x1a614736c8eeede287158c,0x200101111000,[.raw 2 0x3fdd57f 10 0x132020136020a020006]⟩,⟨2,0xb27fbfd10ce2d41cebe1c,0x210101111000,[.raw 2 0x3ddd57f 10 0x132020a040136020004]⟩,⟨2,0x92781c29abfce46e1c2e0,0x1110010200111,[.raw 2 0x15f7fd5 33 0x193628354b345533322d022b019623221f181928160410140f360e01b91b012f02]⟩,⟨2,0x3c904373aa70c2f4da6cf8,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x188f1c86ee0e03b3a4cd30,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1933012b012a0a1814160a150a0d4b0f013202]⟩,⟨2,0xc45c86e55f201d6e4101c,0x1001000110120,[.raw 2 0x1f7f5df 33 0x643601af31192f01c82d122b032601c823461c1e192816500d02f7170135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t573.length) := [(0x26df10f3e75058222903300,3,15),(0x721dcfd534fa71f14c4470,3,19),(0x25352c2397432226e8ea618,3,26),(0x14492ffef34194ef18fef58,3,33),(0xfa2987ffa9db43abfa5f8,3,41),(0x108d146870312a61b9504,10,41),(0x63ab02fb9df592e64e59c0,13,13),(0x7ae17d9f39a33d8cb79498,13,22),(0x2a8dcaf1d909f251f63cb8,13,25),(0x70cbdfe2321487f2680c8,13,33),(0xaf0a770c5a6c7393a8e688,13,36),(0x2fc8e78ed032a0c33e910,13,41),(0x5e9d790e9149232ddc79a,13,43),(0x12a8f7e344e4d4f674e3440,13,49),(0x9e1da77977c5b6339bb78,13,51),(0xbd7492c72d60a2c53595e4,13,52),(0x97edcd7a75f02ba1cd084c,13,53),(0x6427935d5991ebf237e6a,14,43),(0x4ba4b6d37f9e4ef4353668,14,53),(0x5e593af1b0acba349c3c10,18,35),(0xfcb4eb7ebccff892a1ec38,19,35),(0x6cb2c821575311d193f080,22,22),(0x1078560f0f189f25f39920,22,43),(0x6556708f03b1a354ac8f10,22,49),(0x1b388388299de100f3156d4,22,51),(0xf6ddbb7c7ccdb9e192b024,22,55),(0x2d7ecf3f50ed62c5e49e6,23,43),(0x23cab442a5a17698c40a668,24,35),(0xc727f72d1dec18b7431eb0,24,47),(0x26238e2069e21f0300918,25,25),(0x2dc588cd05bf076268ce60,25,45),(0x50d667525d8a47d6f99a34,25,49),(0x17b7b08563ae6fff95c0e4c,26,49),(0x1c049e883ef97c0b4c57b4,26,51),(0x65351ed69523f707bbc280,26,53),(0x1537dfc131550307df1b4,26,55),(0x73a23fef1e915d2ac65058,27,47),(0x288180f82bfa43c0adffb4,27,53),(0x7bb2d805592e8ff5e22c0,27,55),(0x58c11d04f7e1f168669648,28,51),(0x2373da62d059fd493e586a0,28,53),(0xf8a2aab75c2ffc4f29e318,28,54),(0x6420a24051935c99e72f60,28,55),(0x2360e01ae93ea6f2c67790,29,29),(0x7a1bb0101a43c20dbb3220,29,35),(0x5ab45120f227eb7cf23c,29,43),(0x10b84d4dae690a34fa5e308,29,47),(0xa8bd299e9bf3f0e5f6f4ac,29,51),(0x8741aa933b1bc99dba8c58,29,53),(0x55a50420e00b4ca6fba7a4,29,55),(0x4d650760b3012c5b9e45fc,30,51),(0x316516cd8861bfad090598,30,55),(0x2ee9a66fa14a69e92138c,31,43),(0xe065a5c53bf0949571b698,32,49),(0x20575e9e1cdd6ef03bb33e0,33,35),(0x6a618f0c0d1128779e96a0,33,52),(0x10439c49911eb0129e3d21c,33,53),(0x19c6d066cc24bd580b7520,35,38),(0x16fdbdc201180c9125b188,35,41),(0xa5ea49437da61cfc95d6,39,43),(0x6756fad191c681b95b86,39,51),(0x1b9ee9fbb26c45bcba91c,39,55),(0x15cc6064a30f72895328ca,41,55),(0x38d003f8f094adc84fa3,43,43),(0x28f92ddd224eb7d7ef141,43,48),(0x3034df4378d5f78c83272d,43,53),(0x12259f43b9e256bad38683,43,54),(0x3b88e1e7f06b0c0605901e0,44,44),(0xd2cf451ff3b9f06a4c6e94,44,49),(0xd8313f4b0e17415e55c054,44,52),(0x9dd8bb803fa3ac51631e4,46,55),(0xf19554da1257694a69ff90,47,47),(0x13f7ef36e5fd8206d47e96a,51,54),(0xcab2b5bfac305ab3c97bb4,52,52),(0x83c942c39767950236f89a6,53,55),(0xb5f8172c64392928903c20,54,54),(0x190a9dfdffb292abc56cc30,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N573

namespace W113Vega13.C04.N574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x81bb3cfe3e775bd0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020704]⟩,⟨2,0xf15b82a3f6c936e,0x1000200110100,[.raw 2 0x1fff5df 27 0x12d0205370a360a350a2f0a2e081f021d041c0416020d0a031917]⟩,⟨2,0x16997685abda9eb6,0x1112010000111,[.raw 2 0x15f7fd5 10 0x136020a020006012f02]⟩,⟨2,0x2d51a9317ca54b84,0x110201000111,[.raw 2 0x35fdfd5 27 0x1e3705350f33052f192d012b0a280420101f041b040e3717012e02]⟩,⟨2,0x193a44ca5660be64,0x1001200111000,[.raw 2 0x1f7f57f 31 0x13102193501963301962d062b052a062601e61f3c1b3c190a0e320d04d817]⟩,⟨2,0xd23f580aad380f0,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e021e3705350f33052f192d012b0a280420101f041b040e3717]⟩,⟨2,0xdafb57ffa0028cc,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020704012c02]⟩,⟨2,0x1147a327f63563d4,0x2111001000011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩,⟨2,0x67f7cf8676dca56,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x1d62883795cd5454,0x1211010000111,[.raw 2 0x1d77fd5 10 0x136020a020006013202]⟩,⟨2,0xe138014378dee,0x200101111000,[.raw 2 0x3fdd57f 10 0x132020136020a020006]⟩,⟨2,0x9ca2d74b18790c0,0x210101111000,[.raw 2 0x3ddd57f 10 0x132020a040136020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t574.length) := [(0x2c21cadf7fe966f1a,0,49),(0x205ee9b1f95bea9d8,0,52),(0x13be936010211b00c,0,53),(0x2d98936c8268d50a6,0,55),(0x22d71dfe8e1022efc,3,13),(0xcac93ec687edc8a0,3,14),(0xc3399d1cb41b93b8,3,18),(0x69f93a2f03834e7c,3,25),(0x8d4ee03916f1b240,3,26),(0x5b9b681c282b5950,3,33),(0x47f09244144d7c5e0,4,53),(0x989d032fffa81174,7,22),(0x5102e0209cedfaf8,10,13),(0x211dab7c765b9f28,13,13),(0x706b2b775547b70,13,25),(0x3d7cf54366f4138,13,35),(0x582dcfb5046bc2e,13,47),(0x2c1ae04921c4b986,13,55),(0xd84f0953e6af5634,14,35),(0x138c27e9dff69aa,14,43),(0x133daae0a50e9b8,15,43),(0x1588d132ef40670,16,43),(0x3223faec3b5610a,18,43),(0x3c8f26749fa31e74,19,35),(0x30692f4bd9bc3f6,20,43),(0x77617e9f8e578c,21,51),(0x5480a49d4f7fdc88,22,24),(0x548f3c9d6d5908dc,22,31),(0x1e4199f322e122ec,22,32),(0x13072aed83626a848,22,35),(0x51d4b159cb3bfa,22,43),(0x17dd9424d1a5a382,22,51),(0x5e64a919e7f9e0,23,43),(0x16553fdb50feff0c,24,24),(0x3dc53c7dbb1de14c,24,45),(0x10e42fa8420533b08,24,49),(0x10dc3a553822f75a4,24,53),(0x37d53b31abb4d28,25,51),(0x9919e1601ee1b762,26,49),(0xb05b9f6a08d785c,28,35),(0x109a303f491dd1bc,29,51),(0xb1871d7e46320b2,30,51),(0x3dc88acb2d935bf0,31,31),(0x6ebe0fe4074eb63c,31,32),(0x466022ace3deb76,31,43),(0x3b17084f3034827e,31,45),(0x5550558dbb7d4b48,31,51),(0x15ff688ddd5375c6,32,47),(0x9e04499a8913a528,32,49),(0x33bf9a2597bde47c,32,51),(0x9819a7f63c863350,32,52),(0x35a49851f9df6188,32,54),(0x2073d86c182522bf8,33,35),(0x9edf79d5059eade,33,43),(0x11e4542085f852cb8,33,49),(0x29e6d30202133aca,33,51),(0x10fbb9476eb99b3fe,33,53),(0x54e3afb1eae7750,35,39),(0x2fedd56440304f34,35,41),(0x64cbc4f73fd6ec2e,35,55),(0x424a50f5231f84ed,40,52),(0x16bd763bea2b22600,40,53),(0x22e61e3f0996dc9,41,51),(0x882280cfa92d36,42,43),(0x3610e9e2caba841,43,44),(0x49ba1859b34898f,43,48),(0x1fb0c8ef634919c,43,55),(0x415c5dbf1f17ea33,44,52),(0x2442706a5f9ee490,44,54),(0x5954aae4844d5cdf,45,46),(0x544c31637ec3e2e1,45,47),(0xb4def401eb1f1961,45,49),(0x111c9a2a99b98b07a,47,47),(0x23547d345b9749d6,47,50),(0x3bbf35d7f7d58d6,47,51),(0x765160b300ca7bb,51,51),(0x49d9bd116fd47f04,51,53),(0x51399a210cdc6133,54,54),(0x1340b98061f9c2cc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N574

namespace W113Vega13.C04.N576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x34a1b,0x1001200111000,[.raw 2 0x1f7f57f 20 0x131024b371935032b05290326501f1e0e01e10f]⟩,⟨2,0x48dfa,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201350209020306]⟩,⟨2,0x4273f,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020135020904]⟩,⟨2,42502,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12f023237553564342833032b019623061f1019281606101e0f420e01be19]⟩,⟨2,87243,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3237553564342833032b019623061f1019281606101e0f420e01be19012f02]⟩,⟨2,16231,0x111211000011,[.raw 2 0x3575ff5 8 0x135020904012c02]⟩,⟨2,67765,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t576.length) := [(19011,0,0),(37131,0,1),(35983,0,2),(36689,0,3),(37657,0,4),(36390,0,5),(35456,0,6),(36185,0,7),(36460,0,8),(36941,0,9),(36947,0,10),(36037,0,11),(37612,0,12),(18180,1,1),(36990,1,2),(36697,1,3),(36482,1,4),(36980,1,5),(35287,1,6),(36300,1,7),(37094,1,8),(37412,1,9),(37252,1,10),(36060,1,11),(37307,1,12),(18245,2,2),(36785,2,3),(36757,2,4),(36511,2,5),(38195,2,6),(37293,2,7),(36519,2,8),(36266,2,9),(36311,2,10),(37588,2,11),(36223,2,12),(18376,3,3),(36698,3,4),(36758,3,5),(36665,3,6),(36719,3,7),(36721,3,8),(36726,3,9),(36735,3,10),(36681,3,11),(36756,3,12),(0x17e46f,3,16),(0x199dd,3,19),(0x25582,3,22),(4244,3,26),(0x76c11,3,33),(0x113d47,3,51),(0x1d77ab,3,52),(0x8c1334,3,53),(18400,4,4),(36923,4,5),(35055,4,6),(36140,4,7),(36889,4,8),(37193,4,9),(37168,4,10),(35792,4,11),(37544,4,12),(18277,5,5),(37543,5,6),(37076,5,7),(36511,5,8),(36511,5,9),(36397,5,10),(37306,5,11),(36204,5,12),(19068,6,6),(36730,6,7),(37527,6,8),(36137,6,9),(36905,6,10),(36143,6,11),(36392,6,12),(18437,7,7),(37040,7,8),(36992,7,9),(0xcca3a,7,10),(36901,7,11),(36192,7,12),(30820,7,14),(0x1262f5,7,22),(59249,7,29),(0x2bc799,7,47),(0x6829fa,7,53),(0x5ac1a,7,54),(18240,8,8),(36465,8,9),(36379,8,10),(37294,8,11),(36146,8,12),(18742,9,9),(36458,9,10),(37458,9,11),(35891,9,12),(0xdb7d1,9,47),(0x27a70,9,50),(18326,10,10),(36966,10,11),(36779,10,12),(0xb62a5,10,13),(0x22c241,10,35),(18616,11,11),(35795,11,12),(19238,12,12),(0x3c520,12,55),(0x155672,13,35),(5197,13,43),(0x65ca2,13,46),(0xd1cf0,13,49),(49579,13,51),(0x70ba9,13,52),(0xdce58,13,53),(22490,13,54),(0x18b95,14,24),(21453,14,43),(38958,14,50),(0x55e01,14,51),(0x4f8dc,16,35),(36,18,43),(0x2889a,19,35),(723,19,43),(0x8173f,20,35),(195,21,43),(30038,22,24),(0x12894e,22,35),(16294,22,38),(20933,22,43),(0x53465,22,44),(0x51eaf,22,55),(37,23,43),(0x3e4a2,24,49),(0x58801,26,35),(0x18c9e,29,50),(0x6c03a,33,35),(32026,35,38),(0x1fd4c9,35,44),(0x2b4ab6,35,48),(0x194500,35,52),(54322,36,43),(26635,37,43),(33705,38,49),(46666,38,52),(84725,38,53),(1293,39,43),(33505,39,51),(23202,39,55),(15140,43,49),(36204,43,52),(0x298da,43,53),(0x1d761,44,44),(0x1e5b18,44,49),(0xa2e06,44,52),(0x3c2bf,45,45),(0x59d60,45,49),(0xa41bb,47,47),(0x12330f,47,53),(0x1ce43,49,55),(0x2fcae9,51,53),(0x29193,52,52),(0x1966db,52,55),(0x1ec7d1,53,55),(45495,54,54),(0x47746,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15941,![1,0,0,0,0,0,3,-1,0,-4,0,-4,4]),(78,![10,-3,-1,0,1,-5,30,-14,-5,-40,5,-37,40]),(30,![8,0,2,0,0,0,-40,-7,0,-4,21,6,25]),(5385,![12,9,-8,-1,-4,5,-7,0,5,18,9,4,-40]),(1906,![35,20,-19,0,25,-11,-40,-13,-11,10,3,-17,24]),(515,![2,36,-32,1,32,-24,40,14,-24,-17,-22,27,-12])]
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
theorem conclusion : AffineWireTree.Solves t576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N576

namespace W113Vega13.C04.N577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,86329,0x1001200111000,[.raw 2 0x1f7f57f 31 0x13102193501963301962d062b052a062601e61f3c1b3c190a0e320d04d817]⟩,⟨2,0x4d15b,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020135020904]⟩,⟨2,0x2f37a,0x110211000111,[.raw 2 0x35f5fd5 31 0x193501963301962d062b052a062601e61f3c1b3c190a0e320d04d817013102]⟩,⟨2,0x3a6b9,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020137020004]⟩,⟨2,4322,0x1001200111001,[.raw 2 0x1f7f57d 13 0x1310200041935012b01261907]⟩,⟨2,9332,0x2111011001011,[.raw 2 0x3575f75 8 0x137020004012d02]⟩,⟨2,0x1b623,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1933012b012a0a1814160a150a0d4b0f013202]⟩,⟨2,7880,0x1110010200111,[.raw 2 0x15f7fd5 42 0x79d3506b93404a63304a62d162b022a0dd6236e1f01961a02ca1601960f04ba0e02de070dd61b012f02]⟩,⟨2,31545,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t577.length) := [(4696,0,0),(9427,0,1),(8419,0,2),(0x2437c,0,3),(9184,0,4),(8766,0,5),(8884,0,6),(9456,0,7),(8775,0,8),(9249,0,9),(9415,0,10),(8594,0,11),(9022,0,12),(0x69583,0,22),(0x8a552,0,47),(0x4ad5f3,0,49),(0x168b2e,0,51),(0x8447fe,0,53),(0x30768d,0,55),(4921,1,1),(7410,1,2),(9043,1,3),(10050,1,4),(8726,1,5),(8794,1,6),(10267,1,7),(8692,1,8),(9330,1,9),(9678,1,10),(8288,1,11),(7945,1,12),(4490,2,2),(10129,2,3),(9515,2,4),(9384,2,5),(9026,2,6),(8211,2,7),(9360,2,8),(8340,2,9),(8638,2,10),(9400,2,11),(9771,2,12),(4682,3,3),(8142,3,4),(9275,3,5),(9243,3,6),(9324,3,7),(9271,3,8),(8286,3,9),(9235,3,10),(8957,3,11),(8135,3,12),(0x4df5f,3,13),(0x21a9bd,3,14),(0x90169,3,45),(0x148ba4,3,54),(4476,4,4),(8599,4,5),(8574,4,6),(9023,4,7),(8613,4,8),(9013,4,9),(9058,4,10),(8246,4,11),(9206,4,12),(4569,5,5),(9117,5,6),(8743,5,7),(9155,5,8),(8823,5,9),(8840,5,10),(9300,5,11),(8930,5,12),(4770,6,6),(8969,6,7),(9125,6,8),(8964,6,9),(9040,6,10),(9446,6,11),(8399,6,12),(5328,7,7),(8755,7,8),(8777,7,9),(10271,7,10),(8433,7,11),(7576,7,12),(0x30b4f,7,14),(0x148663,7,51),(0x624d7,7,53),(0x11ff6a,7,54),(4580,8,8),(8803,8,9),(8834,8,10),(9312,8,11),(8912,8,12),(5044,9,9),(8334,9,10),(9444,9,11),(8717,9,12),(5217,10,10),(8108,10,11),(8521,10,12),(17025,10,43),(4992,11,11),(8565,11,12),(5885,12,12),(0x4eb1b3,12,35),(0x3732e,13,22),(0x834fe,13,35),(62690,13,49),(0x320a1,13,52),(0xf6b37,13,53),(0x45a8a,13,55),(0x21fcd,14,24),(0xcbe50,14,35),(5432,14,43),(0x18d15,14,47),(0x3a576,14,51),(0x5f2d5,15,35),(13230,15,43),(21390,16,35),(4273,16,43),(0xe5a99,18,35),(1479,21,51),(0x470d8,22,24),(0x1c880,22,32),(0xe5265,22,35),(30945,22,43),(0x1f41d,22,51),(6946,23,43),(0x2ace5,24,45),(0x9a47e,24,49),(0x92850,24,52),(0xe6e48,24,53),(22107,24,54),(0x431c4,24,55),(61378,25,51),(40981,26,35),(0x6fcad,27,51),(13288,31,31),(46193,31,43),(0x2bdce,32,45),(0x11f61d,32,49),(0x74eda,32,52),(0x142ef3,32,53),(0x2fc51,32,55),(0xcfb57,33,35),(0x2dae4,35,52),(0x62e40,35,53),(0x8f3aa,35,54),(0x329dc,35,55),(21093,37,43),(1145,41,43),(2736,42,43),(15098,43,51),(37842,43,53),(0x62f98,45,47),(0x2553d,47,48),(0x1efa0,51,51),(0x1bcdc,51,53),(0x806e3,51,54),(0x5d35a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(956,![9,11,-9,32,22,-17,-19,-33,-17,-17,-4,13,40]),(70,![11,16,-11,3,13,-4,0,23,-4,-21,37,-40,3]),(99161,![1,0,2,4,-3,0,0,2,0,-3,2,3,-2]),(1200,![7,27,-19,7,11,-3,-8,40,-3,3,23,-15,-32]),(56413,![3,2,-3,-1,4,-1,-2,0,-1,-2,-4,-2,4]),(848,![1,7,-8,3,-17,7,2,18,7,16,-10,10,-40]),(371,![15,-1,14,20,-19,3,-2,38,3,-36,40,-12,-3]),(3089,![1,-14,11,-2,6,1,-20,-15,1,-7,-8,-8,40]),(1600,![38,-7,20,3,-30,7,-12,40,7,-18,25,-17,3]),(557,![32,35,-35,-40,18,-21,-17,13,-21,27,6,-16,16])]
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
theorem conclusion : AffineWireTree.Solves t577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N577

namespace W113Vega13.C04.N579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ac22,0x1001200111000,[.raw 2 0x1f7f57f 32 0x1310219347d33193201962d052b0629042601d21f321b28193c0e320704a619]⟩,⟨2,0x351e7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x225c0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x131020134020b04]⟩,⟨2,0x3ff60,0x110100121100,[.raw 2 0x35df75f 15 0x1933012b0126320319090135020704]⟩,⟨2,11335,0x1001011020011,[.raw 2 0x1f75ff5 15 0x1350207041933012b012632031909]⟩,⟨2,8731,0x100102111000,[.raw 2 0x37df57f 8 0x132020134020c04]⟩,⟨2,35790,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b01290a1814160a150a0e4b0f]⟩,⟨2,48430,0x110211000111,[.raw 2 0x35f5fd5 32 0x19347d33193201962d052b0629042601d21f321b28193c0e320704a619013102]⟩,⟨2,19373,0x112011000111,[.raw 2 0x35f5fd5 8 0x134020b04013102]⟩,⟨2,20042,0x1001001020011,[.raw 2 0x1f7dff5 15 0x135021933012b012632073203190b]⟩,⟨2,24140,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x135021933012b012732073203190b]⟩,⟨2,36726,0x111011000211,[.raw 2 0x3575ff5 8 0x134020b04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t579.length) := [(10559,0,0),(20470,0,1),(18711,0,2),(20559,0,3),(20671,0,4),(20219,0,5),(20027,0,6),(0x1adfd8,0,7),(20263,0,8),(19805,0,9),(19612,0,10),(19879,0,11),(20091,0,12),(0x8f334,0,13),(10843,1,1),(19212,1,2),(20353,1,3),(19918,1,4),(20272,1,5),(19945,1,6),(20798,1,7),(20176,1,8),(19796,1,9),(19268,1,10),(19671,1,11),(20172,1,12),(10913,2,2),(20251,2,3),(19194,2,4),(20157,2,5),(20140,2,6),(19584,2,7),(20060,2,8),(20666,2,9),(21196,2,10),(20685,2,11),(20521,2,12),(0x165c74,3,3),(20272,3,4),(19893,3,5),(19652,3,6),(19936,3,7),(19940,3,8),(19732,3,9),(20289,3,10),(20360,3,11),(0xea3e62,3,12),(0x10c7f8,3,15),(0x2052ef,3,16),(0x384918,3,44),(10329,4,4),(20258,4,5),(20020,4,6),(20763,4,7),(20305,4,8),(19866,4,9),(19840,4,10),(20177,4,11),(20177,4,12),(10098,5,5),(19988,5,6),(20507,5,7),(20195,5,8),(19791,5,9),(19802,5,10),(19738,5,11),(19886,5,12),(10266,6,6),(19479,6,7),(20052,6,8),(20494,6,9),(20181,6,10),(20032,6,11),(19920,6,12),(11032,7,7),(20548,7,8),(18957,7,9),(18926,7,10),(19355,7,11),(19848,7,12),(11303,7,23),(0x238899,7,45),(10097,8,8),(19850,8,9),(19858,8,10),(19820,8,11),(19943,8,12),(10366,9,9),(20576,9,10),(20417,9,11),(20035,9,12),(10487,10,10),(20563,10,11),(20212,10,12),(0x3053c,10,24),(10376,11,11),(20335,11,12),(0x8a47e,11,51),(10066,12,12),(1592,13,44),(17720,13,45),(0x5723f,14,35),(37807,14,43),(0x51ffe,14,51),(0x38d18,15,51),(29291,16,24),(0x19612,17,49),(0x46b69,18,35),(0x78438,20,50),(0x19b38,22,24),(20439,22,43),(0x2e91d,22,51),(0x573fd,22,52),(0x9f13d,23,35),(95040,23,49),(0x18ed2,23,50),(0x25bfd,24,31),(11263,24,39),(0x553e2,24,49),(0x405f2,24,50),(21280,24,51),(17715,25,47),(13581,25,50),(0x70a35,26,49),(0x2231a,26,50),(68554,27,49),(0x3bd30,29,49),(13664,31,43),(0xe0463,31,50),(0xfa147,31,51),(0x20cfba,31,52),(51868,32,35),(13693,32,43),(0x48672,32,51),(0x4d6c1,33,50),(0x59fbde,34,52),(42056,35,42),(0x30408,35,44),(0xfc155,35,45),(0x100b14,35,53),(12349,36,43),(6705,37,43),(1574,39,43),(38244,39,51),(0xbf7f5,40,50),(70693,43,44),(53945,43,45),(33277,43,50),(37274,43,51),(0x263248,44,51),(0x1532c4,45,46),(0x1c39a,46,53),(0x3b6ec,47,47),(14734,47,50),(0xbe0d7,47,53),(0x193dc4,49,51),(0x22ed2a,49,52),(0x1cab0,50,53),(0xa9b97,51,51),(0x19154,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(237,![25,29,-33,1,5,14,-3,40,14,-29,-29,-39,-14]),(89623,![4,2,-2,0,0,0,0,1,0,1,-4,0,-1]),(26,![8,6,-11,-4,-11,-7,20,-40,-7,22,8,-2,-5]),(792,![15,8,2,40,1,-7,-14,-10,-7,-10,11,11,7]),(1922,![25,40,-39,0,17,-2,-7,19,-2,-10,-32,-3,-1]),(162,![6,9,-12,0,-2,-16,8,-40,-16,6,2,22,23])]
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
theorem conclusion : AffineWireTree.Solves t579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N579

namespace W113Vega13.C04.N581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe2a10d91f05ba914ece,0x1002100111000,[.raw 2 0x1fdf57f 8 0x131020134020b04]⟩,⟨2,0x1bcc4bf4dc48d5d3ed48,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13102193519347d33193201af2d052b062a042601e61f3c1b3219460d04d819]⟩,⟨2,0xdb9726e6887d3422014,0x100100111200,[.raw 2 0x37df57f 10 0x136020b040134020c04]⟩,⟨2,0x1fbc8ea62a4dd2d6eee8,0x100102111000,[.raw 2 0x37df57f 8 0x132020134020c04]⟩,⟨2,0x132220f0f31f0eb0bb72,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d020134020b020306]⟩,⟨2,0x1ee395b7ed11b7b31108,0x100121100,[.raw 2 0x3fdf75f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x552da94e6259160ae14,0x1001100211000,[.raw 2 0x1f5fd7f 35 0x13102048d3504a633152b0b2a0cc02301dc2003ae1f0a1e0a1a03ae1902ca0e0cd917]⟩,⟨2,0x175f283f198484e92668,0x100111200,[.raw 2 0x3fdf57f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0xfa7e1efa4fa90db6f56,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩,⟨2,0x1bb35b24c72de213e04,0x110011200111,[.raw 2 0x35f5fd5 35 0x48d3504a633152b0b2a0cc02301dc2003ae1f0a1e0a1a03ae1902ca0e0cd917013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t581.length) := [(0xae3aede704535c6cd848,3,16),(0x47efe96ccf0806e0b5e4,3,26),(0x17f96ba6715b38806934,3,41),(0xac0aa17b53001fdb0d8,13,13),(0x2e372243ff5d0895e1e4,13,16),(0x47dc859ef7c4182d8f8,13,18),(0x485ec0a668c799eb3c0,13,25),(0x623f9d717d43cd3985c,13,29),(0x10897ad6334a683a73e,13,39),(0xde50c7b96b90b608a8,13,41),(0x3d4160e16a7c391f618,15,22),(0x5ed89e9d4f14560cecc,15,25),(0xea0b804223067ac7ea0,15,31),(0x26181b324d8c5f6d19a0,15,50),(0x1998fa200b8030b454c8,15,54),(0x3d45e171b363a6eab30,16,25),(0x135355caef3bfde257c,16,26),(0x2de4fe0892a6db74a94,16,31),(0x2e1e19009b7f0cce04,16,33),(0x3e5c792df155445fba,16,50),(0x256c4d03c118a26ac832,18,50),(0xb1b3fcbd4579291b190,20,25),(0x116bffbbae5e551f6f4,20,43),(0x5ed1144af5091eee4a2a,20,51),(0x8af810329a74c9975c4,22,22),(0x7a138bdb08a28bf28ac,22,26),(0x9f755994ed8631b67a8,22,33),(0x4f145633be5fb3276a,22,43),(0x430cf4cd622e30820e42,22,44),(0x219c3f31d16b8766128,23,25),(0x229fb50b9a70d06a5b4,23,35),(0x256c3b2be17e696cea,23,43),(0xa1bdb4328e4628a2268,23,54),(0x19dc601d2524ad6252c2,24,51),(0x2b91d9e308521a7bb670,24,54),(0x6dab8966bf4afb068c4,25,30),(0x3659984d5f7d3d31148,25,31),(0x701438a25c07b3eb0ac,25,33),(0x4bac3443aa5acaec024,25,41),(0x11e506628260268a73bc,26,31),(0x215c68636a86e31ac214,26,36),(0x87149094a444218995fc,26,49),(0x2648903825132ef11a4c,26,50),(0x89c6da87f9534e02e7e,26,51),(0x3b2ac19010dda3d9015e,26,54),(0x63bdb74815dd0a8b0ec,27,53),(0x2648b4451f53e4bd7c24,28,36),(0x1ef5fa1f89b8a63881c,28,46),(0x7a814ce4593548e1a42,29,51),(0x10d387e9101a99a6eed8,30,31),(0x18df7fbe89d3fd96c1c,30,36),(0x754e6677b864909fa52,30,46),(0x66f29256f7cb939940d2,30,54),(0x1c9e942aa1a72a6458ec,31,31),(0x1328a6e93dcd584dc22,31,41),(0x33d80389d251c2dc756,31,43),(0xdf01259166247640554,31,51),(0x3c721acdfda155d68180,32,36),(0x1cda8dac96c1859f2f9a,32,54),(0x13c6b4a9caeb0a0690a2,33,46),(0x3eaa52d05622201a9876,33,49),(0x77d4d9a6114347fffc18,33,50),(0x3cc98c3cb85589134686,33,51),(0x3dd8fef104137b66ec4,36,38),(0x8d171d5fb9ec01ae047,38,49),(0x28b22c8b61e87b7e1,38,50),(0x44ac5687102af98891,39,39),(0x6db806552bba2f6262e,39,49),(0x3f13740a8626a228837,41,46),(0x360abdb1a4c62eefaad,41,47),(0x61330385c81605b8fa0,41,51),(0x230657a2c3393018e5c,41,52),(0xc397f575458e27af219,41,54),(0x86cd139eb534898cf,42,43),(0x69e93499a804be9b0e6,42,52),(0x392c2ff5d78c5bfa218,42,53),(0x17fe3bd824cd317b16,43,43),(0x543bc8dd6f96f65429e,43,45),(0x1ecaad8660320c74697,43,48),(0x1c71bb0ab9e3d9efb9e,43,49),(0x4319b9ece656f9b4471,43,52),(0x2fdae1566728ddecdb2d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N581

namespace W113Vega13.C04.N582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x558e7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x45094,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0x1a1bb,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13102193519347d33193201af2d052b062a042601e61f3c1b3219460d04d819]⟩,⟨2,80520,0x100102111000,[.raw 2 0x37df57f 8 0x132020134020c04]⟩,⟨2,0x2bc82,0x100101211000,[.raw 2 0x37ddd7f 19 0x132021933012b012a0a1814160a150a0d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t582.length) := [(3577,0,0),(7078,0,1),(7229,0,2),(7211,0,3),(7084,0,4),(7306,0,5),(7113,0,6),(7380,0,7),(7251,0,8),(7121,0,9),(7155,0,10),(7101,0,11),(7155,0,12),(44377,0,43),(0x171396,0,51),(0xd5c7f,0,52),(3422,1,1),(7429,1,2),(7113,1,3),(6970,1,4),(7321,1,5),(7065,1,6),(7520,1,7),(7464,1,8),(6923,1,9),(7145,1,10),(7155,1,11),(6847,1,12),(3491,2,2),(7080,2,3),(7393,2,4),(6783,2,5),(7380,2,6),(6557,2,7),(6939,2,8),(7249,2,9),(7288,2,10),(7456,2,11),(7170,2,12),(0xf7f118,3,3),(7187,3,4),(7212,3,5),(7196,3,6),(7227,3,7),(7183,3,8),(7220,3,9),(7183,3,10),(7139,3,11),(7254,3,12),(0x3a71a,3,13),(0x26a4f,3,26),(0x1f8483,3,34),(0x2dd68f,3,35),(0x14184db,3,36),(83443,3,43),(0x1e383e,3,44),(0x63e8bb,3,51),(0xe13378,3,54),(3478,4,4),(7426,4,5),(6993,4,6),(7608,4,7),(7405,4,8),(7047,4,9),(7053,4,10),(6981,4,11),(7063,4,12),(0x282780,4,49),(3479,5,5),(7387,5,6),(6776,5,7),(6932,5,8),(7420,5,9),(7282,5,10),(7344,5,11),(7439,5,12),(3510,6,6),(7507,6,7),(7310,6,8),(7062,6,9),(7090,6,10),(7012,6,11),(7094,6,12),(3190,7,7),(6704,7,8),(7546,7,9),(7359,7,10),(7483,7,11),(7563,7,12),(0x4025e5,7,36),(0x29889,7,46),(0x2cae5a,7,49),(0xcdf60,7,50),(3453,8,8),(7337,8,9),(7227,8,10),(7281,8,11),(7356,8,12),(3558,9,9),(7120,9,10),(7044,9,11),(7156,9,12),(3569,10,10),(7090,10,11),(7140,10,12),(18378,10,25),(0x3fef2,10,49),(3490,11,11),(7052,11,12),(3578,12,12),(0x22350,13,25),(0xb54e5,13,35),(0x13cf9d,13,36),(0x80973,13,46),(11130,13,54),(0xbdb28,16,35),(25336,16,43),(0x1cfd1,16,50),(0xb13dd,16,51),(0x6fdca,19,50),(0x7087e,22,24),(13224,22,43),(0x6916d,23,35),(7349,23,43),(29477,23,50),(0xa422e,24,31),(0xda898,24,36),(0x13b751,24,49),(0x106d2b,24,50),(66987,24,53),(0x3c72c,24,54),(7459,25,43),(0x2cc77,25,44),(0x222bc,25,45),(0x68564,25,51),(0x2506a,26,35),(0xaca22,26,49),(0x38d44,30,50),(55158,31,43),(0x12060b,31,50),(0x9c912,31,51),(0xfd0ae,31,52),(0x8f8ef,32,49),(0x1f894,33,35),(0x417e6,33,50),(0x18b1f,34,47),(0x27e04,34,51),(0x5a6975,34,52),(59120,34,53),(0x572eb,35,44),(56215,35,48),(82967,36,43),(0x1543f6,36,45),(0x30fc4,36,47),(0x116af9,36,50),(0x3ada46,36,51),(0x45ea52,36,52),(21629,42,52),(12312,43,46),(0x2231c,43,49),(13787,43,51),(14495,43,54),(18256,46,46),(0x13ac93,47,49),(0x760e8,48,53),(0x2bccf4,49,51),(0x41e44,50,50),(0x4b599,50,51),(0xa380a,51,51),(0x684e5,51,54),(0xae446,52,54),(0x33325,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3435,![3,-2,2,0,-4,0,-1,-2,0,4,-3,4,-1]),(265,![7,22,-21,0,19,-22,14,-40,-22,14,7,14,14]),(42547,![2,-1,0,0,-4,1,-1,-1,1,2,-3,2,-1]),(0x1f6f6,![1,0,0,-1,0,0,3,-1,0,3,1,-3,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N582

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve582 : AffineWireTree.Solves t582 goal := N582.conclusion
theorem solve581 : AffineWireTree.Solves t581 goal := N581.conclusion
theorem solve580 : AffineWireTree.Solves t580 goal := AffineWireTree.combine t580 l580 goal solve581 solve582
theorem solve579 : AffineWireTree.Solves t579 goal := N579.conclusion
theorem solve578 : AffineWireTree.Solves t578 goal := AffineWireTree.combine t578 l578 goal solve579 solve580
theorem solve577 : AffineWireTree.Solves t577 goal := N577.conclusion
theorem solve576 : AffineWireTree.Solves t576 goal := N576.conclusion
theorem solve575 : AffineWireTree.Solves t575 goal := AffineWireTree.combine t575 l575 goal solve576 solve577
theorem solve574 : AffineWireTree.Solves t574 goal := N574.conclusion
theorem solve573 : AffineWireTree.Solves t573 goal := N573.conclusion
theorem solve572 : AffineWireTree.Solves t572 goal := AffineWireTree.combine t572 l572 goal solve573 solve574
theorem solve571 : AffineWireTree.Solves t571 goal := AffineWireTree.combine t571 l571 goal solve572 solve575
theorem solve570 : AffineWireTree.Solves t570 goal := N570.conclusion
theorem solve569 : AffineWireTree.Solves t569 goal := N569.conclusion
theorem solve568 : AffineWireTree.Solves t568 goal := N568.conclusion
theorem solve567 : AffineWireTree.Solves t567 goal := AffineWireTree.combine t567 l567 goal solve568 solve569
theorem solve566 : AffineWireTree.Solves t566 goal := N566.conclusion
theorem solve565 : AffineWireTree.Solves t565 goal := AffineWireTree.combine t565 l565 goal solve566 solve567
theorem solve564 : AffineWireTree.Solves t564 goal := AffineWireTree.combine t564 l564 goal solve565 solve570
theorem solve563 : AffineWireTree.Solves t563 goal := N563.conclusion
theorem solve562 : AffineWireTree.Solves t562 goal := AffineWireTree.combine t562 l562 goal solve563 solve564
theorem solve561 : AffineWireTree.Solves t561 goal := N561.conclusion
theorem solve560 : AffineWireTree.Solves t560 goal := N560.conclusion
theorem solve559 : AffineWireTree.Solves t559 goal := AffineWireTree.combine t559 l559 goal solve560 solve561
theorem solve558 : AffineWireTree.Solves t558 goal := AffineWireTree.combine t558 l558 goal solve559 solve562
theorem solve557 : AffineWireTree.Solves t557 goal := N557.conclusion
theorem solve556 : AffineWireTree.Solves t556 goal := N556.conclusion
theorem solve555 : AffineWireTree.Solves t555 goal := AffineWireTree.combine t555 l555 goal solve556 solve557
theorem solve554 : AffineWireTree.Solves t554 goal := N554.conclusion
theorem solve553 : AffineWireTree.Solves t553 goal := AffineWireTree.combine t553 l553 goal solve554 solve555
theorem solve552 : AffineWireTree.Solves t552 goal := N552.conclusion
theorem solve551 : AffineWireTree.Solves t551 goal := AffineWireTree.combine t551 l551 goal solve552 solve553
theorem solve550 : AffineWireTree.Solves t550 goal := AffineWireTree.combine t550 l550 goal solve551 solve558
theorem solve549 : AffineWireTree.Solves t549 goal := AffineWireTree.combine t549 l549 goal solve550 solve571
theorem solve548 : AffineWireTree.Solves t548 goal := AffineWireTree.combine t548 l548 goal solve549 solve578
theorem solve547 : AffineWireTree.Solves t547 goal := N547.conclusion
theorem solve546 : AffineWireTree.Solves t546 goal := N546.conclusion
theorem solve545 : AffineWireTree.Solves t545 goal := AffineWireTree.combine t545 l545 goal solve546 solve547
theorem solve544 : AffineWireTree.Solves t544 goal := N544.conclusion
theorem solve543 : AffineWireTree.Solves t543 goal := N543.conclusion
theorem solve542 : AffineWireTree.Solves t542 goal := AffineWireTree.combine t542 l542 goal solve543 solve544
theorem solve541 : AffineWireTree.Solves t541 goal := N541.conclusion
theorem solve540 : AffineWireTree.Solves t540 goal := N540.conclusion
theorem solve539 : AffineWireTree.Solves t539 goal := AffineWireTree.combine t539 l539 goal solve540 solve541
theorem solve538 : AffineWireTree.Solves t538 goal := N538.conclusion
theorem solve537 : AffineWireTree.Solves t537 goal := AffineWireTree.combine t537 l537 goal solve538 solve539
theorem solve536 : AffineWireTree.Solves t536 goal := N536.conclusion
theorem solve535 : AffineWireTree.Solves t535 goal := N535.conclusion
theorem solve534 : AffineWireTree.Solves t534 goal := AffineWireTree.combine t534 l534 goal solve535 solve536
theorem solve533 : AffineWireTree.Solves t533 goal := AffineWireTree.combine t533 l533 goal solve534 solve537
theorem solve532 : AffineWireTree.Solves t532 goal := N532.conclusion
theorem solve531 : AffineWireTree.Solves t531 goal := N531.conclusion
theorem solve530 : AffineWireTree.Solves t530 goal := N530.conclusion
theorem solve529 : AffineWireTree.Solves t529 goal := AffineWireTree.combine t529 l529 goal solve530 solve531
theorem solve528 : AffineWireTree.Solves t528 goal := AffineWireTree.combine t528 l528 goal solve529 solve532
theorem solve527 : AffineWireTree.Solves t527 goal := N527.conclusion
theorem solve526 : AffineWireTree.Solves t526 goal := N526.conclusion
theorem solve525 : AffineWireTree.Solves t525 goal := AffineWireTree.combine t525 l525 goal solve526 solve527
theorem solve524 : AffineWireTree.Solves t524 goal := AffineWireTree.combine t524 l524 goal solve525 solve528
theorem solve523 : AffineWireTree.Solves t523 goal := AffineWireTree.combine t523 l523 goal solve524 solve533
theorem solve522 : AffineWireTree.Solves t522 goal := AffineWireTree.combine t522 l522 goal solve523 solve542
theorem solve521 : AffineWireTree.Solves t521 goal := N521.conclusion
theorem solve520 : AffineWireTree.Solves t520 goal := N520.conclusion
theorem solve519 : AffineWireTree.Solves t519 goal := N519.conclusion
theorem solve518 : AffineWireTree.Solves t518 goal := N518.conclusion
theorem solve517 : AffineWireTree.Solves t517 goal := AffineWireTree.combine t517 l517 goal solve518 solve519
theorem solve516 : AffineWireTree.Solves t516 goal := AffineWireTree.combine t516 l516 goal solve517 solve520
theorem solve515 : AffineWireTree.Solves t515 goal := N515.conclusion
theorem solve514 : AffineWireTree.Solves t514 goal := N514.conclusion
theorem solve513 : AffineWireTree.Solves t513 goal := AffineWireTree.combine t513 l513 goal solve514 solve515
theorem solve512 : AffineWireTree.Solves t512 goal := AffineWireTree.combine t512 l512 goal solve513 solve516
theorem solve511 : AffineWireTree.Solves t511 goal := AffineWireTree.combine t511 l511 goal solve512 solve521
theorem solve510 : AffineWireTree.Solves t510 goal := N510.conclusion
theorem solve509 : AffineWireTree.Solves t509 goal := N509.conclusion
theorem solve508 : AffineWireTree.Solves t508 goal := AffineWireTree.combine t508 l508 goal solve509 solve510
theorem solve507 : AffineWireTree.Solves t507 goal := N507.conclusion
theorem solve506 : AffineWireTree.Solves t506 goal := AffineWireTree.combine t506 l506 goal solve507 solve508
theorem solve505 : AffineWireTree.Solves t505 goal := N505.conclusion
theorem solve504 : AffineWireTree.Solves t504 goal := AffineWireTree.combine t504 l504 goal solve505 solve506
theorem solve503 : AffineWireTree.Solves t503 goal := AffineWireTree.combine t503 l503 goal solve504 solve511
theorem solve502 : AffineWireTree.Solves t502 goal := AffineWireTree.combine t502 l502 goal solve503 solve522
theorem solve501 : AffineWireTree.Solves t501 goal := AffineWireTree.combine t501 l501 goal solve502 solve545
theorem solve500 : AffineWireTree.Solves t500 goal := AffineWireTree.combine t500 l500 goal solve501 solve548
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5048 (by decide)
    have e3 : evalLinear l3 x = signedMass w 7303 := eval_mask w 7303 l3 (by decide +kernel)
    have v299 : Valid t299 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 7303 (by decide))
    have e299 : evalLinear l299 x = signedMass w 1198 := eval_mask w 1198 l299 (by decide +kernel)
    have v397 : Valid t397 x := by
      refine push_valid 38 t299 ⟨negLinear l299, true⟩ x v299 ?_
      change 0 < evalLinear (negLinear l299) x
      rw [evalLinear_neg, e299]
      exact neg_pos.mpr (hneg 1198 (by decide))
    have e397 : evalLinear l397 x = signedMass w 4920 := eval_mask w 4920 l397 (by decide +kernel)
    have v398 : Valid t398 x := by
      refine push_valid 38 t397 ⟨l397, false⟩ x v397 ?_
      change 0 ≤ evalLinear l397 x
      rw [e397]
      exact hpos 4920 (by decide)
    have e398 : evalLinear l398 x = signedMass w 5767 := eval_mask w 5767 l398 (by decide +kernel)
    have v500 : Valid t500 x := by
      refine push_valid 38 t398 ⟨negLinear l398, true⟩ x v398 ?_
      change 0 < evalLinear (negLinear l398) x
      rw [evalLinear_neg, e398]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve500 x (fun j => hw.nonneg _) (weights_mass w hw) v500
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
