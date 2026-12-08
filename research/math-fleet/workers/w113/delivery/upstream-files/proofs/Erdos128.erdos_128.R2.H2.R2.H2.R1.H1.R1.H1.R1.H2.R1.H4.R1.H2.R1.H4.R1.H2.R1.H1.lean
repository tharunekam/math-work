import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
def t1039 := AffineClosure.negative t1 l1
def l1039 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1453 := AffineClosure.negative t1039 l1039
def l1453 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1517 := AffineClosure.negative t1453 l1453
def l1517 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1518 := AffineClosure.positive t1517 l1517
def l1518 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1570 := AffineClosure.negative t1518 l1518
def l1570 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1571 := AffineClosure.positive t1570 l1570
def l1571 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1572 := AffineClosure.positive t1571 l1571
def l1572 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t1573 := AffineClosure.positive t1572 l1572
def l1573 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,1]
def t1574 := AffineClosure.positive t1573 l1573
def l1574 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1575 := AffineClosure.positive t1574 l1574
def l1575 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1576 := AffineClosure.positive t1575 l1575
def l1576 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1577 := AffineClosure.positive t1576 l1576
def t1578 := AffineClosure.negative t1576 l1576
def t1579 := AffineClosure.negative t1575 l1575
def l1579 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1580 := AffineClosure.positive t1579 l1579
def t1581 := AffineClosure.negative t1579 l1579
def t1582 := AffineClosure.negative t1574 l1574
def l1582 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1583 := AffineClosure.positive t1582 l1582
def l1583 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1584 := AffineClosure.positive t1583 l1583
def t1585 := AffineClosure.negative t1583 l1583
def t1586 := AffineClosure.negative t1582 l1582
def t1587 := AffineClosure.negative t1573 l1573
def l1587 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1588 := AffineClosure.positive t1587 l1587
def l1588 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1589 := AffineClosure.positive t1588 l1588
def l1589 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1590 := AffineClosure.positive t1589 l1589
def t1591 := AffineClosure.negative t1589 l1589
def t1592 := AffineClosure.negative t1588 l1588
def t1593 := AffineClosure.negative t1587 l1587
def l1593 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1594 := AffineClosure.positive t1593 l1593
def t1595 := AffineClosure.negative t1593 l1593
def t1596 := AffineClosure.negative t1572 l1572
def l1596 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1597 := AffineClosure.positive t1596 l1596
def t1598 := AffineClosure.negative t1596 l1596
def l1598 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1599 := AffineClosure.positive t1598 l1598
def l1599 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1600 := AffineClosure.positive t1599 l1599
def l1600 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t1601 := AffineClosure.positive t1600 l1600
def l1601 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1602 := AffineClosure.positive t1601 l1601
def l1602 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1603 := AffineClosure.positive t1602 l1602
def l1603 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1604 := AffineClosure.positive t1603 l1603
def t1605 := AffineClosure.negative t1603 l1603
def t1606 := AffineClosure.negative t1602 l1602
def l1606 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1607 := AffineClosure.positive t1606 l1606
def t1608 := AffineClosure.negative t1606 l1606
def t1609 := AffineClosure.negative t1601 l1601
def t1610 := AffineClosure.negative t1600 l1600
def t1611 := AffineClosure.negative t1599 l1599
def l1611 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t1612 := AffineClosure.positive t1611 l1611
def t1613 := AffineClosure.negative t1611 l1611
def l1613 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1614 := AffineClosure.positive t1613 l1613
def l1614 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1615 := AffineClosure.positive t1614 l1614
def t1616 := AffineClosure.negative t1614 l1614
def l1616 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,-1,1,1,1,1]
def t1617 := AffineClosure.positive t1616 l1616
def t1618 := AffineClosure.negative t1616 l1616
def t1619 := AffineClosure.negative t1613 l1613
def t1620 := AffineClosure.negative t1598 l1598
end W113Vega13.C04

namespace W113Vega13.C04.N1577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5b43102bc29e9bdec678708a6,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1cfeb4d2c0f0bc51da74f9d92,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0201c838192e01af2d012a04295a1d321b0a190a0d02c513]⟩,⟨2,0x33f114bbe16a8f93dcd5aee04,0x1000010101120,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xe073356c9d227a3f1f16f95c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xa00ce5ea6a527501b93f8b5c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013402]⟩,⟨2,0x22c8105e7bfa16d84aa46f74,0x110110200100,[.raw 2 0x35d7fdf 19 0x12e0205370a360535041d021c021902120a0f]⟩,⟨2,0x1ff3addbe7324520ce578966,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0xf8a8d923ac334c33baf63eb2,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,0x30d69f149312771c2fa289e2,0x100101112000,[.raw 2 0x37dd5ff 6 0x13402013702]⟩,⟨2,0x8b437f55e20f0de73872df5e,0x111101210001,[.raw 2 0x355ddfd 19 0x19331931192e012b012a1e1c140d4b0f013602]⟩,⟨2,0xd449001170ea2019bae21340,0x1011210000111,[.raw 2 0x1d77fd5 23 0x4b384b3719331931192e012b012a1e1d140d4b13013402]⟩,⟨2,0x6611659ca94ced2737d7d8c,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x71db5f983919fa4d4642fe0c,0x111011200011,[.raw 2 0x3575ff5 28 0x19367d2e01e12d032b052a032901fa23141d281c321902de15012c02]⟩,⟨2,0xa83cf03d07e965cdff08dea,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,0xc2f1b67e4fdbe310f09b95de,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x8077c3e0ff3e02654a540a10,0x100101110020,[.raw 2 0x37dd5ff 11 0x1934012b01291907013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1577.length) := [(0x24ea2cd349c7f1a4a3ab9aff0,13,14),(0xa4ee461bfed1168c9ce8d528,13,18),(0x5adebab043d12ab3cfb28ab0,14,14),(0x15c837d8cb41780a5e6184354,14,15),(0x10b09eff82c51549fafa7ae8,14,18),(0xee8f8707a16f97b19f154ad0,14,26),(0xe4bd1f6aa3f5c1ec22d9ee64,14,31),(0x7cab336301c21f1b70e41b0,14,38),(0x465e8858345d1c45961e6ca2,14,39),(0xc6444f3adeff028ab1f4b0bc,15,15),(0x4bec184cd71d16d53dacd158,15,18),(0x2a7aaa98bf5575de230c2bc7a,15,51),(0x299b3c0533c5335d3b84d4d4c,15,53),(0x8467b63d634659526d27f9f50,15,54),(0xf9c84f0f987399116a2d0a54,16,53),(0x6f9a45c3134b8926fbf964d4,16,54),(0x2627240d3f9d38ff3840dad70,17,53),(0xba7c604781fa8c8807467fe0,18,18),(0x1f6bbf83b79011ba93b7970e,18,43),(0xe084bbae221517e7c88474d8,20,25),(0x2b5e0be22254a8a9271783058,20,46),(0x206cba6a3d96a9568ce23f94,21,21),(0xed03a39d9cb80ab387daeb6c,22,22),(0x3ac34569d85467c649611934,22,23),(0xa0014ba73efcf9ae19e42140,22,31),(0x677c61ebf6495b9560c60e4a,22,55),(0x2df2ddc7c6085884c12a1f10,23,25),(0x13bbb807f70cc01cabc7186e,23,43),(0xc7a969db66dfea58e08f6404,24,28),(0x9f1dd911373f48d96fdf25c8,25,25),(0xd5cbc83b0e1541577f96577c,26,26),(0x1c9d23f870c28920bdc34214c,26,54),(0x4684f9d2dc0d741258fa5145e,26,55),(0x5ef4f36c3d02e30ad71201c1e,26,56),(0x21074d758e57f5d837d4bd14,27,27),(0x108d70a86a6b20fe33eabe3ec,27,45),(0x2be0e9e49e2e9f1be0025bc58,28,29),(0x60eb47d0839ffb6b720b1a268,29,29),(0xacbf9f370d00554888f07ea6,29,43),(0x6cf7b6aba846ab888674ab02e,29,46),(0x19829012c463e23b2d4cde758,31,32),(0x1e52673ae148bf5b2cc99edde,31,45),(0x1eed80b4ef4bbf806b89cb58c,31,46),(0x449b9fbbab10f9866fd2c70b0,33,35),(0xb30c54d338ec1997dfc1a10e,33,46),(0x268a0e1f8bc9f7440bbfa48aa,33,51),(0x171f504809046f63683554ac8,33,53),(0x75d078de644af1d377a49820,35,41),(0x7f1cca0cf0557c9a9cab7b8,38,40),(0x214fc0ff69b4e2210a87dfe,38,45),(0x783c87920f23e009adbcf9e7,38,51),(0x922aa0141ddf0c223397c6fe,38,52),(0x5258c39623f4bc974bf46615,38,56),(0x331685ade03eba53ff2b16f,39,43),(0x1db57bee0135a6e27241972b,39,46),(0x40aaf4ec4112354c32f646c6,39,50),(0x6181d8cab317a7c319f20f0,39,51),(0x12276c6386ebbcb85a6c551b,39,53),(0x6161528734c5af4ec97b7821,39,56),(0x23d78ae829466fa7e870a624,40,43),(0x4581c8b5f19e3739e2ac66f,41,45),(0xbe632321c60745777cca6080,41,46),(0x7999e3f0f6213b39a6b91fe3,41,50),(0x6f78eb308311267676252924,41,51),(0xa4cd4caba2c32731a5cb606e,41,53),(0xe7788c6af1944a283e4c5f2,41,55),(0x29ef08e89b05b585f50f39ae,41,56),(0x189f0ecae431b6dab5fc1b6,42,43),(0x29132999ef944f15927c90,42,50),(0x92141892a980987cf3d12b88,42,51),(0x1f6ced83b89755fbc526fb60,42,53),(0x2ae6f0e5faab55b270d6330d,42,55),(0x469688cd003affae4cf10fb,43,43),(0x2815409a1d607c7248e7cf85,43,47),(0xdad92d57933d43a282bfdfc,43,49),(0x4a18cfb5ef8e1265861a6b61,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1577

namespace W113Vega13.C04.N1578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1cbcc,0x1000110121100,[.raw 2 0x1fd775f 21 0x5360535053314240618020f020d0a071911013802]⟩,⟨2,0x3e642,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,19312,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,11417,0x110110201100,[.raw 2 0x35d7f5f 16 0x1370134012e06013801360131020008]⟩,⟨2,62286,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013402]⟩,⟨2,74925,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360209040138022404]⟩,⟨2,33017,0x1000110101120,[.raw 2 0x1fd775f 25 0x64361930012b012a64240a1d0a180a170a140a127d15013802]⟩,⟨2,86862,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,80788,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,78287,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x20dec,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,45207,0x1011010200110,[.raw 2 0x1d77fd7 16 0x138013701360131012e0a0134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1578.length) := [(20163,0,0),(41049,0,1),(41013,0,2),(40454,0,3),(40345,0,4),(40470,0,5),(40492,0,6),(40451,0,7),(40440,0,8),(40480,0,9),(40426,0,10),(40408,0,11),(40472,0,12),(55318,0,45),(20051,1,1),(40218,1,2),(40565,1,3),(41188,1,4),(40535,1,5),(40431,1,6),(40552,1,7),(40493,1,8),(40489,1,9),(40431,1,10),(40417,1,11),(40467,1,12),(20170,2,2),(40501,2,3),(41106,2,4),(40434,2,5),(40418,2,6),(40532,2,7),(40476,2,8),(40432,2,9),(40485,2,10),(40439,2,11),(40469,2,12),(20284,3,3),(40379,3,4),(40611,3,5),(40659,3,6),(40529,3,7),(40633,3,8),(40655,3,9),(40659,3,10),(40682,3,11),(40606,3,12),(0x13a8c7,3,46),(0x11c8b0,3,51),(0x13a4dc,3,53),(20064,4,4),(40553,4,5),(40489,4,6),(40214,4,7),(40435,4,8),(40559,4,9),(40396,4,10),(40485,4,11),(40463,4,12),(20246,5,5),(40647,5,6),(40703,5,7),(40664,5,8),(40497,5,9),(40689,5,10),(40624,5,11),(40606,5,12),(20318,6,6),(40673,6,7),(40615,6,8),(40658,6,9),(40610,6,10),(40626,6,11),(40622,6,12),(20154,7,7),(40663,7,8),(40727,7,9),(40585,7,10),(40741,7,11),(40661,7,12),(0x521a5,7,46),(0x6f490,7,55),(20297,8,8),(40675,8,9),(40645,8,10),(40650,8,11),(40614,8,12),(20247,9,9),(40682,9,10),(40628,9,11),(40634,9,12),(20307,10,10),(40650,10,11),(40634,10,12),(86975,10,14),(20303,11,11),(40624,11,12),(0x2d36a0,11,36),(20306,12,12),(8136,12,43),(0x1a5363,12,45),(0x288bc8,12,53),(0xff5c5,12,56),(0x46917,13,34),(0x21d21,13,36),(0x791c9,13,45),(20934,13,55),(0x40de8,14,34),(0x52088,14,36),(0x85526,14,44),(0x1cb8f,14,49),(0x19862,14,52),(0x7534a,14,54),(0x3089d,15,45),(0x28e71,18,48),(0x1de1d,18,51),(0x6d104,18,53),(0x20941,20,46),(0x35f96,22,46),(66479,23,45),(0x4dd11,24,44),(0x6c21d,24,52),(89755,25,46),(44278,25,54),(0x6da3c,25,55),(22251,31,44),(0x20c0c,31,48),(0x25063,32,46),(0x99025,35,54),(14984,36,43),(0x21e1c0,36,45),(0x54d0c0,36,46),(0x1b52e4,36,50),(0x2b2330,36,51),(0x1a40ba,36,53),(0x2a8d3f,36,56),(26919,37,51),(0x43475,37,53),(111,39,43),(38884,39,48),(0x383f0,40,46),(0x18fa0,40,54),(23956,43,44),(8861,43,46),(6692,43,49),(14456,43,54),(0x3763d,44,53),(0x7b44e,45,45),(0xecd67,45,54),(11830,45,55),(0x3f283,46,51),(0xc850e,46,53),(0xf69b8,46,54),(0xf0a0a,46,55),(0xa6b3c,47,51),(0x65bd5,48,51),(67884,49,50),(0xb44d7,50,54),(0x5ce76,51,54),(0xf4195,51,55),(0x34db1,52,53),(0xc6243,53,54),(0x2d663,54,54),(0x13bb1c,54,55),(0xf391e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x209cf,![2,0,0,0,1,0,-2,-1,-2,-1,0,4,2]),(639,![3,18,13,-12,-34,11,2,-40,0,14,-5,11,0]),(66202,![1,4,-4,-2,1,1,-4,1,1,0,0,-1,-1]),(2344,![4,-30,-6,5,-1,32,-10,7,-17,40,-11,-1,-5]),(2832,![2,0,-1,-4,-1,1,2,2,-2,-1,1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t1578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1578

namespace W113Vega13.C04.N1580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x407b637c4f2a214c672ec,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219377d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0x10e01b20897db442ea3ea,0x1001100211000,[.raw 2 0x1f5fd7f 33 0x138021937193302932e012b042a0229078423642101821f64190a15460e04d819]⟩,⟨2,0x1b8ce2fca873f0adafb0c,0x1001200111000,[.raw 2 0x1f7f57f 37 0x13802193701963501af3301af2e072b072a052903902401d21f018c1b0a1501960d078419]⟩,⟨2,0x9cdc200c899c87ceb37e,0x100101211000,[.raw 2 0x37ddd7f 21 0x1340219381933192e012b012a14160a15140d4b11]⟩,⟨2,0x71b2eed48ca134daf296,0x110110201100,[.raw 2 0x35d7f5f 27 0x12e012d012c060538053705360535041d02190216020e0a000a13]⟩,⟨2,0x30a9989972f08f17562a,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x367a964e5c854bae9a0,0x110101210000,[.raw 2 0x35dddff 27 0x137020a04283828362833232d012a0a22021b0a1a0219120e4615]⟩,⟨2,0x686d06941485acf153ee,0x1000010201110,[.raw 2 0x1ff7f57 19 0x1360219331931192e012b012a1e1c140d4b0f]⟩,⟨2,0xd2ff5424e3ac61dc260e,0x1000010101120,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1580.length) := [(0x518b29034290f54c8ca3c,0,50),(0x201b0b25937b4ac11a14,10,13),(0x2b2f73527327f6a05f06c,10,20),(0x4402ecbd34a63df3e8218,10,23),(0x21318e906ddabda10eeac,10,25),(0x114801ecabb188ce5d4c0,12,13),(0xa83113467e3fa673bcf8,13,13),(0xc3b3fa3150f8b1b42950,13,15),(0xe4eb0f920b1a8a0e504c,13,16),(0x6ec1ed34e32e11555bf4,13,28),(0xba67efa1f33e838cc2d1c,13,36),(0x4310e7d92e7c32c068a8,13,53),(0x2efdd92af1357eb65887c,13,56),(0x137e62d2b254cf4710458,14,14),(0x8ffb72d60048dfd85bce0,14,35),(0x56748a31ff20af17d0774,14,45),(0x27fb3a084f549752302f8,14,56),(0xa169ea82a83d8ed58f7c4,15,35),(0x5586abaaaf6a5f6988774,15,45),(0x128c7423c2c05f75a2722,15,54),(0x565cb2df789b7a72da84,16,51),(0x66df273a322274c7bb66,16,53),(0x4acc1d17b1cebf9ad2e44,18,35),(0x3053354ae2c511149ee28,18,53),(0x15c8ace785300919d1296,18,55),(0x75d9f5dba9a338b1f35e,19,46),(0x391c05fecd4287cbf0156,20,46),(0xea0d696be254d8abd10,21,43),(0x108a8eeed42cc3b192,22,43),(0x3613015f0de5dee73a530,22,50),(0x15b9f411d084bb09a161e,22,51),(0x13b744cbc5e47e8c892b6,22,53),(0x1125f58e2c166f7d72f94,22,54),(0x76dec502ffc8223e28ac,23,25),(0x5b3d15dc9a5d10c0da1e4,23,45),(0x33b30edfb675a9e604010,23,46),(0xcd3bd4201eb3de2e6748,24,46),(0x40b3904865b6705a8d802,24,55),(0x15c0fce1791ee89184810,25,25),(0x11643c8386084b9b70234,25,29),(0x5ce13924b09d76932e08,25,31),(0x5c5d26bed8042896498b0,25,36),(0x107f71e5e85056588974,25,43),(0x2de96ac070eaec60db98,25,45),(0x14b3a4f99ec5a6f169e8e,25,49),(0x6c5cea207b4668405f206,26,56),(0xb75faf0f0ca230aa2bde,27,55),(0x2e7fd9418ff4ad27e7bcc,28,56),(0xc5b824d4dd3c3d093e74,29,29),(0x5199b788070c869a0b400,29,46),(0x4d3ae0c9e1d78e7efa138,31,45),(0x1df24fdaed2be592a7b22,31,46),(0x7fb0a19c9ee26cd284010,31,51),(0x201f9b875ed8fa213a88,31,53),(0xe00a4e49349846466df2,31,54),(0x196504faf9b403553e22c,31,55),(0xcf1f15588b8741649f294,32,36),(0x371e6e162461699512de6,33,45),(0x2ebcb01a7f259cb80e61e,33,54),(0x7fde451b50290a9e7db0,36,43),(0xf3fb637d99274e9cd097c,36,48),(0x96eecf13662c46c7b3e26,36,50),(0x109ce266a2618764c9cfbc,36,51),(0x457db16afa7f389d1cf2d,37,53),(0x240ad3e00191d1630851,38,45),(0x1769f90e77eab6a72825,38,55),(0xe090bde33e433a73b0dd,41,45),(0x69211ce354b50382b356,41,51),(0x85870847da6d1a9c1b5,41,53),(0x45eae670cc3e5cb80f4,42,43),(0x27fbd570f590da690217,42,45),(0x60edd14bcf2d57e8ffc0,42,46),(0x16ae6da51c3a086ab5a9,42,50),(0x6a8a6c5218c052749877,42,51),(0x11a4cd2adc4b2fcd4260,42,53),(0xe26d32e421bf0e9360c3,43,45),(0xa5391952878f1e1e936,43,46),(0x3af5924b4ae8c64d498e,43,49),(0x14f0eac98978a4738e570,45,53),(0x45603faf6bb5067c0ba94,48,55),(0x87d6a24edc593509be41,50,56),(0x5f13a9169ae0ba3e7bb69,54,54),(0xe1af89fee983f107a8a9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1580

namespace W113Vega13.C04.N1581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c915,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0232383232282e2d2d022b2328101d061c061b0219240e019617]⟩,⟨2,31784,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013802]⟩,⟨2,0x2b8f5,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802012f02]⟩,⟨2,0x2aa8a,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,30242,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩,⟨2,0x1b4a5,0x1010010201110,[.raw 2 0x1df7f57 12 0x136020a0401370209020006]⟩,⟨2,16435,0x111101210001,[.raw 2 0x355ddfd 19 0x19331931192e012b012a1e1c140d4b0f013602]⟩,⟨2,77451,0x1000010101120,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1581.length) := [(27214,0,0),(54413,0,1),(54359,0,2),(54908,0,3),(54309,0,4),(55046,0,5),(55252,0,6),(54684,0,7),(54742,0,8),(54876,0,9),(54890,0,10),(54910,0,11),(54148,0,12),(27246,1,1),(54458,1,2),(55075,1,3),(54980,1,4),(54933,1,5),(54589,1,6),(54666,1,7),(54684,1,8),(54709,1,9),(54427,1,10),(54733,1,11),(54814,1,12),(27034,2,2),(55179,2,3),(55640,2,4),(54865,2,5),(54188,2,6),(55187,2,7),(54806,2,8),(54628,2,9),(54321,2,10),(54567,2,11),(54958,2,12),(27168,3,3),(54569,3,4),(54372,3,5),(54587,3,6),(54543,3,7),(54634,3,8),(54605,3,9),(54650,3,10),(54274,3,11),(54902,3,12),(0x76faa,3,51),(26839,4,4),(54883,4,5),(55409,4,6),(53528,4,7),(54474,4,8),(54827,4,9),(54345,4,10),(54237,4,11),(54700,4,12),(27175,5,5),(54311,5,6),(54929,5,7),(54686,5,8),(54583,5,9),(54826,5,10),(54534,5,11),(54935,5,12),(27033,6,6),(55446,6,7),(54791,6,8),(54580,6,9),(55064,6,10),(55236,6,11),(54810,6,12),(26991,7,7),(54509,7,8),(54808,7,9),(54945,7,10),(55075,7,11),(54294,7,12),(27312,8,8),(54673,8,9),(54783,8,10),(54983,8,11),(54649,8,12),(27336,9,9),(54740,9,10),(54726,9,11),(54746,9,12),(27482,10,10),(55374,10,11),(54023,10,12),(0x28296,10,24),(0x4d41fe,10,36),(0x87e80,10,44),(0x12f7f7,10,48),(0x13ed7f,10,54),(27305,11,11),(53993,11,12),(27445,12,12),(0x7d390,12,13),(0x1c2203,12,35),(0xcccd5,12,51),(0x350243,12,53),(0x12581a,12,54),(0x6f7df,12,56),(0x2cb6d,13,18),(0x1a489,13,22),(88946,13,29),(35438,13,34),(0x13db19,13,36),(0x619f9,13,44),(16528,14,43),(0x8b0b4,14,45),(0x62e6e,14,46),(0x5021b,14,54),(10722,15,44),(0x2d39b,18,45),(0x37771,18,53),(0x45ff2,18,55),(71339,20,55),(0x83f4d,22,45),(99365,22,46),(0x5ab86,22,54),(57610,22,55),(18965,23,29),(0x39732,23,51),(52755,24,29),(15950,24,34),(0x24b70,24,55),(0xdcda5,29,36),(0x362fa,31,45),(0x5819e,31,46),(0x1d1739,34,44),(0x73429,34,53),(0x444ea,34,54),(70937,36,43),(0x2d2a74,36,45),(0x166c68,36,46),(0x17c09e,36,48),(0x136e5b,36,50),(0x10a83f,36,51),(0xbafee,36,53),(0x19088b,36,55),(0x6f23f,37,51),(12903,38,54),(1085,39,56),(3783,42,46),(8692,43,45),(28128,43,46),(6958,43,54),(0x130372,44,45),(0x1fa71,44,48),(0x1a77cf,44,51),(0x25dc7,44,52),(0x2575d,44,54),(0xf17e3,44,55),(0x20c92,45,49),(44286,45,53),(59127,46,46),(54104,47,51),(63694,48,48),(0x6711f,48,49),(0x8e955,48,51),(0x9ba19,48,53),(0x6d090,48,54),(97384,49,55),(55264,50,54),(0x1e8c3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53673,![1,-1,1,1,0,0,-1,-2,-1,0,0,4,2]),(478,![11,-7,8,7,-3,2,-14,-20,-15,-2,-4,40,18]),(919,![10,-5,-25,5,40,-9,-29,32,5,-4,2,7,10]),(1222,![10,9,2,-11,-1,-2,-2,7,0,-4,-40,8,-22]),(5671,![4,3,3,-4,-1,-4,-2,0,0,-1,2,-1,2]),(407,![38,28,34,-40,-6,-36,-18,3,0,-10,21,-15,17]),(993,![25,-10,-1,-4,-22,40,-8,29,-38,9,-1,-19,12]),(1285,![23,-9,-19,-12,-22,-4,18,21,7,1,39,38,-40])]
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
theorem conclusion : AffineWireTree.Solves t1581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1581

namespace W113Vega13.C04.N1584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b4b13384de6b7285af2ee2a,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1dacfa5e6f76665d5899b86,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1c66da1b771b615f7a6bc56,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f360a330a320f2e1e2d012b0420041b06190e0e3715]⟩,⟨2,0x9a510fc5302dbd51b0e064a,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0201c838192e01af2d012a04295a1d321b0a190a0d02c513]⟩,⟨2,0x2aae017797cac5d86ae202e,0x1000102110100,[.raw 2 0x1fdf5df 15 0x193819361935012b0129190b012d02]⟩,⟨2,0x48ba3452b8b35b83e905f5a,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x45878a25992ace1bfa7fcc2,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0x29715a1df24aa2b1b84270a,0x111201010001,[.raw 2 0x357ddfd 21 0x136022838142d142c012b081d081902170a102d11]⟩,⟨2,0x6ba18609824431ee9b81aaa,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,0x34973cb2d689163bd514eaa,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩,⟨2,0x69c9835f545160f6f37d13e,0x1011210000111,[.raw 2 0x1d77fd5 25 0x3c38053714360533012b121d02180c16040e0c0d2315013402]⟩,⟨2,0x828874bba9a55dfd5bcf4e,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,0x161ab6f5ebd9cdcda25d4c2,0x100201111000,[.raw 2 0x37fd57f 25 0x134023c38053714360533012b121d02180c16040e0c0d2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1584.length) := [(0xa75989bae9339069861aa80,13,14),(0x4a1b6018ee8c447000b5a0,13,22),(0xe6b59635f96f79e05eff5c,14,14),(0x35290f968ff941703c001c4,14,16),(0x5e72dd4f5f307afdacd6b84,14,22),(0x18c3eef5728b079b4dea3e,14,39),(0xada9eeb4890a18ddfe9c12,14,43),(0x23b6e83170aa5a4b8941580,14,53),(0xb4a63843741fc6987debba8,15,16),(0x4623a34bd69ae959410b650,15,18),(0x46b43a793d98fa052602c24,15,22),(0x204f3b34d5d3c682684f300,15,26),(0x89fa63419c4876ac396fb70,15,51),(0x1c39f8ca8a24f707d3acd524,15,53),(0x1af0cb213c1355c663df7b6,15,56),(0x120c87cd1678c7ee8b99cc,16,22),(0x4a979692e4e613165ddd556,17,45),(0x53db139970b577224b7f332,17,53),(0x6707a28899104fc7a2faea4,18,18),(0x200c7af56754494b859a73c,18,26),(0x132b2c3cacb3213fb154164,18,43),(0x86fdfff48625de510ec325e,18,45),(0x102afc5cb2496bb1955f5572,18,50),(0x5fd0f37538991165245f2c,19,43),(0x81f5f21787548330235bb92,19,53),(0x1b7d3ee541f1f725c493e46,20,43),(0x7d3a896a3ef0fb63b677196,20,46),(0xe8fe79adaf8f27cc259090e,20,51),(0xd969e2f0188a408d3e32404,22,22),(0x894f98e84e63990d4304fc4,22,23),(0x689af1b756572a25082e534,22,26),(0x3ae9713e6b9b19ea014d8ac,22,31),(0x12721b5dbdd312aaaef0d80,22,41),(0x466bd4cff335b34c46f08a,23,43),(0x98c02c014b88819c593df0,24,24),(0x4d2f3068d99ccc36e936254,24,25),(0x64482498b3c8786197913a,25,38),(0x2319b9eb02d166e0304e78c,26,26),(0x1b279256aa76a063e43d91e2,26,56),(0xb75c990c933b927c1d46352,27,45),(0x88c4fe4f29551e494d29ab2,27,46),(0x40273d5fcdc714a3c50999f0,28,29),(0xca5ea94cab6a12f06eee024,29,29),(0x1d60d5ea713d6c7baba6f3da,29,40),(0x521f53dd0abc1f25dd9d216,29,43),(0x29bd12afe0ce4fece9c43ba4,29,46),(0x4a835910ef9c90bfe356d90,30,51),(0x5e096a742fa53022fbf26c,31,32),(0xa7733ce9ab331ccd91f9fba,31,45),(0x8b447e37c1a5ff395f29f06,31,46),(0x891e22ae57cda007423b470,31,48),(0x2fc7b74b87b3be5083ab460,31,51),(0x4518cad084d20aaf4bccbaa0,33,35),(0xae88be5674d5877c67c5c4,33,43),(0x359509c1c17582e473774b4,33,45),(0x1088eac3034dfb0a77034598,33,51),(0x11b02e637c6716f90c036666,33,53),(0x4e7b13cead5ea67a270f406,35,38),(0x2142eb0978e9792db8959ba,35,39),(0xb06ee6428bd013caa663730,35,41),(0x1d2a362b4518527f2a939fc,38,45),(0xa5231ab067b5c579fa012d,38,51),(0x29969bba03c736590ef2ade,38,52),(0xb85e91963211587343aa0a,38,53),(0x9baca79e971b72511d4e486,38,56),(0x2f4ac605ad14ef6525235a,39,43),(0x1e4ce0d77bad96739f873c5,39,45),(0x35e5f40e7bdaa1313cb90e0,39,54),(0x1cf63803a574a9f6d57859,41,43),(0xce627afe16743207416c8e,41,50),(0x24fcf874b82dbc421937929,41,54),(0x502aba9d37815bc8338e9b2,41,56),(0x7b67ec495d8150309dec2,42,43),(0x2e04c1a7f83d5aeaf58fb8,42,46),(0x2b195c2a4e0cfec2f194b8c,42,51),(0x3354c8e0903cff201628eea,42,53),(0x60fd320b985765ca7a8c3d,42,54),(0x2deb69e45d0b2da513b5d96,42,56),(0xb4525c202be1c07ec2b28d,43,49)]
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
theorem conclusion : AffineWireTree.Solves t1584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1584

namespace W113Vega13.C04.N1585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a4f2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013802]⟩,⟨2,0x23035,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x24e94,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f360a330a320f2e1e2d012b0420041b06190e0e3715]⟩,⟨2,0x18e69,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013702]⟩,⟨2,21528,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x2ece7,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,3448,0x110010201110,[.raw 2 0x35f7f57 10 0x1300223040131020004]⟩,⟨2,2205,0x110010201111,[.raw 2 0x35f7f55 10 0x1300223020006013102]⟩,⟨2,52608,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩,⟨2,0x20691,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,25848,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1585.length) := [(5618,0,0),(10342,0,1),(10664,0,2),(0x3ac488,0,3),(10485,0,4),(11532,0,5),(10840,0,6),(11726,0,7),(10805,0,8),(11360,0,9),(11334,0,10),(10298,0,11),(11140,0,12),(0xc97bc,0,34),(0x2a3c1d,0,44),(0x1b9233,0,48),(5894,1,1),(11569,1,2),(11251,1,3),(11446,1,4),(10287,1,5),(10628,1,6),(10185,1,7),(10642,1,8),(10401,1,9),(10338,1,10),(10798,1,11),(10425,1,12),(5987,2,2),(11127,2,3),(10802,2,4),(10904,2,5),(10269,2,6),(11000,2,7),(10214,2,8),(10613,2,9),(10640,2,10),(9798,2,11),(10662,2,12),(5340,3,3),(10773,3,4),(10811,3,5),(10939,3,6),(10839,3,7),(10989,3,8),(10936,3,9),(10852,3,10),(10920,3,11),(10773,3,12),(0x99259,3,46),(0x142234,3,48),(5667,4,4),(10256,4,5),(11204,4,6),(10110,4,7),(11386,4,8),(10839,4,9),(10567,4,10),(11693,4,11),(10546,4,12),(5809,5,5),(10819,5,6),(11732,5,7),(10597,5,8),(11084,5,9),(11404,5,10),(10518,5,11),(11447,5,12),(5611,6,6),(10751,6,7),(11360,6,8),(11143,6,9),(10978,6,10),(11372,6,11),(10845,6,12),(5958,7,7),(10408,7,8),(10967,7,9),(11454,7,10),(10480,7,11),(11630,7,12),(0x44c8b1,7,44),(0x17c103,7,45),(5750,8,8),(10932,8,9),(10826,8,10),(11861,8,11),(10859,8,12),(5413,9,9),(11079,9,10),(11450,9,11),(11387,9,12),(5627,10,10),(10804,10,11),(11298,10,12),(0x7503b,10,36),(5674,11,11),(10290,11,12),(0x27e922,11,44),(0x2d8d06,11,45),(5493,12,12),(0x20007,12,35),(0x11721b,12,44),(29233,12,48),(0x13b657,12,53),(0x460f4,13,45),(0x81697,14,52),(33473,18,45),(0x29b4a,18,46),(1222,18,50),(0x3e686,18,51),(52193,18,52),(0x4fb9e,18,53),(10856,20,51),(0x1e21f,22,22),(93832,22,24),(27738,22,25),(0x38bb4,22,36),(40109,22,48),(39877,24,28),(0x48d63,24,34),(19365,24,43),(0x41ba3,24,45),(0x7b96d,24,52),(0x1dd28,24,55),(0x22158,25,45),(92288,25,55),(0x40846,27,45),(70204,28,48),(0x7bf9f,29,45),(0xc08c5,29,51),(9932,29,54),(13667,34,43),(0x7302b,34,55),(0xbc91f,35,36),(0x196974,35,48),(79615,36,43),(0x2c70d1,36,45),(0x438e1a,36,46),(0xef4f2,36,53),(0xe76db,36,56),(12906,39,52),(1658,42,43),(471,43,43),(13189,43,46),(67941,43,48),(28100,43,49),(7401,43,51),(6650,43,55),(0x2cf1f,44,50),(0xd7238,44,53),(0x2f87f,45,46),(0x567e6,45,48),(0x68ba5,46,47),(0x606b3,48,53),(0xbd548,48,54),(0xf6ab3,48,55),(0x48c6c,48,56),(0x959a5,49,51),(0x139749,49,54),(59738,51,54),(0x606ee,51,55),(0xeec67,52,52),(4484,52,54),(0x49755,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95077,![0,1,-2,0,4,-1,-2,3,-2,-2,0,0,0]),(557,![24,-7,13,6,-6,-2,5,-13,-13,-30,-2,40,31]),(72968,![2,2,-1,-1,0,0,-4,-1,2,1,1,1,0]),(1568,![25,-13,23,-5,-36,32,-17,40,-29,1,18,-38,21]),(39279,![4,-2,1,4,1,1,-1,-1,2,-1,-1,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t1585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1585

namespace W113Vega13.C04.N1586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c72e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020f360a330a320f2e1e2d012b0420041b06190e0e3715]⟩,⟨2,50804,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,79633,0x111001020011,[.raw 2 0x357dff5 10 0x137020a040132022404]⟩,⟨2,87750,0x1010110101120,[.raw 2 0x1dd775f 21 0x5350530142402190216041402100a0a1411013702]⟩,⟨2,0x25d7a,0x101001010021,[.raw 2 0x377ddfd 21 0x1370205350530142402190216041402100a0a1411]⟩,⟨2,0x235ca,0x100101211000,[.raw 2 0x37ddd7f 21 0x134021936192e192c012b012a0a191e160a0d4b11]⟩,⟨2,32461,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,61155,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1310201300223020006]⟩,⟨2,0x1da44,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,18183,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,66696,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1936192e192c012b012a0a191e160a0d4b11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1586.length) := [(7693,0,0),(16348,0,1),(16172,0,2),(17252,0,3),(18782,0,4),(15086,0,5),(16510,0,6),(16567,0,7),(15620,0,8),(16332,0,9),(15913,0,10),(16515,0,11),(16327,0,12),(0x5fe52,0,44),(0x141ced,0,48),(7660,1,1),(15776,1,2),(17404,1,3),(15792,1,4),(17080,1,5),(16440,1,6),(17747,1,7),(16778,1,8),(16448,1,9),(16570,1,10),(16555,1,11),(16945,1,12),(7833,2,2),(17116,2,3),(15295,2,4),(17266,2,5),(16355,2,6),(17969,2,7),(17165,2,8),(16784,2,9),(16632,2,10),(15860,2,11),(16667,2,12),(8121,3,3),(16219,3,4),(16049,3,5),(15476,3,6),(16395,3,7),(16547,3,8),(15978,3,9),(17148,3,10),(15726,3,11),(0x40ddad,3,12),(0x7b652,3,23),(0x49f048,3,36),(0x222fba,3,46),(99302,3,52),(0x8afcd,3,55),(9438,4,4),(16272,4,5),(14728,4,6),(15214,4,7),(15976,4,8),(16281,4,9),(17128,4,10),(17898,4,11),(16844,4,12),(7737,5,5),(18292,5,6),(15791,5,7),(15838,5,8),(15652,5,9),(16184,5,10),(16342,5,11),(16717,5,12),(7752,6,6),(16716,6,7),(17016,6,8),(17507,6,9),(15729,6,10),(16221,6,11),(14798,6,12),(7719,7,7),(15840,7,8),(14775,7,9),(16815,7,10),(17275,7,11),(17940,7,12),(0x1ad0c4,7,44),(0x1b31f9,7,45),(8441,8,8),(17337,8,9),(15848,8,10),(15630,8,11),(15848,8,12),(8981,9,9),(16099,9,10),(15564,9,11),(15743,9,12),(7904,10,10),(16952,10,11),(16398,10,12),(0x434a9,10,14),(0x1f8b9,10,18),(0x4be8c,10,51),(8003,11,11),(16137,11,12),(8108,12,12),(43405,12,43),(0x1469cb,12,51),(0x67775,12,55),(0x27f53,14,34),(0x2c0bf,14,52),(90132,16,45),(36261,18,45),(91949,18,52),(0x8390b,18,53),(0x36ad6,20,51),(0x23074,22,22),(24721,22,24),(0x798e0,22,48),(0x218c5,22,51),(22048,22,54),(2355,23,23),(0x3935f,23,51),(56591,24,45),(42072,24,51),(0x19517,24,52),(0x241d8,24,53),(10884,28,48),(0x6cc13,29,45),(75899,29,54),(17320,31,34),(73655,31,45),(28637,34,43),(0x7863a,34,51),(0x24521,35,48),(87898,36,43),(0x176048,36,45),(0x49541d,36,46),(0x983e5,36,48),(0x8efaf,36,50),(0x44af1,36,51),(0x91cee,36,53),(0x19d995,36,54),(0x204d8d,36,55),(0x318e3,37,45),(85776,40,46),(591,43,43),(14035,43,46),(40712,43,48),(26498,43,54),(0x250f9,44,46),(0x11be0c,44,52),(0x33336,44,53),(0x54e49,44,55),(0xbde71,45,48),(0x214e2,45,54),(0x862ec,46,47),(0x53c14,46,48),(98555,46,52),(0x1243fc,48,52),(0xb0db1,48,53),(0xb873c,51,54),(0x10747b,52,54),(0x92a5b,53,55),(0x53df4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(684,![15,-4,-17,6,40,-2,-20,11,-29,-37,9,33,21]),(14,![17,-1,16,0,-26,2,6,-40,2,-3,1,35,21]),(502,![21,26,-25,-18,1,9,-40,-12,18,19,18,-8,4]),(293,![5,-37,-40,-27,35,10,32,-32,2,29,-9,19,-27]),(794,![23,10,-7,4,1,2,-16,-15,-13,-30,-7,40,26]),(616,![23,-8,-7,-4,-19,36,-40,19,10,12,-1,1,-18]),(588,![40,13,10,-33,-20,-4,12,-19,15,-10,37,-27,12]),(886,![22,-8,-15,12,40,-20,-20,-13,10,22,8,-7,1])]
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
theorem conclusion : AffineWireTree.Solves t1586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1586

namespace W113Vega13.C04.N1590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x84d5ae954c13e589a42ecea,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1a4557de6bb9a35bbe36e34,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c020a350531052d0525041f021d021b02191911]⟩,⟨2,0x1f1a9b0ca3f453da9719c50,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c02193519347d2e01fa2d042b052a042902ac230a1d281c32190a15039019]⟩,⟨2,0x196210c06f7fba01da814da,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013102]⟩,⟨2,0x47ee8f8f9a3344fed79432,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x1ed6935ed02b35c6321c28a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩,⟨2,0x27a349210b56bd71be94dac,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,0x103e6532746753b84c688ac,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x10c8c4899260533d301ccf2,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0xf0ab0ce1be6eb92197a846,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1590.length) := [(0x119c7b32581609e79ea2932,3,38),(0x794f60a4dd9f6a19161af6,10,42),(0xb44b3fe70be2a6c55b247c,13,14),(0x1adcb1e43f2ce26892649d4,13,21),(0x186a0b0e59937ae43114dc,13,22),(0x1530ce82732cba7e30d1a98,13,35),(0x373cd1c15348ce70d9b2f0,13,39),(0x61112d26e6950ff8e424ac,14,18),(0x110268d4c242f47da206d28,14,25),(0x1619116132e42a093ef678c,14,32),(0x1d2c2cbecbb588f42dc69c,14,39),(0x35c34ee956b217f02a3cec6,14,52),(0xd30f70c9c2a2b9329a4246,14,55),(0x1572b197898f1f5973458dc,15,35),(0x78153056795f9a1f6a7e02,16,50),(0xcedad5e4a6a1469dc02728,17,35),(0x9399783871ba6d313aba936,17,52),(0x15a93a3b5f68978b3a77f48,17,55),(0x11d381bf9155d26e5cfc51c,18,18),(0x3c6041791313bfa19b1e6e8,18,35),(0x29523a3fcbab3bd7bda5c2,18,43),(0x33cf5a029fca8d593b34eae,18,50),(0xbcc8ae624f98a4604fd962,19,51),(0x2670c26920c96f28e5f634,20,43),(0x76601bbd3d395f5b39523e,20,46),(0x77564a7cb64719317796056,20,51),(0xcb792a9ab09e9fb1d93a14,21,49),(0x15a93a3b5f68978b3a77f48,21,54),(0x376befde9ed3454fbbeb184,22,22),(0x6be612e2d8c8fd18fe174,22,25),(0x9646be49bbade6ab5e15d8,22,26),(0xeede88ead8c4e48384386,23,43),(0x14dbb257cfb047ab878c31c,23,51),(0x23e43ac214e8afb78bad5d0,24,25),(0x627071d7944dd1d72377b8,25,25),(0x1d4a6bbff6e93f0cb31f190,25,44),(0x7a08aa849d604855edf420,25,49),(0x994d1b1497030c868582b4,26,35),(0x20d419131eb295b2ea9389e,26,44),(0x1dbc2f0260d8e31defc7aee,26,55),(0x3ed84a80328eb246eb7bbe2,27,40),(0x33eaf74f891b8671d839ed8,27,45),(0xcc1a1f8d27f7c3260b6c960,28,29),(0x319b5d5a19d0523c7201378,29,29),(0x148cda11d507a612ff3a030,29,43),(0x6ccc9474cc4fbaf5ec3560,29,45),(0x3469d8bc9853d8a62a73726,29,46),(0x3a3e26e2a8b37e2b1087cfc,30,51),(0x18654b599b3596fa37a2eac,31,32),(0x2726cb6e99ec435a069a0e,31,46),(0x18d5b422ddb79f8aeeae2b8,32,53),(0x473122f458a8c045dae4a4a,32,55),(0x13811717382a676f3fde04b4,33,35),(0x7542f2f68cb1b752e0440,33,43),(0xe8338977843daf8045040c,33,46),(0xac9047d4c5867cd99d3162,33,51),(0x1033930855c3aeca62c800e,35,38),(0x29e96979fc8de39fda100ca,35,41),(0x71c053588423cbf881dea,38,43),(0x48612797acdce9a4ab56d7,38,45),(0x5867a8cd5988c075bd3299,38,47),(0xa7918fd76c443ebc450f23,38,52),(0x6e44c831c3c4223ed746bf,38,54),(0x21ea74098a6272fadb1eef,38,55),(0x1bf8aeba0b44f13603f375d,38,56),(0xb95d153c539b043caf19b,39,43),(0x99df19bfc9bd5b7c40eed8,39,45),(0x499a667fa983d37203c9c8,39,50),(0x41a7d58978d5bd6d032719,39,51),(0xb7cd427bd41d340a8d8759,41,45),(0xa0d6786ce102261657eefb,41,51),(0x352e06ee543b315543151b,41,54),(0xe9020d812b07105adaf4dc,41,56),(0xe8777ec36d01e026c1e98,42,43),(0x342eca491c0ddc31ebb74f,42,49),(0x4f36d641df5916ade908e6,42,54),(0x164433c71929ed492a71f4,43,44),(0x7e3278786f438809ebfba,43,49),(0x24a7368d09020421511507,43,54),(0x510f655ed7665c2656ec35c,45,53),(0x7c3c6b7180ddaff38988114,46,54),(0xe3f99ba0579e5addea564e5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1590

namespace W113Vega13.C04.N1591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xad0febe396756ee6961ac0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x156cdecdd8c975b6df2c920,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c020a350531052d0525041f021d021b02191911]⟩,⟨2,0x120def06b6dc0890381b840,0x1000100211100,[.raw 2 0x1fdfd5f 32 0x12c02193519347d2e01fa2d042b052a042902ac230a1d281c32190a15039019]⟩,⟨2,0x1e343dac544d53c0af3c9a0,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013102]⟩,⟨2,0xd556602bae81ce4b6bd990,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013802]⟩,⟨2,0x1e23e63057933580d5068f0,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013802]⟩,⟨2,0xac4d54e6b4b0dba6a5d120,0x110210001111,[.raw 2 0x35f7f55 31 0x78370191355f334630012b0a21441f0a1c0a1a0a180a100a0f038119013102]⟩,⟨2,0x1bf4b412e943dac3f361b20,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013602]⟩,⟨2,0x765f497c3aceebd2ba2620,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138022404]⟩,⟨2,0x2a8d26e01971f1558c83f0,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩,⟨2,0x25b3a5dac4ee1a5d62cee50,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,0xf31ae29cd793ca5377df0,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x8e57e765f55ce64ee7e40,0x111001020011,[.raw 2 0x357dff5 8 0x138020132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1591.length) := [(0x104cc861c96b0bbc63f85c0,3,38),(0x1ba6a0c16051ebd63b8aba0,13,35),(0x228fc5c4b81f75071ff4470,13,45),(0x9d87f283b80c0725dc02d0,13,56),(0x5f4db6e561741ef17dba20,14,14),(0x235ab2314065f300124300,14,18),(0xda4989905d1e41c10b83a,14,43),(0x52927f353a63b6f2c805f10,14,47),(0x5c529013e91f34bc915860,14,52),(0xbd6d9af35d57ef0de04be0,15,55),(0x55c27e9f0bdb483d902fd40,16,35),(0x42e5c8f56b3d32f0be5bb0,16,55),(0x1b407dadba90b1101731f92,17,52),(0x886b1de342eb300f40b16,18,43),(0x319ef84505ea90f2bd90fd0,18,44),(0x552ec510dcae5604192d9ee,18,52),(0x217e714ad44c325c2b8440,18,55),(0x59a8509a15dcf7c03c96db0,20,51),(0xd61949b9f5fb42cf44c9a0,21,23),(0x16e6433b888aee4724c8da0,21,54),(0x591eb7002a82439270d80,22,22),(0x2e27893c96b490487602c0,22,24),(0x39735ac066ef577ef22d00,22,25),(0x8c0c6205eed2a18501a98,22,43),(0x5cd721daf5344d80ad15b0,22,51),(0x3cf6f27e63a17e155abb110,22,53),(0x419a06a84065e43966b1260,22,54),(0x1565d06f50152f2dc502de0,22,55),(0x4793e39abdf60b41be5d8e0,23,35),(0x1bc37ee9550c8e5b946dcf0,23,40),(0xc092afb661e09c3bfd09c,23,43),(0x89d444c0f3289ef742bc40,24,25),(0x1055c529c3154bb27fc0d00,24,35),(0x24b6ac59eb1b43d103c666,24,43),(0x41153c197c4a37ffc5ab580,24,45),(0x921bddffe40f419667cda0,24,50),(0x12bbe4f57ed846f5cf5c790,24,54),(0xd62193c380478df6f78960,25,25),(0x30d6948788f91a1fa15c00,25,29),(0x1a77d4d5fb526345b4f3ce0,25,53),(0x27ecb372e39fa8fa1ef8460,25,54),(0x57c8aa5862eb65e1146d2,27,43),(0x55f00225572338e629a6b0,27,45),(0xbda001c458ac94060a870,28,43),(0x50e796a9c6baab5ee6586c0,28,53),(0xf6a3c81bf6b1925c25f6a0,29,29),(0x3314e76ac2db38497790a2,29,43),(0x6ca991576b7ba0f13daec30,29,45),(0x2f2550b20577970afa23940,29,51),(0xd38a5371144350e40581b0,29,53),(0xb6844c59544bcc0e217770,29,56),(0x299a367f6b5f55e64a9e0,31,39),(0x31c6343dcb57d2c7b5aacd0,31,45),(0x4c14884ee0a4bd428d04250,31,46),(0x1dd7c6febf1ae88a2c140d0,31,52),(0x2e1149ebf41749a8a91a600,32,55),(0x507ccbadbfb2ace5c033f70,33,52),(0xda52998217656402d4288b0,35,55),(0x8eced15cb2f46c7727898d0,36,46),(0x3687fb32508310f6e40ce8,38,45),(0x3338bd234557954a5bb940,38,47),(0x66c4a1d3244bfe7056a0bb,38,52),(0x888ccfff1ec5550405e19,39,43),(0x4566b5a0ed0c17e681cfc8,39,54),(0x86610aa2e03334b9fff78,39,55),(0x214ba6b0559276c222713c,40,43),(0x61824b0ed3a7318b688128,41,45),(0x5d57f7f0d9d6afe438c4e8,41,51),(0x78153ee0d9d490a37c640,42,43),(0x15709f662b9bb9221aafd0,42,51),(0x45215ca301e89d91d46f78,42,52),(0x463efa549562445b197420,42,54),(0x26b99ad34812bc2997ae3a,43,53),(0x136b0cf90d642870f589718,45,48),(0x451b85f9ccc310c55572d08,46,47),(0x3e7633554a9955204e4cfb0,46,54),(0x2b14786436c44cfbffd4f58,47,50),(0x489d60abd8776f01c39e220,53,56),(0xec17599228aed519fcdcb88,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1591

namespace W113Vega13.C04.N1592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x453ab,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02143723330a320a30192e322d012b0620061d06190218260d5519]⟩,⟨2,0x1cc35,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0228374135192d022901271a1f0a1d041b0a17100e01a515]⟩,⟨2,0x2a48d,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201300223020c020008]⟩,⟨2,8333,0x1201110000,[.raw 2 0x3f7d5ff 10 0x137020130020c020006]⟩,⟨2,0x2b583,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x1360246375a355a344633192d082b029823021d061c08192e12120e360d01cd1b]⟩,⟨2,65695,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020006013702]⟩,⟨2,0x21619,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,37131,0x1110010201111,[.raw 2 0x15f7f55 12 0x1300223020c020008013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1592.length) := [(23015,0,0),(43896,0,1),(44567,0,2),(44672,0,3),(45215,0,4),(45142,0,5),(45584,0,6),(44530,0,7),(44276,0,8),(45759,0,9),(45006,0,10),(43763,0,11),(44950,0,12),(16375,0,43),(21928,1,1),(44935,1,2),(45706,1,3),(45493,1,4),(43910,1,5),(45246,1,6),(44550,1,7),(45454,1,8),(44875,1,9),(45480,1,10),(43873,1,11),(44110,1,12),(22360,2,2),(45681,2,3),(45114,2,4),(45125,2,5),(43726,2,6),(45051,2,7),(44425,2,8),(44188,2,9),(44506,2,10),(45103,2,11),(45003,2,12),(22185,3,3),(44412,3,4),(44620,3,5),(44664,3,6),(44604,3,7),(44660,3,8),(44667,3,9),(44624,3,10),(44659,3,11),(44628,3,12),(0x1072e9,3,13),(0xd48b7,3,32),(0x17b198,3,50),(0x469a8,3,52),(22457,4,4),(44769,4,5),(45293,4,6),(44321,4,7),(44381,4,8),(44860,4,9),(44155,4,10),(44522,4,11),(44641,4,12),(22280,5,5),(45527,5,6),(44698,5,7),(44987,5,8),(45680,5,9),(45743,5,10),(43672,5,11),(44730,5,12),(22572,6,6),(44632,6,7),(44369,6,8),(44489,6,9),(43384,6,10),(45859,6,11),(45138,6,12),(22582,7,7),(45206,7,8),(45041,7,9),(45628,7,10),(44773,7,11),(44870,7,12),(22646,8,8),(44218,8,9),(44483,8,10),(46262,8,11),(44986,8,12),(22418,9,9),(44305,9,10),(45366,9,11),(45433,9,12),(22320,10,10),(46131,10,11),(45628,10,12),(0x23de19,10,53),(0x1aedb9,10,54),(22138,11,11),(44171,11,12),(0x3e78da,11,44),(0x2a0737,11,45),(22429,12,12),(0x7b4ba,12,13),(0x3d8cb4,12,35),(0xc2bad,12,50),(0x387c8f,12,51),(0x21565,13,25),(0x6c00d,13,34),(17038,13,36),(0x22872,13,44),(0x21480,13,52),(0x54cfb,13,53),(13079,14,43),(0x839b1,14,44),(0xdd4cc,14,52),(0x2ea78,14,53),(50993,15,45),(14175,18,43),(38782,18,51),(13320,20,43),(417,22,43),(0x6e1fc,22,48),(0xb9469,22,50),(0xb1d29,22,51),(33214,23,29),(0x75869,24,52),(55392,25,29),(12990,29,36),(2745,29,43),(17351,29,45),(0x6f9c0,29,48),(0x53c74,29,51),(0x67af9,29,52),(7425,29,53),(26246,30,45),(532,31,43),(37589,32,53),(0x1b32c,32,54),(0x4e0e9,33,52),(0x378f9,34,45),(0x1094ed,35,36),(0x28ff82,35,44),(0x5085e,35,48),(0x2cb2d5,35,53),(0x1cb646,36,48),(0xe1a8f,36,50),(0x1b1db4,36,51),(2441,38,45),(20173,39,45),(47754,41,45),(1195,42,43),(31139,43,44),(19557,43,49),(58927,43,51),(14864,43,53),(4829,43,54),(0x6d9a4,44,50),(55852,44,51),(0x1025bc,45,53),(0x31c9a,45,55),(0x971dc,46,55),(0x65fd1,49,51),(0xb30c0,50,52),(0x273f58,51,52),(0x269595,51,53),(0x1586f0,51,54),(0x10ee5b,52,52),(0xf597f,52,55),(0x19f3b,54,55),(0xb5262,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33958,![1,-3,4,0,-4,0,0,-3,0,4,-3,4,0]),(956,![13,29,-17,0,-1,28,-29,9,-21,-22,-35,40,18]),(27023,![3,-1,-3,0,2,-2,-3,-1,4,1,2,2,2]),(196,![17,-12,17,0,-20,19,-40,23,-18,13,36,-18,21]),(78514,![4,-1,-1,0,2,1,2,-1,-3,2,-2,-3,1]),(1135,![40,-13,-11,0,22,15,19,-15,-28,16,-18,-25,5])]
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
theorem conclusion : AffineWireTree.Solves t1592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1592

namespace W113Vega13.C04.N1594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a8ab,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201370131012d06]⟩,⟨2,32713,0x1210010001111,[.raw 2 0x1df7f55 14 0x137012d012c060136012f012e06]⟩,⟨2,61106,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x24b63,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,4812,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1370131013006012802]⟩,⟨2,60223,0x1000110121100,[.raw 2 0x1fd775f 10 0x1320224040136020a04]⟩,⟨2,18930,0x111001020011,[.raw 2 0x357dff5 10 0x136020a040132022404]⟩,⟨2,21996,0x1210110100100,[.raw 2 0x1dd77df 17 0x137012e012c012502090136012d012c06]⟩,⟨2,4023,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013702]⟩,⟨2,2591,0x1001010121100,[.raw 2 0x1f7775f 10 0x1320201360224020a06]⟩,⟨2,0x18b83,0x200101111000,[.raw 2 0x3fdd57f 8 0x134020137020904]⟩,⟨2,79543,0x100101211000,[.raw 2 0x37ddd7f 33 0x1340201af374b330196326431642e032b032a0529461d0a1901aa163c1504bf19]⟩,⟨2,78043,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1370131012806013002]⟩,⟨2,0x234e3,0x201001010011,[.raw 2 0x3f7ddf5 15 0x136020137012e022d032c0125020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1594.length) := [(2109,0,0),(5085,0,1),(4561,0,2),(4097,0,3),(3987,0,4),(4179,0,5),(3440,0,6),(3475,0,7),(4330,0,8),(4279,0,9),(4099,0,10),(4493,0,11),(3861,0,12),(0x73660,0,44),(2161,1,1),(3656,1,2),(4122,1,3),(4864,1,4),(3908,1,5),(3917,1,6),(3374,1,7),(4525,1,8),(4588,1,9),(4172,1,10),(4056,1,11),(4290,1,12),(2130,2,2),(4110,2,3),(4614,2,4),(4273,2,5),(4191,2,6),(4514,2,7),(3794,2,8),(3852,2,9),(4135,2,10),(4202,2,11),(3940,2,12),(2137,3,3),(4118,3,4),(4279,3,5),(4339,3,6),(4314,3,7),(4316,3,8),(4340,3,9),(4283,3,10),(4306,3,11),(4296,3,12),(0x2dfa4,3,26),(0xeda8e,3,46),(0x128975,3,50),(2042,4,4),(4203,4,5),(3999,4,6),(4296,4,7),(4147,4,8),(4102,4,9),(4069,4,10),(3967,4,11),(4032,4,12),(2232,5,5),(4242,5,6),(4627,5,7),(3860,5,8),(3879,5,9),(4276,5,10),(4493,5,11),(4179,5,12),(2636,6,6),(5457,6,7),(4490,6,8),(4477,6,9),(4318,6,10),(3330,6,11),(4635,6,12),(3259,7,7),(3439,7,8),(3395,7,9),(0x9d65c,7,10),(3468,7,11),(4470,7,12),(0x1c3155,7,36),(2468,8,8),(4950,8,9),(4303,8,10),(4126,8,11),(4768,8,12),(2488,9,9),(4295,9,10),(4094,9,11),(4778,9,12),(0x206fb1,10,10),(4345,10,11),(4294,10,12),(0x1f6bd,10,13),(0x3597e,10,15),(0x570ae,10,23),(0xc62fc,10,34),(0xdda97,10,35),(0x8e289,10,36),(0x1afed5,10,46),(0x1105fb,10,51),(0xcf871,10,52),(0x25b64e,10,53),(0x1097e5,10,55),(2736,11,11),(3748,11,12),(2245,12,12),(21131,13,22),(0x56bd7,13,45),(472,14,44),(0x1a5b0,16,44),(40885,19,44),(0x29ebb,20,45),(2301,20,51),(69853,21,44),(81511,22,25),(6146,22,43),(0x43240,22,45),(7241,22,48),(0x48bca,22,50),(0x1a672,24,47),(0x3e1e6,24,49),(0x1d04f,25,44),(0x2928f,25,47),(0x3327e,25,49),(54324,26,44),(14928,27,45),(18295,28,43),(40128,28,45),(0x63553,28,52),(0x331eb,29,35),(0x94a07,29,45),(0x71383,29,49),(0x432ee,30,44),(0x63286,31,36),(0x398cc,32,36),(0x17c599,35,36),(0x9c105,35,48),(0x9bcf9,35,53),(34029,36,43),(0x1a19a8,36,48),(0x18348d,36,50),(0xbbc0c,36,51),(20058,38,45),(3047,39,43),(22670,39,52),(45597,40,48),(0x25171,40,53),(28767,43,46),(38001,43,53),(1198,43,55),(0x2fc51,44,46),(64262,45,45),(0x1cd8e0,47,51),(0x69645,48,51),(61147,49,49),(0x5fc5c,49,51),(0x151be7,51,53),(0x6cd09,52,52),(0x9c086,52,53),(0x58ca3,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1083,![30,9,1,0,15,-13,1,-40,-16,-14,0,19,19]),(152,![6,7,2,0,-10,-7,-13,-40,11,12,0,22,-2]),(1025,![27,18,-16,0,13,-5,-25,-40,7,7,0,13,1]),(81926,![4,-1,-4,0,0,4,-2,3,0,0,0,-2,2]),(503,![10,-19,14,0,1,20,-30,8,-36,-36,0,40,-26])]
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
theorem conclusion : AffineWireTree.Solves t1594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1594

namespace W113Vega13.C04.N1595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18d9b,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c027d37323601c83301af2e01e12d082b0326141b141501820e460d03c217]⟩,⟨2,0x32215,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214371933192e1e2d012b0220021d021902181e0d3715]⟩,⟨2,0x1d58d,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,59454,0x1210110101100,[.raw 2 0x1dd775f 12 0x12e012d012c020c08013602]⟩,⟨2,0x2d7a7,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340219331931192e012b012a1e16140d4b0f]⟩,⟨2,0x1d1e8,0x101001020011,[.raw 2 0x377dff5 10 0x1360201320224020a06]⟩,⟨2,58662,0x111001020011,[.raw 2 0x357dff5 10 0x136020a040132022404]⟩,⟨2,6660,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,68450,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,18201,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,55698,0x1011010200111,[.raw 2 0x1d77fd5 19 0x19331931192e012b012a1e16140d4b0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1595.length) := [(4175,0,0),(8671,0,1),(7964,0,2),(8585,0,3),(8882,0,4),(8139,0,5),(8507,0,6),(8089,0,7),(8703,0,8),(8285,0,9),(8348,0,10),(8821,0,11),(8401,0,12),(4297,1,1),(7615,1,2),(8778,1,3),(8235,1,4),(8738,1,5),(8888,1,6),(8198,1,7),(7974,1,8),(8616,1,9),(8905,1,10),(9266,1,11),(10018,1,12),(3878,2,2),(8841,2,3),(7710,2,4),(9291,2,5),(8453,2,6),(9705,2,7),(8807,2,8),(9073,2,9),(8930,2,10),(8851,2,11),(8663,2,12),(4151,3,3),(8619,3,4),(8318,3,5),(8310,3,6),(8252,3,7),(8368,3,8),(8342,3,9),(8297,3,10),(8216,3,11),(8198,3,12),(0x199a87,3,46),(0xdce5e,3,51),(6886,3,52),(0x231457,3,54),(4637,4,4),(8040,4,5),(8763,4,6),(7683,4,7),(9057,4,8),(8729,4,9),(8667,4,10),(8366,4,11),(8433,4,12),(4156,5,5),(8269,5,6),(8538,5,7),(8455,5,8),(8454,5,9),(8088,5,10),(8143,5,11),(7940,5,12),(3639,6,6),(8672,6,7),(9504,6,8),(9514,6,9),(8720,6,10),(6881,6,11),(7218,6,12),(4731,7,7),(7732,7,8),(7950,7,9),(0x13498f,7,10),(8392,7,11),(8550,7,12),(3999,8,8),(6932,8,9),(8313,8,10),(9721,8,11),(8336,8,12),(3161,9,9),(7589,9,10),(10474,9,11),(9160,9,12),(4179,10,10),(8916,10,11),(8317,10,12),(0x190b65,10,35),(0x1672c0,10,36),(0x52ae0,10,46),(0x310f9,10,51),(0x115849,10,53),(2883,11,11),(7170,11,12),(4510,12,12),(0x142350,12,51),(10145,13,22),(0x1db5b,13,45),(66587,13,55),(0x4a02b,14,52),(35398,14,55),(0x72e41,15,45),(7169,18,43),(0x2602e,18,44),(41219,22,22),(76949,22,25),(1837,22,43),(0x4188d,22,48),(0x47199,22,50),(0x4eba6,22,51),(0x3d2b4,23,44),(0x30b2f,23,45),(35946,23,55),(0x29aee,25,53),(36313,28,45),(72468,29,55),(0x1ebce,30,45),(8198,31,45),(0x3b5d9,31,55),(0x4b630,32,36),(0x24850,33,45),(0x3122af,35,44),(0x28516a,35,53),(52755,36,38),(0x264181,36,46),(0x37e3bf,36,48),(0x6237a,36,50),(0x3f0505,36,51),(0x35526a,36,54),(0x413cd,37,55),(0x19805,38,44),(34826,38,52),(13608,38,55),(522,39,43),(9304,39,51),(875,43,43),(12135,43,53),(0x6fd1f,44,46),(0xd554a,44,50),(0xc6840,44,51),(0xc203f,44,54),(0x516c8,45,48),(0x58602,45,52),(0x334ee,45,53),(0x1d8c8,46,55),(0x40e11,48,53),(0x3216e,49,55),(0x70d35,50,52),(0x80a7d,51,52),(0x7d784,51,53),(0x116ea2,52,54),(0x2cb1b,52,55),(14419,53,53),(0x9b94f,53,54),(0x72e3c,53,55),(0xed3c9,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86,![2,7,-40,0,27,13,-32,29,-1,-2,7,1,13]),(361,![8,33,-8,0,0,2,-19,-40,-1,2,-3,10,-3]),(461,![13,-11,-6,0,16,6,27,-11,-32,-37,-5,40,31]),(176,![6,-17,-17,0,21,-11,14,-17,40,-14,34,7,-20]),(43465,![1,2,2,0,0,-1,0,-4,0,0,0,0,-2]),(1058,![7,23,20,-2,-5,-11,4,-40,1,2,-3,-3,-16]),(1246,![17,21,-27,0,30,-8,-2,-18,-16,-9,3,8,40]),(1761,![27,-6,-4,-4,6,6,-15,-1,6,33,15,-40,1]),(64,![8,-40,-27,12,36,3,27,-26,26,2,-3,13,-30])]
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
theorem conclusion : AffineWireTree.Solves t1595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1595

namespace W113Vega13.C04.N1597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2e807dde24e35600,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x19f292d275a7bf0c,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0xa469a77e40d7af4,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x3d536e6834e9200,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x242abb687d2e00,0x111011200011,[.raw 2 0x3575ff5 28 0x642e01c82d032b042a0429192801fa230a1d141c1e1902ac15012c02]⟩,⟨2,0x3944b6973252a00,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1597.length) := [(0x2e2533620349c488,3,26),(0xfee46d153556e00,11,18),(0x3a249cc8e47eb000,12,32),(0x5c3270235e58e00,13,45),(0x48c246296b03800,14,14),(0xc1e657231d5ba00,14,18),(0xb6f33680f36e00,14,28),(0x47aab28da0d6bf00,14,35),(0x17a0e378f182b800,14,44),(0x44673bfc53ce2944,14,45),(0x256a83b1b600a200,14,52),(0xabd6bdd66962e00,14,53),(0x36a6ae93ed303b00,15,35),(0x11b33941784f7100,15,44),(0x43a5f81fbb12400,15,45),(0xc1cf48f5d27ce00,16,45),(0x12bc7ea032604800,16,51),(0x10e7ffdf343ded0,17,28),(0x237138ccfd74530,18,28),(0x594ee159e6fea00,18,32),(0x312a62fccb485400,18,35),(0x10f5bf7233a4586,18,43),(0x438d5c9c2657400,18,44),(0x5fd2fcd626d1200,18,50),(0x7f72368a9aab700,18,52),(0x3099fa19d5c81000,20,35),(0x857114516c583e,20,43),(0x7aeeef72eea9500,20,45),(0x30d2ce3b74cdb00,20,51),(0x3b9d3e6098c2f00,21,53),(0x68d98b057ed5600,22,50),(0x3fff23145767700,22,51),(0x903e0d26831100,23,28),(0x351f53fa93beb00,23,35),(0x844f670cdd15c00,24,29),(0x18ffa7ffaae72d80,24,45),(0x89a9b656bb366900,26,35),(0xd3d740d9c9793bc,26,44),(0x7d24d634b0336000,26,53),(0x136e9c006f654900,27,28),(0x2352a2c4dea3500,27,43),(0x59e341e05023000,27,45),(0x4aee6356e946cd00,27,53),(0x46d2ddec1dd0a100,28,29),(0x7b31be036b18b8,28,38),(0x15d8105a0f861980,28,40),(0x3886d2c5320300,28,51),(0xf051a1cca3a1000,29,29),(0x13a3c3cb8f61000,29,32),(0xb38438114e23800,29,40),(0x866fa26b3ac3b7a,29,43),(0x435f96cfe3e8980,29,45),(0x2128cc452d503100,29,46),(0x46556741e7b7b200,29,50),(0x1ccb04a2ae8ebb00,29,51),(0x2872e7720d4c48,31,43),(0x9530898c9213600,31,46),(0x145864d79122800,32,39),(0xadac8a1fc9a000,32,42),(0xa6e8ea634d81800,32,44),(0x2d2be6f37afe800,32,49),(0x68d98b057ed5600,32,52),(0x6f6ea90d24fd3500,33,35),(0x6e88713f93313e,33,43),(0x12cb938e5a08c000,33,44),(0x3b2344c9f42ea6c4,33,45),(0x96303e5e1a43080,35,38),(0x6cbe938cec7d400,35,41),(0x4a8e95029f5e280,35,42),(0x62488594d0681100,36,46),(0x8d111abd2c9a2200,36,51),(0xc51c6338ab5ac,38,43),(0xcd1fd257771a480,38,53),(0x258ece0cbf828,39,43),(0x668ccc0379feba,39,45),(0xa40ae170051a80,39,51),(0xa6123833ed1b00,39,52),(0x19e6c2eac7fd2080,40,51),(0x32a9e00819ab31,42,43),(0xe613db0e9e7300,42,51),(0x155dda6cc340b5f,43,44),(0xb0ef2428b21500,43,47),(0x95d737daaf4234,43,52),(0x13e9d885a82ac980,46,52),(0x106a1200dc8ca00,47,50)]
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
theorem conclusion : AffineWireTree.Solves t1597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1597

namespace W113Vega13.C04.N1604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7881,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02323928353232282e2d2d022b2328061c161b0219240e01be17]⟩,⟨2,0x3a8ce,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3705360f350a33052e142d022006190418080d2315]⟩,⟨2,12300,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020135022404]⟩,⟨2,0x2e2c9,0x1020110101100,[.raw 2 0x1fd775f 6 0x13b02013502]⟩,⟨2,92475,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,31207,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201380134013106]⟩,⟨2,0x1e33a,0x110012001111,[.raw 2 0x35f7f55 8 0x139020304013102]⟩,⟨2,0x1fccc,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013b02]⟩,⟨2,21034,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,31238,0x1011010000211,[.raw 2 0x1d77ff5 11 0x134021938012b01261907]⟩,⟨2,13910,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13401310130022308013802]⟩,⟨2,12620,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1380134013106013002]⟩,⟨2,30762,0x1001201111001,[.raw 2 0x1f7d57d 8 0x128020c04013702]⟩,⟨2,63664,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1604.length) := [(1700,0,0),(4717,0,1),(3644,0,2),(4228,0,3),(5538,0,4),(4216,0,5),(2947,0,6),(3435,0,7),(4180,0,8),(4894,0,9),(5341,0,10),(4771,0,11),(3333,0,12),(2145,1,1),(4483,1,2),(4335,1,3),(3885,1,4),(4207,1,5),(4590,1,6),(4632,1,7),(4165,1,8),(4087,1,9),(3762,1,10),(4050,1,11),(4836,1,12),(2033,2,2),(4264,2,3),(4760,2,4),(4329,2,5),(3665,2,6),(3831,2,7),(4279,2,8),(4512,2,9),(5039,2,10),(4613,2,11),(3729,2,12),(2109,3,3),(4374,3,4),(4205,3,5),(4189,3,6),(4233,3,7),(4255,3,8),(4320,3,9),(4301,3,10),(4279,3,11),(4175,3,12),(1872,4,4),(3877,4,5),(5271,4,6),(5499,4,7),(3897,4,8),(3206,4,9),(3103,4,10),(3773,4,11),(5623,4,12),(2220,5,5),(4485,5,6),(4156,5,7),(4462,5,8),(4420,5,9),(4162,5,10),(4192,5,11),(4129,5,12),(1537,6,6),(3082,6,7),(4475,6,8),(5013,6,9),(5694,6,10),(4908,6,11),(2844,6,12),(1791,7,7),(4132,7,8),(4681,7,9),(5328,7,10),(4776,7,11),(3406,7,12),(0x21884e,7,35),(0x27cfe5,7,45),(2238,8,8),(4472,8,9),(4156,8,10),(4188,8,11),(4157,8,12),(2142,9,9),(3241,9,10),(3765,9,11),(4917,9,12),(1555,10,10),(3716,10,11),(5360,10,12),(0xd6d41,10,51),(0x31dbf,10,58),(1994,11,11),(4790,11,12),(1619,12,12),(0x7442d1,12,35),(0x2517a2,12,44),(0x18a603,12,45),(0x2e9ba,12,58),(565,14,43),(26827,14,45),(0x4325b,15,35),(8982,15,43),(0xa8df5,15,45),(0x20e4c,16,35),(19145,16,43),(3243,18,43),(5441,22,43),(0x7603c,24,35),(73044,25,51),(0x32809,25,52),(48964,25,59),(21668,27,43),(2153,28,43),(0x2d971,28,55),(0x2709f,28,56),(67951,29,46),(0x22560,29,55),(6694,29,56),(3575,31,43),(0x84100,31,45),(0xc714e,34,56),(860,35,37),(66615,35,39),(1773,35,42),(0xa0f86,35,52),(0xfc64a,35,55),(0x17b8bd,35,58),(0x52ce9,35,59),(0x2a8251,36,46),(0xeaa5a,36,58),(0x9296b,40,49),(0xd72a8,40,51),(3412,43,46),(19889,43,48),(1853,43,51),(14650,43,58),(0x17939c,44,44),(0x633aa,44,45),(0x755a8,44,47),(0x848e5,44,54),(0x1e6f35,44,57),(0x28fd28,44,58),(0x70e1e,45,51),(0x23454,45,57),(0x7eb4c,45,58),(0x72e6b,45,59),(0x2fcd3,46,56),(6610,47,54),(0xa68db,48,54),(7856,49,49),(0x2bec6,49,51),(0x7027e,50,51),(0x18849,50,59),(0x46468,51,52),(0x21d8c,51,54),(0x27196,51,55),(0x47eec,51,59),(0x919f4,52,58),(0xa7a0b,52,59),(0x42c21,55,59),(16795,57,59),(0xb3375,58,59),(0x799b3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(843,![15,4,0,2,40,-24,-15,20,-24,-26,5,6,17]),(56749,![1,-2,2,0,0,-1,0,-3,-1,1,-1,4,2]),(257,![34,-13,19,2,-36,-2,40,31,-2,-23,-39,-18,36]),(477,![16,21,-18,5,6,-2,-25,-4,-2,40,-33,-15,21])]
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
theorem conclusion : AffineWireTree.Solves t1604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1604

namespace W113Vega13.C04.N1605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,84225,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3705360f350a33052e142d022006190418080d2315]⟩,⟨2,95130,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c024b3b643919343232192e322d022b0226141c281b0a160a15140e02931b]⟩,⟨2,33863,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,5542,0x200100110100,[.raw 2 0x3fdf5df 12 0x13b012e012c06012d020c04]⟩,⟨2,42539,0x100100111200,[.raw 2 0x37df57f 14 0x13b012e012c0203080134020604]⟩,⟨2,0x1a7ba,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,20595,0x100100211100,[.raw 2 0x37dfd5f 20 0x13b012e012c02030801340131012d022402230a]⟩,⟨2,10277,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380137013406012f02]⟩,⟨2,22991,0x110210001111,[.raw 2 0x35f7f55 10 0x1380134013006013102]⟩,⟨2,13782,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,5785,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013502]⟩,⟨2,4589,0x101001020011,[.raw 2 0x377dff5 10 0x13b0201320224020a06]⟩,⟨2,0x1a105,0x101001010021,[.raw 2 0x377ddfd 14 0x13b0201340130012f022402230a]⟩,⟨2,247,0x1210110101100,[.raw 2 0x1dd775f 8 0x13a020a04013b02]⟩,⟨2,3640,0x1010110100120,[.raw 2 0x1dd77df 16 0x13401310130022402230a013b020304]⟩,⟨2,79241,0x1010110101120,[.raw 2 0x1dd775f 14 0x1340130012f022402230a013b02]⟩,⟨2,71887,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13401310130022308013802]⟩,⟨2,22354,0x100101111200,[.raw 2 0x37dd57f 11 0x1938012b01261907013402]⟩,⟨2,46239,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1380134013106013002]⟩,⟨2,35907,0x1001201111001,[.raw 2 0x1f7d57d 8 0x128020c04013702]⟩,⟨2,20199,0x110101010200,[.raw 2 0x35dddff 27 0x1360201e13b01fa3a192d0b2b012a141a641701c8160a1204a613]⟩,⟨2,88250,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13b02013a020a04]⟩,⟨2,77486,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x131020139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1605.length) := [(4337,0,0),(8169,0,1),(9348,0,2),(9173,0,3),(9648,0,4),(8636,0,5),(9388,0,6),(9021,0,7),(8605,0,8),(8523,0,9),(9132,0,10),(10225,0,11),(8882,0,12),(4256,1,1),(9961,1,2),(9142,1,3),(8291,1,4),(9233,1,5),(10167,1,6),(8972,1,7),(9464,1,8),(9288,1,9),(9275,1,10),(9008,1,11),(7919,1,12),(3809,2,2),(9165,2,3),(9706,2,4),(9314,2,5),(8460,2,6),(8389,2,7),(9050,2,8),(9134,2,9),(9107,2,10),(9837,2,11),(9810,2,12),(4479,3,3),(9185,3,4),(8941,3,5),(8967,3,6),(8966,3,7),(8939,3,8),(8957,3,9),(8948,3,10),(8996,3,11),(8999,3,12),(4360,4,4),(8470,4,5),(9356,4,6),(10083,4,7),(8632,4,8),(8692,4,9),(8732,4,10),(9029,4,11),(10190,4,12),(4742,5,5),(8988,5,6),(9211,5,7),(9566,5,8),(9565,5,9),(9301,5,10),(7998,5,11),(8277,5,12),(3969,6,6),(9047,6,7),(8835,6,8),(9009,6,9),(8996,6,10),(8969,6,11),(9850,6,12),(4029,7,7),(9065,7,8),(8931,7,9),(9103,7,10),(9838,7,11),(8403,7,12),(0x647c6,7,45),(4793,8,8),(9583,8,9),(9367,8,10),(8065,8,11),(8231,8,12),(4785,9,9),(9379,9,10),(8272,9,11),(8006,9,12),(4529,10,10),(8238,10,11),(8812,10,12),(0x829d4,10,24),(48511,10,25),(0x1aca61,10,45),(0xa9335,10,46),(0x96300,10,55),(4636,11,11),(11005,11,12),(4226,12,12),(0x3801e1,12,35),(9627,15,35),(68210,16,44),(0x27dd2,18,35),(0x5db73,18,44),(87878,21,45),(52366,22,45),(0x18967,23,45),(0x3cf6e,23,51),(0x85599,24,35),(30481,24,36),(34252,28,44),(0x2e9b6,30,44),(4535,31,43),(0x85e22,31,45),(0x17ef98,34,35),(0x485f5,34,44),(0x9a90f,35,37),(0x1a8e7f,35,48),(0x173f5d,35,52),(0x93fe9,35,58),(25568,36,38),(44721,36,43),(0x641f3,36,45),(0x3580e0,36,46),(0x16405f,36,48),(0xe9b2d,36,50),(0xfee6f,36,51),(0x54f21,36,52),(0xec08e,36,54),(0x5d886,36,55),(0x48161,36,57),(8485,38,51),(924,39,43),(793,39,52),(38412,40,52),(19184,43,44),(58190,43,46),(9949,43,48),(52430,43,52),(6772,43,58),(0x61cb7,44,45),(0x11622b,44,48),(0x1f135,44,59),(0x3008d,45,46),(0x3e0da,45,52),(0x18ef87,45,55),(79525,46,51),(0x27688,46,52),(0x3ad78,51,52),(0x300b5,51,54),(0x2ce1c,51,58),(0x3737a,52,58),(27532,54,55),(0x5a537,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56772,![2,-1,1,0,2,-3,0,0,-3,-3,-2,4,3]),(214,![16,-11,13,1,19,-28,3,3,-30,-29,-15,40,34]),(47,![1,28,-40,0,24,9,-31,-17,0,2,6,14,9]),(1918,![15,21,2,0,-22,-4,-18,26,-2,5,-6,-28,40]),(81800,![1,-1,-1,0,4,-1,-2,1,-1,-1,1,1,0]),(99304,![0,3,0,0,1,-1,1,-4,-1,-1,-1,1,2]),(1131,![40,-5,-39,0,12,15,6,-15,15,15,-10,-15,13])]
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
theorem conclusion : AffineWireTree.Solves t1605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1605

namespace W113Vega13.C04.N1607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f7ce,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013102]⟩,⟨2,94286,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,3998,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,9767,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3705360f350a33052e142d022006190418080d2315]⟩,⟨2,43711,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02323928353232282e2d2d022b2328061c161b0219240e01be17]⟩,⟨2,0x1c4f2,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201380134013106]⟩,⟨2,81968,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b04013a020704]⟩,⟨2,4995,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370223020c06012802]⟩,⟨2,3191,0x110110201100,[.raw 2 0x35d7f5f 29 0x12e020304143a05340a31052d012b14241e230a2208190a121e0c2d17]⟩,⟨2,31881,0x120110101100,[.raw 2 0x37d775f 10 0x12e020304013a020c04]⟩,⟨2,0x29037,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013902]⟩,⟨2,0x1b981,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,69185,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x13a020c04012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1607.length) := [(25125,0,0),(51397,0,1),(51413,0,2),(50367,0,3),(50249,0,4),(50428,0,5),(50312,0,6),(50097,0,7),(50339,0,8),(50395,0,9),(50350,0,10),(50521,0,11),(50443,0,12),(24554,1,1),(49132,1,2),(50868,1,3),(51348,1,4),(50830,1,5),(50701,1,6),(50694,1,7),(50799,1,8),(50768,1,9),(50841,1,10),(50962,1,11),(50850,1,12),(24554,2,2),(50824,2,3),(51370,2,4),(50799,2,5),(50772,2,6),(50790,2,7),(50803,2,8),(50796,2,9),(50797,2,10),(50804,2,11),(50816,2,12),(25259,3,3),(50340,3,4),(50490,3,5),(50558,3,6),(50568,3,7),(50526,3,8),(50562,3,9),(50533,3,10),(50494,3,11),(50520,3,12),(0xc29d5,3,59),(25139,4,4),(50423,4,5),(50385,4,6),(50394,4,7),(50346,4,8),(50358,4,9),(50329,4,10),(50304,4,11),(50356,4,12),(25240,5,5),(50518,5,6),(50460,5,7),(50509,5,8),(50548,5,9),(50561,5,10),(50616,5,11),(50518,5,12),(25348,6,6),(51041,6,7),(50575,6,8),(50472,6,9),(50499,6,10),(50122,6,11),(50413,6,12),(26026,7,7),(50655,7,8),(50352,7,9),(50257,7,10),(49186,7,11),(50172,7,12),(25269,8,8),(50568,8,9),(50549,8,10),(50490,8,11),(50549,8,12),(25264,9,9),(50627,9,10),(50772,9,11),(50526,9,12),(0x52e9f8,9,35),(25294,10,10),(50783,10,11),(50635,10,12),(25919,11,11),(50954,11,12),(0x2060a,11,43),(0x1dd9b5,11,58),(25287,12,12),(0xc40cf,12,45),(0x384b3,13,58),(0x22439,13,59),(0x3bfa5,14,55),(44803,16,58),(0x507ba,18,36),(0x1f6fc,18,56),(0x3543e,22,49),(87427,22,50),(0x2c9bb,25,34),(1599,25,39),(38961,25,46),(0x263b7,25,52),(0x47beb,26,58),(0x8b16f,28,35),(1640,28,58),(43992,31,55),(0x7f215,31,58),(0x399e4,34,35),(0x5de4c9,34,36),(88264,35,43),(0x1bc308,35,44),(0x25cf6,35,45),(0x169072,35,46),(0x18e4f1,35,52),(0x25ce40,35,59),(0x17f4a6,36,46),(0xcf789,36,49),(45508,38,44),(582,39,43),(45541,39,45),(27004,39,50),(34453,39,55),(23862,39,56),(61827,41,58),(480,43,43),(23395,43,45),(0x21150,43,49),(2896,43,53),(22890,43,54),(81603,43,55),(72890,44,44),(0xcd74b,44,45),(0x99083,44,50),(0x6680c,44,54),(17873,44,59),(0x1c08bf,45,46),(0x30ccc,45,53),(0x6f9f7,45,54),(0xa04c6,45,55),(0x127778,45,58),(0xb740f,46,48),(0x6d92e,46,55),(0x6382c,46,56),(0x5e8fb,46,58),(0x73666,48,54),(0x1b1192,48,59),(0x54de0,49,51),(0x5b9bb,49,52),(0x1d14ab,51,55),(0xffa9b,52,55),(0x8cf96,53,59),(0x50dc2,54,54),(0x3b296,54,56),(0x3a4a6,54,59),(0xeeee5,55,57),(0x3281f,55,58),(0x22d2f,56,56),(0x2f439,56,58),(0x18bdd,58,59),(0x8675d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76221,![1,0,0,0,0,0,-1,-4,0,1,1,4,1]),(2320,![6,4,1,-1,-1,1,-13,-40,-2,5,7,37,10]),(54311,![2,1,3,-4,0,-2,-3,1,-4,2,-1,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t1607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1607

namespace W113Vega13.C04.N1608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,73570,0x1100100111200,[.raw 2 0x17df57f 14 0x12c020b04013b01390134020308]⟩,⟨2,25963,0x1110210001111,[.raw 2 0x15f7f55 12 0x13801340130020c08013b02]⟩,⟨2,90243,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02143b05390f3705350f33052e192d0420061a140d3215]⟩,⟨2,90947,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020f3b23390f35053319320f2e1e2d012b081c0e1b041a160e7319]⟩,⟨2,5848,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13b0134012c020b08012d02]⟩,⟨2,13576,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020139020c020306]⟩,⟨2,55965,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b0203040139020c04]⟩,⟨2,17876,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b0201390222020c020308]⟩,⟨2,0x20486,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13b020134020b020306]⟩,⟨2,71326,0x2101111000,[.raw 2 0x3fdd57f 10 0x13b0203040134020b04]⟩,⟨2,7800,0x1201111000,[.raw 2 0x3f7d57f 14 0x13b020304013801370134020c08]⟩,⟨2,0x187ad,0x110210000110,[.raw 2 0x35f7fd7 19 0x13702053a0531052c021f0217021604120f0f]⟩,⟨2,11326,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201380134013106]⟩,⟨2,42560,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02013902]⟩,⟨2,44607,0x120110101100,[.raw 2 0x37d775f 10 0x12e020304013a020c04]⟩,⟨2,30323,0x1110010201111,[.raw 2 0x15f7f55 12 0x1390222020c020308013b02]⟩,⟨2,25139,0x1110012000111,[.raw 2 0x15f7fd5 10 0x139020c04013b020304]⟩,⟨2,0x1c301,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,1812,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x143a05340a31052d012b14241e230a2208190a121e0c2d17012e020304]⟩,⟨2,43164,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x13a020c04012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1608.length) := [(20741,0,0),(40744,0,1),(41392,0,2),(41174,0,3),(40959,0,4),(40824,0,5),(41323,0,6),(41333,0,7),(41331,0,8),(40963,0,9),(40899,0,10),(41062,0,11),(41386,0,12),(20759,1,1),(41096,1,2),(41102,1,3),(41195,1,4),(41256,1,5),(40831,1,6),(41001,1,7),(40810,1,8),(41274,1,9),(41225,1,10),(41014,1,11),(40952,1,12),(20965,2,2),(41068,2,3),(40727,2,4),(40523,2,5),(41221,2,6),(41509,2,7),(40699,2,8),(41254,2,9),(40747,2,10),(40724,2,11),(41700,2,12),(20560,3,3),(41103,3,4),(41093,3,5),(41193,3,6),(41075,3,7),(41106,3,8),(41161,3,9),(41127,3,10),(41128,3,11),(41086,3,12),(0xaa3d1,3,44),(20676,4,4),(41380,4,5),(41006,4,6),(40914,4,7),(41191,4,8),(41138,4,9),(41318,4,10),(41227,4,11),(40835,4,12),(20818,5,5),(40930,5,6),(40816,5,7),(41319,5,8),(41055,5,9),(41423,5,10),(41392,5,11),(40653,5,12),(20664,6,6),(41264,6,7),(41268,6,8),(41059,6,9),(40994,6,10),(41135,6,11),(41315,6,12),(20633,7,7),(41052,7,8),(41091,7,9),(40882,7,10),(40991,7,11),(41401,7,12),(20818,8,8),(40819,8,9),(41242,8,10),(41415,8,11),(40921,8,12),(20642,9,9),(41044,9,10),(40995,9,11),(41216,9,12),(20636,10,10),(41257,10,11),(40783,10,12),(20661,11,11),(40892,11,12),(19420,11,43),(20820,12,12),(84470,12,43),(0x1d235,13,52),(0x22062,13,58),(99641,15,45),(0x4ec2b,16,58),(0x134c84,18,35),(8815,18,43),(0x6bdc5,18,44),(6674,18,51),(0x3d09a,18,56),(36064,18,57),(0x545ef,18,58),(0x1efed,20,45),(0x1cb40,22,55),(0x6aaf0,23,44),(25754,23,45),(0x238bb,24,35),(83282,25,34),(47024,25,44),(80867,25,52),(22489,27,45),(78221,28,36),(98572,28,58),(1612,29,51),(0x3e289,29,56),(0x20a7d,29,58),(0x18dfd,30,45),(13217,31,55),(0x51906,31,58),(0x5935d,32,44),(2099,33,58),(0x2f0337,34,35),(11309,34,36),(0x1a966b,34,51),(0x2a3ffe,35,48),(0x32d1bd,35,52),(0x55083,36,45),(0xdf418,36,46),(0x12db68,36,50),(0x178d1a,36,51),(0x3402b,36,53),(0x289e7c,36,55),(0x9931c,36,58),(28203,37,45),(29606,39,51),(54176,39,55),(3694,39,56),(3823,41,45),(12201,42,58),(22682,43,52),(12370,43,54),(48065,43,55),(746,44,47),(0x9d642,44,50),(0x6a45e,44,56),(44524,45,46),(50485,46,55),(59487,47,58),(0x4c09e,48,51),(0x1320c9,48,56),(0x546e1,51,52),(0x33c4d,51,55),(0x7d5fd,51,59),(23952,54,58),(0x8dd56,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88537,![0,0,2,0,-2,0,1,-4,0,1,0,2,0]),(1003,![17,15,-6,0,32,-17,-18,-9,-16,-21,16,33,40]),(704,![20,-12,40,0,-19,-33,14,20,-13,5,-22,-17,33]),(1307,![30,-30,-13,0,-5,-3,18,7,40,-25,1,16,-2])]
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
theorem conclusion : AffineWireTree.Solves t1608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1608

namespace W113Vega13.C04.N1609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8c9678e05ffcd2684f6,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219360f3519331932282e462d022b0a28061c0c1b0c19240e018c19]⟩,⟨2,0x2afa0e10a97c57ba6d44,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020a37053605350a330a32052e142d0220041d0619080d2317]⟩,⟨2,0x113c2760a3fe15447320,0x1001200111000,[.raw 2 0x1f7f57f 32 0x1390201af3701fa3601fa33032b142a032902ca1f1e1b64191e0f640d08b317]⟩,⟨2,0x2e3894e6c2bb2327262,0x100101111200,[.raw 2 0x37dd57f 11 0x1938012b01261907013402]⟩,⟨2,0xdfac1b06a1f362acf76,0x1002100111000,[.raw 2 0x1fdf57f 30 0x1390219360f3519331932282e462d022b0a28061c0c1b0c19240e018c19]⟩,⟨2,0x3d6f7336f83193a8142,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013502]⟩,⟨2,0x3c2f1b8d05ef816d76a,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1380134013106013002]⟩,⟨2,0xa158b1d60d6df2f23ec,0x112011000111,[.raw 2 0x35f5fd5 30 0x19360f3519331932282e462d022b0a28061c0c1b0c19240e018c19013902]⟩,⟨2,0x5325231ff5d1e6545e2,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,0x1ffaf9cf54e0e976ba8,0x120101010100,[.raw 2 0x37ddddf 14 0x1360201390134012d022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1609.length) := [(0x70b8dfb5f16476f26350,3,15),(0x98337a6ac99c793a47c,13,13),(0xe6848426d3a4f1d20c3c,13,35),(0x6117b956f1e91da055b0,13,36),(0xa9984efb3c84eb2f790,14,14),(0x431f287a774e0aa10e80,14,35),(0x39907744e4de1d6cbe,14,43),(0x46b64c2f0168e96830e6,14,44),(0x18ff1ed11aaf6eeeeec8,15,44),(0x50b172cb9bbe47361398,16,35),(0x81d899dd524e1691658,16,51),(0xfc485a86d54c9ae571c,17,35),(0x9ad47351a4916b5836,18,43),(0x23fa090ac757e0ef77b2,18,44),(0xda8e2a2438d76058188,18,54),(0xc8cbe5d94d04f6ba62,19,54),(0xfc485a86d54c9ae571c,22,35),(0x9ad47351a4916b5836,22,43),(0xa9326c369418e2abd2,23,43),(0x1a533ffa94f19b59da84,23,45),(0x2cd4d351783f15213ebc,23,46),(0x6675da89deca7c5e124c,24,36),(0x6ee1f90448e08077edc,25,25),(0x5f0ad82e3a1d22da374,25,29),(0x7ef09a8b916a631f5cbc,25,36),(0x147486c102386ebfdadc,25,40),(0x28a3f6dffbc20ec75f0,25,54),(0x1b8267b2738f50b4a64e,25,55),(0x6a59461b1bc209390c18,25,57),(0x3d40ac9859f546686b4c,26,35),(0x494b31e3bf4267c2447c,26,36),(0x9f829e909523be90100,26,44),(0x4bd6f727b379f48e1c92,26,57),(0xb7ff337e7d36a7362c6,27,57),(0x63af0912aa043e6d67b0,28,57),(0xc5984b989fa8bb996ec,29,29),(0x7a5e65ae436cac3fe5c8,29,36),(0xe5f4577dedc531abbd2,29,54),(0x22a007a6cba07d4f1e74,29,55),(0x226708973a6caf1b018c,30,51),(0x2a047989128b629d4c26,31,45),(0x38259e14d363e648728,31,48),(0x3661a4ea53b8ca8bae68,31,51),(0xf4ef9d7ead47d1485874,32,36),(0x5e7044dd80c3375dc66,32,45),(0x9cfcc44ea4685cfa1de,32,57),(0xabd6849bb9d7bc4069ec,33,35),(0x15246f4f6c4d33bb0dd4,33,45),(0x9f3c85811c16ebcebb6,35,38),(0x108ac3f59b7ca2c620a,35,39),(0x11e4f0ec0c592e6e29ce,35,42),(0x100d0d7619bb7341233be,36,48),(0x13e84215bc71a8a7ea,38,43),(0xfd5d2aa345d383e3c4,38,45),(0x746cd90bfbe2fc32ddd,38,57),(0x65ccf7d828caba5894,39,43),(0x5a3215841e05d6ac42f,39,45),(0x3dbde8db3b5042c8af9,39,54),(0x196b39e72988a4a33b52,40,40),(0x2699b48a54baa545fa39,40,46),(0xff8f5059f29cbbb507f,41,45),(0x26c4a73a1510d7c6d17,41,51),(0x30240db196ebcea28a,41,54),(0x29dedd60f411c1fdf67,42,51),(0x7c41e994727d476a4f,42,54),(0x1be318044d58806108,43,44),(0x3ba3ff781b21beb12c2,43,46),(0x5586032a37cd68e1c4b,43,51),(0x5ad66d5d833a69e04ca,43,57),(0xc22855fb6554bf0a04f,44,45),(0x6ac99f8ead95633fe72a,46,46),(0x49a84423c0d5a2f36361,46,49),(0x241c34544822337695c9,46,52),(0x19a50df7cd8480e08756,51,51),(0x18fc1329fa4fb664c1b4,53,56),(0x42739c99d9f177de7bb2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1609

namespace W113Vega13.C04.N1610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x218cd,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219360f3519331932282e462d022b0a28061c0c1b0c19240e018c19]⟩,⟨2,0x30647,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3705360f350a33052e142d022006190418080d2315]⟩,⟨2,32913,0x110210000110,[.raw 2 0x35f7fd7 8 0x13702012f020004]⟩,⟨2,82572,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,29349,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,62588,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,33007,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013502]⟩,⟨2,17715,0x112010001111,[.raw 2 0x35f7f55 12 0x1380133012d020b08013102]⟩,⟨2,42447,0x1112010000110,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,65184,0x111011000211,[.raw 2 0x3575ff5 30 0x19360f3519331932282e462d022b0a28061c0c1b0c19240e018c19012c02]⟩,⟨2,66955,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,35073,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020004013702]⟩,⟨2,0x21a31,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13802240223060128020b04]⟩,⟨2,1473,0x101101211001,[.raw 2 0x375dd7d 12 0x128020b0401380224022306]⟩,⟨2,57311,0x1001201111000,[.raw 2 0x1f7d57f 8 0x12f020137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1610.length) := [(2286,0,0),(5520,0,1),(5395,0,2),(5345,0,3),(5496,0,4),(5121,0,5),(5565,0,6),(5422,0,7),(5127,0,8),(4986,0,9),(5516,0,10),(4394,0,11),(4861,0,12),(0x194173,0,35),(1171,1,1),(4561,1,2),(5103,1,3),(5142,1,4),(5866,1,5),(5721,1,6),(5910,1,7),(5816,1,8),(6856,1,9),(5432,1,10),(5318,1,11),(4573,1,12),(1049,2,2),(5136,2,3),(7225,2,4),(5891,2,5),(4714,2,6),(6757,2,7),(5851,2,8),(4555,2,9),(6515,2,10),(4165,2,11),(4668,2,12),(2049,3,3),(4997,3,4),(5703,3,5),(4524,3,6),(5967,3,7),(5731,3,8),(5415,3,9),(5597,3,10),(4893,3,11),(3834,3,12),(88205,3,46),(0x1be676,3,50),(0x1fa3be,3,51),(0x14ba86,3,54),(0x5b3ee1,3,55),(1940,4,4),(5022,4,5),(5233,4,6),(4200,4,7),(5028,4,8),(6324,4,9),(4090,4,10),(6282,4,11),(5245,4,12),(2429,5,5),(5637,5,6),(4724,5,7),(4870,5,8),(4772,5,9),(5022,5,10),(5384,5,11),(5947,5,12),(2311,6,6),(6049,6,7),(5627,6,8),(4379,6,9),(5849,6,10),(4923,6,11),(4582,6,12),(2307,7,7),(4740,7,8),(4436,7,9),(4732,7,10),(5666,7,11),(6639,7,12),(0x335440,7,45),(0xdac8b,7,56),(2441,8,8),(4798,8,9),(5044,8,10),(5420,8,11),(6019,8,12),(2517,9,9),(5230,9,10),(5732,9,11),(5721,9,12),(2221,10,10),(5806,10,11),(6095,10,12),(2199,11,11),(4193,11,12),(0x12d84a,11,35),(0x18d26c,11,36),(1494,12,12),(0x3a7fbe,12,35),(0x106863,12,51),(41850,13,35),(0x3aaea,13,36),(0x6d6ad,13,44),(0x30e0b,13,56),(2276,14,43),(0x254f4,15,35),(0x4cea2,15,45),(0x707de,15,56),(0x792e8,16,35),(7531,17,43),(0x1f7df,18,51),(0x26069,23,51),(0xa8446,25,56),(0x28584,26,35),(23784,26,45),(2301,28,43),(3406,29,43),(0x3ceb4,29,45),(0x48030,29,55),(0x3acf0,31,45),(65652,31,51),(0x885dd,31,56),(2563,32,43),(74774,34,35),(0x1963d7,34,50),(0x1e8008,34,54),(0x33a5d,34,55),(81202,35,41),(0x4da643,35,48),(0xde5af,35,51),(0x1f17a6,35,52),(0x2b5af,35,53),(0x2c60e1,36,45),(0x3b8891,36,50),(0x56b453,36,51),(0x2f8af0,36,54),(0x8b601b,36,55),(0x4491f,36,56),(106,39,43),(22127,39,51),(442,43,43),(70858,43,46),(15067,43,48),(6105,43,51),(47390,43,56),(0x44def,44,46),(0x1b8bdc,44,50),(0x3a211,45,48),(0x3a6a7,45,51),(97549,47,50),(0x92c72,47,55),(0x1918c9,48,56),(34409,51,56),(0x8331b,52,56),(0x556e1,55,56),(0x1b3ba,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12113,![3,1,0,0,1,-1,-2,-1,-1,-3,1,3,4]),(425,![0,32,-31,1,40,-8,-25,-8,-8,-27,26,2,9]),(430,![2,-1,-2,6,-12,7,22,31,7,-40,12,-29,3]),(56255,![1,-1,-2,-3,0,2,-3,2,2,1,1,0,-4]),(734,![10,-10,-16,-34,-1,17,-28,23,17,9,11,-4,-40]),(0x22443,![4,0,0,1,0,0,-1,0,0,1,-2,-3,1]),(664,![20,-1,35,1,-26,-7,-4,-30,-7,15,-23,40,21]),(2465,![11,40,-12,6,4,-3,-10,1,-3,-34,-8,4,22])]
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
theorem conclusion : AffineWireTree.Solves t1610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1610

namespace W113Vega13.C04.N1612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x74ad46f548bd5880d7ed2,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013502]⟩,⟨2,0x6aa2bba24793eda77787fc,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c020a3719360f3519331932282e462d022b061c101b0c19200e018c19]⟩,⟨2,0x5723ccdd04cfd56e85010,0x110110201100,[.raw 2 0x35d7f5f 15 0x1370130012e061937012b01291907]⟩,⟨2,0x9c732258be85c79541411a,0x20110101100,[.raw 2 0x3fd775f 12 0x1380137012e060135020c04]⟩,⟨2,0x4cc94419197e772c88a9e2,0x10110201100,[.raw 2 0x3dd7f5f 31 0x1380137012e06072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x7bee368bde925848ef4208,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a3505330530052e0a2d04190218040d1413]⟩,⟨2,0x897c9f9eaaa9b8255a106,0x1020110101100,[.raw 2 0x1fd775f 12 0x1380137012e020c08013502]⟩,⟨2,0x1f82e74e9ca14acce76d96,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x48dab117765e26b1f85c8,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021937012b01291907]⟩,⟨2,0x47214b9838224879fb724c,0x111011020011,[.raw 2 0x3575ff5 23 0x5360a3505330530052e0a2d04190218040d1413012c02]⟩,⟨2,0x1246d62114ab028b04cf2,0x111011200011,[.raw 2 0x3575ff5 28 0x642e01c82d032b042a0429192801fa230a1d141c1e1902ac15012c02]⟩,⟨2,0x1649f0b1c9538d0b4952a2,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1937012b0129190701370130012e06]⟩,⟨2,0x15b77cb6aff4b76748e612,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,0x5354a2d13b50e6d1586d2,0x1101001112001,[.raw 2 0x177d5fd 8 0x137020b04013802]⟩,⟨2,0xc94544039aea3edf49bd4,0x1001101210001,[.raw 2 0x1f5ddfd 10 0x1310200040130022304]⟩,⟨2,0x48befd4f11c0ea096c010,0x1101101210000,[.raw 2 0x175ddff 19 0x131020b04013801340133012d02240423020d]⟩,⟨2,0x5fa76343065a9dd7a76ba,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1612.length) := [(0x1780bc2cec52bfeef09333c,11,16),(0x13f753c041ea2fdbf808710,12,14),(0x4b47fa902d169c77f1f20,13,13),(0x73b13cafe5e6aadace3caa,13,48),(0x52fba28fa5df6c5b477570,14,14),(0x3a51131862337135aee82,14,39),(0x171212069e2c0ed8b981162,14,55),(0x66d022de33870ad6260308,15,35),(0x174b11ee6cd541bd9871444,15,44),(0x13a3d31dec487ba74ea7db6,16,45),(0x51dc754a877c52a5128c68,16,50),(0x7c992f8f9846763eeffcaa,16,51),(0x45a387a1d61118b8078db4,17,18),(0x48763b43353277d4f874ec,18,18),(0x542f9858452ca3dbfe1d4c,18,27),(0x8e922221153a9dad6a2c38,18,28),(0x8ef0b5e7d371cda369e28,18,29),(0x6612bc7c8281016934ec,18,40),(0x35806171cf29410580806e,18,43),(0x1671e1ea249caba363bda20,18,54),(0x67415060658e13b863d74c,18,55),(0x6e68f12be30eb2df232f80,22,48),(0x33699c6998dbb3a11d0b2a,22,56),(0x34bcb773e09bc3c6ff75a30,23,34),(0x477ed066d41755c14bba7c,23,35),(0x184e8d7dc8ce041b80b3ce2,23,45),(0x7321e37c96ab26435d80d6,23,55),(0x107834afc395d811bc3cb10,24,35),(0x78eb9cd0690d734cc05a0,24,43),(0x2bf1032720b5bad5421e1a,24,46),(0x238941542bcb529f6609e66,24,55),(0x66d98cab57087ccf50c7c8,25,34),(0x96fdd49b4bc0dac0ac5d8,25,43),(0xc2f631dcc194c60db0a74c,26,35),(0x2055754cbad8572c3872250,27,56),(0xd5ded23cbd951cffe8558e,28,56),(0x27cf317b305ce7c4f56cc,29,29),(0x75b46f782cc94a314a636,29,49),(0x1e3dc671672ca7717d211c,29,54),(0x3c6bf3df46637ac30330b4,30,51),(0x3f0bbd9fbcec26f119e38,31,32),(0x14efc17806387531c251e10,31,35),(0x1a30598734794ad0055c0a,31,45),(0xc573967f13acd639dd7be6,31,53),(0x1af6b08d007e76851398f12,31,55),(0x46d3d8a66105a806751800,32,36),(0x8ef495d273ffee330a4dea,32,56),(0xc4115406a104a53cff74a6,33,56),(0x1a5730d3be72b39f08a9e,34,43),(0xe252c9c4be26a27c80f5bc,36,50),(0x6c8ac6687f1d4c4e91f426,36,53),(0x11847f03f2258a811b9103,38,55),(0x279edc32dc45aab772ff4d,38,56),(0x1e4b2ece7b8eaac192887,39,43),(0xa4a71a44a4bd14ad02f3e,39,45),(0x38d090d46194af7da0fa00,39,46),(0xccc1ce49fdf8d8f7672f,39,54),(0x1f87cb7807104f616a38dc,39,55),(0x8139664790144a01b9309f,40,46),(0x149c02cb9c87b731af2f9be,40,49),(0x2b55ef2db6fe6024e1fb09,41,45),(0x13c4a6e402de8ad7a6175,42,43),(0x5144820675a5e9f62944f,42,45),(0xaeb792462a6547bde16ee,42,46),(0x24cda5390049a9c0ed0a51,42,51),(0x6bc68c0abb24607332f5b,42,54),(0x7ff477c1cb334783ade22,42,55),(0x12f4ec137fe7ecea1f481,43,43),(0x384ca577791c9f4c1f392,43,45),(0x1273ade7fd342ad11f1866,43,46),(0x7d999b1e80b3fc38d14e,43,49),(0x3cb7575280f3e9f9c9b92c,43,56),(0x1b5813b6424ded4ea1ae303,46,46),(0x123512cb13deace226e49bd,49,49),(0x12277491423ff756d99d709,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1612

namespace W113Vega13.C04.N1615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9fd66bdfe0fecb5fd8,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a3505330530052e0a2d04190218040d1413]⟩,⟨2,0x2e05bf1445b3ffad70,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c020a3a0a3819360f35193319321e2e462d022b061c101b0c19200e018c1b]⟩,⟨2,0x130987243d779728f0,0x111011000211,[.raw 2 0x3575ff5 32 0xa3a0a3819360f35193319321e2e462d022b061c101b0c19200e018c1b012c02]⟩,⟨2,0x4c010677dd265cff98,0x20110101100,[.raw 2 0x3fd775f 8 0x13a020135020c04]⟩,⟨2,0x3cf18c4a6f6dad89c8,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13a0214380f35012b021c081908120810020d2811]⟩,⟨2,0x2a96027d3a1173a948,0x111011020011,[.raw 2 0x3575ff5 23 0x5360a3505330530052e0a2d04190218040d1413012c02]⟩,⟨2,0x26e73a1ccc2f174228,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x20bc22c7bfabaed8a0,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x9ba7c74ad19e48268,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021937012b01291907]⟩,⟨2,0x29d1d9002cd308ef60,0x1121001010011,[.raw 2 0x177ddf5 8 0x135020c04013a02]⟩,⟨2,0x1c6bb83c7c3d7cddd8,0x1101001210011,[.raw 2 0x177ddf5 21 0x14380f35012b021c081908120810020d2811013a02]⟩,⟨2,0x1745bd34b83c7515c8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,0x14838c29af68110278,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1310201300223020006]⟩,⟨2,0xc2aee3536c95119e0,0x1001101210001,[.raw 2 0x1f5ddfd 10 0x1310200040130022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1615.length) := [(0x212128583064e5bfb70,0,52),(0x666f0c5d10b33c31800,7,34),(0x21bde42c37405ff9648,12,56),(0x28811a51c938a4e360,13,48),(0xfdf6330669a79ec700,14,44),(0x1b6d7fc7c175ad7cec,14,52),(0xe5d2d0682acfb28770,14,55),(0xcdc7a4ab0874d8d6c0,15,44),(0x8ca23436565c714728,15,48),(0xb7d7775cef684dd350,16,51),(0x1ddf6562e4aab15d1c8,16,56),(0xba495ce6fd1e200cac,17,55),(0xb4c4c24f538f357550,18,18),(0x8da1d60a79decaedc0,18,29),(0x22825fbdd172e2b6d8,18,43),(0xbc57122f04d9b12b2c,18,45),(0x5421cf9a32cdc45f74,18,46),(0x7cac625392f46ae15c,18,51),(0x11fc5a88daf460a51b0,18,54),(0x4af4db04f1c46d6638,18,56),(0x287bd68489ec10247f4,18,58),(0xa9c466528c182da0c,22,51),(0x264e9779ca9f57769c,22,56),(0x728074edf1eb2a95d0,23,34),(0x4ded852ebfc8b2a698,23,45),(0x4ac460946be8310c10,23,55),(0x321f4e83665ddd59f0,24,29),(0xaed0fa46b41dba328,24,43),(0x2572b61608c357fd98,24,55),(0x117c515e2182533faa0,25,34),(0x7b3a54efa6dfb4b218,26,45),(0x171ea57aa2fb078480,26,55),(0x4f30a0ab299844f6a,27,43),(0x83b673a60381c9c9fc,27,45),(0xd85b0369dc5f37b860,27,58),(0x3559af1f37024e951c,28,45),(0x5ca862162c27f09da,29,43),(0x503b5b6bd60860cff8,29,49),(0x7d4e44487feaa960d8,29,54),(0x6ca4238cd1e4c98f2,31,43),(0xc4a0aa220d3a729ac4,31,45),(0x142eb967fba15f3fd8,31,53),(0xb407df027bc6402614,33,45),(0x11365ba727ee8f5c2c,33,52),(0x1d72725bfe189020e18,34,51),(0x5533f278a6290351858,35,36),(0xccb255fcb109c7fba0,36,50),(0x60d711b04c60c4978b8,36,51),(0x97eeb63eee2f2f3a48,36,52),(0x5c648b2a74e2ef30dc8,36,53),(0x21009fd50b24a96acb0,36,54),(0x1293b11b9b34c5671bc,36,56),(0x1084284ab5b0cafd6,38,55),(0x22dbba18b845e30a3,39,43),(0x56a52cdb651d1f4b0,39,45),(0xb0ab6bb8e9bb04210,39,58),(0x3d4dec3a32213af87c,41,45),(0xd7a3cc73542da099,42,43),(0x95052446b1dcfb57,43,43),(0x14f20c2ed9df87ece0,43,46),(0x54c59ddf553301d9a,43,49),(0x1e098d2399d69d9bc4,43,51),(0x587130e39cb0d57f7,43,54),(0x31f5b2931336772570,44,50),(0x88c760a16562e2da28,47,54),(0x10208c2347793113a20,48,48),(0x52c40d01cf09d894814,48,57),(0x68d2b0f6ecbf198cac,49,49),(0x10a5aaa302a46e2210,49,54),(0x180bbd9e92fbab7ecac,49,58),(0x40fd94c200720e8f960,50,55),(0x136037df95c7a73496,52,52),(0xd02efa4b207a308222,52,53),(0x3e0ccb483b7c10898c,52,54),(0x33dc041b089b25614c,52,56),(0x18e2f631242fab0c482,52,57),(0x109c9f8d342cc83f1bc,54,58),(0x47d465f29927b20372c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1615

namespace W113Vega13.C04.N1617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,94276,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x34f28,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360a3505330530052e0a2d04190218040d1413]⟩,⟨2,0x1ec8c,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219360f3519331932282e462d022b0a28061c0c1b0c19240e018c19]⟩,⟨2,26025,0x110210001110,[.raw 2 0x35f7f57 15 0x1300201380134013101280224020b]⟩,⟨2,71870,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021937012b01291907]⟩,⟨2,23655,0x111011000211,[.raw 2 0x3575ff5 30 0x19360f3519331932282e462d022b0a28061c0c1b0c19240e018c19012c02]⟩,⟨2,49509,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,25504,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a0139012e06012802]⟩,⟨2,0x27575,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a02012e020304]⟩,⟨2,46072,0x1001201110001,[.raw 2 0x1f7d5fd 15 0x1380134013101280224020b013002]⟩,⟨2,74795,0x1010010201110,[.raw 2 0x1df7f57 10 0x13902013a012e012806]⟩,⟨2,84186,0x101101210001,[.raw 2 0x375ddfd 10 0x13a012e012806013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1617.length) := [(706,0,0),(1534,0,1),(2796,0,2),(2003,0,3),(1051,0,4),(1415,0,5),(1453,0,6),(1768,0,7),(1724,0,8),(2531,0,9),(970,0,10),(1311,0,11),(1494,0,12),(1259,1,1),(1566,1,2),(1927,1,3),(2251,1,4),(809,1,5),(1021,1,6),(1966,1,7),(1882,1,8),(669,1,9),(2068,1,10),(979,1,11),(1548,1,12),(1356,2,2),(1661,2,3),(1291,2,4),(809,2,5),(1345,2,6),(1396,2,7),(2442,2,8),(2211,2,9),(338,2,10),(1619,2,11),(726,2,12),(1077,3,3),(1872,3,4),(1076,3,5),(1512,3,6),(1507,3,7),(2735,3,8),(980,3,9),(1225,3,10),(1906,3,11),(781,3,12),(0xe4563,3,46),(0x38ceb6,3,54),(1037,4,4),(1508,4,5),(1552,4,6),(1635,4,7),(1575,4,8),(730,4,9),(2265,4,10),(1728,4,11),(1691,4,12),(1479,5,5),(2214,5,6),(1473,5,7),(519,5,8),(2226,5,9),(2177,5,10),(1972,5,11),(2469,5,12),(1200,6,6),(769,6,7),(1423,6,8),(1780,6,9),(1659,6,10),(2554,6,11),(1801,6,12),(81068,6,45),(1705,7,7),(1760,7,8),(1799,7,9),(1818,7,10),(97,7,11),(1890,7,12),(1506,8,8),(1325,8,9),(930,8,10),(1685,8,11),(876,8,12),(1569,9,9),(689,9,10),(1668,9,11),(1823,9,12),(1447,10,10),(1485,10,11),(2342,10,12),(1580,11,11),(1363,11,12),(1096,12,12),(0x2b969,13,59),(0x1a1d0,14,51),(62353,18,45),(0x45923,18,51),(0x608b9,21,45),(1610,24,43),(0x202d1,25,45),(0x1bed7,25,46),(96925,28,45),(49361,29,45),(0x4a953,29,55),(49277,30,45),(51602,31,34),(0x8b861,31,51),(0x19262,32,46),(438,34,43),(0x61204,34,54),(0x18217e,34,57),(0x6ca436,35,36),(0xb02a7,35,45),(0x294d6,35,46),(0xfb052,35,59),(0x2644a5,36,45),(0x119833,36,50),(0x4f7cf,36,51),(0x54832,36,53),(0x1c57d8,36,54),(0xc2c5a,36,58),(0xe5bc8,36,59),(0x4e0eb,37,45),(3169,39,43),(24291,39,45),(9037,39,51),(29868,39,54),(18822,40,54),(20486,43,44),(27870,43,46),(36426,43,49),(27675,43,52),(17481,43,55),(15981,43,59),(0x1e8d5,44,46),(0x50fd0,44,50),(0xc0263,45,45),(0x8a5fa,46,48),(0x139703,46,49),(0x108884,46,51),(0x41261,46,53),(0x6dc36,46,54),(0x25741,46,58),(7825,48,51),(44848,48,52),(0xc41d7,48,57),(76644,49,51),(0x79cec,49,54),(0x167f8b,49,55),(0x284b96,50,55),(0x82f5f,50,57),(94368,51,59),(0xd25b4,52,57),(74069,53,55),(0x22b09,54,55),(0x2491c,54,59),(0x8f36a,55,58),(0xa2a9d,55,59),(0xfd438,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26533,![1,1,-3,0,4,1,-3,1,-3,-3,2,2,1]),(62,![8,7,-27,2,40,7,-29,11,-27,-34,24,15,10]),(578,![3,8,6,8,-13,9,3,-14,-9,-15,-29,40,11]),(58,![30,9,-11,-40,-1,3,-1,-5,5,0,-10,1,-14]),(123,![3,36,22,11,5,-40,-17,-4,25,-26,-4,-4,-18]),(116,![40,-2,5,-3,3,-8,-13,7,-10,-35,-5,19,18]),(332,![23,-18,33,7,-17,-9,3,-14,18,27,-40,16,-20]),(603,![12,8,9,-5,-7,-9,-23,40,4,13,-7,-39,1]),(1130,![3,16,-10,-40,6,-27,11,-4,24,-5,-1,2,-12]),(1520,![12,-4,-1,-40,-13,20,5,-8,-31,25,1,0,16])]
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
theorem conclusion : AffineWireTree.Solves t1617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1617

namespace W113Vega13.C04.N1618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fa34,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c02463b018c351e3305320530412e3c2d012b101b101a0a18420d01f019]⟩,⟨2,63060,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c0219360f3519331932282e462d022b0a28061c0c1b0c19240e018c19]⟩,⟨2,6772,0x111011000211,[.raw 2 0x3575ff5 30 0x19360f3519331932282e462d022b0a28061c0c1b0c19240e018c19012c02]⟩,⟨2,0x1de80,0x101101210001,[.raw 2 0x375ddfd 10 0x13a012e012806013902]⟩,⟨2,13858,0x1101001020011,[.raw 2 0x177dff5 21 0x13a02023b013601340133013201300222040a0311]⟩,⟨2,0x22c3e,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a02012e020304]⟩,⟨2,76838,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020304013a02]⟩,⟨2,1739,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021937012b01291907]⟩,⟨2,51114,0x110120001110,[.raw 2 0x35dff57 10 0x13002013b0138013406]⟩,⟨2,1936,0x110210001110,[.raw 2 0x35f7f57 15 0x1300201380134013101280224020b]⟩,⟨2,60882,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x2e16c,0x1011010000211,[.raw 2 0x1d77ff5 27 0x13402193b19380f360a320a300f2e022b0820041f0e1228033c17]⟩,⟨2,58231,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,16772,0x1010010201110,[.raw 2 0x1df7f57 10 0x13902013a012e012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1618.length) := [(9277,0,0),(18917,0,1),(17451,0,2),(16685,0,3),(17252,0,4),(18807,0,5),(16869,0,6),(17375,0,7),(18014,0,8),(18155,0,9),(17828,0,10),(18197,0,11),(17633,0,12),(0x3d00a4,0,45),(9043,1,1),(17476,1,2),(17336,1,3),(18253,1,4),(18020,1,5),(16996,1,6),(17944,1,7),(17567,1,8),(18036,1,9),(17619,1,10),(17532,1,11),(17896,1,12),(9456,2,2),(18876,2,3),(18651,2,4),(16509,2,5),(18257,2,6),(18586,2,7),(17201,2,8),(17678,2,9),(17585,2,10),(16648,2,11),(18122,2,12),(9603,3,3),(18155,3,4),(16737,3,5),(18867,3,6),(18546,3,7),(17553,3,8),(17706,3,9),(17917,3,10),(17206,3,11),(18222,3,12),(0x18807c,3,59),(8966,4,4),(17385,4,5),(18025,4,6),(17941,4,7),(17540,4,8),(17585,4,9),(17990,4,10),(17701,4,11),(17893,4,12),(9628,5,5),(17275,5,6),(17198,5,7),(18547,5,8),(18225,5,9),(18083,5,10),(18844,5,11),(17606,5,12),(9602,6,6),(17930,6,7),(18210,6,8),(17542,6,9),(17975,6,10),(18052,6,11),(17800,6,12),(9270,7,7),(17417,7,8),(17974,7,9),(17785,7,10),(17170,7,11),(18302,7,12),(9241,8,8),(17874,8,9),(17950,8,10),(18737,8,11),(17627,8,12),(9085,9,9),(17727,9,10),(17910,9,11),(18110,9,12),(9028,10,10),(18393,10,11),(17945,10,12),(0x17970e,10,59),(9348,11,11),(17300,11,12),(9086,12,12),(0x481ff,13,34),(25249,13,48),(22476,18,35),(1137,18,43),(2748,24,43),(48338,24,52),(0x58051,25,45),(0x4d9f8,29,45),(42856,29,46),(0x2cb7c,31,48),(0x74620,34,35),(0x2129bb,34,52),(0xb2736,34,55),(0x72c36,34,57),(0x2db067,35,36),(0x7e23e,35,44),(0x1b65d6,35,46),(0x3355ff,35,48),(0x1893c,36,45),(0x14d02c,36,46),(0x150f94,36,48),(0x12103c,36,50),(0x43c362,36,51),(0x19b203,36,53),(0xa8f88,36,54),(0x1cbdf3,36,58),(2759,39,43),(9834,39,51),(0x190c1,40,59),(20708,43,46),(29631,43,49),(16662,43,51),(14200,43,52),(2045,43,54),(39955,43,55),(0x29e77,44,46),(0x57a03,44,48),(0x8059c,44,50),(0xee918,44,58),(0x5faec,45,52),(51236,45,53),(96982,45,56),(0x5da6d,45,59),(0x566b7,46,48),(0xd6185,46,51),(0x3e036,46,53),(0x524c8,46,55),(0x18a379,46,59),(0xb84d2,47,59),(0x131e4b,48,48),(0x92aeb,48,54),(0x47d7c,48,57),(0x2c514,48,59),(0x1b0576,50,55),(0x3bb62,50,57),(0x38128,51,52),(0x4161c,51,54),(0x7f167,51,55),(0x588fb,51,57),(0xea48b,52,52),(0x1df5c,52,55),(0xd7ecd,52,59),(0xf1726,53,55),(17849,55,58),(0x34690,56,58),(0x3c2e7,57,59),(0x21977,58,58),(0x57248,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(340,![2,-3,-12,1,40,-4,-17,3,-21,-19,32,8,4]),(747,![1,0,1,1,0,0,0,0,-1,-1,-3,4,2]),(235,![10,1,13,6,-1,0,-3,3,-15,-15,-26,40,19]),(198,![32,8,-39,-38,-11,40,-22,-22,17,7,4,27,-11]),(4675,![2,3,1,-1,-1,0,-4,2,-2,2,-1,-3,2]),(1038,![19,30,11,-10,-6,-1,-40,20,-24,18,-11,-29,17])]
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
theorem conclusion : AffineWireTree.Solves t1618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1618

namespace W113Vega13.C04.N1619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,71747,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩,⟨2,11731,0x110110201100,[.raw 2 0x35d7f5f 15 0x1370130012e061937012b01291907]⟩,⟨2,10364,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x2234a,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1937012b0129190701370130012e06]⟩,⟨2,0x2d448,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c020f390f361e35233323322d2e5a2d022b0820141b0c190615280e01b91b]⟩,⟨2,72275,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205360535053305320530052e0a2d021d0419040d1415]⟩,⟨2,78361,0x100100111200,[.raw 2 0x37df57f 14 0x1390130012c0223080134020604]⟩,⟨2,55126,0x110210001110,[.raw 2 0x35f7f57 27 0x1300214392837143414332831052c012a01291e24022102175517]⟩,⟨2,76777,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021937012b01291907]⟩,⟨2,2852,0x102101010001,[.raw 2 0x37dddfd 12 0x1390201340130012f022308]⟩,⟨2,0x189f1,0x101201010001,[.raw 2 0x377ddfd 14 0x1390201340130012f022402230a]⟩,⟨2,3855,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1340201390130012f022308]⟩,⟨2,5308,0x1011010000211,[.raw 2 0x1d77ff5 14 0x1340201390130012c022302060a]⟩,⟨2,94118,0x1012010101110,[.raw 2 0x1df7757 12 0x1340130012f022308013902]⟩,⟨2,198,0x1010210101110,[.raw 2 0x1df7757 14 0x1340130012f022402230a013902]⟩,⟨2,72747,0x1001201111000,[.raw 2 0x1f7d57f 14 0x12f02013901340130022402230a]⟩,⟨2,18169,0x102101111000,[.raw 2 0x37dd57f 12 0x1390130012f022308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1619.length) := [(2090,0,0),(5310,0,1),(5739,0,2),(4422,0,3),(4017,0,4),(5057,0,5),(4826,0,6),(3946,0,7),(4743,0,8),(5129,0,9),(5211,0,10),(4110,0,11),(3829,0,12),(2251,1,1),(4039,1,2),(4636,1,3),(6285,1,4),(4275,1,5),(4944,1,6),(3768,1,7),(4491,1,8),(4241,1,9),(5449,1,10),(4884,1,11),(4857,1,12),(1936,2,2),(5009,2,3),(5188,2,4),(4832,2,5),(4445,2,6),(5179,2,7),(5650,2,8),(5060,2,9),(3280,2,10),(4545,2,11),(3586,2,12),(2319,3,3),(4119,3,4),(5159,3,5),(4788,3,6),(5016,3,7),(4431,3,8),(5125,3,9),(5127,3,10),(4526,3,11),(5057,3,12),(2259,4,4),(4734,4,5),(4325,4,6),(4411,4,7),(4140,4,8),(5034,4,9),(6026,4,10),(3653,4,11),(5248,4,12),(2278,5,5),(5037,5,6),(4821,5,7),(5116,5,8),(4204,5,9),(3930,5,10),(5777,5,11),(4510,5,12),(2089,6,6),(5854,6,7),(4923,6,8),(5085,6,9),(4271,6,10),(4332,6,11),(5119,6,12),(2153,7,7),(5157,7,8),(5073,7,9),(4827,7,10),(5130,7,11),(3989,7,12),(1536,8,8),(4386,8,9),(5952,8,10),(4999,8,11),(6462,8,12),(1845,9,9),(4146,9,10),(6213,9,11),(5578,9,12),(2070,10,10),(5083,10,11),(4802,10,12),(5832,10,43),(1808,11,11),(4403,11,12),(0x1a768,11,55),(1741,12,12),(0x25974,12,43),(0x87c0c,13,36),(0x5bc21,13,55),(37549,14,45),(67368,14,52),(0x762a6,14,55),(0x29999,21,45),(0x29ec3,22,55),(94588,25,45),(40358,25,57),(0x38929,26,55),(0x68b4b,27,55),(6502,29,43),(0x2b976,29,45),(10454,29,54),(73070,29,55),(0x28985,29,57),(10683,31,44),(0x629e8,31,48),(0x2a8d2,33,55),(0x13ee3f,34,54),(0x1f7b7c,35,36),(0x199957,35,44),(0x2f735,35,47),(0xe7bad,35,48),(0x8fc63,35,52),(0x27204,35,57),(0x1f789,36,43),(0xe6c43,36,45),(0x145cf2,36,51),(0xb4e04,36,52),(0x7af0a,36,53),(0x17ce61,36,54),(0x16c390,36,57),(2017,39,43),(754,39,51),(3438,39,52),(25540,39,54),(0x27432,40,57),(54,43,43),(54011,43,45),(62716,43,52),(9811,43,54),(219,43,55),(24371,43,57),(84456,44,46),(0x13a145,44,50),(0xacac5,44,51),(58558,44,54),(0x5a669,45,46),(0xd27d8,45,52),(14409,45,57),(0x44a27,46,48),(0x1d7ae,46,51),(0xd513c,46,52),(0x47653,47,51),(0x6fd99,48,54),(18364,49,51),(0x5a063,49,57),(0x22c63,53,55),(0x559f9,55,56),(0x52bb9,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(990,![12,11,-8,0,4,-2,-22,-15,-10,-9,-12,40,22]),(8455,![3,-4,4,0,-3,-1,0,-2,1,2,0,1,-1]),(4553,![13,24,8,-40,-5,-2,9,-13,-18,8,-16,-11,-9]),(161,![22,-5,13,4,14,-17,1,2,-26,-40,-5,40,35]),(232,![0,36,-31,-10,40,-19,-6,-23,4,-10,39,-18,12]),(237,![19,20,-25,4,3,-3,-36,40,14,1,-35,-11,15]),(73,![11,-6,-15,14,22,-16,11,-23,38,-15,-29,24,-40]),(314,![19,21,-12,0,36,-25,-14,-29,-18,-35,29,29,40]),(3,![40,-6,10,3,-7,-4,-22,19,4,-8,-8,-11,6]),(366,![23,-8,3,4,6,1,10,-30,17,-16,-13,19,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1619

namespace W113Vega13.C04.N1620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5e22c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,52890,0x1000110121100,[.raw 2 0x1fd775f 8 0x132022404013502]⟩,⟨2,0x1a185,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,4319,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩,⟨2,0x2e13c,0x1001010101120,[.raw 2 0x1f7775f 15 0x19361932012b012732090135022404]⟩,⟨2,60700,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,25164,0x1000110101120,[.raw 2 0x1fd775f 15 0x19361932012b01276424320b013502]⟩,⟨2,13170,0x1001001211011,[.raw 2 0x1f7dd75 12 0x1360135012c020608012e02]⟩,⟨2,37845,0x1001101210000,[.raw 2 0x1f5ddff 10 0x1310201300223020006]⟩,⟨2,59628,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,65088,0x111001020011,[.raw 2 0x357dff5 8 0x135020132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1620.length) := [(3518,0,0),(4733,0,1),(5504,0,2),(5291,0,3),(4878,0,4),(5517,0,5),(4720,0,6),(3799,0,7),(5623,0,8),(5406,0,9),(4833,0,10),(5927,0,11),(5091,0,12),(2589,1,1),(5441,1,2),(5098,1,3),(4675,1,4),(5665,1,5),(5437,1,6),(5170,1,7),(5171,1,8),(5805,1,9),(5482,1,10),(5430,1,11),(5512,1,12),(2338,2,2),(3805,2,3),(4736,2,4),(5964,2,5),(4778,2,6),(4319,2,7),(5682,2,8),(6172,2,9),(5595,2,10),(5624,2,11),(5321,2,12),(2247,3,3),(5939,3,4),(5225,3,5),(5159,3,6),(5574,3,7),(6091,3,8),(5687,3,9),(5526,3,10),(4771,3,11),(4902,3,12),(0x2a7138,3,35),(21738,3,38),(0x2bc810,3,46),(2818,4,4),(5186,4,5),(5690,4,6),(5903,4,7),(5384,4,8),(5284,4,9),(5293,4,10),(4908,4,11),(5127,4,12),(2470,5,5),(5061,5,6),(5041,5,7),(4740,5,8),(4675,5,9),(5029,5,10),(5415,5,11),(5346,5,12),(2715,6,6),(5871,6,7),(5137,6,8),(5104,6,9),(5447,6,10),(4962,6,11),(5303,6,12),(33506,6,44),(3287,7,7),(5525,7,8),(5531,7,9),(5524,7,10),(4276,7,11),(4894,7,12),(0x20cc8b,7,45),(2678,8,8),(4409,8,9),(4859,8,10),(5347,8,11),(5330,8,12),(1954,9,9),(5003,9,10),(5659,9,11),(5839,9,12),(2605,10,10),(0x1689a5,10,11),(5180,10,12),(0x231cc,10,25),(9433,10,43),(0xbf4e3,10,45),(2592,11,11),(4712,11,12),(81743,11,32),(0x1f1612,11,35),(0x155536,11,36),(0x27b2c,11,54),(2267,12,12),(0xb04bc,12,35),(16367,12,43),(0x38882,13,45),(95030,13,54),(0x19543,14,35),(0xa5dfd,14,44),(0x659fb,14,54),(33840,17,44),(0xddc35,18,35),(0x1b1a1,22,46),(0x6613e,23,46),(52376,24,46),(0x28d9b,24,49),(0x432e0,25,45),(35919,28,49),(1823,29,43),(27886,30,46),(0xc00ad,31,44),(0x20626,31,46),(0x2d96e,32,50),(37969,32,54),(0x1e2ed,35,38),(5500,35,39),(0x1a794c,35,44),(2374,35,46),(0x1daaa1,35,48),(0x34ab42,35,52),(0x2472c1,35,54),(0x2bdea,36,43),(0x4dacc2,36,45),(0x1ee4aa,36,46),(70236,36,48),(0x2c5934,36,50),(0x2c6cd5,36,51),(0xda058,36,52),(0xfc0cc,36,53),(2595,38,44),(130,39,43),(6236,39,50),(13883,39,51),(3575,43,44),(70375,43,46),(33200,43,54),(0x13f539,44,44),(0x89f52,44,46),(0x1d3a6e,44,50),(0xdf557,45,48),(0x5c139,45,52),(0xc6833,45,54),(0xd6a3b,46,46),(19990,46,51),(32716,46,54),(52476,49,50),(0x3ee9f,49,51),(0x1d86d0,50,54),(0x112f83,51,54),(0x343d3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(309,![12,21,-38,-24,6,11,-25,-30,4,-14,2,40,14]),(64046,![3,0,3,0,0,-3,-1,2,-2,-4,2,0,4]),(0x18914,![2,1,-4,-3,3,0,-2,1,0,-2,1,1,0]),(584,![8,6,24,19,1,-15,-3,13,-19,-40,-6,15,22]),(563,![6,40,14,-8,-15,-12,-10,-14,13,-13,-9,-17,-25]),(1835,![14,-17,-13,33,5,-9,-1,12,40,-10,-11,-8,-12]),(260,![40,5,19,-12,-16,5,-19,-40,1,-2,-10,19,-2]),(1527,![15,-4,-39,-40,17,5,-9,3,10,8,15,3,10]),(29,![18,-39,-9,16,0,20,11,-8,28,28,-10,-25,-40]),(14288,![2,3,-1,1,-2,-4,0,2,3,-1,1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1620

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1620 : AffineWireTree.Solves t1620 goal := N1620.conclusion
theorem solve1619 : AffineWireTree.Solves t1619 goal := N1619.conclusion
theorem solve1618 : AffineWireTree.Solves t1618 goal := N1618.conclusion
theorem solve1617 : AffineWireTree.Solves t1617 goal := N1617.conclusion
theorem solve1616 : AffineWireTree.Solves t1616 goal := AffineWireTree.combine t1616 l1616 goal solve1617 solve1618
theorem solve1615 : AffineWireTree.Solves t1615 goal := N1615.conclusion
theorem solve1614 : AffineWireTree.Solves t1614 goal := AffineWireTree.combine t1614 l1614 goal solve1615 solve1616
theorem solve1613 : AffineWireTree.Solves t1613 goal := AffineWireTree.combine t1613 l1613 goal solve1614 solve1619
theorem solve1612 : AffineWireTree.Solves t1612 goal := N1612.conclusion
theorem solve1611 : AffineWireTree.Solves t1611 goal := AffineWireTree.combine t1611 l1611 goal solve1612 solve1613
theorem solve1610 : AffineWireTree.Solves t1610 goal := N1610.conclusion
theorem solve1609 : AffineWireTree.Solves t1609 goal := N1609.conclusion
theorem solve1608 : AffineWireTree.Solves t1608 goal := N1608.conclusion
theorem solve1607 : AffineWireTree.Solves t1607 goal := N1607.conclusion
theorem solve1606 : AffineWireTree.Solves t1606 goal := AffineWireTree.combine t1606 l1606 goal solve1607 solve1608
theorem solve1605 : AffineWireTree.Solves t1605 goal := N1605.conclusion
theorem solve1604 : AffineWireTree.Solves t1604 goal := N1604.conclusion
theorem solve1603 : AffineWireTree.Solves t1603 goal := AffineWireTree.combine t1603 l1603 goal solve1604 solve1605
theorem solve1602 : AffineWireTree.Solves t1602 goal := AffineWireTree.combine t1602 l1602 goal solve1603 solve1606
theorem solve1601 : AffineWireTree.Solves t1601 goal := AffineWireTree.combine t1601 l1601 goal solve1602 solve1609
theorem solve1600 : AffineWireTree.Solves t1600 goal := AffineWireTree.combine t1600 l1600 goal solve1601 solve1610
theorem solve1599 : AffineWireTree.Solves t1599 goal := AffineWireTree.combine t1599 l1599 goal solve1600 solve1611
theorem solve1598 : AffineWireTree.Solves t1598 goal := AffineWireTree.combine t1598 l1598 goal solve1599 solve1620
theorem solve1597 : AffineWireTree.Solves t1597 goal := N1597.conclusion
theorem solve1596 : AffineWireTree.Solves t1596 goal := AffineWireTree.combine t1596 l1596 goal solve1597 solve1598
theorem solve1595 : AffineWireTree.Solves t1595 goal := N1595.conclusion
theorem solve1594 : AffineWireTree.Solves t1594 goal := N1594.conclusion
theorem solve1593 : AffineWireTree.Solves t1593 goal := AffineWireTree.combine t1593 l1593 goal solve1594 solve1595
theorem solve1592 : AffineWireTree.Solves t1592 goal := N1592.conclusion
theorem solve1591 : AffineWireTree.Solves t1591 goal := N1591.conclusion
theorem solve1590 : AffineWireTree.Solves t1590 goal := N1590.conclusion
theorem solve1589 : AffineWireTree.Solves t1589 goal := AffineWireTree.combine t1589 l1589 goal solve1590 solve1591
theorem solve1588 : AffineWireTree.Solves t1588 goal := AffineWireTree.combine t1588 l1588 goal solve1589 solve1592
theorem solve1587 : AffineWireTree.Solves t1587 goal := AffineWireTree.combine t1587 l1587 goal solve1588 solve1593
theorem solve1586 : AffineWireTree.Solves t1586 goal := N1586.conclusion
theorem solve1585 : AffineWireTree.Solves t1585 goal := N1585.conclusion
theorem solve1584 : AffineWireTree.Solves t1584 goal := N1584.conclusion
theorem solve1583 : AffineWireTree.Solves t1583 goal := AffineWireTree.combine t1583 l1583 goal solve1584 solve1585
theorem solve1582 : AffineWireTree.Solves t1582 goal := AffineWireTree.combine t1582 l1582 goal solve1583 solve1586
theorem solve1581 : AffineWireTree.Solves t1581 goal := N1581.conclusion
theorem solve1580 : AffineWireTree.Solves t1580 goal := N1580.conclusion
theorem solve1579 : AffineWireTree.Solves t1579 goal := AffineWireTree.combine t1579 l1579 goal solve1580 solve1581
theorem solve1578 : AffineWireTree.Solves t1578 goal := N1578.conclusion
theorem solve1577 : AffineWireTree.Solves t1577 goal := N1577.conclusion
theorem solve1576 : AffineWireTree.Solves t1576 goal := AffineWireTree.combine t1576 l1576 goal solve1577 solve1578
theorem solve1575 : AffineWireTree.Solves t1575 goal := AffineWireTree.combine t1575 l1575 goal solve1576 solve1579
theorem solve1574 : AffineWireTree.Solves t1574 goal := AffineWireTree.combine t1574 l1574 goal solve1575 solve1582
theorem solve1573 : AffineWireTree.Solves t1573 goal := AffineWireTree.combine t1573 l1573 goal solve1574 solve1587
theorem solve1572 : AffineWireTree.Solves t1572 goal := AffineWireTree.combine t1572 l1572 goal solve1573 solve1596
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
    have v1039 : Valid t1039 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1039 : evalLinear l1039 x = signedMass w 4699 := eval_mask w 4699 l1039 (by decide +kernel)
    have v1453 : Valid t1453 x := by
      refine push_valid 38 t1039 ⟨negLinear l1039, true⟩ x v1039 ?_
      change 0 < evalLinear (negLinear l1039) x
      rw [evalLinear_neg, e1039]
      exact neg_pos.mpr (hneg 4699 (by decide))
    have e1453 : evalLinear l1453 x = signedMass w 3207 := eval_mask w 3207 l1453 (by decide +kernel)
    have v1517 : Valid t1517 x := by
      refine push_valid 38 t1453 ⟨negLinear l1453, true⟩ x v1453 ?_
      change 0 < evalLinear (negLinear l1453) x
      rw [evalLinear_neg, e1453]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e1517 : evalLinear l1517 x = signedMass w 3470 := eval_mask w 3470 l1517 (by decide +kernel)
    have v1518 : Valid t1518 x := by
      refine push_valid 38 t1517 ⟨l1517, false⟩ x v1517 ?_
      change 0 ≤ evalLinear l1517 x
      rw [e1517]
      exact hpos 3470 (by decide)
    have e1518 : evalLinear l1518 x = signedMass w 3215 := eval_mask w 3215 l1518 (by decide +kernel)
    have v1570 : Valid t1570 x := by
      refine push_valid 38 t1518 ⟨negLinear l1518, true⟩ x v1518 ?_
      change 0 < evalLinear (negLinear l1518) x
      rw [evalLinear_neg, e1518]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e1570 : evalLinear l1570 x = signedMass w 4796 := eval_mask w 4796 l1570 (by decide +kernel)
    have v1571 : Valid t1571 x := by
      refine push_valid 38 t1570 ⟨l1570, false⟩ x v1570 ?_
      change 0 ≤ evalLinear l1570 x
      rw [e1570]
      exact hpos 4796 (by decide)
    have e1571 : evalLinear l1571 x = signedMass w 317 := eval_mask w 317 l1571 (by decide +kernel)
    have v1572 : Valid t1572 x := by
      refine push_valid 38 t1571 ⟨l1571, false⟩ x v1571 ?_
      change 0 ≤ evalLinear l1571 x
      rw [e1571]
      exact hpos 317 (by decide)
    exact solve1572 x (fun j => hw.nonneg _) (weights_mass w hw) v1572
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
