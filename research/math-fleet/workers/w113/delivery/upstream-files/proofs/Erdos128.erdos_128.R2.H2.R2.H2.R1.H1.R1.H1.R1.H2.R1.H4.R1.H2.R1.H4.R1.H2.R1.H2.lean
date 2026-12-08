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
def t1621 := AffineClosure.negative t1571 l1571
def l1621 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1622 := AffineClosure.positive t1621 l1621
def l1622 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1623 := AffineClosure.positive t1622 l1622
def l1623 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1624 := AffineClosure.positive t1623 l1623
def l1624 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1625 := AffineClosure.positive t1624 l1624
def l1625 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1626 := AffineClosure.positive t1625 l1625
def t1627 := AffineClosure.negative t1625 l1625
def t1628 := AffineClosure.negative t1624 l1624
def t1629 := AffineClosure.negative t1623 l1623
def l1629 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1630 := AffineClosure.positive t1629 l1629
def t1631 := AffineClosure.negative t1629 l1629
def t1632 := AffineClosure.negative t1622 l1622
def l1632 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,1]
def t1633 := AffineClosure.positive t1632 l1632
def l1633 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1,1]
def t1634 := AffineClosure.positive t1633 l1633
def t1635 := AffineClosure.negative t1633 l1633
def t1636 := AffineClosure.negative t1632 l1632
def t1637 := AffineClosure.negative t1621 l1621
def l1637 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1638 := AffineClosure.positive t1637 l1637
def l1638 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1639 := AffineClosure.positive t1638 l1638
def t1640 := AffineClosure.negative t1638 l1638
def l1640 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1641 := AffineClosure.positive t1640 l1640
def t1642 := AffineClosure.negative t1640 l1640
def l1642 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1643 := AffineClosure.positive t1642 l1642
def t1644 := AffineClosure.negative t1642 l1642
def l1644 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1645 := AffineClosure.positive t1644 l1644
def l1645 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1646 := AffineClosure.positive t1645 l1645
def t1647 := AffineClosure.negative t1645 l1645
def t1648 := AffineClosure.negative t1644 l1644
def t1649 := AffineClosure.negative t1637 l1637
def l1649 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1650 := AffineClosure.positive t1649 l1649
def l1650 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1651 := AffineClosure.positive t1650 l1650
def t1652 := AffineClosure.negative t1650 l1650
def l1652 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1653 := AffineClosure.positive t1652 l1652
def l1653 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1654 := AffineClosure.positive t1653 l1653
def l1654 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1655 := AffineClosure.positive t1654 l1654
def t1656 := AffineClosure.negative t1654 l1654
def t1657 := AffineClosure.negative t1653 l1653
def l1657 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1658 := AffineClosure.positive t1657 l1657
def t1659 := AffineClosure.negative t1657 l1657
def l1659 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1660 := AffineClosure.positive t1659 l1659
def t1661 := AffineClosure.negative t1659 l1659
def l1661 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1662 := AffineClosure.positive t1661 l1661
def l1662 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1663 := AffineClosure.positive t1662 l1662
def l1663 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1664 := AffineClosure.positive t1663 l1663
def t1665 := AffineClosure.negative t1663 l1663
def t1666 := AffineClosure.negative t1662 l1662
def t1667 := AffineClosure.negative t1661 l1661
def t1668 := AffineClosure.negative t1652 l1652
def l1668 : Linear 13 := ![-1,1,-1,-1,1,-1,-1,-1,1,-1,1,1,1]
def t1669 := AffineClosure.positive t1668 l1668
def l1669 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1670 := AffineClosure.positive t1669 l1669
def t1671 := AffineClosure.negative t1669 l1669
def t1672 := AffineClosure.negative t1668 l1668
def l1672 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t1673 := AffineClosure.positive t1672 l1672
def l1673 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1674 := AffineClosure.positive t1673 l1673
def t1675 := AffineClosure.negative t1673 l1673
def l1675 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1676 := AffineClosure.positive t1675 l1675
def t1677 := AffineClosure.negative t1675 l1675
def t1678 := AffineClosure.negative t1672 l1672
def t1679 := AffineClosure.negative t1649 l1649
def l1679 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1680 := AffineClosure.positive t1679 l1679
def l1680 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1681 := AffineClosure.positive t1680 l1680
def t1682 := AffineClosure.negative t1680 l1680
def l1682 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1683 := AffineClosure.positive t1682 l1682
def t1684 := AffineClosure.negative t1682 l1682
def t1685 := AffineClosure.negative t1679 l1679
def l1685 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1686 := AffineClosure.positive t1685 l1685
def l1686 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1687 := AffineClosure.positive t1686 l1686
def t1688 := AffineClosure.negative t1686 l1686
def l1688 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1689 := AffineClosure.positive t1688 l1688
def l1689 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1690 := AffineClosure.positive t1689 l1689
def t1691 := AffineClosure.negative t1689 l1689
def t1692 := AffineClosure.negative t1688 l1688
def t1693 := AffineClosure.negative t1685 l1685
def l1693 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1694 := AffineClosure.positive t1693 l1693
def t1695 := AffineClosure.negative t1693 l1693
def l1695 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t1696 := AffineClosure.positive t1695 l1695
def l1696 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1697 := AffineClosure.positive t1696 l1696
def t1698 := AffineClosure.negative t1696 l1696
def l1698 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t1699 := AffineClosure.positive t1698 l1698
def l1699 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1700 := AffineClosure.positive t1699 l1699
def t1701 := AffineClosure.negative t1699 l1699
def t1702 := AffineClosure.negative t1698 l1698
def t1703 := AffineClosure.negative t1695 l1695
def l1703 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1704 := AffineClosure.positive t1703 l1703
def t1705 := AffineClosure.negative t1703 l1703
def l1705 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1706 := AffineClosure.positive t1705 l1705
def t1707 := AffineClosure.negative t1705 l1705
def l1707 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t1708 := AffineClosure.positive t1707 l1707
def l1708 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1709 := AffineClosure.positive t1708 l1708
def t1710 := AffineClosure.negative t1708 l1708
def t1711 := AffineClosure.negative t1707 l1707
end W113Vega13.C04

namespace W113Vega13.C04.N1626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2e03b3b9b0897e1d806,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0xc8f4e35d32dbec7136e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x294df4996dfde6306e0,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1340131013006012802]⟩,⟨2,0x2275fc77d9c327a92e2,0x1000200111100,[.raw 2 0x1fff55f 14 0x12c02013601350131012e012d0a]⟩,⟨2,0x15a8da8dce37758aef20,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340131012d06]⟩,⟨2,0x2c11cef0607c950ef5a,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x5bb6b6beab78ecae284,0x1011010000121,[.raw 2 0x1d77fdd 25 0x136020f380f3505330531052e0a230220041d021c02180f15]⟩,⟨2,0x7e0b7b8dca7320e254,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201340130012806]⟩,⟨2,0x343dfb86b764f365c94,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13601350131022308012e012d012c06]⟩,⟨2,0x756ffdea4985dd79f0c,0x1000010201110,[.raw 2 0x1ff7f57 19 0x138020536052e0220021d021c021902120a0f]⟩,⟨2,0x3171cd7e78fca744ba4,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x13601350131022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1626.length) := [(0x944eed36c5fa025f22,0,39),(0x114f119b4469db7541d0,7,29),(0x2b278465fe35bc84a594,10,25),(0x6be1e5846d838c4fe2c,10,53),(0x1de1889d584e247b286c,14,35),(0x784456c30037a69a966,14,56),(0x61c7deeadf49839d784,18,18),(0x12a9bc611c631bdb28b4,18,35),(0x145c05be451bada395c,18,43),(0x15c27d7fc565075806b8,18,44),(0xbbb46a6d904150cc56e,18,52),(0x9c1109b72d65f13c756,20,46),(0x2e2a550df618f42c23e2,22,50),(0x281cf790058c1b766b4,22,53),(0x129a58f50f90cc711c38,23,36),(0x177100ff84d0ef2706be,23,56),(0x2255e505a7e58593b258,24,36),(0x224b2b2bfee2ea4b4a8e,24,40),(0x1cc647a0446b24e7e8cc,24,44),(0xcd509c59b2ad36da2,24,46),(0x11ce1624f30c290cb64,24,56),(0x4640f0e4e417b463c60,25,25),(0x227cefe24afa63436448,25,36),(0x3f1bf71b985fd6c150c,25,49),(0x2f8b5942c7bb19b8068,25,51),(0x872113b32356c7ab3d2,25,55),(0xdb113075ffcb91a76e4,26,56),(0x19c4f31bcc164f538170,28,35),(0x18875c705fe401dbcc,28,43),(0x889546aec5838498612,28,45),(0x1390078c5ff46e7264de,28,46),(0x9b5a3b71657d431b792,29,40),(0x1006d1ba380c1179ff2,29,43),(0x4e2b2086d3472b753d0,29,50),(0x1504d552498a2d83f120,29,53),(0x77405025247ec390324,29,55),(0x5b87e520f84e07f6464,31,31),(0x1064a587d8741becd1b4,31,36),(0x11b14166948872f5dd3c,31,44),(0x9a1c8998f8e4216dc7c,31,47),(0x190aa6d560a7530be2e4,31,51),(0x11703f510b61fee01834,31,54),(0x272029d12c1b9e04f8a8,32,36),(0x1b3a072377b4cf6f2860,32,45),(0x12783daf19a620f46062,32,46),(0x1042669e0348252f612,32,54),(0xe7e85c99de0dc4ba500,33,56),(0xc943b0889b2ef2bbadc,35,51),(0x907bf028451512a78fa,36,43),(0x398e1d6fbc2af62689fa,36,50),(0x87d0fc326a6e8bcc7d38,36,55),(0x9f956dfbb370f495ee,38,40),(0x2f53795dafbefeb23e,39,43),(0x5a8370a235d159129c,39,52),(0x3e61609211656df6e5e3,40,45),(0x1a8bc5a8f049fece327f,40,47),(0x15841b20236146987ed5,40,48),(0x14ba6a011ead289b32f9,40,51),(0xe83eee22c55dca90,42,43),(0x1980c020b7673af2e49,43,44),(0x295003413c54b7aaf4,43,46),(0x2acc989282bc15e6809,43,51),(0x4d28f103c13d82ea475,43,52),(0x349c8d6ba0abc2d7072,43,56),(0x147c344ceeb522642f35,44,44),(0x4e38137b64540fe755d6,44,46),(0x3a8170afaba511b470b,44,48),(0x12181c80935622259333,44,53),(0x1cc1eadd6e5c8155585,44,56),(0x4b496c31f3e1eb799df9,45,52),(0x226de9abcb615473afe5,46,48),(0x1c1d238ccec45a390ee1,46,54),(0x301283f3b66aa8d67b11,47,53),(0x3d0702f758bfeb781d0,48,55),(0x745d8299228110572ff,49,50),(0xa52b8b112d7c169b145a,50,51),(0xf8836e43e775fb1f5e,50,56),(0x43360a5963846a71b3b,52,56),(0xa9c8c831c8899602c5b,53,54),(0x24910153b2d589fc3458,53,55),(0x129f109db46f6c9fdd92,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1626

namespace W113Vega13.C04.N1627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3976f43,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x2440b9a8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xc622f68,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340131012d06]⟩,⟨2,0x1c9ad12,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1340131012806013002]⟩,⟨2,0x1eae79,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13601350131022308012e012d012c06]⟩,⟨2,0x256c8b5,0x1011010100120,[.raw 2 0x1d777df 22 0x4b374b334b314b2e072b01290126281601af11013502]⟩,⟨2,0x3214d6d,0x100101011021,[.raw 2 0x37ddd7d 22 0x135024b374b334b314b2e072b01290126281601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1627.length) := [(0xca79d,0,0),(0x194fc6,0,1),(0x194ed0,0,2),(0x1949ce,0,3),(0x1948f6,0,4),(0x194e64,0,5),(0x194e38,0,6),(0x194e30,0,7),(0x194e37,0,8),(0x194ac2,0,9),(0x19498c,0,10),(0x194c06,0,11),(0x195048,0,12),(0xca65c,1,1),(0x194b36,1,2),(0x194e00,1,3),(0x195004,1,4),(0x194ecc,1,5),(0x194cbc,1,6),(0x194bfc,1,7),(0x194e13,1,8),(0x194c8a,1,9),(0x194ace,1,10),(0x194ce2,1,11),(0x194b82,1,12),(0xca6d5,2,2),(0x194ba4,2,3),(0x194e6c,2,4),(0x194ba4,2,5),(0x194c81,2,6),(0x194e82,2,7),(0x194bb9,2,8),(0x194d53,2,9),(0x194f6e,2,10),(0x194c72,2,11),(0x194fee,2,12),(0xca4df,3,3),(0x194d3e,3,4),(0x194ea8,3,5),(0x1950d1,3,6),(0x194c52,3,7),(0x194d05,3,8),(0x194edf,3,9),(0x194bd6,3,10),(0x194ec8,3,11),(0x194bf0,3,12),(0x2e529ca9,3,46),(0xca76f,4,4),(0x194cdd,4,5),(0x194cf1,4,6),(0x194a0a,4,7),(0x194cf8,4,8),(0x194f4f,4,9),(0x194df4,4,10),(0x194fa6,4,11),(0x1947be,4,12),(0xca81f,5,5),(0x194e08,5,6),(0x194c8e,5,7),(0x194fe6,5,8),(0x194b4d,5,9),(0x1948fa,5,10),(0x194cb1,5,11),(0x194bc6,5,12),(0xca790,6,6),(0x194fa0,6,7),(0x194eb7,6,8),(0x194c6f,6,9),(0x194bc5,6,10),(0x194b15,6,11),(0x194e94,6,12),(0xfb7153c,6,51),(0xca7f5,7,7),(0x194cab,7,8),(0x194ca2,7,9),(0x1a59a239c,7,10),(0x194ce0,7,11),(0x1951f4,7,12),(0x3bd23343,7,44),(0xca709,8,8),(0x194c90,8,9),(0x1949cf,8,10),(0x194d00,8,11),(0x194cfd,8,12),(0xca803,9,9),(0x1951f7,9,10),(0x194f47,9,11),(0x194b1e,9,12),(0xcab0f,10,10),(0x19511e,10,11),(0x194dc4,10,12),(0x63d4ac2,10,25),(0x1d095b9a1,10,46),(0x200c625d,10,50),(0x4edfa2b,10,52),(0x1939b148a,10,53),(0xca70b,11,11),(0x194b6a,11,12),(0xff12a6,11,43),(0xcaade,12,12),(0x16f4924,13,43),(0x7348192,13,45),(0xc133e34,14,35),(0x35d9a2d,14,43),(0x1a1a3a7,15,43),(0x324c185,16,43),(0x124d99b3,22,35),(0x21e37d,22,43),(0x19eca5f8,22,50),(0x57a6210,22,53),(0x5da8e00,23,44),(0xc20694a,25,44),(0x4d207e9,25,51),(0xa9298fc,25,55),(0x7a6789,28,43),(0x998f2e6,29,45),(0xa254aaf,29,53),(0x16a2900b,31,51),(0x1ef7c131,32,34),(0x4a0f8a5,32,35),(0x638407b,32,36),(0x7120d6,32,43),(0x1b2f2536,32,45),(0xfdb81b72,34,40),(0x375acca8,35,35),(0x4c3f5c,35,43),(0x91a7d58,35,45),(0x29bcef3e,35,46),(0x151863bf,35,50),(0x94252f2e,35,51),(0x252098fc,35,52),(0x3db82a64,35,54),(0x262feaeb,35,55),(0x7c74e259,35,56),(0xad9477f5,36,40),(0x25769081,36,46),(0x115f3404a,36,50),(0x5076d018,36,53),(0x26c97d83,36,56),(0x1b73c,39,43),(0x288678f6,40,48),(0xe13ef2e4,40,51),(0x535f2941,40,53),(0x63dd698e,40,55),(0xdc0093,43,45),(0x17f715d,43,46),(0x15e002b,43,52),(0x1d35c16,44,44),(0x22bb3cb1,44,50),(0x8b8971,44,52),(0xe40820c,44,53),(0x1bd9b2f,45,45),(0x1ba1555,45,46),(0x14c1bfc6,45,52),(0xd69b690,45,53),(0x41bc1be8,45,55),(0x928494,45,56),(0x55e5a077,50,51),(0x2be1046c,51,54),(0x112ddf4d,51,56),(0x7ac992e,52,52),(0x1a1f63be,54,55),(0x2574612,55,55),(0xa2f7ce2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72aa5b,![2,2,-2,-2,4,0,3,-4,-3,0,-2,0,0]),(0x31105,![23,-2,9,40,14,4,-20,-3,-11,-3,-5,-14,0]),(0x11c7b2,![0,7,2,7,-2,-11,29,33,-3,-6,-5,-40,25]),(0x6ad8d,![15,30,-35,-1,23,25,12,-11,18,-4,-40,-22,-33]),(0xe9bca,![30,-1,4,-14,-23,-1,0,21,3,-16,-8,-19,40]),(0x7127a,![11,15,-8,3,14,-14,10,23,-3,-5,10,-40,15]),(0x29ed6f,![6,10,-14,15,23,8,10,-27,-2,7,-40,-10,-2]),(0x2c3c3a,![4,9,-6,-8,-1,2,1,31,4,4,-1,-40,17]),(0x1abc9c,![9,1,-5,8,-12,25,7,-4,15,-20,-40,-1,-1]),(0x6060d,![6,-5,14,40,-6,-11,-21,11,20,-14,13,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t1627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1627

namespace W113Vega13.C04.N1628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x64ec4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,11686,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x44815,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340133012806]⟩,⟨2,8132,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201340131012806]⟩,⟨2,84754,0x110101000210,[.raw 2 0x35ddff7 12 0x137020a0401340132012806]⟩,⟨2,74958,0x1001010111201,[.raw 2 0x1f7757d 12 0x13401320128060137020a04]⟩,⟨2,34752,0x1011010100120,[.raw 2 0x1d777df 12 0x13601310130022308013502]⟩,⟨2,10475,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13601350131022308012e012d012c06]⟩,⟨2,81268,0x100101011021,[.raw 2 0x37ddd7d 12 0x13502013601310130022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1628.length) := [(8670,0,0),(16148,0,1),(15169,0,2),(16184,0,3),(16203,0,4),(15795,0,5),(14160,0,6),(16056,0,7),(15760,0,8),(16120,0,9),(14963,0,10),(14672,0,11),(15797,0,12),(7959,1,1),(15595,1,2),(15864,1,3),(15619,1,4),(15610,1,5),(15446,1,6),(16006,1,7),(15684,1,8),(15591,1,9),(15501,1,10),(15012,1,11),(15769,1,12),(7822,2,2),(15439,2,3),(15821,2,4),(15468,2,5),(15888,2,6),(15337,2,7),(15555,2,8),(15524,2,9),(15934,2,10),(16128,2,11),(15386,2,12),(7921,3,3),(15926,3,4),(15706,3,5),(15143,3,6),(15814,3,7),(15722,3,8),(15728,3,9),(15421,3,10),(15179,3,11),(15647,3,12),(0x86e98,3,46),(0x18d7f3,3,53),(7574,4,4),(15815,4,5),(15285,4,6),(16045,4,7),(15804,4,8),(15744,4,9),(15343,4,10),(15134,4,11),(15834,4,12),(7931,5,5),(15448,5,6),(15792,5,7),(15818,5,8),(15658,5,9),(15828,5,10),(15341,5,11),(15320,5,12),(8678,6,6),(15590,6,7),(15440,6,8),(15016,6,9),(16168,6,10),(15875,6,11),(15869,6,12),(0x311c36,6,36),(8071,7,7),(15755,7,8),(15440,7,9),(15693,7,10),(14568,7,11),(15653,7,12),(0x46a44,7,22),(0x24f582,7,44),(0x102545,7,51),(7911,8,8),(15601,8,9),(15793,8,10),(15329,8,11),(15290,8,12),(8010,9,9),(15284,9,10),(15945,9,11),(15714,9,12),(8083,10,10),(15558,10,11),(15142,10,12),(0x2c814b,10,46),(0xca721,10,48),(96147,10,50),(0x10a0aa,10,52),(0x1031c1,10,53),(0xd96a3,10,55),(8803,11,11),(15691,11,12),(8259,12,12),(0x3d569,13,45),(0x360f5,18,35),(17054,18,43),(0x6ba82,19,35),(0x194d4,21,35),(34637,22,25),(89233,22,35),(10671,22,43),(23285,22,46),(0xd7ac8,22,50),(69351,23,36),(42569,25,35),(62275,25,51),(7113,28,43),(0x1a791,28,48),(0x84520,29,35),(0x42594,29,50),(0x7beae,29,53),(0x4841b,31,36),(12413,31,43),(30546,31,44),(0x2ff9f,31,51),(0x123216,32,34),(93340,32,44),(0xa69bb,32,45),(17585,32,51),(0x325b8d,34,40),(0x885ff,34,50),(47899,35,43),(0xc28b6,35,45),(0x12172a,35,51),(0x1dd48d,35,52),(53919,35,53),(0xb48bc,35,54),(0x144784,35,55),(0x1d6c84,36,40),(1389,36,43),(0x2891ce,36,50),(0xb8f9d,36,54),(0x65da1,36,55),(0x2dbc92,40,51),(0xd5f71,40,53),(79383,43,44),(33995,43,45),(39274,43,46),(0x22454,43,51),(91687,43,52),(24603,43,55),(0xaeb06,44,44),(0xa3453,44,46),(0x9bf24,44,50),(0x186a2f,44,53),(0x15e417,44,55),(93975,45,45),(0x53855,45,48),(0xa0671,45,52),(0x4f34f,46,52),(0xa029e,46,55),(0xa25a2,48,55),(0xcc571,50,51),(85532,51,55),(0xc31cd,52,54),(0x64882,52,55),(0xc26bd,54,55),(0x5f9c1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43192,![1,-1,0,0,0,-1,-3,-2,-1,2,-2,4,1]),(733,![13,-6,4,0,-2,-7,-31,-24,-7,22,-20,40,5]),(1636,![2,9,-5,0,2,-16,16,4,-16,-2,-20,-3,40]),(793,![4,-9,21,5,-40,6,-2,12,6,1,-7,-5,7]),(2129,![40,13,-11,15,12,6,-32,16,6,7,-12,-32,1])]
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
theorem conclusion : AffineWireTree.Solves t1628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1628

namespace W113Vega13.C04.N1630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1473c733,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x19410aae,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x18c48e8,0x2110010001110,[.raw 2 0x35f7f57 10 0x1370201340131012806]⟩,⟨2,0x376e59e,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5340531052e021d021a041602150f0f013602]⟩,⟨2,0x8e2c998,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340133012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1630.length) := [(0x8b46f,0,0),(0x116ab5,0,1),(0x117709,0,2),(0x11782b,0,3),(0x116ae1,0,4),(0x1175d7,0,5),(0x1172a2,0,6),(0x1176d1,0,7),(0x117115,0,8),(0x117066,0,9),(0x1214139d5,0,10),(0x116f9d,0,11),(0x116e17,0,12),(0x2bd51269,0,51),(0x8b72e,1,1),(0x117606,1,2),(0x11755a,1,3),(0x116ddf,1,4),(0x1171e4,1,5),(0x117166,1,6),(0x1176c4,1,7),(0x1172b2,1,8),(0x117124,1,9),(0x117022,1,10),(0x116d07,1,11),(0x116e6a,1,12),(0x8b602,2,2),(0x116ae6,2,3),(0x1174f3,2,4),(0x116d73,2,5),(0x116fa6,2,6),(0x116a5f,2,7),(0x116f53,2,8),(0x1170d6,2,9),(0x117069,2,10),(0x11728d,2,11),(0x117249,2,12),(0x8b4b2,3,3),(0x117530,3,4),(0x116d37,3,5),(0x116fe7,3,6),(0x116b8f,3,7),(0x117141,3,8),(0x11706f,3,9),(0x11718d,3,10),(0x11728e,3,11),(0x117261,3,12),(0x2cf98a92,3,46),(0x8b770,4,4),(0x11708e,4,5),(0x117187,4,6),(0x117a48,4,7),(0x1174d0,4,8),(0x117205,4,9),(0xb47ddb14,4,10),(0x116b32,4,11),(0x116fac,4,12),(0x8b967,5,5),(0x1170d3,5,6),(0x116852,5,7),(0x116d0e,5,8),(0x116f26,5,9),(0x11711a,5,10),(0x117708,5,11),(0x117142,5,12),(0x8b7ae,6,6),(0x116d31,6,7),(0x116f7a,6,8),(0x117109,6,9),(0x117100,6,10),(0x117393,6,11),(0x117103,6,12),(0x8b79e,7,7),(0x11731f,7,8),(0x1173ad,7,9),(0x253f855ef,7,10),(0x116eb2,7,11),(0x11749e,7,12),(0x248ea72b,7,36),(0x8b8d9,8,8),(0x1172c5,8,9),(0x1170b8,8,10),(0x116de7,8,11),(0x11733a,8,12),(0x8b87d,9,9),(0x117121,9,10),(0x116e2a,9,11),(0x117156,9,12),(0x8b83d,10,10),(0x11709a,10,11),(0x11719d,10,12),(0x31a93fd8,10,29),(0xbc2d6127,10,34),(0xc2b776,10,43),(0x12e9e8055,10,45),(0x1af622c86,10,46),(0x1f9a00b9,10,48),(0x4939d444,10,50),(0x3c9d9e5b,10,52),(0x1f5ebc42,10,53),(0x8ba38,11,11),(0x116faa,11,12),(0x8b76f,12,12),(0xcd59882,13,22),(0x8668e1,13,49),(0x3e6691b,14,43),(0xe6a080d,14,54),(0x36e5b87,15,43),(0x32ec444,16,43),(0x2652272,18,40),(0xf4089b3,20,40),(0xafe86bf,22,23),(0x203adc5,22,25),(0x73ce472,22,31),(0xe59df1,22,33),(0x1cc4b2b8,22,50),(0x14793b6b,23,36),(0x3ee99e21,24,36),(0xb188aaa,24,40),(0x125c46b,25,25),(0x71f7fc9,25,36),(0x388cfb6,25,49),(0x281a3824,28,54),(0x1e0ae15,29,29),(0x22d2719,29,32),(0x7430533,29,35),(0xf5fc590,29,40),(0x2b400ee,29,43),(0xbd0570e,29,45),(0x9f3cb2,29,52),(0x10898b47,29,54),(0x8a29ec6,31,44),(0x5ba18fd,31,49),(0xdfbcc5,31,54),(0x8fedcdc,32,45),(0x283e271,32,54),(0xa670578,33,45),(0x43009bf6,34,40),(0x29dc90c,34,43),(0x4bc9e92,35,43),(0xe5888c7,35,44),(0x24e5f079,35,48),(0x473681c9,36,44),(0x363825e8,36,50),(0x2cc35000,36,52),(0x8164d22,40,46),(0xba6a62e,40,49),(0x24fcf6c1,40,51),(0x650cf12c,40,52),(0x3b438ae9,40,55),(0x5b1f4,43,43),(0x268d1af,43,44),(0xe60ff4,43,46),(0x3eb5442,43,51),(0x557fbc2,43,52),(0x2e07e5c,43,55),(0x57514a0,44,45),(0xe661a70,44,54),(0xc02e8bf,45,46),(0x23a5ff38,45,52),(0x898f5e2,46,54),(0x36ea6eac,49,50),(0xad678d4,49,53),(0x1da38b6d,50,51),(0x1bedb,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23f3c24,![1,-1,1,0,-2,1,-3,-3,0,1,0,4,-2]),(0x11f81c,![9,-14,7,1,-22,14,-33,-33,3,12,0,40,-18]),(0x2b51d,![31,25,-23,-10,40,-25,-18,-35,-15,5,0,5,31]),(0xa1f13a,![1,-2,2,1,-4,1,2,-3,-1,-1,-1,2,1]),(0x529bf31,![1,1,0,-1,-2,0,2,3,1,-1,-2,-4,4]),(0x42eea,![11,9,-4,-5,-16,0,22,31,5,-8,-19,-40,38]),(0xf4616,![26,4,-7,-40,-1,-3,7,-9,23,-19,13,1,-11]),(0x6f203,![6,-14,4,-2,-30,35,7,-39,-23,-15,0,40,-13]),(0x276ba,![40,30,-35,-40,26,-21,-7,-35,-5,2,0,14,9])]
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
theorem conclusion : AffineWireTree.Solves t1630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1630

namespace W113Vega13.C04.N1631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,27074,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x23147,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x296c9,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020136020904]⟩,⟨2,67899,0x1110010001112,[.raw 2 0x15f7f57 10 0x134012d012c06013702]⟩,⟨2,56290,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0219370a3414320f2e1e2d012b0420041f041d0e0e020d3717]⟩,⟨2,0x42546,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340133012806]⟩,⟨2,38516,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201370134012f06]⟩,⟨2,0x1e321,0x1011010201110,[.raw 2 0x1d77f57 27 0x193619331932012b022016160c14020d280a501301370136013406]⟩,⟨2,0x18c76,0x100101210001,[.raw 2 0x37dddfd 27 0x1370136013406193619331932012b022016160c14020d280a5013]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1631.length) := [(1885,0,0),(2965,0,1),(3436,0,2),(2983,0,3),(2469,0,4),(2718,0,5),(2913,0,6),(2504,0,7),(2656,0,8),(2472,0,9),(2164,0,10),(3439,0,11),(3528,0,12),(0xb24ea,0,51),(1947,1,1),(2627,1,2),(2816,1,3),(3650,1,4),(2423,1,5),(2898,1,6),(3335,1,7),(2959,1,8),(3207,1,9),(2807,1,10),(2272,1,11),(3113,1,12),(1687,2,2),(2777,2,3),(2253,2,4),(3047,2,5),(3057,2,6),(2710,2,7),(2831,2,8),(2706,2,9),(3271,2,10),(3471,2,11),(2826,2,12),(1587,3,3),(3132,3,4),(2978,3,5),(2818,3,6),(2861,3,7),(2974,3,8),(3167,3,9),(2728,3,10),(3112,3,11),(3009,3,12),(2017,4,4),(2659,4,5),(2726,4,6),(3308,4,7),(3122,4,8),(3554,4,9),(2629,4,10),(2234,4,11),(3017,4,12),(1677,5,5),(2955,5,6),(2842,5,7),(3029,5,8),(3025,5,9),(3376,5,10),(3281,5,11),(2598,5,12),(1754,6,6),(3416,6,7),(3033,6,8),(2259,6,9),(3347,6,10),(2564,6,11),(3307,6,12),(1855,7,7),(3190,7,8),(2663,7,9),(3390,7,10),(2074,7,11),(3150,7,12),(0xc5d75,7,22),(0x102f39,7,36),(1547,8,8),(2933,8,9),(3192,8,10),(2687,8,11),(2899,8,12),(1950,9,9),(2633,9,10),(3049,9,11),(2451,9,12),(2004,10,10),(2514,10,11),(2460,10,12),(0x84cd3,10,25),(0x2a541c,10,34),(0x2b1fc,10,35),(0x5bc879,10,36),(0x38096b,10,45),(0x51b41b,10,48),(2040,11,11),(2785,11,12),(1889,12,12),(0x8bab7,13,35),(233,14,43),(0x203fc,14,54),(13442,15,43),(15496,16,43),(5559,18,43),(0x77be8,18,54),(4237,20,43),(2063,22,22),(68800,22,25),(5983,22,48),(0xa00c5,22,50),(0x1c136c,24,36),(3017,24,43),(15694,25,29),(0x360e2,25,44),(40230,25,52),(81951,25,53),(8718,27,43),(73194,28,48),(71298,28,54),(0x5119e,29,35),(9858,29,43),(65334,29,53),(0x46ae5,29,54),(0x288d3,29,55),(94575,31,36),(468,31,48),(92249,31,51),(8288,31,52),(0x7e464,31,54),(0x2b55a,33,34),(0x683e5,34,44),(0x278f48,34,55),(0x144ba2,35,44),(0x89f9a,35,45),(0x528b5,35,52),(77097,36,43),(0x1f96f6,36,45),(0x281958,36,50),(0x2f413e,36,52),(0x2da6f8,36,55),(3666,39,43),(4948,42,52),(3993,43,46),(45468,43,51),(56514,43,52),(0x91aae,44,44),(0x83e6f,44,46),(0x11dc7a,44,48),(0x7a848,44,54),(0x1eadc,45,45),(0x7742d,45,46),(0x32014,45,48),(0x28764,45,51),(0xd46cb,45,52),(0x1ab43,46,51),(89383,46,52),(0x8ec42,46,54),(0x1b4614,50,51),(0x8d1fb,51,52),(0x162a30,51,55),(0x53444,52,52),(0x1910b,52,54),(59542,53,53),(0x245ab,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6939,![0,2,-2,0,4,-1,-1,3,0,-1,2,-3,-1]),(24678,![1,-1,1,0,-1,3,0,-1,1,-2,4,0,-3]),(1104,![24,-26,20,2,-31,9,-7,-29,-10,-6,-12,40,-2]),(47955,![3,1,0,0,0,-2,2,1,0,-3,-2,-1,4]),(1399,![32,8,-3,-1,-2,-19,19,10,-4,-30,-20,-8,40]),(32096,![1,2,-2,1,3,-1,-3,-2,-1,3,-4,1,0]),(607,![11,16,-17,12,28,-13,-27,-16,-6,32,-40,9,5])]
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
theorem conclusion : AffineWireTree.Solves t1631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1631

namespace W113Vega13.C04.N1634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x339e91be87af7479f388,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x245b7ba8c46aa3745970,0x1110210000110,[.raw 2 0x15f7fd7 41 0x1fa3601fa3504bf3402f73303db30192e01fa2c012b062905ee24642201821d01821808e51b012802]⟩,⟨2,0x24914480450a7a04c8d0,0x2110010001111,[.raw 2 0x35f7f55 10 0x134012d012c06013102]⟩,⟨2,0x692bbdc77544b9e3c820,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340133012806]⟩,⟨2,0x1117f9fb661f0eeda920,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02642e01c82d032b042a0429192801fa230a1d141c1e1902ac15]⟩,⟨2,0x2a0e2d69b20c1b7fea38,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x53705360534052d0a2c05280a23041d06190f13012e012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1634.length) := [(0x919c6789e0622b50e938,4,48),(0x4e17f9be9b05b156ce10,7,22),(0x71692238e309ef6e3d60,7,25),(0xe60dcb88eaf1babe6880,10,25),(0x741b89f75c5d0bab3468,10,48),(0x1247e0ef3e92be562660,11,18),(0x12a3570b92fd82c624788,13,45),(0x50f900b6d1946e795d8,13,52),(0x2f0ea6f7f6e5595fd4a,14,43),(0x35d187d4405a5b3a558,14,45),(0x1d699aefc6ced7a68960,14,55),(0x2c3ce0b2ecf8b04af14,17,55),(0x15f5d0df2013a13a5f30,18,18),(0xb95629cc58429ae848c0,18,35),(0x8183664d6ca32600458,18,43),(0x49e9e26ec567f57605a0,18,45),(0x3d46ac9a40aae7385214,18,55),(0x1210bc12e2433ff13b4,19,43),(0x4c5db87a527eef742280,19,52),(0x4df6611bac32d08424c8,20,50),(0xb411f82149f91121c8,21,43),(0x3b4485bc32c55c5208f8,21,45),(0x3ebef72101993c551f8,22,43),(0x101a4f3f7361afde1e98,22,45),(0x4756bc1e1923fda11488,22,48),(0x24162b93cf47ba3b4758,23,40),(0x13d3d13b2207c8b9902a0,24,36),(0x189b466a9be1ca15bf60,24,40),(0x32d8b854c0314c585cb8,24,44),(0x3972b5213cbd74979050,25,25),(0xdcc5d0c1fa448188180,25,31),(0xf2265808ce2ad27b9450,25,36),(0x17b4d4f73ca8f4da0328,25,44),(0x172c9e90e3ca50eb20a0,25,52),(0x9b55098d6ca0fc33f1d0,25,53),(0x12368e4d572eafb21548,26,45),(0x1b98992e97211dea294,26,55),(0xb74a74ee5e64a717fa0,28,29),(0xaaa79dfea9614d586000,28,34),(0xdbd7b58b8f9f982398,28,45),(0x124d5b1eb2d595239190,29,32),(0x9202df5e18cf3613e2a0,29,34),(0x7e88b9b6e270d00dc960,29,35),(0x88b227a8cca4cacee2e8,29,40),(0x125b1cf3f3d1e87bb110,29,46),(0x40a07e82f2348abebed0,31,36),(0x68b0d17d65663e6df2f0,31,53),(0x508ae68c61bf0498ea90,31,55),(0x1143fd1c879a503d9600,32,34),(0xb2c309b34ccd2c6f8e88,32,45),(0x4322b677ff502f8b64c0,32,46),(0xb9e5b5678b177f83bb0,32,54),(0x5bb6634d342034eacea0,33,34),(0x158806cd6bb5a3ab0c5d0,33,36),(0x3079908f31b9f0ac1ac,33,43),(0x34c963bfdacee464aff0,33,45),(0x31fce25ae203165c1680,33,51),(0x7620aa0189a178d46cd8,34,50),(0x1f5522c5cb6cab7fb80,35,42),(0xfed38332e77481247578,35,52),(0x3ad333a79c8d6a436c78,35,54),(0xbeb51c15d3d338f07a78,35,55),(0x18b9cb9574260f7b8bc10,36,50),(0xd10d45cc2364e202da4,39,40),(0xbf993b61e51aba7545,39,43),(0x53f88419784353990c34,40,54),(0x4c530ce7a1f32cb905,41,43),(0xa0be30a617cdfa56048,41,44),(0x4433b4395b87c7c9170,41,52),(0x1027d80ec1a7c15d93,42,43),(0x2f87cd33b9065503300,43,45),(0xdeb3663b1d115eb1493,43,51),(0xdfd4be8e4e8f0431108,43,52),(0xa3e94aae86ba3ef6774,43,54),(0x3309021cd2ab5cf83bf0,44,51),(0x35e1ec8dc6139dba4164,45,55),(0x378c4001428c14ac7820,46,46),(0x15547abdcd76dd144a380,46,48),(0x145d4f2a5e96277e456d4,46,55),(0x47ac5db95830d38d7f40,48,48),(0x4efdd69cf51bbf835488,48,53),(0xf630c78621a76c1fe0dc,50,51),(0x18aebcfa964b763462506,50,55),(0x826ae1b29a50bb2015fc,51,52),(0x7af3f9be1615f3807c44,52,52),(0xa47814064deb5994e048,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1634

namespace W113Vega13.C04.N1635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x81e7c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,35663,0x1110010200110,[.raw 2 0x15f7fd7 34 0x1936193505ee3405d53303db2e03c22c1f2b152910822301d210780f108217012802]⟩,⟨2,34186,0x2110010001111,[.raw 2 0x35f7f55 10 0x134012d012c06013102]⟩,⟨2,0x4cd75,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340133012806]⟩,⟨2,42482,0x1011010201100,[.raw 2 0x1d77f5f 32 0x135012d012c062d371436012b14285a240182232822101d021c021308125a17]⟩,⟨2,35490,0x100101211011,[.raw 2 0x37ddd75 29 0x14370530052f232d1e2c012b05283c2446230a22081d0a122d19013502]⟩,⟨2,5347,0x100101210011,[.raw 2 0x37dddf5 32 0x2d371436012b14285a240182232822101d021c021308125a170135012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1635.length) := [(2123,0,0),(3171,0,1),(4438,0,2),(4432,0,3),(3950,0,4),(4026,0,5),(3795,0,6),(5111,0,7),(4764,0,8),(4529,0,9),(5602,0,10),(4299,0,11),(4597,0,12),(0xcf50f,0,45),(1935,1,1),(5049,1,2),(4443,1,3),(3537,1,4),(4465,1,5),(3836,1,6),(4728,1,7),(4395,1,8),(5050,1,9),(5271,1,10),(4394,1,11),(4334,1,12),(2158,2,2),(4422,2,3),(4173,2,4),(4363,2,5),(4806,2,6),(4211,2,7),(4635,2,8),(3514,2,9),(3883,2,10),(4782,2,11),(4677,2,12),(2131,3,3),(4416,3,4),(4246,3,5),(4280,3,6),(4245,3,7),(4259,3,8),(4255,3,9),(4267,3,10),(4266,3,11),(4232,3,12),(0x78067,3,31),(0x3e3b6c,3,34),(1234,3,43),(0x22ce0,3,46),(0x23f814,3,50),(0x784ff,3,55),(2131,4,4),(4334,4,5),(4098,4,6),(4895,4,7),(3925,4,8),(5330,4,9),(4686,4,10),(3974,4,11),(4834,4,12),(2270,5,5),(4309,5,6),(4416,5,7),(4115,5,8),(5150,5,9),(4121,5,10),(3447,5,11),(3993,5,12),(1881,6,6),(4360,6,7),(4148,6,8),(4988,6,9),(4973,6,10),(4282,6,11),(3997,6,12),(1871,7,7),(4504,7,8),(3248,7,9),(4222,7,10),(4772,7,11),(3546,7,12),(2760,8,8),(3645,8,9),(4962,8,10),(3870,8,11),(3581,8,12),(2407,9,9),(2905,9,10),(4178,9,11),(3409,9,12),(1782,10,10),(4134,10,11),(4314,10,12),(0xab6b7,10,24),(0x1d1e5,10,34),(0x22eec3,10,46),(2309,11,11),(5987,11,12),(67614,11,43),(2251,12,12),(28768,15,43),(0x36d1a,15,45),(0x21bed,17,35),(22417,17,43),(82269,22,31),(17,22,32),(0x48186,22,35),(18022,22,46),(0x1a757,22,50),(0x63ee5,22,55),(0x4a78a,24,44),(45230,25,44),(0x2c7ca,26,45),(0x1da67,28,45),(0x19bcdf,29,35),(0xbe4d0,29,48),(0x8549b,29,55),(69762,30,44),(0x12b4ed,31,36),(0x648cb,31,51),(37544,31,53),(0x2fac2,32,34),(1303,32,35),(0x15c185,32,36),(3138,32,43),(0x8b42d,32,45),(65716,32,51),(0x5c217,33,45),(0x48f395,34,40),(0x1d031c,34,44),(67331,35,38),(15721,35,43),(0x1c7bb,35,44),(0x1fbe47,35,45),(0x448e5,35,48),(0x1b9d12,35,50),(0x14daf5,35,51),(0x291b6c,35,52),(0x3342cc,35,53),(0x1cc7df,36,40),(0x1f7019,36,46),(0x717eb8,36,50),(0x1c1389,36,52),(4308,39,43),(0x132df9,40,44),(0x3f901,40,48),(0x2fd201,40,51),(3021,43,46),(8742,43,48),(30359,43,51),(0x2cb7c,43,52),(27288,43,53),(0xa95fe,44,54),(0x10792b,44,55),(66296,45,48),(0x5c083,45,50),(0x63ba1,45,52),(0x1185e6,48,53),(0xf816b,50,51),(0xae778,50,53),(0x75085,51,55),(0xbf560,52,53),(0x1a501,52,54),(0xbcf2b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44052,![0,2,-1,0,3,-1,0,3,0,-1,2,-4,0]),(21,![18,-3,8,0,-11,-12,-4,0,37,-40,23,16,-11]),(1863,![13,10,-8,0,2,3,3,23,7,-2,-3,-40,0]),(112,![15,-5,4,0,3,16,-35,-7,14,8,23,-1,-40]),(3223,![1,-2,1,0,-1,0,-3,-2,0,1,0,4,-2]),(443,![0,6,-11,0,3,19,9,-15,19,11,-6,-16,-40]),(2821,![14,20,-15,0,3,-2,17,23,-2,2,-27,-40,26]),(39620,![1,-1,1,0,-4,0,1,1,0,-3,-2,3,3]),(1990,![35,27,-28,0,28,17,26,-39,17,-40,-32,21,-37])]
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
theorem conclusion : AffineWireTree.Solves t1635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1635

namespace W113Vega13.C04.N1636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9f98a6010dd41dc6,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402012f02]⟩,⟨2,0x17b76ce03bc14fd4e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x2bffc3cb71b5765c,0x2110010001111,[.raw 2 0x35f7f55 10 0x134012d012c06013102]⟩,⟨2,0x48cb0404fdcd82fe,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1340131013006012802]⟩,⟨2,0x1ab0ed1437206c27c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201340131012d06]⟩,⟨2,0x5af9b0fba702a3c0,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201340131012806]⟩,⟨2,0x1a4707c8269e49de,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1340131012806013002]⟩,⟨2,0xca7aa279902131ca,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201340130012806]⟩,⟨2,0xa9ca5ef8546cd66,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1636.length) := [(0x38ff4e98caaac17c,0,45),(0x4e9d634ec76aaff44,3,18),(0x96b9af4b2fb2fca8,7,53),(0x246f5920f772be894,11,22),(0xfe24bd2c99a25b844,11,29),(0x16b0416587102a5314,11,35),(0x19fc8293a5cd8fe8d8,11,44),(0x5df644e50bf1f5502,11,53),(0x1c4b365fe2457e05c,13,36),(0x4c277b1ca49f900c,13,43),(0x7bae735e705e4964,13,44),(0x605464e1513ee2380,13,51),(0x1025542269d931184,13,54),(0x3f62c8efb9141a018,15,36),(0x23b3731a026d692c,16,43),(0x2545a42917a41920,16,54),(0x37c696d3e26f35c4,18,29),(0x71dd565bb261db7bc,18,35),(0x16346e6a2fd985e22,18,44),(0x19cd0c3e22c6ea118,20,54),(0x71875252c97825dc,22,25),(0x5f2081e37bfe1630,22,50),(0x46db5d8ed135e87a0,23,51),(0xcf25eed174e1138d8,24,36),(0x730713010d4ac2c,24,43),(0x6a988ffd753a00128,24,44),(0x336929224b04e97c8,25,36),(0x11e83ab7915750260,25,40),(0x479e2698038691b44,25,44),(0x15dc3270c75bbdf6c,25,49),(0x50964c008cf68c65c,25,54),(0xe6d5ed4396103e0,28,46),(0xfe45cfbe10654e3c,28,48),(0x2c7963c57eb170900,29,35),(0x227b238702018e3c8,29,40),(0x1918324dcb3aee,29,43),(0x2ba5c971f1d380b48,29,44),(0x3dee55e4f26092e96,29,46),(0x41f0d93d7e0f80c6,29,48),(0x17340dee7ea6897a8,29,54),(0x8104015cc8faa16c,31,35),(0x8fc87e9170db2d4ec,31,36),(0x2bb36b75884a1c06,31,43),(0x1e1c8976befed5b54,31,51),(0x950f628e05714a7c,32,34),(0xd4b7dcc41dec4186,32,44),(0x2c41a8af46b20050,32,45),(0x1875f935c5ca239fe,32,48),(0x854c2d6e129c81f8,32,51),(0x181af9d322640100,32,52),(0xdb5893a474679bb2,32,53),(0x48ae6668e45cfae68,33,36),(0x3885aedc73bbecacc,33,45),(0x3183c30195dadd48e,33,54),(0x90e36609a21558b4c,35,46),(0xd3fa96ca5e474bcd2,35,48),(0xf6cf372022f14506a,35,52),(0x9dc913b9d19af0e7e,36,46),(0x120003d59244feeacc,36,54),(0x37fa1feffb60d58,38,43),(0x538b2e447da28c0,39,43),(0x16e893c9c867ef38,40,45),(0x345932bf2f3708738,40,47),(0x6a317db9eecc9257f,40,51),(0x4cd872ea462a196,41,43),(0x378b3848562a162,43,43),(0x553266467cd6fe1f,43,44),(0x334ef4953c4de55c,43,51),(0x1d91197b34d968a0,43,52),(0xab233dfc15369cb31,44,46),(0x11d7065eb336500852,45,46),(0x1238bbfe3fb143d41f,45,50),(0x2f552f1e800bd07f7,45,54),(0x89f9e06e6b448fa11,46,53),(0x156245e3bee597ef6,47,54),(0x4de4548adce2b8c1,48,53),(0x1a0186d435f41dc9f,48,54),(0xb90cb22f28ad64d2,50,51),(0xc2abf71af45334954,50,53),(0x1358b8bd793a520cc,51,54),(0xf9530a6d6cc2076e,52,52),(0x1c05b34064571fa7e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1636

namespace W113Vega13.C04.N1639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,20147,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1350224020b06013402]⟩,⟨2,0x85467,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,64229,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,27771,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,19429,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020134020b04]⟩,⟨2,0x296bf,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩,⟨2,10648,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020004012c02]⟩,⟨2,84577,0x110100001120,[.raw 2 0x35dff5f 24 0x1360203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,57642,0x110200001110,[.raw 2 0x35fff57 17 0x13602052e052c021d02190417020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1639.length) := [(24200,0,0),(48677,0,1),(48646,0,2),(48541,0,3),(48515,0,4),(48342,0,5),(48403,0,6),(48475,0,7),(48398,0,8),(48288,0,9),(48462,0,10),(48418,0,11),(48413,0,12),(0x1a99cf,0,18),(0x49943,0,22),(0x5578ca,0,34),(0x30906,0,44),(0x3e5226,0,51),(0x276a7e,0,53),(24599,1,1),(48077,1,2),(47923,1,3),(48336,1,4),(48886,1,5),(47958,1,6),(48801,1,7),(48794,1,8),(48637,1,9),(48509,1,10),(48329,1,11),(47948,1,12),(24956,2,2),(48146,2,3),(47245,2,4),(48562,2,5),(49503,2,6),(48298,2,7),(48436,2,8),(48818,2,9),(48250,2,10),(48540,2,11),(48825,2,12),(0xff33c,2,54),(24393,3,3),(48701,3,4),(48489,3,5),(48731,3,6),(48553,3,7),(48492,3,8),(48521,3,9),(48570,3,10),(48574,3,11),(48718,3,12),(24697,4,4),(48465,4,5),(47864,4,6),(48554,4,7),(48497,4,8),(48563,4,9),(48833,4,10),(48840,4,11),(48684,4,12),(24250,5,5),(48457,5,6),(48653,5,7),(48539,5,8),(48107,5,9),(48407,5,10),(48042,5,11),(48158,5,12),(24637,6,6),(48204,6,7),(48508,6,8),(48532,6,9),(48091,6,10),(48293,6,11),(48299,6,12),(24286,7,7),(48704,7,8),(48494,7,9),(48302,7,10),(48190,7,11),(47751,7,12),(24273,8,8),(48154,8,9),(48429,8,10),(48071,8,11),(48197,8,12),(24018,9,9),(48678,9,10),(48485,9,11),(49023,9,12),(24244,10,10),(48768,10,11),(48413,10,12),(24538,11,11),(49268,11,12),(0x4cdb9d,11,35),(0x100ece,11,54),(24387,12,12),(0x10ec95,12,35),(0x13b08d,13,35),(0x70433,13,53),(0x10334c,14,35),(2347,14,43),(0x5011a,14,54),(0x27509,15,54),(0x1c411,16,35),(0x4017a,17,54),(69670,18,32),(17462,18,43),(0x3ec22,18,50),(0x2d090,18,54),(0x1ace2,19,35),(21229,20,46),(1125,22,31),(21041,22,35),(1245,22,43),(93715,22,44),(0x5423d,22,46),(0x925fd,22,50),(34039,23,33),(0x6f572,23,50),(0xd1b68,25,35),(0x53a52,26,54),(0x2e9c3,29,46),(0x1b239,31,34),(0xe3f90,31,35),(0x5efa0,31,36),(46344,31,45),(0x7c5db,31,46),(0x29bbe,31,51),(0xa40d0,31,53),(0x1b09b0,32,34),(0x66c7c,32,36),(0x53b0f,32,45),(0x6dc24,32,51),(0x207a76,33,36),(0xd65c2,33,45),(58188,34,46),(0x4df13,34,54),(41698,35,43),(0xa530f,35,45),(0x2af182,35,53),(728,36,43),(0x228697,36,44),(23547,36,46),(0x3c11da,36,50),(0x20c20b,40,44),(0x5745c,40,46),(1381,42,43),(9800,42,44),(10406,42,46),(77223,43,44),(22588,43,46),(51814,43,51),(33733,43,53),(49438,43,54),(0x19fe7b,44,46),(0x3a9f2,44,53),(23187,45,45),(0x2d668,46,46),(30792,46,54),(0xf9c06,48,53),(0x1b9a09,50,51),(0x21367,50,53),(0x4f068,50,54),(85262,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(295,![1,9,14,-1,-26,18,24,17,18,-12,-17,-40,-37]),(125,![5,-15,-17,6,7,16,-17,-20,16,37,-16,14,-40]),(65596,![0,3,-4,0,2,1,-3,1,1,0,0,-1,-2]),(1339,![0,25,-40,-5,23,9,-32,11,9,-3,4,-7,-21]),(0x20c4a,![0,1,-1,-3,1,-2,-1,0,-2,-1,2,3,4])]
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
theorem conclusion : AffineWireTree.Solves t1639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1639

namespace W113Vega13.C04.N1641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1aff9,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩,⟨2,0x2877a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020134020b04]⟩,⟨2,0x78301,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,37623,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0x2f4d5,0x1000010201110,[.raw 2 0x1ff7f57 19 0x1370205360535052e0220021d041c02130f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1641.length) := [(14017,0,0),(27995,0,1),(27938,0,2),(28003,0,3),(28035,0,4),(28035,0,5),(28066,0,6),(28094,0,7),(28117,0,8),(28006,0,9),(0x212e29,0,10),(27911,0,11),(27976,0,12),(0xc918a,0,22),(0x806b2,0,28),(0x848bc,0,35),(35974,0,43),(0x15b808,0,51),(0x93363,0,52),(0x7b402,0,55),(13758,1,1),(29185,1,2),(27816,1,3),(26861,1,4),(27915,1,5),(28915,1,6),(27613,1,7),(27828,1,8),(27956,1,9),(27654,1,10),(28694,1,11),(28336,1,12),(13344,2,2),(28299,2,3),(29526,2,4),(28114,2,5),(26382,2,6),(28660,2,7),(28093,2,8),(27925,2,9),(28645,2,10),(27271,2,11),(27367,2,12),(0x3ae48f,2,55),(13993,3,3),(27760,3,4),(27962,3,5),(28291,3,6),(27957,3,7),(28124,3,8),(28109,3,9),(27920,3,10),(27930,3,11),(27969,3,12),(0xb5e20,3,55),(13251,4,4),(27875,4,5),(29570,4,6),(27490,4,7),(28050,4,8),(28213,4,9),(27450,4,10),(28409,4,11),(28421,4,12),(0x15f332,4,45),(13997,5,5),(28250,5,6),(27994,5,7),(28085,5,8),(28031,5,9),(27956,5,10),(27971,5,11),(27996,5,12),(13329,6,6),(28566,6,7),(28027,6,8),(27861,6,9),(28567,6,10),(27675,6,11),(27813,6,12),(13794,7,7),(27672,7,8),(28050,7,9),(27735,7,10),(28731,7,11),(28627,7,12),(0x5b3936,7,36),(98172,7,52),(13801,8,8),(28104,8,9),(27940,8,10),(28810,8,11),(28608,8,12),(14069,9,9),(28075,9,10),(27844,9,11),(27967,9,12),(13889,10,10),(28308,10,11),(28269,10,12),(13351,11,11),(26886,11,12),(0xf44f0,11,35),(13659,12,12),(5385,12,43),(0x6bf0a,13,35),(0x84323,13,45),(0x552f1,13,53),(67773,14,55),(26710,15,46),(36481,17,46),(0x21e70,18,31),(9054,18,43),(0x7b2d7,18,44),(0x5adf3,18,50),(0x33529,18,54),(98207,20,46),(99113,22,31),(0x3bace,22,46),(5947,22,55),(0x729f8,23,44),(0x4cc2f,24,44),(5157,24,46),(0x34317,28,31),(75655,28,46),(0x51ead,28,48),(0x44dfb,28,54),(0x188014,29,44),(40210,29,46),(0x33de8,31,34),(0x5dba3,31,36),(18928,31,45),(0x78d74,31,51),(0x4bef6,31,55),(47228,32,46),(0x48c62,32,55),(0x10d629,33,36),(11090,33,45),(0x6123e,33,46),(0xa5154,33,53),(0xdc04f,34,50),(0x172c6d,34,54),(0x1a8bf2,35,51),(0x115ce2,35,53),(0x30123,36,43),(14999,36,44),(0x4a8639,36,50),(0x67ecb,36,54),(0x21439,40,44),(0x37a11,40,55),(34167,43,45),(12633,43,46),(0x19d92,43,51),(64237,43,53),(40571,43,55),(0x12b9f2,44,46),(0x1f17f,44,52),(0x2d02ab,44,55),(0xe5b5b,45,50),(0x46b57,45,54),(0x750c9,46,46),(0x110640,46,53),(0x1a11ff,50,51),(0x1140f5,50,52),(0x1d200d,50,53),(0xc5bb8,50,55),(0x96ebb,51,54),(16160,52,54),(0x20672,53,53),(17818,53,54),(0x11f33e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(499,![1,-26,40,-5,-38,-3,35,-20,-8,3,-15,27,18]),(1199,![4,6,-12,7,17,6,-17,-12,-23,-3,2,40,26]),(0x28e07,![1,-2,3,-1,-1,-2,0,1,-2,0,4,0,3]),(1824,![9,3,-40,-11,17,9,11,23,-7,-17,3,-10,23]),(1224,![2,15,-3,-3,-8,3,4,-10,-10,-16,-2,40,7])]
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
theorem conclusion : AffineWireTree.Solves t1641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1641

namespace W113Vega13.C04.N1643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf82e075de11acbb8db4,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xbeeacaef61b9bb5892c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x36dc48fb1bd72c4fc74,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩,⟨2,0x3d655e61939066a55fe,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x54284f86076cb6977d0,0x1000200111100,[.raw 2 0x1fff55f 26 0x12c0201c838192e01af2d012a04295a1d321b0a190a0d02c513]⟩,⟨2,0x4f97a444858d2c4b9ba,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,0x558ee0b0a745fe0ebbc,0x1000210101101,[.raw 2 0x1ff775d 25 0x1380200040196347d33062b0126781d0a10320f0a0d02ac11]⟩,⟨2,0xa6d9e8a4b7e8e7e4a2,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13502240223020b08013402]⟩,⟨2,0x35f5d6208c735f6936c,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013302]⟩,⟨2,0x6a9aecc111568f1654e,0x1000210100110,[.raw 2 0x1ff77d7 15 0x1938012b012919070137012d012c06]⟩,⟨2,0x10be01607e94dcf468,0x111011200011,[.raw 2 0x3575ff5 28 0x642e01c82d032b042a0429192801fa230a1d141c1e1902ac15012c02]⟩,⟨2,0x10a8889c7c1bf3d59bc,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x52fe5037eb5afc72f3a,0x111001010211,[.raw 2 0x357ddf5 25 0xf370532012b0a2302210220041c021a040e040d1915013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1643.length) := [(0x2713124fb954b14986c,3,38),(0x4950c1c7666e2c68a0,3,41),(0x137527af524846e596c,3,42),(0x3aba0d085de2981bf98,13,13),(0x55f79fb9cda8e0f35a18,13,35),(0x119eb31c6cafbf10a4fe,13,45),(0xa4411d3cc800b38fce4,13,54),(0x7931fce7cf7f68aae8c,14,14),(0x341a9fe038b9c241ce8,14,32),(0x3ac933a5701b710df46,14,54),(0x5d922c3b7a18bc8a74,15,33),(0x31a3e6f7a3baf563c38,16,32),(0xc78442a846142ef64ae,16,44),(0x13bd41907287db02d0,18,32),(0x58cc417bbe295581690,18,33),(0x1dcd853457f135e24654,18,35),(0x9663b62220c9cfe65a,18,43),(0x3789ed571be0928591e,18,50),(0xc0f8ed623d5f987b3ba,19,44),(0x1dcd853457f135e24654,20,35),(0x9663b62220c9cfe65a,20,43),(0x3789ed571be0928591e,21,50),(0xab58e3882058a4991e6,21,56),(0x58cc417bbe295581690,22,31),(0x15a009da1d06f3e21d4,22,56),(0x541a62eb137037312,23,43),(0x25e6ea01f9e21deb09f0,24,35),(0x102124127fb517cc714,24,43),(0x49da7000a69a1b1f9d2,24,56),(0x4586ab1b925a6726a48,27,56),(0xca7b109fdc8f68f846,28,44),(0x1da60d85b97d9d29740,28,48),(0x1ecb52db003b9a8cad64,28,55),(0x37296e041f45131a8d4,29,32),(0x28be76ecb2e318312ba,29,43),(0x1ae3e6c9d861dd21eb18,29,46),(0x3218063a830026a3c74c,29,52),(0x4f72eebba2e75e7b8202,29,55),(0x596e142285d7f6c8b02,30,56),(0x71def3aa85ec672224,31,43),(0x5f4f1c78ec40824e10e,31,46),(0xfcd5a4ec51d0f4afc,31,50),(0x5a6d37d6bd728d2d0f8,32,33),(0x2eead30c312ec0e84a4,32,48),(0xedfd52755bf5f7d79c2,32,51),(0x315923e91e53a38708,32,53),(0x44fbd5fb7029d53857bc,33,35),(0xb96b5fe25a224bf4b8,33,43),(0x81b6ea638522a3a824c,35,38),(0x2310be1e96917186ba6,35,39),(0x81c2958c6066526459e,35,41),(0x6cfa9f9c9d5db89a0a4,35,42),(0x36af3e351fc15373c,38,43),(0x1e985dcc74f07f67eec,38,44),(0x6e405cd36102458ee81,38,56),(0x48e2ea7df719cada2b,39,43),(0x182657c10a0438e8a1f,39,44),(0x3fb5717e9c8eac334a7,39,45),(0x29b93ce61d2a7be8f3,39,50),(0x444df3c1c6781e9695c,39,55),(0x11249e21cbe6e1404c71,40,40),(0x19202b35888ec1f38258,40,46),(0x287fb97073e8a40092,41,43),(0x1ceebd3af3552c556f9,41,44),(0x42d46547a66cfea1240,41,56),(0x6e02c0313edddcf71,42,43),(0x10ff383ea15794c7c0e,42,44),(0x18274cc7f75a00ce5e,42,56),(0xea4d741501f0d359a51,46,46),(0x60f6555272cdd414b63,46,48),(0x1a182e278e5e94a7e85c,47,50),(0x6b072504d47ab857230,50,51),(0x94dfd33eb2c4ee84fe8,51,54),(0x26490d5d7e16f02d4dc6,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1643

namespace W113Vega13.C04.N1646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f928,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02283a0f380a3719362832192e322d032b101c161b1a0e01aa17]⟩,⟨2,0x23e86,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,52709,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,51728,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020134020b04]⟩,⟨2,3609,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩,⟨2,59344,0x1110010200111,[.raw 2 0x15f7fd5 10 0x13a0222020c06013402]⟩,⟨2,4867,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138022404]⟩,⟨2,65130,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,68744,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02012f02]⟩,⟨2,29347,0x1110012000111,[.raw 2 0x15f7fd5 8 0x13a020c04013402]⟩,⟨2,41701,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,78651,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402013a020c04]⟩,⟨2,4237,0x1201111000,[.raw 2 0x3f7d57f 10 0x1340201350224020b06]⟩,⟨2,73931,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402013a0222020c06]⟩,⟨2,16767,0x121101010001,[.raw 2 0x375ddfd 6 0x13702013902]⟩,⟨2,1775,0x101101211000,[.raw 2 0x375dd7f 12 0x134020b0401350224022306]⟩,⟨2,20874,0x110101020011,[.raw 2 0x35ddff5 8 0x138022404013202]⟩,⟨2,84652,0x1020010101110,[.raw 2 0x1ff7757 6 0x13902013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1646.length) := [(2822,0,0),(5778,0,1),(3980,0,2),(5529,0,3),(5545,0,4),(5650,0,5),(5403,0,6),(7134,0,7),(7444,0,8),(5049,0,9),(5902,0,10),(3867,0,11),(5008,0,12),(0x26c1f,0,48),(0x13b605,0,57),(3239,1,1),(7388,1,2),(5357,1,3),(5591,1,4),(5148,1,5),(5385,1,6),(3260,1,7),(4460,1,8),(4187,1,9),(5832,1,10),(6953,1,11),(4990,1,12),(1788,2,2),(5327,2,3),(6055,2,4),(5343,2,5),(4727,2,6),(7398,2,7),(6711,2,8),(6375,2,9),(5042,2,10),(2405,2,11),(5244,2,12),(2740,3,3),(5496,3,4),(5513,3,5),(5550,3,6),(5523,3,7),(5489,3,8),(5568,3,9),(5533,3,10),(0x12709a,3,11),(5553,3,12),(0x228b29,3,35),(46483,3,43),(0x692a3,3,46),(0x29e99,3,48),(0xecb71,3,50),(0x49b3b,3,51),(2953,4,4),(5401,4,5),(5644,4,6),(3971,4,7),(4623,4,8),(5168,4,9),(5547,4,10),(6996,4,11),(5231,4,12),(2707,5,5),(5502,5,6),(5537,5,7),(5236,5,8),(5815,5,9),(5076,5,10),(5975,5,11),(6051,5,12),(2748,6,6),(5823,6,7),(5712,6,8),(5956,6,9),(4945,6,10),(5566,6,11),(5777,6,12),(3021,7,7),(5059,7,8),(5153,7,9),(6216,7,10),(6179,7,11),(6624,7,12),(0xea30c,7,34),(0x168ff1,7,44),(2962,8,8),(3989,8,9),(5830,8,10),(7251,8,11),(5957,8,12),(3339,9,9),(5507,9,10),(5768,9,11),(5709,9,12),(2625,10,10),(5473,10,11),(6392,10,12),(1830,11,11),(3749,11,12),(0x1aeb29,11,44),(0xc1727,11,53),(2408,12,12),(0x2c6e2,13,45),(16720,14,43),(9353,14,45),(0x12dd96,18,35),(6956,18,43),(0x23cf1,18,48),(0x51256,22,48),(0x5af38,23,35),(25285,26,45),(40428,27,45),(0x28840,28,48),(0x3de79,29,35),(2565,31,43),(0x152210,34,34),(0x310483,34,35),(0xb9ab7,34,40),(0x90c49,34,46),(0x7321b,34,48),(0x13ad23,34,56),(0x30eaf2,34,58),(0x292690,35,36),(0x34f145,35,44),(0x4ba27,35,48),(0x249398,35,51),(0x2d16e9,35,53),(0x1dcc55,36,40),(0x38f493,36,44),(0x3bf899,36,48),(0x1c8d4e,36,50),(0x51d08,36,52),(0x2ebd97,36,56),(0x442f48,36,58),(689,43,43),(60167,43,44),(47209,43,46),(51476,43,51),(35250,43,53),(0x394ab,44,50),(0x49a86,44,51),(0x1e6c2,45,46),(0x9a706,45,56),(0xc9f14,45,58),(0x66155,46,48),(0x3e6dc,46,51),(93570,46,52),(0x3b9a1,46,53),(0xcf25b,50,57),(0x1a0114,51,58),(0xbac99,53,58),(56732,54,57),(0x650f5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(153,![14,-35,33,0,-40,13,19,18,10,10,-11,-28,-29]),(16,![9,1,21,0,-34,1,7,16,-3,3,-40,2,13]),(382,![23,-30,39,0,-8,1,9,-35,-25,-17,24,40,6]),(1514,![20,14,2,0,0,-16,-23,13,-2,-10,18,-9,40]),(504,![25,-3,37,0,-19,-14,-7,-11,-22,-5,-24,40,32]),(1235,![12,-29,10,0,-24,2,1,40,10,9,4,-23,16]),(0x18a53,![1,1,-3,0,2,-1,-2,1,0,1,0,0,4]),(531,![6,13,-31,0,17,-14,-20,9,3,7,1,1,40]),(618,![30,5,-7,0,-4,-4,0,3,40,-40,6,12,-9])]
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
theorem conclusion : AffineWireTree.Solves t1646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1646

namespace W113Vega13.C04.N1647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x54af9,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0219381e3737362832372e462d052b101f101c0a1b260e01be17]⟩,⟨2,0x4851a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,18899,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x1cdec,0x110211000111,[.raw 2 0x35f5fd5 30 0x293370293367d2e162b062a0b2901fa2402ca1f3c0f320e07b615013a02]⟩,⟨2,4760,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138022404]⟩,⟨2,81238,0x1001200111000,[.raw 2 0x1f7f57f 30 0x13a020293370293367d2e162b062a0b2901fa2402ca1f3c0f320e07b615]⟩,⟨2,0x19da0,0x1012010000111,[.raw 2 0x1df7fd5 8 0x135020134020b04]⟩,⟨2,27871,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1647.length) := [(25617,0,0),(51768,0,1),(51968,0,2),(51422,0,3),(51422,0,4),(51408,0,5),(51417,0,6),(51395,0,7),(51417,0,8),(51444,0,9),(51371,0,10),(51375,0,11),(51436,0,12),(0x3eed3,0,22),(0x4161b,0,23),(0x6a03a,0,31),(0xc8bce,0,36),(0x58f1c,0,46),(0x14a765,0,51),(0xbd012,0,57),(26411,1,1),(51632,1,2),(50811,1,3),(50890,1,4),(51372,1,5),(51475,1,6),(50020,1,7),(51478,1,8),(51713,1,9),(50283,1,10),(51748,1,11),(50625,1,12),(25768,2,2),(51725,2,3),(51710,2,4),(51150,2,5),(50947,2,6),(52594,2,7),(51202,2,8),(50603,2,9),(52353,2,10),(50902,2,11),(51799,2,12),(25909,3,3),(51463,3,4),(51472,3,5),(51500,3,6),(52043,3,7),(51446,3,8),(51434,3,9),(52024,3,10),(51493,3,11),(51978,3,12),(0x28109d,3,35),(0x52970,3,51),(25411,4,4),(51684,4,5),(51957,4,6),(50620,4,7),(51655,4,8),(52282,4,9),(50981,4,10),(52240,4,11),(51589,4,12),(0x659999,4,36),(25829,5,5),(51650,5,6),(51412,5,7),(51626,5,8),(51673,5,9),(51387,5,10),(51566,5,11),(51377,5,12),(25776,6,6),(51607,6,7),(51624,6,8),(51510,6,9),(51502,6,10),(51369,6,11),(51348,6,12),(26024,7,7),(51357,7,8),(51696,7,9),(52197,7,10),(51854,7,11),(52577,7,12),(0x5638cf,7,36),(36424,7,53),(25801,8,8),(51659,8,9),(51355,8,10),(51538,8,11),(51369,8,12),(25691,9,9),(51484,9,10),(51247,9,11),(51158,9,12),(26138,10,10),(51633,10,11),(52478,10,12),(25580,11,11),(51339,11,12),(0x3cdc26,11,44),(0x552ee4,11,45),(0x97aea,11,58),(26119,12,12),(0x83c611,12,35),(0xc00a1,13,35),(0x31392,14,35),(34824,14,43),(98766,14,45),(0x1d68e,15,35),(0x24d85,17,35),(9134,18,43),(0x656e7,18,44),(0x329e6,18,46),(0xcbb83,20,35),(55393,22,40),(19563,22,43),(0x12bc3b,23,35),(3629,23,43),(10871,24,43),(0xa8eb9,26,35),(0xc023e,27,45),(0x59233,28,35),(0x40c9c,31,31),(0x32d20,31,40),(12256,31,43),(0x1a6f54,31,58),(8751,32,43),(71133,32,45),(0x1163b1,33,35),(0x167577,34,56),(26170,35,38),(32767,35,53),(0x694c16,36,40),(0x4a363f,36,48),(0x3aa257,36,50),(0x5fdfa2,36,56),(978,38,43),(0x145992,40,46),(84806,40,52),(0xfd5e5,40,53),(16240,42,46),(80548,43,44),(17980,43,45),(90285,43,46),(43331,43,52),(0x79def,44,51),(0x5e0b9,45,45),(0xb3af7,45,46),(0x87e73,45,50),(0x107950,45,52),(0x1a0adf,45,54),(0x1dd5ad,45,56),(0x154b24,46,46),(0x4db0f,46,54),(0x2ada0,46,58),(0x119697,48,53),(0x100458,48,57),(0x707f4,50,53),(0x4b4884,50,58),(0x18d01,52,52),(0x1b969e,52,58),(0x2626d,53,53),(0x3c0a1,53,56),(0x6627d,54,58),(0x21de17,55,58),(49656,56,57),(0x22af36,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5248,![0,2,-3,0,4,0,-1,3,0,-3,2,-3,-1]),(404,![0,24,-27,0,40,-2,-14,30,-2,-26,15,-28,-10]),(433,![0,7,-5,1,23,-14,-20,-14,-14,-5,4,40,22]),(1595,![0,32,-33,-19,12,10,9,-40,10,15,-39,6,-34])]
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
theorem conclusion : AffineWireTree.Solves t1647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1647

namespace W113Vega13.C04.N1648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf444d3b,0x100100111200,[.raw 2 0x37df57f 14 0x1390130012c0223080135020604]⟩,⟨2,0x11b306f,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0219381e3737362832372e462d052b101f101c0a1b260e01be17]⟩,⟨2,0xf48a3,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201380136013006]⟩,⟨2,0x57d2277,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x2e31488,0x1000200111100,[.raw 2 0x1fff55f 39 0x12c0204a63904a63503db344b3303db3001962e06872d162a172905ee24461f3c1d3c190ca71b]⟩,⟨2,0x4e34d48,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020004013002]⟩,⟨2,0xea06e,0x1001201111000,[.raw 2 0x1f7d57f 14 0x12f02013901350130022402230a]⟩,⟨2,0x54d821b,0x1001021110001,[.raw 2 0x1f7d5fd 6 0x13602013002]⟩,⟨2,0x42ebf59,0x111001020011,[.raw 2 0x357dff5 8 0x138020132022404]⟩,⟨2,0x465471e,0x1012010100110,[.raw 2 0x1df77d7 40 0x3c35193401a0334632693101822e192c082b0182221a1942160214028e0a02ed1b0139012d012c06]⟩,⟨2,0xd46ca9,0x1001010121100,[.raw 2 0x1f7775f 8 0x132020138022404]⟩,⟨2,0x4c42fbb,0x1112010000111,[.raw 2 0x15f7fd5 8 0x135020b04013402]⟩,⟨2,0x4a54bdd,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x5ba6e2b,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1350224020b06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1648.length) := [(0x158dfb,0,0),(0x2b2a87,0,1),(0x2b29c8,0,2),(0x2b2cfd,0,3),(0x2b25fa,0,4),(0x2b3935,0,5),(0x2b2c42,0,6),(0x2b33ec,0,7),(0x2b334d,0,8),(0x2b30a6,0,9),(0x2b3863,0,10),(0x2b2616,0,11),(0x2b1e90,0,12),(0x159339,1,1),(0x2b3159,1,2),(0x2b2e0a,1,3),(0x2b28df,1,4),(0x2b3036,1,5),(0x2b3065,1,6),(0x2b2c55,1,7),(0x2b2cc6,1,8),(0x2b2d4b,1,9),(0x2b3142,1,10),(0x2b2f39,1,11),(0x2b2a13,1,12),(0x159075,2,2),(0x2b2e11,2,3),(0x2b3534,2,4),(0x2b2f10,2,5),(0x2b2849,2,6),(0x2b2d72,2,7),(0x2b30c4,2,8),(0x2b2fd7,2,9),(0x2b2c57,2,10),(0x2b2d50,2,11),(0x2b2a80,2,12),(0x159678,3,3),(0x2b2cdf,3,4),(0x2b2ced,3,5),(0x2b2ce6,3,6),(0x2b2d07,3,7),(0x2b2cf5,3,8),(0x2b2cf4,3,9),(0x2b2d16,3,10),(0x2b2d11,3,11),(0x2b2d11,3,12),(0xbe871e0,3,43),(0x39fae8a5,3,46),(0x4a736eda,3,50),(0x1591ca,4,4),(0x2b30b5,4,5),(0x2b3226,4,6),(0x2b2cee,4,7),(0x2b2dd3,4,8),(0x2b2ed8,4,9),(0x2b3203,4,10),(0x2b29e4,4,11),(0x2b26e4,4,12),(0x159196,5,5),(0x2b2d8d,5,6),(0x2b2c9e,5,7),(0x2b29eb,5,8),(0x2b2d0a,5,9),(0x2b24b4,5,10),(0x2b2ca5,5,11),(0x2b3ad2,5,12),(0x15955a,6,6),(0x2b2c1f,6,7),(0x2b2ed7,6,8),(0x2b2df4,6,9),(0x2b2a69,6,10),(0x2b2efa,6,11),(0x2b28fb,6,12),(0x159883,7,7),(0x2b2c27,7,8),(0x2b2b72,7,9),(0x2b2d6b,7,10),(0x2b2a5a,7,11),(0x2b32ee,7,12),(0x15954c,8,8),(0x2b2971,8,9),(0x2b2991,8,10),(0x2b30de,8,11),(0x2b3170,8,12),(0x1591db,9,9),(0x2b2d54,9,10),(0x2b36e9,9,11),(0x2b2f75,9,12),(0x15930a,10,10),(0x2b2e35,10,11),(0x2b3baf,10,12),(0xa1d169,10,43),(0x143fb81a,10,45),(0x22cb7ec2,10,48),(0x1591bf,11,11),(0x2b27b8,11,12),(0xa614e8f4,11,44),(0x158fcd,12,12),(0x4b8a692,12,43),(0x6cf6191c,12,53),(0xb72c067,13,34),(0x1bb264a0,13,45),(0xb52b5,14,43),(0x10bc5edc,14,45),(0xaa09830,15,45),(0x3372be2,18,44),(0x13d2cb44,18,53),(0x786bdaf,20,45),(0xfc697ab,22,45),(0x15c8d2cb,22,53),(0x10f02f0e,22,57),(0xe30b1ff,24,44),(0x160f8126,25,44),(0xcfc8f58,29,57),(0x5611dda,30,44),(0x276a542,31,34),(0x827498d,31,36),(0x5f5d80,31,43),(0x102f364f,31,45),(0x11e87cc5,31,51),(0xc9fe267,32,36),(0x3a9310cb,33,34),(0x1b710ed0,33,36),(0x24e30be,33,45),(0x39f67187,34,44),(0x4675e56f,34,50),(0x474bb084,34,53),(0x1ff0f625,34,54),(0x14132f6f,34,57),(0xc9e41934,35,36),(0x10dcfb9,35,43),(0xd7939364,35,51),(0x7400a588,35,52),(0x114d28388,35,53),(0x71f1f005,36,48),(0x2f23b346,36,50),(0x110abf999,36,53),(0x26897ac,36,56),(0x3026b70e,36,57),(0x1f41f492,37,44),(0xc98ac,43,43),(0x4af95b1,43,46),(0x2d7445,43,48),(0x39e5e82,43,51),(0x53f2c8d,43,53),(0x230f4d44,44,51),(0x5c0bd31,45,48),(0x7395b10,45,53),(0x9f872aa,46,48),(0x4c5fa0f8,46,53),(0x41124d,48,48),(0x174f036c,48,51),(0x3d16d0a,48,52),(0x41678a1,50,51),(0x7119a788,51,53),(0x646770e9,51,57),(0x1e7460b,52,52),(0x7c1a8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a276,![2,-20,-6,0,-18,11,9,40,17,13,-10,-37,-6]),(0x1ed47,![28,0,6,0,-2,-17,2,15,-10,-4,-34,9,40]),(0x3b0aa,![38,-22,32,0,6,-24,11,-9,-24,-25,-9,40,33]),(0xac251,![40,16,-11,0,35,-11,-26,-14,-15,-16,-15,33,20]),(0x18c619,![34,-1,21,0,-9,-32,14,-11,-1,34,-25,-40,26]),(0x1368d9,![12,-10,-2,0,-13,12,-25,40,-9,-5,28,-12,40]),(0x72a88,![18,-6,40,0,-21,-4,23,-20,-21,-38,10,24,16]),(0x2c00c9c,![3,4,-2,0,4,-4,0,-2,-1,-1,-3,1,4]),(46748,![28,36,-24,0,40,-38,-3,-19,-6,-10,-32,12,40]),(0xdcbf6,![1,-13,6,0,-19,-14,1,37,0,8,-6,-15,40])]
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
theorem conclusion : AffineWireTree.Solves t1648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1648

namespace W113Vega13.C04.N1651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,13354,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013601330128020008]⟩,⟨2,0x74717,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,67516,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,48067,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x2c9b3,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,18908,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩,⟨2,93280,0x110100201100,[.raw 2 0x35dff5f 24 0x1370203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,99216,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1651.length) := [(7604,0,0),(15435,0,1),(16482,0,2),(16546,0,3),(16941,0,4),(16905,0,5),(14996,0,6),(15524,0,7),(15246,0,8),(16697,0,9),(14931,0,10),(15485,0,11),(16765,0,12),(79,0,18),(0x258e42,0,22),(0x8cd57,0,25),(20099,0,35),(0x232d12,0,44),(0x28ee6f,0,51),(0x200f36,0,53),(8124,1,1),(15730,1,2),(16395,1,3),(17395,1,4),(16829,1,5),(14270,1,6),(16140,1,7),(15298,1,8),(16214,1,9),(16223,1,10),(14896,1,11),(16892,1,12),(8163,2,2),(15639,2,3),(14923,2,4),(15204,2,5),(17355,2,6),(16068,2,7),(16293,2,8),(15919,2,9),(15721,2,10),(17207,2,11),(15769,2,12),(7797,3,3),(15350,3,4),(15345,3,5),(16813,3,6),(16310,3,7),(16770,3,8),(15597,3,9),(16684,3,10),(16336,3,11),(15045,3,12),(0x1824a8,3,46),(7710,4,4),(15125,4,5),(16403,4,6),(16805,4,7),(17164,4,8),(14876,4,9),(18246,4,10),(15807,4,11),(14638,4,12),(7507,5,5),(17133,5,6),(16601,5,7),(17266,5,8),(15169,5,9),(17422,5,10),(16263,5,11),(14505,5,12),(8497,6,6),(14370,6,7),(15317,6,8),(17497,6,9),(12839,6,10),(15638,6,11),(16289,6,12),(25475,6,55),(8109,7,7),(15065,7,8),(15837,7,9),(16115,7,10),(15666,7,11),(17675,7,12),(7693,8,8),(17042,8,9),(14924,8,10),(14822,8,11),(16202,8,12),(7994,9,9),(16638,9,10),(16596,9,11),(14046,9,12),(8056,10,10),(14341,10,11),(17105,10,12),(0x33586,10,22),(0x45a80b,10,36),(79065,10,54),(8618,11,11),(17844,11,12),(8815,12,12),(86212,12,43),(0x21167,13,22),(5647,13,43),(0x9fc99,13,45),(0x28250,13,51),(10446,13,55),(92133,14,34),(18851,14,43),(0x351ef,14,45),(1304,15,43),(26944,16,43),(76029,17,55),(59580,18,33),(0x6095b,18,44),(0x20b1e,18,55),(5602,20,43),(0x33460,22,31),(0x45059,22,35),(10364,22,43),(0x53fb3,22,46),(0xd3871,22,50),(10236,23,31),(34437,23,33),(1406,23,50),(0x37707,23,55),(477,24,31),(0x3acd7,24,44),(0x37cfc,27,44),(0x3e568,27,55),(0x30bcb,28,55),(86280,29,45),(41247,29,53),(0x378a2,29,55),(58715,31,34),(842,31,43),(15153,31,52),(34091,31,54),(0x33f7c,32,34),(34877,32,55),(0x7a4c3,33,34),(0x1126ea,33,36),(0x7551b,33,45),(0x4a662,33,51),(62795,33,55),(0x292947,35,51),(0x19ba57,35,54),(0x7bf78f,36,50),(0x2ebd7e,36,54),(8208,37,43),(26772,38,55),(30425,39,55),(0x8e245,40,44),(18530,43,48),(6319,43,51),(28867,43,54),(0x18b14,44,45),(0x66e35,44,46),(0x3799b,44,53),(0x1a4bee,45,50),(0x3864a,45,54),(0x97f49,45,55),(0x3f91e,48,54),(0x248eda,50,51),(0x159272,50,52),(0x8302a,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(465,![2,-24,27,0,-30,-9,33,-10,-13,0,-35,40,31]),(936,![5,15,-9,-6,-2,-4,-1,18,-5,-33,12,-3,40]),(756,![10,-8,15,7,-25,3,28,-18,-20,-13,-2,13,40]),(2026,![1,10,-3,-4,3,-7,-40,22,-13,-9,23,19,29]),(94638,![4,0,0,-2,1,1,-2,-4,0,0,0,2,-1]),(1384,![28,24,-17,-22,-35,-35,35,21,30,-31,40,21,-27])]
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
theorem conclusion : AffineWireTree.Solves t1651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1651

namespace W113Vega13.C04.N1655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc62052d134022457e5e54,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201360131012d020008]⟩,⟨2,0x163b8386fecb4db0638af52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x70db6cdd35fea61c026ba,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013502]⟩,⟨2,0x5c58875bfc5c38d1a98aee,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x12c02193a1935193404f12e09b02d132b1a2a12290a942332223c1d01be1c01fa190ea11b]⟩,⟨2,0x945561e8f450c522caca68,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1939012b012a19070135020004]⟩,⟨2,0x24fdff7552457b65879c1c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013502]⟩,⟨2,0x391c8d73ea4396dd05732,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020004012c02]⟩,⟨2,0x8b7370e3070835f4b613e,0x110110201100,[.raw 2 0x35d7f5f 31 0x1380135012e060f3a143714310a2c012b05283223081d0612040e0a002d17]⟩,⟨2,0x366966f0a07e3b40a9205e,0x111211000011,[.raw 2 0x3575ff5 12 0x1360131012d020008012c02]⟩,⟨2,0x27491ea954b94da612d10,0x1011210000110,[.raw 2 0x1d77fd7 12 0x13801360131060135020004]⟩,⟨2,0x523682b835b3ec0c1a8c22,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x950fcff91da5b6671170c,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,0x20b52e3704d5ef0d4bc35c,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x308c03e37e73c630f21200,0x1001001111021,[.raw 2 0x1f7d57d 27 0xf3a0a380f370a340f2f012b28230421021d0a12020d2817013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1655.length) := [(0x7b864400b1b96576741c64,0,42),(0x1c10e1e9aff5e133b387d0,11,18),(0x135a2e4ea28f2825f95f51a,13,45),(0x16aec36af2d693927c4cd88,13,51),(0x1c699a690a4958a415a81d0,13,58),(0xe97d9fc755bdff14e6cdc8,14,14),(0x19f9c61c94f85ab8b52a390,14,35),(0x29b38b31c3bbfe435a68a,14,45),(0x243885e16f8b56779f85300,14,53),(0x396327040dbfdca29f24,15,54),(0x8e133a2ad87eeac381ec4e,15,58),(0xce578f40d7e61807bac60,16,43),(0x972f63023e38d6bdba05b8,18,18),(0x10d48d1c048633d998c1d4,18,43),(0xe71964be7447e66e39e24,18,44),(0x1fd2ab99e7cdfa5c09cf81c,18,50),(0x168805800b0129b298ea840,18,53),(0xb3d23a8e1c503a63f63de,20,43),(0xa4162514e08ddb17dfba10,20,46),(0x10990d6103e45bbdb1efb8,21,31),(0x305184ef3ba1d364b003a0,22,31),(0x14f479135cfe8ab464fd414,22,45),(0xae21a65c3d539e0be28620,22,58),(0x1b9c42281ab391dc4da158,23,24),(0x679ba985db4371aa259be,23,43),(0xd2c1ff068b125bdabbdd20,23,57),(0x422cc3ce9af831c4133730,24,24),(0x120bea289e179760f0dba0,24,29),(0x16548fd287935443136bac,24,31),(0x33ee32b7b3b5dd4de9fec6,24,52),(0x53688fcc1f599acbbd580c,25,29),(0x515eef4455ff7966cc0556,25,56),(0x387519e1bb9d12d701c0fc,26,29),(0xece92662d871b6a099e1ec,26,54),(0xa05162af6876437845c650,26,55),(0x1a5dafe90c410628d88563c,26,58),(0x155c5b0dde3bdc97b436e8a,27,52),(0x3c024ef2bba2461cb24be4,29,34),(0xeb4978b29758115eababc0,29,45),(0x9c038be5417ade708f298,29,46),(0x1d21875026c5a23e385bb6,29,52),(0x6df9b877558b1551b17d4c,29,53),(0xec093aad8be1c4042a779a,29,54),(0x6fba0381d510085ca33f24,29,57),(0x4a0ad439f611e6b797de8,30,56),(0x2ff419a7031c1e07f60be8,31,31),(0x89173826665f689ff6898,31,32),(0x374d6d23861b483fb230c,31,38),(0xa91e96f838d66411d89088,31,44),(0x9a574cacc923009dfd109a,31,46),(0x75a79aa62307511bc3ccf2,31,56),(0x4f6a39f8552a3e006dada4,32,36),(0x3e2f29f3468e7bf510bc1c,32,51),(0x14e11c81ce4c01d44efd8f4,32,52),(0x60ac25a6f2c766e91607c2,32,54),(0x661f6026fce358565860ba,32,58),(0xf20d0884873d918a78cec8,33,54),(0x3ca02d75d67bb84ed20090,33,58),(0x11f817b964bb86521a71dc,36,38),(0x778a8ec0fc2cbf1652d1,38,43),(0xefb1540a352139ea9ec26,38,53),(0xf1a08fce5d0b2ab061a6f,38,54),(0x4cd9496122d069bcc34116,38,58),(0x18f8555725c295d05315,39,43),(0x11b5a3d1b4e748b83e88d2,39,46),(0x20b1b507247116b77efd05,39,50),(0x6c62b84fd35c0a7f97b1ad,40,40),(0x13ef6a309a6d413121cf8,41,43),(0x13072b0f26706322c2829a,41,54),(0x2b0a11e01e91623404ad0e,41,57),(0x1bb423677a9594f9e57f2,42,43),(0x3f78042cc9b2d1e55e6a7,42,46),(0xe16b5397970dfd279789,42,50),(0x245f25df71734c5ce56c92,43,44),(0x5636069c576df76f7a009d,43,51),(0x2926ded902b41f4666f304,43,56),(0x1df47c9ee46628c91307df,43,58),(0x34485bc6bc989ddc93315f9,50,51)]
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
theorem conclusion : AffineWireTree.Solves t1655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1655

namespace W113Vega13.C04.N1656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb448fbf,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c02463a1e392837502e7d2d042b0a230c20041d10151c0e020d01c80001cd1b]⟩,⟨2,0xce7f4fd,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x890b338,0x100101211001,[.raw 2 0x37ddd7d 13 0x1350200041939012b012a1907]⟩,⟨2,0x56717b5,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1939012b012a19070135020004]⟩,⟨2,0x1c865b0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013502]⟩,⟨2,0x10e4b52,0x110120101100,[.raw 2 0x35df75f 10 0x1380135012e06013702]⟩,⟨2,0x74ad46e,0x1201111000,[.raw 2 0x3f7d57f 10 0x134020136020c020006]⟩,⟨2,0x4671c31,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x5b9014c,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,0x134d76a,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1656.length) := [(0xb9381,0,0),(0x172717,0,1),(0x172876,0,2),(0x194989b6d,0,3),(0x1729c9,0,4),(0x17267d,0,5),(0x172980,0,6),(0x172a7a,0,7),(0x172c95,0,8),(0x1729fb,0,9),(0x172c41,0,10),(0x172a76,0,11),(0x17298b,0,12),(0x2bf8ec914,0,34),(0x3f2ee2586,0,36),(0xf7970e00,0,51),(0xfdd7b4b2,0,56),(0xb9559,1,1),(0x172a93,1,2),(0x172876,1,3),(0x172850,1,4),(0x17282e,1,5),(0x172ad3,1,6),(0x17288d,1,7),(0x172928,1,8),(0x1729ba,1,9),(0x172998,1,10),(0x172b1d,1,11),(0x172b22,1,12),(0xb94aa,2,2),(0x17297f,2,3),(0x17282d,2,4),(0x172a2c,2,5),(0x172927,2,6),(0x172a18,2,7),(0x172b1e,2,8),(0x172b66,2,9),(0x1729b7,2,10),(0x17273e,2,11),(0x172697,2,12),(0xb939e,3,3),(0x172a5e,3,4),(0x172aaf,3,5),(0x1728f2,3,6),(0x1727c7,3,7),(0x17294f,3,8),(0x172cef,3,9),(0x17277a,3,10),(0x1726f9,3,11),(0x172704,3,12),(0x6c3397c0,3,44),(0xe4c112b8,3,54),(0xb95db,4,4),(0x172717,4,5),(0x172976,4,6),(0x1727e9,4,7),(0x1728dd,4,8),(0x172849,4,9),(0x172af8,4,10),(0x172e17,4,11),(0x172d9e,4,12),(0xb941e,5,5),(0x1729b1,5,6),(0x172ca3,5,7),(0x172c63,5,8),(0x172872,5,9),(0x172b93,5,10),(0x1727f6,5,11),(0x1727bc,5,12),(0xb9536,6,6),(0x172b70,6,7),(0x17293e,6,8),(0x17267d,6,9),(0x1728e0,6,10),(0x1726f9,6,11),(0x172961,6,12),(0xb94fa,7,7),(0x1726af,7,8),(0x1728ed,7,9),(0x17267f,7,10),(0x17280c,7,11),(0x172a17,7,12),(0xb9259,8,8),(0x1729a6,8,9),(0x1726b0,8,10),(0x172c8d,8,11),(0x172bb1,8,12),(0xb945d,9,9),(0x172b88,9,10),(0x172d17,9,11),(0x172937,9,12),(0xb9338,10,10),(0x172901,10,11),(0x17292e,10,12),(0xc7d068e,10,54),(0xb91ad,11,11),(0x1723f7,11,12),(0xb93a7,12,12),(0x208f0fb,13,36),(0x79a437e,13,45),(0x4dd8bb3,13,56),(0xfa9d0b,18,43),(0x2d01b60d,18,53),(0x5be114,20,43),(0x35eede90,22,54),(0x13bea117,23,44),(0x10695528,24,53),(0x516841,25,44),(0x35ccf4e,28,53),(0x65c373,29,43),(0x1f2b66b5,29,53),(0xb5facec,29,54),(0x4d1392f,29,55),(0xa3259dc,29,57),(0x1ba29685,31,36),(0x6be1a12,31,51),(0xf7584b,32,34),(0xa21cc48,34,43),(0x178951ae,34,44),(0x16f922d5,34,46),(0x1dd3bb5,34,53),(0x149ca43ca,34,57),(0x744934bf,34,58),(0x4b71dcda,35,54),(0x71f6f5dd,35,56),(0xe97bd0b,36,43),(0x249dbe7e,36,44),(0xb93534ce,36,46),(0xfe3eaf3c,36,54),(0x37628615,36,55),(0x19d23734c,36,57),(0xdbcab099,36,58),(0x371ee,39,43),(0x8c835a7,40,53),(0x4932a09,43,44),(0x152bf80,43,46),(0x134c973,43,49),(0x6a5cf5f,43,51),(0x3c2cea5,43,52),(0x5d98506,43,54),(0x4528c52,43,56),(0xf680acd,44,44),(0x3c68ef32,44,53),(0x18ebcd68,44,55),(0x3272a8f5,44,57),(0x223d2f,45,46),(0x668c3fb,45,54),(0x1506b060,45,58),(0x8566775,46,51),(0x135d4e9f,46,52),(0x50fe94e6,46,53),(0x2c964038,48,53),(0x34db31ec,50,51),(0x3e04adfd,50,56),(0x34a12a3b,51,54),(0x69a22f81,51,57),(0x14e59419,52,54),(0x8257c6de,52,57),(0x3bb1c503,53,56),(0x59190e8,53,58),(0x3a29cf2f,54,57),(0xf8e58e9,55,57),(0x46b44d1e,56,57),(0xc56a772,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94693,![4,15,-23,-10,33,-14,-13,1,26,11,5,-40,-30]),(0x13a8c60,![0,2,-2,-1,2,0,2,1,-1,-4,0,-1,3]),(0xb9071,![4,18,-17,-9,16,-4,20,15,-11,-40,-5,-11,27]),(0x4e9b388,![1,2,-1,0,1,0,-1,0,-2,-3,0,4,4]),(0x45458,![8,16,-15,-4,40,-26,-19,-22,11,10,9,1,-3]),(0x19773f,![25,22,-10,21,8,8,-5,10,-17,-40,3,12,18]),(0xa008f,![36,-1,-6,-25,13,38,5,-26,-35,22,-40,-12,-1])]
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
theorem conclusion : AffineWireTree.Solves t1656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1656

namespace W113Vega13.C04.N1658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x56f69736f3e903275c8,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,0x13caea3590cfa4f7780,0x2110010001110,[.raw 2 0x35f7f57 8 0x13a020131020004]⟩,⟨2,0x44295539cb3001460bc,0x1110010002111,[.raw 2 0x15f7fd5 8 0x13a020004013402]⟩,⟨2,0x17f9485b3715fc9c484,0x1011010200110,[.raw 2 0x1d77fd7 14 0x138013601310223080135020004]⟩,⟨2,0x2b4064fe2d56641d820,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x30d4d11a3357aa118ec,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053905360533052e052d041d041702160f11]⟩,⟨2,0x1eb959ef8302d2970f8,0x110101000121,[.raw 2 0x35ddfdd 14 0x139020a04013a01370134022208]⟩,⟨2,0x545f7773a6efe075678,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020139020a04]⟩,⟨2,0x1e46893b511e3a78ec0,0x110100101120,[.raw 2 0x35df75f 14 0x13a013901340222020a0a013702]⟩,⟨2,0x2b5cb3a22533a99ba44,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052e052c021d02190416020e0a0d]⟩,⟨2,0x1495fd54ba91b603564,0x100101211001,[.raw 2 0x37ddd7d 14 0x135020004013801360131022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1658.length) := [(0xd64db37b24e8ce54b8,0,22),(0xe53f6786da1f8dc98c,0,39),(0xf53b094ae813fc074b8,10,25),(0x170d9b60a5e70d72c620,10,31),(0x1a10e57545cc264a840,10,43),(0x27752a70b6ef343b92c0,10,54),(0x89a1d5d8209b700a4,12,43),(0x10878ad86dd375805938,13,34),(0x21fa9e897d4e6f1ed2,13,43),(0x4a9ff275a0417d49f0,13,52),(0x7890fd22c6837ad5398,14,45),(0x8d1cf59f787ef9a43f0,14,52),(0x6ea378f42949b507fc4,14,53),(0x1011906dc92982f7f8c,14,57),(0x940d9507233424fccc4,15,52),(0x56f8fd2e4e70d5f0450,16,44),(0x4783f7a4010fb4dd6a4,16,58),(0xad82f7ec2b8b2290540,18,35),(0xddb1482a6be483b2428,18,44),(0xdc1ea8f6059859ede4,18,50),(0x1cf4efd999a43387a4,18,57),(0x5f234efed2a6c5f654,18,58),(0x7cb7d5ddbc822e79c34,19,58),(0x8b0a7f2a73264f9fdf8,20,46),(0x3b19e6bfacd15c780c0,20,54),(0x19456c15f6ae78e725b8,21,36),(0x5685d6c49f5331b488,22,43),(0x1061f07ee04e68514b54,22,46),(0x9b3847220f77ccd67c8,22,50),(0xcdae6388ec2e8ec1b08,22,55),(0xbf16809c5647767e818,22,56),(0xc118e6844e61a42b68,22,58),(0x8b92266317ef988ed90,23,44),(0xac596b33bbaa7ca8304,24,44),(0x1c82f20fef23aed57d4,24,52),(0x7345a8fa84c50b5684,24,56),(0x6aa1e3606c908c1ac0,25,36),(0x2be88ed793e70990fe8,25,44),(0x8859d4fec140ea6b524,25,55),(0x8ba2c446a942fe29148,25,56),(0x8237f3c15ebfe9d5710,26,34),(0x2ace6ea4e3dcafa11e0,26,44),(0x7627f0925b3e92acb14,26,58),(0x130075800a36de34a30,27,52),(0x14925eeb26e961543f0,28,28),(0x1dae9aac60e0c4ce1328,28,34),(0x7631174388bc8a1dde0,28,53),(0x36817ee472924fc1c30,29,29),(0x4079a8f5b927fc2fcc0,29,35),(0x26135473e2c5c88ddd4,29,45),(0xc96dfae04cec271eb18,29,50),(0x278b9e800b9cf6a1ac,29,52),(0x13ed4c9c927ab2f1a8c,29,53),(0x1577bb4e815a38b8ad8,29,54),(0xd8578ab1901c45cb94,29,58),(0xd72ad9181d6d6f96da0,31,36),(0x1676cd5894d1cea5874,31,46),(0x87460877345e050b60,31,52),(0x38f7b5f6854c293d720,32,34),(0x7781af3c92372ada7b8,32,36),(0x3a997bb987290a7fcec,32,45),(0x7d29949366e92934f10,33,34),(0xbb74a0db0f2761c834,33,52),(0x15d6631c6ae0b8fe2d78,33,58),(0x3c2c75e3ad011512ed2,34,43),(0xbeaacf4edea558d4a8,35,43),(0x1de9cd262b66a5781e,36,43),(0x5505af0207b04882b34,36,46),(0x277c17f405cb8ef2a08,38,52),(0x4ab2d16fdcb222c3f4,39,46),(0x31362deb755bbb6d43b,43,44),(0xdae05fc3d5c3a4ea0a,43,46),(0x30b7be2d14cc27d8cd,43,49),(0x3750c102e63321b0eba,43,51),(0xd86e4b957e23c8c1e98,46,52),(0x44c54f85ede7579d132,49,50),(0x13a4e302e028025196ce,49,55),(0x1ec7ecdd1f7f978c6e96,50,51),(0x2cbd0eb9c0a2a32f342,51,55),(0x6fdef5c253c40f9be46,53,57),(0x1f8e82fbef23da0ff68a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1658

namespace W113Vega13.C04.N1660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x68cb8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013402]⟩,⟨2,0x3d75b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x2408b,0x1011010200110,[.raw 2 0x1d77fd7 14 0x138013601310223080135020004]⟩,⟨2,53739,0x110120101100,[.raw 2 0x35df75f 8 0x12e020304013702]⟩,⟨2,26356,0x110210001110,[.raw 2 0x35f7f57 8 0x13002013a020c04]⟩,⟨2,62026,0x100101211001,[.raw 2 0x37ddd7d 14 0x135020004013801360131022308]⟩,⟨2,29307,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13702012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1660.length) := [(5772,0,0),(11447,0,1),(11450,0,2),(11501,0,3),(11465,0,4),(11485,0,5),(11600,0,6),(11599,0,7),(11532,0,8),(11502,0,9),(11598,0,10),(11489,0,11),(11537,0,12),(0xf13e2,0,51),(5741,1,1),(11557,1,2),(11436,1,3),(11632,1,4),(11516,1,5),(11533,1,6),(11660,1,7),(11587,1,8),(11419,1,9),(11745,1,10),(11486,1,11),(11582,1,12),(5841,2,2),(11465,2,3),(11367,2,4),(11525,2,5),(11320,2,6),(11457,2,7),(11611,2,8),(11601,2,9),(11370,2,10),(11735,2,11),(11549,2,12),(5448,3,3),(11524,3,4),(11360,3,5),(11281,3,6),(11620,3,7),(12065,3,8),(11561,3,9),(11587,3,10),(11320,3,11),(11570,3,12),(0x15ee91,3,44),(6011,4,4),(11478,4,5),(11647,4,6),(11654,4,7),(11399,4,8),(11329,4,9),(11877,4,10),(11206,4,11),(11416,4,12),(5734,5,5),(11407,5,6),(11526,5,7),(11669,5,8),(11567,5,9),(11471,5,10),(11458,5,11),(11510,5,12),(5421,6,6),(11361,6,7),(11721,6,8),(11967,6,9),(11096,6,10),(11991,6,11),(11453,6,12),(5718,7,7),(11341,7,8),(11569,7,9),(11433,7,10),(11590,7,11),(11466,7,12),(5543,8,8),(11484,8,9),(11349,8,10),(11682,8,11),(11453,8,12),(5658,9,9),(11643,9,10),(11220,9,11),(11589,9,12),(5710,10,10),(11727,10,11),(11383,10,12),(0x1c14e4,10,35),(81367,10,43),(0x374b11,10,45),(0x20af32,10,46),(0x5127f0,10,54),(0x22146,10,55),(5514,11,11),(11548,11,12),(5746,12,12),(0x1b503,12,43),(55058,13,36),(0x921c9,14,36),(40714,14,43),(0x699c1,14,52),(3730,15,43),(9885,16,43),(5810,17,43),(7047,18,43),(872,20,43),(2845,22,43),(0x12cdc7,22,44),(0xe528d,22,46),(30372,22,50),(0x7cd99,22,54),(0x844de,22,59),(0x3c6c2,24,44),(0x5420e,25,56),(0x29a4f,28,45),(0x20df3,28,53),(0x7368a,28,59),(0x803fe,29,34),(54872,29,35),(0x332b0,29,53),(0x26325,29,59),(0x89fc7,32,36),(82259,32,45),(0x4477c,32,52),(62182,34,43),(0x218c3,34,55),(0x88acc,34,57),(0x2a0493,34,58),(0x431276,34,59),(0x243de7,35,35),(0xa4a51,35,51),(0x48f711,35,55),(0x2ba8e1,35,56),(0x2119fe,36,44),(0x3580e9,36,46),(0x1a272c,36,50),(0xb0cae,36,54),(0x82e7f1,36,55),(0x3000db,36,56),(27928,38,52),(0x169693,40,51),(4856,43,46),(66905,43,51),(97542,43,54),(0x4b46b,44,44),(0xaf472,44,48),(0x1be1a0,44,52),(0x127322,44,53),(0x465f9,44,57),(74850,45,46),(0x3ca77,45,51),(0xbba4b,45,56),(0x14cd8c,46,52),(0x1aae4f,46,53),(0x378a4,48,56),(0x19f76b,50,51),(0x1167cd,50,52),(0x26103,51,53),(0x7ebb6,51,55),(0x3c2d2,51,59),(0xe5ebb,52,56),(0x17ac66,53,57),(0x28827,54,57),(0x2de3fd,55,56),(0x503bb,56,56),(0x1a08dd,57,59),(0xe6689,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1247,![3,-14,9,0,-40,3,9,-7,9,9,-20,10,9]),(37262,![0,1,-1,0,1,0,-4,-1,0,2,-2,3,0]),(159,![4,6,-9,-3,11,-3,-40,-9,2,22,-21,30,-4]),(1766,![40,7,-6,-19,10,5,9,-18,-7,-18,-16,-2,18]),(305,![3,6,1,40,1,10,12,-9,-35,-1,-7,15,-4])]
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
theorem conclusion : AffineWireTree.Solves t1660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1660

namespace W113Vega13.C04.N1664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x859fc56f2678e36fdb3d8b0,0x1000210101100,[.raw 2 0x1ff775f 24 0x13e020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x34eb528b7386e0c22a864a0,0x100100121100,[.raw 2 0x37df75f 8 0x13d020137020a04]⟩,⟨2,0x48fd9561d33343d91d822c,0x200100111100,[.raw 2 0x3fdf55f 10 0x13d02013c0133012d06]⟩,⟨2,0x3613b8baef7cb42baba6c5c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013c0133012d06]⟩,⟨2,0xc9403b6aa66dc93272a7bc,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c0201963e1937192e01962d012a0429461d281b029311]⟩,⟨2,0x4504a279d15c897a9a7aad0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13e02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x220db2c245fde8090d7213c,0x1011010200110,[.raw 2 0x1d77fd7 27 0x143b14330531142e0f2c012b1216020f080d2d13013c0135012d06]⟩,⟨2,0x55f7d3696e38ed9cdaef4c,0x1010210101100,[.raw 2 0x1df775f 29 0x13e020a04053e0f3d053b0a3905380f370533052d0a22081d02121917]⟩,⟨2,0xf940f675730e921a3cbd04,0x110120101100,[.raw 2 0x35df75f 8 0x12e020304013702]⟩,⟨2,0x11511d28c33c8df06c228e8,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020139020a04]⟩,⟨2,0xa5c10215cafefc78fe22a8,0x1011210000111,[.raw 2 0x1d77fd5 30 0x1963e7d3c193b02f7387d366431012a04293c1d281b0a0d02f717013502]⟩,⟨2,0x1247faa033f01335c8e1e7c,0x1012010001111,[.raw 2 0x1df7f55 25 0x13802143d1e3b05390a33052e052d0a220412020e040d2315]⟩,⟨2,0x1bd3d6ebf59c664c4603c68,0x1011010001211,[.raw 2 0x1d77f75 38 0x13802323d01af3c01af3b01c83902c53501963201af2e072b022650201419460e460d04bf1b]⟩,⟨2,0x14285a94ad035633256ba0,0x2011010001111,[.raw 2 0x3d77f55 10 0x13802013c0135013306]⟩,⟨2,0x17fa5276fefd8f01a611d3c,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13c0136012d020c08013402]⟩,⟨2,0x43388cb94297a01a0908d4,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b02013c0130012d0223020c0a]⟩,⟨2,0x26353b971fb9bffd41c1bf0,0x1201111001,[.raw 2 0x3f7d57d 8 0x128020136020c04]⟩,⟨2,0x142709e66721d913133f904,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13702012e020304]⟩,⟨2,0x1a0a010db7928398152d7f0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13702013d020a04]⟩,⟨2,0xea0419f30218196c66b638,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013e02]⟩,⟨2,0xafd6164a0ad617355d4468,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1664.length) := [(0x13e9d9ca74a504e71e367c,0,39),(0x19efd464961ee7735ca554c,0,42),(0x1a0dc09233d088ffee198e8,3,38),(0x2629c08ca170c84b3771d78,13,13),(0xf4ad31ca819a60411df36,13,43),(0x33fbe73215b5688308f0fe8,13,45),(0x6ba7927e48a4d26dca8d59c,13,51),(0x149dd524687a713bdaa328,14,14),(0x549bb82af30286598020200,15,44),(0x68389a94018daf670d4a60,16,32),(0x117b10d3740433b7f9f18b0,16,33),(0x49bb4415f401840969690,16,43),(0x1fdaed5a2436be091a9ed6c,16,60),(0x178d6ffb44b075efee14d58,18,18),(0xef9f4ba294e5e637b8c3ce8,18,50),(0x380f1e3563cf6fba918dfe8,18,55),(0x59beef39b53015b8a4d87e0,18,57),(0x2067b6aa33a048d2cdcded8,18,60),(0x2c62b333252594ca43f6ad8,18,61),(0x62f0b00aadb33b5a55ebc8,19,43),(0x37fe61cf3dfe908af991538,20,46),(0x3a023c9f99f1d5517d78bac,20,59),(0x1967cac1bd4d28861cbbd54,21,45),(0x1dfbe85720a9a71fc620ea8,22,22),(0x41c419cb75ceb4bf09eee38,22,26),(0x953c839b3ac49edfc068e0,22,28),(0x23fe1d3ac68ede005caa690,22,31),(0xd4c3f7cb334d7be29a55c50,23,35),(0x32bb33a90463f892eef80,23,53),(0x420a0bd3a0e88901e443200,25,55),(0x57bf986a3faf87ca8f99f30,25,56),(0x1717c4fcb97ca092b8056c4,26,44),(0x2fcc414e154b8270c7749cc,26,55),(0x436d60f497e2845057570b0,26,56),(0x11a8e48adf46fafb56197250,28,29),(0xa97bd3ab9649c4c2f5bbd8,29,43),(0x54f050068823154fc4989c,29,46),(0xa7479328cdf2dcd56438cfc,29,59),(0x95fb923e0f8111bf409ab74,30,56),(0x1c653c0d0b5720cadd2d988,30,60),(0x3c8dbcb6466a3201ae07920,31,32),(0x1d467398e5267fcdc315b8,32,32),(0x12a874a983e94e9084ce0f0,32,33),(0x4900a363d92dc3e0b401e4,32,43),(0x9564bc4387c7baac207d7c8,33,35),(0x135f17e9a564deb931d9c,33,39),(0x151aad7407c71875733b58,33,43),(0x8140c94fde481726d5f360,33,53),(0x446c0288832980212b25170,35,38),(0x42b95ff9cd8a1a2e3fa88b0,35,41),(0x55fba3475fbed11d8950a,38,43),(0x8851a405ac83f8b3dcedb6,38,45),(0x935e28661e9afb71714836,38,53),(0x28791037fa84a62b801e7b6,38,62),(0xdf49f375774dffe105c77,39,43),(0x77a5bf4af5f60c5ff6e8a,39,45),(0x2112b6f97323b2a08de10e,39,56),(0x795859e83be6b3206da7e0,39,61),(0x9f6ad0d0dda39496ffbba,41,43),(0x594bf0d6bcc5a2dfdc5976,41,45),(0x65a56840054d8bea2ba9ea,41,56),(0x22a8983269dd97c1bcac6,41,59),(0x177277b3d2f845034711804,41,62),(0xb8115e360c517a7f95ff0,42,43),(0x747145b86d9c1255113ee2,42,45),(0x7b1cefff0938c5e99bdc3c,42,53),(0x47121ea11a10c07255598,42,58),(0x388cabc8b797df5250afc,43,43),(0x599f88b050fc3e534a6b11,43,51),(0x3964f88f3c30469863b1e7a,50,51),(0x14e0dccab74cb9a228c754be,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1664

namespace W113Vega13.C04.N1665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e4b647,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013c0133012d06]⟩,⟨2,0x11d6de67,0x100100121100,[.raw 2 0x37df75f 8 0x13d020137020a04]⟩,⟨2,0x21a6370,0x1000200111100,[.raw 2 0x1fff55f 34 0x12c024b3a1939323801af363233192e01af2d042a01293224321d32170a1202de1b]⟩,⟨2,0x8020955,0x1110210001111,[.raw 2 0x15f7f55 12 0x13c0130012d020c08013b02]⟩,⟨2,0x27ce407,0x110210001110,[.raw 2 0x35f7f57 8 0x13002013a020c04]⟩,⟨2,0x1523a33,0x111001020011,[.raw 2 0x357dff5 8 0x13e020132022404]⟩,⟨2,0x187477e,0x1001010121100,[.raw 2 0x1f7775f 8 0x13202013e022404]⟩,⟨2,0x73810a,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020139020a04]⟩,⟨2,0x31125be,0x1011010200110,[.raw 2 0x1d77fd7 27 0x143b14330531142e0f2c012b1216020f080d2d13013c0135012d06]⟩,⟨2,0x1037f97,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013b02]⟩,⟨2,0x8e71241,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13b020138020b04]⟩,⟨2,0xcf71bb,0x1101210000,[.raw 2 0x3f5ddff 14 0x13b02013c0130012d0223020c0a]⟩,⟨2,0x4e524cd,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13702012e020304]⟩,⟨2,0x44893ae,0x1110010201111,[.raw 2 0x15f7f55 14 0x13c0130012d0223020c0a013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1665.length) := [(0x22e93,0,0),(0x45bb2,0,1),(0x45609,0,2),(0x458e8,0,3),(0x45aee,0,4),(0x45a3c,0,5),(0x4562b,0,6),(0x4573d,0,7),(0x45cfb,0,8),(0x45677,0,9),(0x45e59,0,10),(0x456fe,0,11),(0x45835,0,12),(0x11a12c59,0,51),(0x22e8d,1,1),(0x457fb,1,2),(0x45982,1,3),(0x45d2c,1,4),(0x45a02,1,5),(0x45463,1,6),(0x45467,1,7),(0x4563f,1,8),(0x45671,1,9),(0x45c71,1,10),(0x45e20,1,11),(0x4596f,1,12),(0x22e6f,2,2),(0x4588f,2,3),(0x4574d,2,4),(0x45633,2,5),(0x45c88,2,6),(0x45860,2,7),(0x4586e,2,8),(0x45d42,2,9),(0x454ea,2,10),(0x4570f,2,11),(0x45696,2,12),(0x22c7c,3,3),(0x45947,3,4),(0x45929,3,5),(0x45909,3,6),(0x45967,3,7),(0x458e9,3,8),(0x458dc,3,9),(0x458c7,3,10),(0x45894,3,11),(0x4595c,3,12),(0x2951ebd7,3,31),(0xe4ed9a,3,38),(0x22f61,4,4),(0x45824,4,5),(0x4540f,4,6),(0x45457,4,7),(0x45769,4,8),(0x4560b,4,9),(0x45d65,4,10),(0x45e24,4,11),(0x45a99,4,12),(0x22f89,5,5),(0x4568b,5,6),(0x45ac2,5,7),(0x45832,5,8),(0x457fe,5,9),(0x45a3f,5,10),(0x45798,5,11),(0x457e8,5,12),(0x22f47,6,6),(0x45b9b,6,7),(0x45aed,6,8),(0x45b57,6,9),(0x455d6,6,10),(0x4567f,6,11),(0x4589d,6,12),(0x22f87,7,7),(0x45abe,7,8),(0x45942,7,9),(0x4587e,7,10),(0x456ff,7,11),(0x45a18,7,12),(0x7b143b6,7,56),(0x22e62,8,8),(0x457c4,8,9),(0x45868,8,10),(0x4577f,8,11),(0x45a3e,8,12),(0x22e5b,9,9),(0x45510,9,10),(0x45845,9,11),(0x4567c,9,12),(0x22ccf,10,10),(0x45ac7,10,11),(0x45c40,10,12),(0x5d7b8b3c,10,36),(0x5d27a0d2,10,54),(0x22cc8,11,11),(0x45a15,11,12),(0xa1a6a22f,11,56),(0x22e1a,12,12),(0xa0f564d4,12,56),(0x4b27f046,13,36),(0x2adef6ed,13,45),(0x10a5f80,14,43),(0x30bc0a3,14,45),(0x1abd7ce2,14,53),(0x1f752012,15,56),(0x14a1dd72,16,56),(0x37ede0,18,43),(0x1d8da145,22,54),(0x6bc1b0c,22,55),(0xe92280,22,61),(0x2b447266,24,44),(0x1397b3e9,25,56),(0x4755f9,28,43),(0x2448b566,31,34),(0x1df799ae,31,44),(0x2b562da0,31,56),(0x1af5ed03,31,57),(0x1652222,32,34),(0x1d3e51d4,32,53),(0x212a9b75,33,34),(0xd3ddc0a7,34,35),(0x1633eb95,34,55),(0x917e5a3f,34,60),(0xc4d84cf4,35,36),(0x43fb24f,35,54),(0x1252eea02,35,56),(0xf8b71b4,35,57),(0x949bfb6c,36,36),(0x7ddc7e17,36,55),(0x393bdf3d,36,60),(0x346cdd4,36,62),(0x1d4e847,38,45),(0x19b47b3,38,53),(0x26ad29c,43,44),(0x1c4f068,43,46),(0x4759e5f,43,51),(0xe47cb4,43,57),(0xa2d9f4,43,61),(0x4fe661,43,62),(0x2df1f653,44,46),(0x16b72efd,44,50),(0x18563c76,44,52),(0x4d4253e3,44,57),(0x1f19c9a8,44,61),(0x3defbe2f,45,54),(0x10bac03f,45,56),(0xb3f47fd,45,60),(0x690b425,46,46),(0x1738b69f,46,48),(0x2c87b17a,46,53),(0x238b27f9,46,54),(0x28462b38,51,55),(0x87927ee,51,56),(0x37fd4589,51,60),(0x3f0f09d9,51,61),(0xd93cf0f,53,54),(0x17424c3,53,56),(0x28268bed,54,57),(0x25510f8f,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdbd5e,![3,26,-18,0,40,-18,-13,-10,-13,-15,4,20,26]),(78063,![25,-30,-22,0,-6,-6,-1,29,40,-24,27,5,26]),(0x1e21a9f,![4,0,1,0,1,-1,0,-1,-2,-2,-2,4,3]),(0xd9764,![35,-3,10,1,10,-13,-3,-14,-18,-19,-21,40,25]),(0x360d0,![5,35,-40,-5,28,8,7,20,-12,-12,-24,-27,25]),(0x55137,![14,-11,1,0,-6,16,-16,-7,24,23,15,-23,-40]),(0x8f6a7,![12,-4,33,0,8,-28,-11,-40,-1,4,6,33,-10]),(0x23e80,![39,40,-36,0,33,31,-39,-18,-8,-33,27,11,8]),(0x4ac6b,![40,-2,-5,0,-2,-22,28,-7,32,-17,-6,-19,14])]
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
theorem conclusion : AffineWireTree.Solves t1665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1665

namespace W113Vega13.C04.N1666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3e0909b2e9ee8195f5e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013c0133012d06]⟩,⟨2,0x286261f55b6d7cf57fe,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053d053a23361e2d012a0a1d0a1702123c11]⟩,⟨2,0xfe9c9ac1acb3f9be60,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013502]⟩,⟨2,0x80dbf0ea4c0c5b84e,0x1011012000111,[.raw 2 0x1d77fd5 28 0x4b3d193c193a32381937022b02260a200a1f0a15140e019617013502]⟩,⟨2,0x2bc63980bdfa486519a,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13d013901320222080135020a04]⟩,⟨2,0xf3489bda77963d824c,0x1011010001211,[.raw 2 0x1d77f75 31 0x138027d3c4b3b323a643902933564327d2e072b02262820320e320d02f719]⟩,⟨2,0x9b1bd1329ba3d68a08,0x100102110100,[.raw 2 0x37df5df 33 0x7d3c4b3b323a643902933564327d2e072b02262820320e320d02f719013d020304]⟩,⟨2,0x1b8806d9d3c03558986,0x110120101100,[.raw 2 0x35df75f 8 0x12e020304013702]⟩,⟨2,0x8ed13a2d54c6c6160,0x1001010111200,[.raw 2 0x1f7757f 8 0x132020139020a04]⟩,⟨2,0x481f11baff4e5c4312,0x1110210001110,[.raw 2 0x15f7f57 8 0x130020c04013a02]⟩,⟨2,0x1af656f6b1655c1b5a,0x1110210000110,[.raw 2 0x15f7fd7 10 0x13c0133013006012802]⟩,⟨2,0xaf7ed815f383a8146,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13b020138020b04]⟩,⟨2,0x3c1b8468cc83c32e30,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13b0201380224020b06]⟩,⟨2,0x4a1c6da0c01c68ea76,0x100102111000,[.raw 2 0x37df57f 28 0x135024b3d193c193a32381937022b02260a200a1f0a15140e019617]⟩,⟨2,0x9bcf065c0b5c78222,0x100101211001,[.raw 2 0x37ddd7d 27 0x13c0135012d06053c193b19330f2e0a2c012b1216040f060d2d13]⟩,⟨2,0x2b0476c58622b73994a,0x110101000211,[.raw 2 0x35ddff5 8 0x139020a04013202]⟩,⟨2,0x151a366c764e73a2d94,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13702012e020304]⟩,⟨2,0x3a5a9cbd50c71da90a,0x110210000110,[.raw 2 0x35f7fd7 21 0x13602053d053c0a2f052802210217021604121911]⟩,⟨2,0x1a1322724e0e04a879a,0x101101210001,[.raw 2 0x375ddfd 14 0x13a020b04013d0130012c022308]⟩,⟨2,0x17d0d0795288393ec,0x101101211001,[.raw 2 0x375dd7d 33 0x53a0a390a350532052e0a2d021d061c041a021806122317013d0136012c022308]⟩,⟨2,0x362ab0cc413ecdf5de,0x110120000110,[.raw 2 0x35dffd7 14 0x13602013d013c01350132012d0a]⟩,⟨2,0x6c149f50fb33b11b50,0x1001001211011,[.raw 2 0x1f7dd75 32 0x2d3d0a3505342d2c022b50230221101d121906161412040d01a0035f1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1666.length) := [(0x94113f3d8d1fca2266,3,38),(0x14c254fc3d8b46e2118,13,13),(0x3d1b31561aea80c684e,13,45),(0x60ae8eabd8e3b8a53c,13,51),(0xf776c92448823a03d2,13,56),(0x3085a892f8836fd49fe,14,51),(0x316cd94608b28c32334,14,56),(0x48e39e4bcfd855d2460,14,57),(0x269d1f16ef944bd64c0,15,44),(0x2ee0cd6987965316456,16,60),(0x35e369faefadd760c28,17,53),(0xb893fd3a7b36ab28c30,18,35),(0x10a3f362d49bdd6115e,18,50),(0x3e27db73b1871fcc738,18,60),(0x1d54c1417a774d5100,20,56),(0x53cefe45dcc2333d4bc,22,54),(0x128c31ce1ea9dc859ec,22,56),(0x8ae78fcd52033d1330,22,60),(0x152d09dc0f2d9251f8a,23,45),(0x1407d8256e499172,24,43),(0x50697f69f48f901c6b2,24,44),(0x482574a4c8626228564,24,48),(0xe5d6825a5d1fd2c1f0,24,53),(0x5dfee2cf4c9456bdf38,26,34),(0x20f4bbeff99eefd8dda,26,44),(0x23618e746cd3189bca0,26,53),(0x6c2818b46b984820136,26,61),(0x4f60a983e9ea6969c24,27,45),(0x26737e45c3c16f470fc,29,35),(0x210de631b3387c46baa,29,50),(0x7dfece33a95635d7344,31,34),(0x102323c06672db56d44,31,61),(0x7c8fc19879e5b7139c,32,53),(0xa28785e48374f3b943a,32,54),(0x4ec02ad11c9c521285c,32,57),(0x12e38c5bd4acc7bb359c,32,61),(0x76b8c26076fcd02dee2,33,53),(0x95fb11ab4cc112bfcc,33,61),(0x2c0f92c8320ab950c6c,34,43),(0x311088cb3725f5d53cc4,34,50),(0x104342023e5a5ddcecb2,34,55),(0x16bc1c6bd45c4196576,38,44),(0x2ff7c1cfef6dfc196a,38,48),(0x1fd4dca75df6a9e6193,38,53),(0x6ceb888f79bc2658c6,39,46),(0xb4de7688e7179f8672,39,56),(0x2d50fdea5247de94de8,40,40),(0x13e41dc589a390b9f,43,43),(0x14de880214a0d3f2a8a,43,44),(0x11eb730353408d7b80,43,45),(0x579d4583e709417559,43,48),(0x17239e9191c1d80dee4,43,50),(0x78ca0e664e920c3d0a,43,51),(0x14f41d1e6527fed20bb,43,53),(0x138e301efa53fabe300,43,57),(0x2abbfb2132f34c214dd,43,61),(0x3b60be2fff6fb1d35f9,46,46),(0x487a0b0044346261541,46,48),(0x40b47d5395b43dec944,46,54),(0xf399cd7ff660c81a257,46,59),(0x46f2480cbcb4f8f5189,48,50),(0x1168b5991e2341d311c0,50,51),(0x14a31122656b375db6ee,50,61),(0x7b82d041f807d3b9422,52,59),(0x103495f97d06583c5e1,53,58),(0x52a2bf7c400d36b0d29,55,55),(0x15afa4c33ad1f19165b5,55,61),(0x950838e95bc6ff0e902,57,57),(0x109357536e1a86afac64,58,61),(0x302bbc806ba7ab5ca6a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1666

namespace W113Vega13.C04.N1667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5b684,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,21072,0x1011010200110,[.raw 2 0x1d77fd7 25 0x143b14330531142e0f2c012b1216020f080d2d130135020004]⟩,⟨2,0x2b3b5,0x1011010200111,[.raw 2 0x1d77fd5 19 0x193a192e192c012b012a1e16140d4b0f013502]⟩,⟨2,44755,0x110101000121,[.raw 2 0x35ddfdd 14 0x139020a04013c0137012c022208]⟩,⟨2,19147,0x1110010201110,[.raw 2 0x15f7f57 10 0x1300223020c06013a02]⟩,⟨2,7132,0x1110010201111,[.raw 2 0x15f7f55 12 0x13802240223020b08013b02]⟩,⟨2,28661,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020b06013b02]⟩,⟨2,43897,0x110101001120,[.raw 2 0x35ddf5f 14 0x13c0139012c020a080137022204]⟩,⟨2,38734,0x110120101100,[.raw 2 0x35df75f 10 0x1380135012e06013702]⟩,⟨2,31832,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13b020138020b04]⟩,⟨2,31968,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02013802240223020b08]⟩,⟨2,36478,0x110210001110,[.raw 2 0x35f7f57 8 0x13002013a020c04]⟩,⟨2,47401,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,34845,0x110101000211,[.raw 2 0x35ddff5 8 0x139020a04013202]⟩,⟨2,18398,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x131020130020004]⟩,⟨2,44199,0x100101211000,[.raw 2 0x37ddd7f 19 0x13502193a192e192c012b012a1e16140d4b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1667.length) := [(1163,0,0),(5678,0,1),(5189,0,2),(4938,0,3),(4220,0,4),(3676,0,5),(5395,0,6),(4168,0,7),(4341,0,8),(5293,0,9),(4054,0,10),(4357,0,11),(4164,0,12),(0xa244b9,0,34),(0x3e5046,0,35),(0x54b7b0,0,51),(0x44bbb3,0,56),(2363,1,1),(3555,1,2),(5060,1,3),(5926,1,4),(4826,1,5),(3988,1,6),(5170,1,7),(4644,1,8),(3789,1,9),(5550,1,10),(5461,1,11),(5670,1,12),(2230,2,2),(5715,2,3),(4321,2,4),(5039,2,5),(4770,2,6),(5151,2,7),(5256,2,8),(5070,2,9),(5049,2,10),(4752,2,11),(4287,2,12),(1485,3,3),(4140,3,4),(4901,3,5),(4337,3,6),(4330,3,7),(4650,3,8),(4411,3,9),(4336,3,10),(4249,3,11),(4564,3,12),(2809,4,4),(4200,4,5),(4369,4,6),(4438,4,7),(4107,4,8),(3995,4,9),(4718,4,10),(4987,4,11),(5502,4,12),(2129,5,5),(4929,5,6),(4638,5,7),(4875,5,8),(4954,5,9),(4625,5,10),(4622,5,11),(4249,5,12),(2022,6,6),(5239,6,7),(5595,6,8),(4150,6,9),(5445,6,10),(5070,6,11),(4627,6,12),(2038,7,7),(4032,7,8),(5250,7,9),(3796,7,10),(4087,7,11),(4448,7,12),(2066,8,8),(5721,8,9),(3554,8,10),(3811,8,11),(4085,8,12),(2192,9,9),(5373,9,10),(4946,9,11),(4304,9,12),(1717,10,10),(3905,10,11),(4624,10,12),(0x6c7e4,10,46),(0xd9336,10,54),(0x2e32e,10,55),(2128,11,11),(4917,11,12),(0xe7076,11,60),(2655,12,12),(0xe4543,12,35),(0x42421,13,35),(84888,13,36),(92388,13,56),(86639,14,44),(0x856ec,14,60),(0xb6a9d,18,44),(26462,18,53),(7997,22,43),(50329,22,50),(0xec538,22,54),(0x30445,23,35),(0x19654,28,60),(0x54930,29,36),(0x2a2fe,29,46),(0x6c431,29,60),(0xc150d,32,34),(6126,32,36),(0x2763a,32,57),(0x42d35,33,34),(0x1b8163,33,36),(0x53705,33,56),(0xb629d,34,35),(67686,34,43),(0x3542f0,34,50),(0x3b846,35,46),(0x2b9860,35,51),(0x3c3808,35,56),(0x32af2b,36,46),(0x4f067f,36,50),(0x826f7,36,54),(0x2912b0,36,56),(44666,38,60),(16765,43,46),(82963,43,51),(21749,43,56),(4490,43,57),(5101,43,59),(0x1a98ce,44,44),(0x239d6c,44,46),(0x150d06,44,50),(0x112460,44,51),(0x216443,44,56),(0x20ca00,44,57),(0x1fe798,44,59),(0x1d7998,44,60),(29679,45,56),(0xa8708,46,53),(0x24e26,46,57),(76116,46,59),(0xc688b,46,60),(0xbe74b,50,51),(0x1c763f,50,60),(0x7e4b1,51,54),(0xa161a,53,57),(0x6a6da,54,57),(0x55cb8,55,56),(0xa4a9b,56,56),(0x4dc77,57,57),(0x7209c,57,60),(0x56cd4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x220f3,![0,1,-1,0,1,1,0,1,1,-1,2,-4,-2]),(1007,![3,-35,23,6,-40,11,10,5,22,23,-4,-13,-32]),(68639,![0,1,-1,0,1,1,-4,-1,0,3,0,1,-2]),(57,![40,-31,-17,9,7,12,-25,27,30,-24,37,24,8]),(577,![40,-14,-17,17,16,24,18,-9,-25,19,-21,-12,6]),(1943,![21,4,17,-40,-5,12,-11,-6,-3,-9,-6,-8,4])]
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
theorem conclusion : AffineWireTree.Solves t1667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1667

namespace W113Vega13.C04.N1670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x408e1f898df4ea5a707489ca,0x110101021001,[.raw 2 0x35ddf7d 11 0x13a021932012b01291907]⟩,⟨2,0x5e8c327338a1894caf0f2e00,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0xa3de0c02e5ac87d529af952,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052e052c021d02190416020e0a0d]⟩,⟨2,0x93da413d226772f83e36658,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,0x2cf4f31a42c4ec866b2c190,0x100101210001,[.raw 2 0x37dddfd 23 0x1380200041939193419331932012b01260a1e28166411]⟩,⟨2,0x8afc77d2ce9f57a66f2f4e2,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02323a3732372e372d022b0220021f181d021a1619180d7317]⟩,⟨2,0xc0a21ba4480c8e105595446,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02323a3232502e412d042b2d280c1d021c021b0e19340e019617]⟩,⟨2,0x17bcda8bdf1c38b90d01c5b8,0x110101000211,[.raw 2 0x35ddff5 11 0x193a012b012a1907013202]⟩,⟨2,0x4ea62aed887028d82495678c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x2556c9cbf2fd6aff1ed11fc,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x9d9cde933d9f654fa9a2cf0,0x110101001120,[.raw 2 0x35ddf5f 13 0x193a012b012719070137022204]⟩,⟨2,0x1bcc60c3e3bea30c4a7338ba,0x111011000211,[.raw 2 0x3575ff5 28 0x323a3232502e412d042b2d280c1d021c021b0e19340e019617012c02]⟩,⟨2,0xd5703a373b36c8c90c21bfc,0x111211000011,[.raw 2 0x3575ff5 12 0x1360131012d020008012c02]⟩,⟨2,0x138da30407f237556ee6a96e,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360223020c06012802]⟩,⟨2,0x1d82a8a9cc8351dc2b72c0d6,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩,⟨2,0x36ef3d8a0a14512568ea732,0x111011020011,[.raw 2 0x3575ff5 27 0x323a3732372e372d022b0220021f181d021a1619180d7317012c02]⟩,⟨2,0x810c5f868b4093e2dc5a4,0x110101020010,[.raw 2 0x35ddff7 34 0x6e3a41390538193637343733232e042b0820021e041d1a190215018c1b0132020004]⟩,⟨2,0x25d186a3cf72a4c7032b007a,0x1001010111200,[.raw 2 0x1f7757f 11 0x13202193a012b012a1907]⟩,⟨2,0x2f2610a652458c591aeb2398,0x100101120000,[.raw 2 0x37dd7ff 17 0x13802193a012b02210c180c160c0d1e0d]⟩,⟨2,0x1629f021ff8252684242b528,0x110100121100,[.raw 2 0x35df75f 13 0x193a012b012632221909013702]⟩,⟨2,0x36fbd21da290b7bce745c3ae,0x110110000120,[.raw 2 0x35d7fdf 27 0x136020f3a053905370f2f0a2d052c012b14230619061606121e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1670.length) := [(0x94d58c1ced8d2a306ffcc1ca,13,45),(0x72a51244e2cae1c150a9fba4,14,18),(0x2932e625010b4f01404750a,14,42),(0xc1a8c11e25f598afa78175e,14,43),(0x41f55594efd1eaef23081052,14,51),(0xc012830cc734a5081441a83c,15,57),(0xbd10baacb2defa3d1b4e902,16,43),(0x2a0d84bd1bfe77d4628b1ce8,16,50),(0x10f1318262949d3b24c801a0,16,57),(0x128f10c30cbb808c4b048c08e,16,58),(0x19757e3da177be5458bdf78,17,57),(0x918c99d20e9f20a729d1d70,18,18),(0x3a5e47053af2a79a9ec7e550,18,35),(0xf67c7126acb94ba5d122b44,18,43),(0xbd4374e13f1c64ce416defe4,18,50),(0x198ab2b0f63a526e7dacbbc6,18,51),(0xdc6e2bdedb950da2d52f2e92,18,56),(0x878559d8e556d1f6ab33c062,18,57),(0x744d53d50c5b351439b484a6,20,46),(0x11c477c443898d766405d40c,20,58),(0x7c35ccd1c65a767a18554338,21,36),(0x2bf67ea7ec527e196f52ba46,21,54),(0x75ede9a09d921672d5a36e80,22,22),(0x2ef44c2ef5e9e174e27467b8,22,23),(0x13ea95bf1a65a2fed0a459bc,22,25),(0x54d8cbc6e8dbf228f114a410,22,26),(0x164ed27fba00a73b013f4d0,22,41),(0x1e9bed5c18f6b17504ae879a,22,46),(0xe03bd760d41c5063ce1546be,22,54),(0x8112829159cb52b6c8ce7aea,23,46),(0x36c6be4a47f5e37821e1a044,24,24),(0x4cedce30d0200211637b944,24,39),(0x19fa0225eef7b40be74ba68,24,43),(0x3951749516d2735ee88436b2,24,48),(0x1130bd2ac79bd8c9f85664ef0,24,52),(0x7dc655a86c9b3efa1c36480,25,25),(0x454afa0c41e0e605539ef00,25,43),(0xb1e708bc2c2edae8a0e33c0e,25,55),(0xcd127dd8199fdd7401b6070,26,26),(0x700c39e408a0a321ba820f60,26,34),(0xc2a2acffd98c385cf04d50,26,43),(0xae4c0a1c758fdde4ec55ab38,26,57),(0x6dea3efe860cd8647ada0180,28,58),(0x30bd1c6b90f5f21fe8d18fb6,29,45),(0x10e9ee391e8d786395735fc,29,52),(0x39d70818b91ab94333cbba44,29,56),(0x1f89e2229a8ab6c6dd21f7f4,30,57),(0x6d64aafe5d374af4996dae,31,43),(0x3a543573a614859b714942e,31,44),(0x1649fb95ad04b0f7a7a772b6,31,46),(0x20b984fe0612a97e17427692,31,57),(0x29651d794a41a6cbd39b35b0,32,54),(0x8398a7d397d3e975fbb08796,33,58),(0x204125a6d6c5c485e8ceef62,36,38),(0xbe1ff0b51dc4be2fadfb9e9,38,45),(0x19473a0a3e5f1106149bd26,38,54),(0x114dd8e85edfbcbd00ddefd,39,43),(0xb1755aa2ca34d4578ea18ff,39,49),(0x14a6f58bd2af0a3f9c03fa3,39,54),(0xcaf4ec7d6825bd309fcb53,39,57),(0x92f7c6f89d083f9a27b1873,39,58),(0x772daa7eb1f7640dfbafe3,41,58),(0xe4f431f217631856d4e69,42,43),(0x116c11f0cc4f91d389eeb8a0,42,46),(0x387e1a5de17593280547d29,42,49),(0x1c753cbacaf584b33c9f643e,42,58),(0x351ca0083e7e27c38e561e6,43,46),(0x1edd22238ad540be9633c88b,43,54),(0xe91a8d718791dd96a785c54,43,56),(0x2ebf90022560586c01243715,45,57),(0x1d75e259edaecf6d41db4261,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1670

namespace W113Vega13.C04.N1671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5002a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,48170,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013802]⟩,⟨2,11745,0x1101211000,[.raw 2 0x3f5dd7f 12 0x1340201360223020c020008]⟩,⟨2,0x1be26,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052e052c021d02190416020e0a0d]⟩,⟨2,0x27b9d,0x1001010200110,[.raw 2 0x1f77fd7 10 0x13a020135020a020006]⟩,⟨2,675,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩,⟨2,0x1c1f4,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,35683,0x110101211001,[.raw 2 0x35ddd7d 10 0x135020a020006013a02]⟩,⟨2,61177,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,20746,0x111011002011,[.raw 2 0x3575ff5 6 0x12d02012c02]⟩,⟨2,61418,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020004012c02]⟩,⟨2,34731,0x110120101100,[.raw 2 0x35df75f 10 0x12e012d012c06013702]⟩,⟨2,5813,0x1001021011011,[.raw 2 0x1f7dd75 10 0x137012d012c06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1671.length) := [(1629,0,0),(4772,0,1),(3670,0,2),(6166,0,3),(4262,0,4),(4008,0,5),(6828,0,6),(6256,0,7),(4825,0,8),(6902,0,9),(4542,0,10),(5568,0,11),(1783,0,12),(0x1a239e,0,22),(0x4f417e,0,36),(19260,0,43),(0x211b1d,0,45),(0xea6ff,0,51),(0x1f29c8,0,56),(0x21d6a9,0,57),(2300,1,1),(4072,1,2),(6462,1,3),(3358,1,4),(4074,1,5),(7294,1,6),(6088,1,7),(4275,1,8),(5952,1,9),(5570,1,10),(6480,1,11),(2413,1,12),(2446,2,2),(3556,2,3),(5564,2,4),(5551,2,5),(4430,2,6),(5722,2,7),(5029,2,8),(5631,2,9),(4002,2,10),(3438,2,11),(5197,2,12),(1488,3,3),(4000,3,4),(3977,3,5),(5126,3,6),(7938,3,7),(1256,3,8),(6712,3,9),(6466,3,10),(4694,3,11),(7221,3,12),(2905,4,4),(6117,4,5),(4258,4,6),(3108,4,7),(6117,4,8),(3083,4,9),(4538,4,10),(4510,4,11),(6221,4,12),(2532,5,5),(4542,5,6),(3929,5,7),(6134,5,8),(3630,5,9),(3367,5,10),(4196,5,11),(5914,5,12),(1444,6,6),(5454,6,7),(3123,6,8),(6050,6,9),(6307,6,10),(4492,6,11),(5333,6,12),(1994,7,7),(5330,7,8),(4602,7,9),(5250,7,10),(6440,7,11),(1883,7,12),(1745,8,8),(4300,8,9),(5030,8,10),(3253,8,11),(9451,8,12),(1961,9,9),(5707,9,10),(6672,9,11),(4007,9,12),(0xc1ab8,9,44),(2211,10,10),(6164,10,11),(2729,10,12),(0xa15af,10,34),(0x35d62d,10,36),(0x20465a,10,45),(76541,10,56),(2021,11,11),(5167,11,12),(246,12,12),(19606,12,43),(0x6eb16,13,45),(0x67ddc,14,35),(96603,14,36),(0xd564e,14,45),(0x6596a,14,56),(24590,14,57),(7494,18,43),(0x85f73,18,44),(45871,18,54),(144,22,43),(0x4abd4,22,44),(0x3f8a0,22,48),(0x8c860,22,50),(0x99432,22,54),(0x5cf4c,22,55),(0x83d21,24,35),(0x2cc7d,29,36),(9173,29,44),(73983,29,45),(28041,29,53),(0x1cae5,31,46),(49761,31,57),(0x11645d,33,36),(0x20765,33,51),(6298,33,58),(0x34ce7,34,54),(0x29c5b,34,55),(0x15b006,35,45),(0x9fe44,35,57),(6177,36,43),(0x5c7a7d,36,50),(0x3c299e,36,54),(4203,42,44),(2083,43,48),(86980,43,51),(35135,43,54),(12094,43,57),(33621,43,58),(0xcef76,44,51),(0x54b5a,44,52),(0x182d53,44,54),(0x359af,44,58),(0xb47a3,45,46),(0x13a3ab,45,50),(0xec6b4,45,57),(0x91627,46,52),(0x8daff,46,57),(0x84656,50,57),(42413,50,58),(0x526f6,51,54),(0x325dc,54,56),(88365,54,57),(0x58ebe,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20491,![3,3,3,4,-2,0,-2,-3,2,-2,0,-1,-3]),(137,![28,27,33,40,-19,-3,-21,-29,23,-20,2,-15,-29]),(931,![33,19,6,-19,-8,16,-40,4,-32,5,28,-13,39]),(956,![27,8,16,4,-1,-14,1,-19,-6,-34,-8,40,21]),(31623,![2,-4,1,0,-3,4,2,-3,1,-1,4,0,-3]),(2447,![22,19,40,0,-27,3,-16,15,-9,-2,-3,-29,-2]),(151,![0,17,-26,-2,26,4,-40,11,14,28,-6,-19,-28]),(1621,![17,16,-5,-21,9,-17,-3,18,-15,1,-3,-19,40]),(563,![31,40,-17,33,-37,-32,23,31,-36,31,28,26,-32]),(861,![31,-17,22,1,-23,6,21,-8,3,-40,19,13,13]),(233,![18,40,21,10,1,-22,-24,-16,3,-12,-20,2,2]),(1660,![10,16,5,-34,-8,-1,-8,29,-34,4,10,-22,40])]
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
theorem conclusion : AffineWireTree.Solves t1671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1671

namespace W113Vega13.C04.N1674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3d3794201b92734f2,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013102]⟩,⟨2,0xb2999650734040484,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020138020904]⟩,⟨2,0xf3985d3baecafb5ce,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013402]⟩,⟨2,0x5e9b12bf8e17352d4,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13b021934012b01291907]⟩,⟨2,0xbf54aa3c67e2c75a2,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c02373a1e3937383c363732552d012b02202e1d021a0c19240d01af19]⟩,⟨2,0x15f2c3a69d6d91cdc8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x644e4471f2cecfe2a,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013601330128020008]⟩,⟨2,0xedc4751c43ce8a24a,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13402013b02]⟩,⟨2,0x979a6f41b537813ce,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341e33012b0220021a161602140a0f3c110138020004]⟩,⟨2,0xd5c7b6f42d9926ace,0x100101210001,[.raw 2 0x37dddfd 23 0x13802000419341e33012b0220021a161602140a0f3c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1674.length) := [(0x9ea5f0c4ce8a3272b2,0,56),(0xc98e9ef3ccd944a85e,10,48),(0x12c65464c11f98f8fc4,10,52),(0x138109fda6506ec4ecc,10,54),(0xfcd1f5af10bf721980,10,55),(0x91d09b35cf06881c34,10,58),(0x3bd5374c8d88351e20,13,34),(0x7247a5de335e3c918,13,45),(0x11497a2566e4c197a2,13,59),(0x972317975069aba7c,14,45),(0xf5d901307827378f2,15,44),(0x3e828f0a318eade2,18,43),(0x1399c8218057fee070,18,44),(0x422d195975bda9201c,18,56),(0x7aef2d11d48dfb30,20,43),(0x21b08fe4a7aad323c,22,22),(0x3eee9989d48c731660,22,34),(0x379f0938c6f75ea566,22,50),(0x5080e078bb30246006,22,54),(0xaa0f1d9ea47bec1f4,22,55),(0xde57c55a13bd7e456,22,57),(0xd9443774a55f255b6,22,58),(0x1f0a3fcbc8f71699b0,23,36),(0x97ea8653814cf2ce,23,43),(0xd270dce0de93d1c40,24,34),(0x7e0db79e23b7c3e328,24,36),(0x191098545f619bce5a,24,51),(0x1efe186622b0d65844,24,52),(0x672e54072ea6ca7b8,25,29),(0x2aba8a4615a53113c8,25,34),(0x26065d9fb51a23cd98,26,44),(0x27d6360873b427d7b0,27,36),(0x259d70e5917caf63e8,27,56),(0x6ae36720ba5a01ed8,29,29),(0x63b663b01321a09300,29,34),(0x40097bfe63bf915a28,29,35),(0x15a10ab4e00d0512e4,29,36),(0x111978be57dd06e46,29,43),(0x423bac58c3e2d29dd4,29,45),(0x15063617b55345dd70,29,54),(0x1fb50a62fa9a7135e6,29,56),(0x19d8286a403c381778,31,36),(0x37ef859d24a2e5e,31,43),(0x3eb490175c8b00168,31,44),(0x6f699720586bfc00e,31,56),(0x6e336785d0b3c8fb28,34,34),(0x1d904651d3a5358324,34,55),(0x9e2b38d6862c3cc478,34,58),(0x334aeda8c62289100,36,43),(0x25f202e2916d3f1e6,36,54),(0x8c97827fde8ba28ac4,36,55),(0x19bc67b330fe04ed066,36,58),(0x2dbbe2a6fe0b0bc62,37,43),(0xbbebaf1c8bf281a00,38,52),(0x12efbfe4dc00cbd6,39,43),(0xe4efd938d6b1a7d9,41,54),(0x2971386845dd25ba,42,43),(0x9eb05cb2af19e3112,43,44),(0x2cef7ae58aa972e74,43,49),(0x6f353f8955a116387,43,51),(0x6dddbb8641d67fd0a,43,54),(0x20d0c4a51c7ce1ef8,44,53),(0x3097907f8dc7b3f259,44,56),(0xc1be534793aa76c83,44,59),(0x2f3d32c0d1d837f3ca,45,49),(0x4d30110a55f5f058e6,45,58),(0xc0767d2d97efba14e,46,53),(0x2427b76c15bee3d314,48,54),(0x1276e118493325c9cb,48,58),(0x1306fb4ae299ff6e42,50,51),(0x343f3b512a319550cd,51,52),(0x9bc2759b1f321fe7b,51,54),(0x2904aa129f8a867dbf,51,55),(0x1905cdc7d4b734546e,51,57),(0x8883a398cbfc210cc6,51,58),(0x4b0934ae9c6e0a4fdc,52,54),(0x2bf98600dfcb575c81,52,58),(0xa00e88cd862c8aaeeb,53,54),(0x323e62fda764a15c2f,54,54),(0x7cf63f618dcdb76438,55,55),(0x504d65ef1544f0528e,56,59),(0x89e638398cb4b99a51,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1674

namespace W113Vega13.C04.N1676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,27711,0x1010110101120,[.raw 2 0x1dd775f 31 0x503a46354b33052f032b02b6240221021e02191e164014041001f519013c02]⟩,⟨2,0x2bb27,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c02643c643a01c83901c82e01c82d132b04260a1d461c6e1b780e6e0d06eb19]⟩,⟨2,3615,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,77194,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c020a3b0f360a330a2d0a24021d021b0217021602121e001917]⟩,⟨2,9229,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0x23899,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b0201300223020c020008]⟩,⟨2,26282,0x200100111100,[.raw 2 0x3fdf55f 14 0x13c012e012c0203080133020004]⟩,⟨2,18182,0x1210110101100,[.raw 2 0x1dd775f 10 0x12e020c020306013c02]⟩,⟨2,11173,0x101001020011,[.raw 2 0x377dff5 27 0x13c021e3b3c3a05331e301e2c01263c2402180a140a0d0a0a5a17]⟩,⟨2,0x21ff3,0x101001010021,[.raw 2 0x377ddfd 31 0x13c02503a46354b33052f032b02b6240221021e02191e164014041001f519]⟩,⟨2,27760,0x111001020011,[.raw 2 0x357dff5 10 0x13c020a04012c020704]⟩,⟨2,24284,0x1001010121100,[.raw 2 0x1f7775f 10 0x13202013c0224020a06]⟩,⟨2,36350,0x1011010200110,[.raw 2 0x1d77fd7 25 0x143b14330531142e0f2c012b1216020f080d2d130135020004]⟩,⟨2,10900,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013502]⟩,⟨2,28663,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341e33012b0220021a161602140a0f3c110138020004]⟩,⟨2,34298,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩,⟨2,55882,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,42169,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052e052c021d02190416020e0a0d]⟩,⟨2,69968,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020128020c04]⟩,⟨2,12164,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,20382,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1676.length) := [(3419,0,0),(7156,0,1),(7005,0,2),(6960,0,3),(7126,0,4),(6752,0,5),(7229,0,6),(6820,0,7),(6872,0,8),(7187,0,9),(7272,0,10),(6607,0,11),(7114,0,12),(0x1348c6,0,34),(0x121d39,0,35),(0x177052,0,36),(95412,0,53),(0x352a0,0,58),(0x198436,0,60),(3464,1,1),(6833,1,2),(7104,1,3),(7352,1,4),(7031,1,5),(6953,1,6),(6996,1,7),(6961,1,8),(7137,1,9),(6980,1,10),(6707,1,11),(7200,1,12),(3806,2,2),(7095,2,3),(6255,2,4),(7092,2,5),(7730,2,6),(6145,2,7),(7149,2,8),(7413,2,9),(6913,2,10),(6812,2,11),(7177,2,12),(3491,3,3),(6930,3,4),(6977,3,5),(6977,3,6),(6974,3,7),(7001,3,8),(6981,3,9),(7012,3,10),(7009,3,11),(6962,3,12),(0xa8a33,3,46),(3901,4,4),(7053,4,5),(5963,4,6),(7952,4,7),(6682,4,8),(6510,4,9),(6662,4,10),(7573,4,11),(7146,4,12),(3437,5,5),(7104,5,6),(7013,5,7),(7082,5,8),(7008,5,9),(7269,5,10),(6698,5,11),(6765,5,12),(3616,6,6),(6457,6,7),(7326,6,8),(6878,6,9),(6875,6,10),(7504,6,11),(6887,6,12),(3985,7,7),(6660,7,8),(6832,7,9),(6990,7,10),(7109,7,11),(7062,7,12),(3412,8,8),(7217,8,9),(6783,8,10),(7212,8,11),(7330,8,12),(3385,9,9),(6981,9,10),(7296,9,11),(6798,9,12),(3200,10,10),(7869,10,11),(7524,10,12),(0xaef60,10,34),(0xc822a,10,54),(0x27104,10,60),(2910,11,11),(6391,11,12),(3177,12,12),(0x1546c0,12,53),(0xd9955,14,36),(0x62eb5,15,45),(0x5a2ea,18,35),(19014,18,43),(0x336f5,18,53),(3979,18,56),(0x54f3c,18,58),(0x3d836,19,44),(51070,20,45),(0x44cf6,22,22),(31364,22,48),(0xd92e0,22,54),(93370,22,55),(0x1cbfe,22,57),(49711,22,60),(90190,24,35),(0x75ec2,24,36),(1532,24,43),(0x228e0,25,44),(20479,27,45),(0xf4e31,29,36),(0x96dfb,29,45),(0x4aa0f,29,56),(0x373f1,31,57),(57787,33,44),(0xd2960,34,58),(0x2d470,34,60),(0x1d6d60,35,54),(5071,36,38),(0x1d8b09,36,46),(0x2bc26d,36,48),(0x132ed6,36,57),(0x3b1d8,36,58),(42613,43,51),(54617,43,54),(0xeb018,44,53),(14964,44,56),(0x257c8,44,57),(0xf2fa7,44,58),(0x26bdd,45,51),(0x55812,48,56),(0x59d8d,51,55),(0x512a2,51,56),(0xa5a4c,51,57),(0x5f0b6,51,58),(0x43eb4,51,60),(0x719ff,52,57),(0x74f06,53,54),(0x4c0e1,54,56),(0x38c14,55,58),(0x26158,57,57),(0x4ad6a,57,59),(0x8d0c0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(514,![3,-3,32,0,-40,0,28,-36,10,10,2,-2,-1]),(50501,![1,0,0,0,-2,1,-1,0,-1,-1,-3,4,2]),(242,![11,4,1,0,-16,11,-13,0,-8,-7,-28,40,20]),(662,![30,40,1,0,14,-16,-14,-28,-6,-2,0,-17,17]),(504,![40,-22,-11,0,6,21,9,-2,1,8,-14,-12,-10]),(247,![21,9,20,0,-14,0,-31,12,32,-32,12,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t1676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1676

namespace W113Vega13.C04.N1677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3aa0e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,71655,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c02193c323b643632334b2d012b012a141d14170a1201c800019617]⟩,⟨2,71236,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f3905320f2e0a2d012b0221021d041c041b080e080d3217]⟩,⟨2,56228,0x1110010201111,[.raw 2 0x15f7f55 12 0x1300223020c020008013b02]⟩,⟨2,51903,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b0201300223020c020008]⟩,⟨2,73502,0x1101211000,[.raw 2 0x3f5dd7f 12 0x1340201360223020c020008]⟩,⟨2,30824,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341e33012b0220021a161602140a0f3c110138020004]⟩,⟨2,76081,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360223020c06012802]⟩,⟨2,2496,0x1110010201110,[.raw 2 0x15f7f57 12 0x1300223020c06013b020004]⟩,⟨2,0x1e95f,0x1110210001111,[.raw 2 0x15f7f55 10 0x130020c020006013b02]⟩,⟨2,47502,0x1000120110100,[.raw 2 0x1fdf5df 10 0x137012e012c06012d02]⟩,⟨2,52071,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,69400,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x13c02193932380537192d032b46234622141d061a02191412100d6419]⟩,⟨2,6529,0x1000100110120,[.raw 2 0x1fdf5df 11 0x192c012b01291907012d02]⟩,⟨2,7447,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,17706,0x101001210011,[.raw 2 0x377ddf5 29 0x193932380537192d032b46234622141d061a02191412100d6419013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1677.length) := [(78,0,0),(1884,0,1),(1987,0,2),(1588,0,3),(1486,0,4),(2163,0,5),(1584,0,6),(1535,0,7),(557,0,8),(2813,0,9),(1551,0,10),(1605,0,11),(1566,0,12),(0x29634,0,22),(0x2c7512,0,34),(0x2152b4,0,35),(0x205149,0,36),(0x27c24,0,43),(0x1aaa38,0,60),(293,1,1),(511,1,2),(2052,1,3),(2066,1,4),(2032,1,5),(2180,1,6),(1871,1,7),(1893,1,8),(2226,1,9),(1885,1,10),(2023,1,11),(2070,1,12),(251,2,2),(2049,2,3),(2003,2,4),(2114,2,5),(1981,2,6),(1938,2,7),(1987,2,8),(2185,2,9),(2014,2,10),(2032,2,11),(2001,2,12),(797,3,3),(1596,3,4),(1604,3,5),(1584,3,6),(1613,3,7),(1611,3,8),(1586,3,9),(1651,3,10),(1609,3,11),(1596,3,12),(0xec2bd,3,57),(822,4,4),(1575,4,5),(1721,4,6),(1625,4,7),(1557,4,8),(1588,4,9),(1539,4,10),(1613,4,11),(1706,4,12),(814,5,5),(1287,5,6),(1699,5,7),(1987,5,8),(1332,5,9),(1821,5,10),(1616,5,11),(1472,5,12),(1030,6,6),(1622,6,7),(1628,6,8),(1352,6,9),(1405,6,10),(1623,6,11),(1812,6,12),(804,7,7),(1629,7,8),(1707,7,9),(1634,7,10),(1650,7,11),(1607,7,12),(445,8,8),(2407,8,9),(1520,8,10),(1563,8,11),(1633,8,12),(382,9,9),(1825,9,10),(1619,9,11),(1448,9,12),(0x84341,9,56),(868,10,10),(1602,10,11),(1529,10,12),(0x1ed172,10,48),(803,11,11),(1605,11,12),(854,12,12),(0x28075,12,43),(0x7892e,14,34),(0x7be0b,14,45),(79979,14,53),(0x46633,15,45),(0x4a2ef,18,35),(35502,18,43),(0x33bc3,18,53),(0x27436,18,56),(68358,18,58),(70437,19,45),(0x90b1b,22,50),(0xb9c21,22,54),(86408,22,55),(28182,22,57),(0x44e2d,22,58),(0x60db3,23,44),(0x333c7,24,35),(0x59654,24,44),(0x2504d,26,45),(4911,29,43),(9639,29,45),(0x71aa1,29,48),(0x1a50b,29,54),(0x78904,29,56),(95907,29,57),(29997,29,58),(0x31d2a,29,60),(0x36281,31,34),(0x64cd4,32,44),(0x4c159,33,34),(0x3da7b,33,45),(41113,34,43),(0x153df0,34,58),(0x5a835,35,40),(64229,36,43),(0x3a3845,36,50),(32447,36,54),(0x28e2f2,36,58),(4734,38,44),(3550,43,43),(41374,43,46),(10555,43,48),(91975,43,51),(65946,43,54),(39571,43,60),(0x37a8c,44,52),(0x3f4d1,44,57),(66858,46,53),(0x612d2,48,56),(0x15d71c,48,60),(0x46522,51,54),(0xbff1e,51,57),(0x1cfe5a,51,58),(0xa0eaa,52,56),(0x502e5,52,58),(0x1eb327,53,54),(51951,53,57),(0x80d75,54,56),(0x1cad8,55,55),(0xada08,56,60),(0x4fd18,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78682,![1,-2,2,0,-3,1,1,-2,0,0,-2,4,2]),(0x37126,![1,3,-2,0,2,0,-3,0,-2,-1,0,3,4]),(1471,![13,-7,8,0,-11,24,-40,2,3,16,20,0,-21]),(3143,![40,5,3,0,2,-13,-3,2,28,-31,4,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1677

namespace W113Vega13.C04.N1678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1dab5,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c020a3a05371e360a330f2e1e2d012a041f121d1017041614005519]⟩,⟨2,0x2fe60,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x277fa,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f3905320f2e0a2d012b0221021d041c041b080e080d3217]⟩,⟨2,7022,0x110120101100,[.raw 2 0x35df75f 10 0x12e012d012c06013702]⟩,⟨2,72887,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013502]⟩,⟨2,28620,0x1011010201110,[.raw 2 0x1d77f57 27 0x535143419330532012b022016160414080f020d3c150138020004]⟩,⟨2,16838,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013802]⟩,⟨2,25061,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360223020c020008013402]⟩,⟨2,79399,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,36922,0x1101211000,[.raw 2 0x3f5dd7f 12 0x1340201360223020c020008]⟩,⟨2,48488,0x110120100100,[.raw 2 0x35df7df 10 0x12e020137012d012c06]⟩,⟨2,62619,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13702012e012d012c06]⟩,⟨2,14911,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,90494,0x1110210000111,[.raw 2 0x15f7fd5 10 0x136020c020006013402]⟩,⟨2,10255,0x110210000110,[.raw 2 0x35f7fd7 8 0x13602012f020004]⟩,⟨2,26983,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1678.length) := [(816,0,0),(2495,0,1),(2264,0,2),(2437,0,3),(2758,0,4),(2287,0,5),(3352,0,6),(2445,0,7),(2318,0,8),(2952,0,9),(2008,0,10),(2361,0,11),(2528,0,12),(0x248d19,0,22),(0x65d705,0,35),(0xe756ed,0,36),(0x11a741,0,54),(0x31a131,0,58),(1331,1,1),(2603,1,2),(2590,1,3),(2462,1,4),(2561,1,5),(2518,1,6),(2432,1,7),(2530,1,8),(2754,1,9),(2509,1,10),(2559,1,11),(2371,1,12),(1176,2,2),(2601,2,3),(2611,2,4),(2523,2,5),(2663,2,6),(2437,2,7),(2522,2,8),(2873,2,9),(2332,2,10),(2618,2,11),(2476,2,12),(1255,3,3),(2572,3,4),(2495,3,5),(2662,3,6),(2594,3,7),(2500,3,8),(2502,3,9),(2505,3,10),(2507,3,11),(2625,3,12),(0x66c42,3,32),(0xfaaad,3,46),(1257,4,4),(2625,4,5),(2454,4,6),(2532,4,7),(2642,4,8),(2446,4,9),(2681,4,10),(2543,4,11),(2515,4,12),(1201,5,5),(2927,5,6),(2764,5,7),(2392,5,8),(2461,5,9),(2413,5,10),(2364,5,11),(2854,5,12),(793,6,6),(2230,6,7),(2948,6,8),(2578,6,9),(2931,6,10),(3003,6,11),(2085,6,12),(905,7,7),(2894,7,8),(3211,7,9),(2375,7,10),(2927,7,11),(1605,7,12),(1182,8,8),(2330,8,9),(2508,8,10),(2331,8,11),(2990,8,12),(901,9,9),(2919,9,10),(2257,9,11),(3310,9,12),(1110,10,10),(2572,10,11),(2334,10,12),(0x1e834,10,22),(0x4b0dc2,10,34),(0x37c7b,10,35),(0x54f93c,10,36),(0x1e0a0f,10,45),(0x1ee3e9,10,54),(0x984cf,10,57),(1146,11,11),(3030,11,12),(689,12,12),(0x2c657d,12,35),(0x19cf8,12,43),(0x673fe,13,35),(33750,13,45),(16214,14,34),(0x59ba3,14,35),(0x3365a,14,45),(37551,16,44),(0x27c78,17,44),(64903,18,44),(13412,22,33),(29555,22,43),(82697,22,48),(0xe0206,22,50),(0x70fda,22,54),(0x3b729,24,35),(94000,27,45),(27931,28,57),(46681,30,44),(13810,30,45),(0x208f0,31,35),(78990,31,45),(19500,32,46),(0x9caa9,33,36),(0x4ab5e,33,58),(44207,34,43),(0x1ce32,34,48),(0x955f5,34,51),(0x32c9b,34,55),(0x3d135,34,57),(0x46e84,35,48),(0x187cf,35,55),(0x1a965,36,43),(0x565029,36,50),(0x333d37,36,54),(32045,43,44),(21553,43,45),(31605,43,46),(80568,43,51),(51240,43,58),(0x2755c,44,46),(0x5a332,44,53),(0x8e4c7,44,56),(0x1dc45,44,57),(7392,45,48),(0x990d6,46,46),(0x5adef,46,52),(0x76050,46,53),(0x5c250,46,57),(0x1428e1,46,58),(0x6136e,48,58),(0x281a7,50,53),(0x77f76,50,58),(0x3cffe,51,57),(0x8d419,52,52),(0xcb195,56,58),(0x98e8b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a071,![0,1,-2,0,2,1,0,1,1,0,2,-4,-2]),(1236,![0,4,-40,1,31,1,-26,12,-2,11,-7,25,28]),(935,![3,-6,-5,3,-1,11,-21,-32,17,26,-5,19,-40]),(904,![40,5,15,3,-9,10,-33,7,8,-21,25,7,4])]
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
theorem conclusion : AffineWireTree.Solves t1678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1678

namespace W113Vega13.C04.N1681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xc93e9f9c6c8f2678,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0xd0a7272106ca7b8,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13802052e0a240221021f021b0219020e0f0f]⟩,⟨2,0xb8a7f0ad73af20,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013302]⟩,⟨2,0x133c000d9236488,0x100101211000,[.raw 2 0x37ddd7f 28 0x1350202933702932e0b2b012a0a1d0a1a781678150a0f6e0d04d815]⟩,⟨2,0x1a524ff161d95f0,0x1011010200111,[.raw 2 0x1d77fd5 28 0x2933702932e0b2b012a0a1d0a1a781678150a0f6e0d04d815013502]⟩,⟨2,0x7bb76decee50240,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1936012b0129190701360130012e06]⟩,⟨2,0x13d59e0d31b6f8,0x110110201100,[.raw 2 0x35d7f5f 15 0x1360130012e061936012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1681.length) := [(0x242e7aefd4741170,0,22),(0x5636483383c0cb60,0,31),(0x943b35e9ba280a60,4,36),(0x97a586639ad8830,10,22),(0x491e396da73353f0,11,11),(0x1c3e4f1e49b5bd990,13,35),(0x2d75fdfe02b84218,13,45),(0xbec0dde6119d184,14,43),(0x858d1ce502377bcc,14,45),(0x130cdccd41a667b90,14,54),(0x20211ae47e1319d8,15,54),(0x106d4a46934185c4,16,44),(0x27ab3c1a636df0,17,43),(0x37c8cc851bd2998,17,45),(0xac97a42a976cfac0,17,46),(0xf9b4b95ad45e346c,17,54),(0x13d59e0d31b6f80,22,28),(0x28b27a241b46520,22,34),(0x176c8b8780a22e90,22,35),(0xa0e15e66d71be378,22,46),(0xe0a4625246a9d884,22,54),(0x13fc7aeceadf6a8,23,34),(0x5b1f4f0c44400744,24,46),(0x90c3ce03e4da8828,24,56),(0x9179932cd580d38,25,29),(0x4611848c46b960a0,25,34),(0x30332125d212a364,25,52),(0x236825e1526a5ace0,26,36),(0xc9ee88b4ab7f9d0a,26,45),(0xcd8bb15ed79cd24,26,55),(0xf902b1bb3102255c,26,56),(0x5a58a3b78f024ec,28,43),(0x7180bf548408688c,28,45),(0x5fcf234a9734cf40,28,46),(0x9179932cd580d38,29,29),(0x397b88482e80a364,29,56),(0x108dfae25fb2a4e8,31,43),(0x1fad17f2890a90578,31,46),(0x1409f6acb199a80,31,53),(0x11c8021bea674b638,31,54),(0x2ddd43f90c7fa9dc,32,46),(0x27963c14218622dc,32,54),(0x86fa92909f22cbdc,32,55),(0x72bbe200a19702e0,32,56),(0x424a49d2782ed6610,33,36),(0x188ffbba978e34d58,33,45),(0x67e7affb9b90fdf8,33,51),(0x13361a7b4edf491e4,33,56),(0x3642037f5045330,35,39),(0x2417f52f35981388,35,41),(0x13177ec246bad8,35,42),(0x3e4896fd7a140b3c,36,40),(0x24e1203a6afc830,36,44),(0x5bc068343e0d5ab0,36,48),(0x494a1368481d87838,36,50),(0x459c39b2a002c54d4,36,52),(0x1efdc6f49dade38,36,53),(0x155a2b8ec5769e8,38,43),(0xb281f0e1b8aa61f,38,45),(0x13cf8b2d7c57c390,38,46),(0xd6508dad5e4fa04,38,54),(0x133d123ccc1ef3a,39,46),(0x94f2f3cc8bddcf6,40,40),(0xe97ae09462e34a0e,40,55),(0xe5eda85f8a0841e,42,44),(0xa349fd149e4e668,42,48),(0x2baa82b4464ea2a,43,43),(0xce838a0a51ffa8a,43,44),(0x1feaeefbb0af3c08,43,45),(0x32d26aa5567136ce,43,46),(0xb5f8eaadebb961c,43,50),(0x2be7434b47003b54,43,54),(0x245fe9ed342ce95a,43,55),(0x66cd1ed3d1f9a34c,44,51),(0x73c4dbff1430da36,44,55),(0x29a6654c18f588ce5,45,50),(0x149d04f229470e0f6,45,54),(0x1790a38ade8cd7c44,46,55),(0x18d2384bf4731fbe0,48,51),(0x4ce83d2cce179a0e,48,54),(0x15707ed92fe3723e4,50,51),(0x1a2fb95adc2f32208,50,55),(0xc3e94b53e36b4894,52,52),(0x576b1a3fcc67ba4,53,53),(0x5b23c1036eee5f3c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1681

namespace W113Vega13.C04.N1683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9fd79f6ce20053f1e0,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0232383232282e2d2d022b2328101d061c061b0219240e019617]⟩,⟨2,0x7f90a618bed2097940,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201380137013306]⟩,⟨2,0x16bea2bf971a0516c4,0x1011010200111,[.raw 2 0x1d77fd5 28 0x2933702932e0b2b012a0a1d0a1a781678150a0f6e0d04d815013502]⟩,⟨2,0xb80b4eeb117ddfffc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1380222020c06013402]⟩,⟨2,0x223f57ae4831e316c0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x138020c04013402]⟩,⟨2,0x287db77e4994289808,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020138020c04]⟩,⟨2,0x319881a99d2681c5dc,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1936012b0129190701360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1683.length) := [(0xb6b9f086dc79a78ddd4,4,36),(0x78175bc1c23cfcb2018,4,57),(0xe955838324546f5220,11,11),(0x572e2c6936cd984954,13,51),(0x2b447b29e1e869c8a8,13,53),(0x5c4f520e0cabcd8de,14,43),(0xcfb3380903888bd5b2,14,46),(0x1a9c22546655a48d350,14,54),(0xe09a6e6aad93d8974,15,48),(0x43ea5bdfaca16fbe88,16,54),(0x20c0f4b93c18c4f34,17,43),(0x9a7cbd0e310f4b2152,17,45),(0x5efffc517ac20868,18,43),(0x4c4c0a9d47c8c301a4,18,54),(0x9112db4a554f608ce,20,45),(0x256d8bb77d58f886fc,20,48),(0x398ba9ae99716c11d2,21,45),(0x7196b47ecb9d4aa4ee,22,45),(0x1a8642ee23d74514ac,22,46),(0x95a9f8f8f0c39f020,22,48),(0xec0d66e62a225c24,23,43),(0x75c6d7d3d5a901955c,23,45),(0x706b4a28fc1586e3d0,23,56),(0x1ee5945d45b651a51c,24,45),(0xd4592a243bc1dc8ec,24,48),(0x785b1e99c55b413384,25,54),(0x942a2a6d7cd75f7c4c,25,55),(0xca16d9ffe194aa7180,26,36),(0xa857ede4739d37e388,26,45),(0x210519b3153974154cc,26,55),(0x56fac0f386baeba2e8,26,57),(0x36928f4e367b237be,27,43),(0x3dcf190276138302d2,28,45),(0x6384a6a38c3a32da04,28,55),(0x109a4c40b874435df0,29,36),(0xa9700d7a7d577324d8,29,45),(0x10c8749f40c545df538,29,53),(0x7906eea25ccda94404,29,55),(0x2e65e18822676801a,31,43),(0x6e435ad1f9ba93140c,31,46),(0x18e4c3f39a2333bcd4,31,56),(0x7f1855b694f889540,32,48),(0x15784e62feb513dcf40,32,55),(0xec0d66e62a225c24,33,43),(0x5b1940df75fe2a2a02,33,45),(0xa8c84b0d34fd84f70,33,51),(0x8579bfe05f3f03f974,33,53),(0x5f8e2d45069bfe71b0,33,57),(0x9749efa51693ec124,35,39),(0x3d38793fd3e409ef00c,35,51),(0x2fdab548df55b413082,36,40),(0x6f6bf440afd85a4e50,36,50),(0x167326a7ba1e0e88584,36,52),(0x1fd753ef8577d08b,38,43),(0x8a529727265cd1470,38,45),(0x507dde7e9d5eb461e,38,46),(0x204dd7bdd457c2b1ac,38,55),(0xf5305c89c4542fb5,39,43),(0x115348b77521afb09f,39,46),(0x121c8941bb81a7c8a4,39,56),(0x4a95f9fc6f71faf73c,40,52),(0xe0c1e10eb71bcff4ee,40,57),(0x113805c0cd8852ec74,41,55),(0x19df315d6fc8f9cba,42,43),(0x60d7a42bda8378247,42,45),(0xacc8a648697df059b,43,54),(0xfdb7b3b26a3dc6f3e,43,55),(0x8c6d896f77cb0e0f3e,44,48),(0x22b4bc3849f7b0a37f6,44,50),(0x171d2a2ef6cbb53cf3c,44,53),(0x23bea5d0e1b56e073ab,46,46),(0x16d32b29ad4050b45c4,46,52),(0x15bf48e2cd5b240807d,46,54),(0xe1f2d4457853ae9eed,46,55),(0x252fd306fd1d21bffbc,50,51),(0x2cd70ed43c19bc6d512,50,53),(0x15708ecbbfb2af04f4,50,57),(0x194d30d5fe3a781c340,51,56),(0x25ddaab3a3ef55c33c6,52,52),(0x20958b3de2c70ac390,52,57),(0xd7e923c4542107f0e8,53,53),(0x3011b9f5d4c3d2fc60,53,55),(0xa106db5c38f1bd722,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1683

namespace W113Vega13.C04.N1684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3ab8f,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0232383232282e2d2d022b2328101d061c061b0219240e019617]⟩,⟨2,0x37c45,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201380137013306]⟩,⟨2,0x23811,0x100101211000,[.raw 2 0x37ddd7f 28 0x1350202933702932e0b2b012a0a1d0a1a781678150a0f6e0d04d815]⟩,⟨2,40203,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1380222020c06013402]⟩,⟨2,94795,0x1110012000111,[.raw 2 0x15f7fd5 8 0x138020c04013402]⟩,⟨2,0x2e941,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1936012b0129190701360130012e06]⟩,⟨2,3602,0x110210001110,[.raw 2 0x35f7f57 10 0x1300201380137013106]⟩,⟨2,56242,0x1210010100110,[.raw 2 0x1df77d7 12 0x1380133012c022208013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1684.length) := [(2486,0,0),(6196,0,1),(5235,0,2),(5175,0,3),(6819,0,4),(8141,0,5),(6055,0,6),(7628,0,7),(7027,0,8),(6719,0,9),(7330,0,10),(5574,0,11),(6410,0,12),(41393,0,43),(0x71f67,0,45),(0x868b7,0,51),(0x2be473,0,54),(2540,1,1),(8661,1,2),(6791,1,3),(6195,1,4),(7405,1,5),(5475,1,6),(5898,1,7),(5555,1,8),(5681,1,9),(6134,1,10),(7704,1,11),(6004,1,12),(3009,2,2),(5742,2,3),(6782,2,4),(6374,2,5),(5986,2,6),(6945,2,7),(6746,2,8),(6560,2,9),(6733,2,10),(4667,2,11),(6221,2,12),(2889,3,3),(6952,3,4),(7258,3,5),(6074,3,6),(6857,3,7),(6534,3,8),(6474,3,9),(6655,3,10),(6449,3,11),(6595,3,12),(0x22252e,3,46),(3360,4,4),(5861,4,5),(7133,4,6),(5728,4,7),(6128,4,8),(6344,4,9),(5823,4,10),(7431,4,11),(6597,4,12),(0x2b733e,4,36),(2632,5,5),(6561,5,6),(6591,5,7),(6937,5,8),(6914,5,9),(6707,5,10),(6231,5,11),(6744,5,12),(4007,6,6),(6042,6,7),(6578,6,8),(6613,6,9),(6051,6,10),(6403,6,11),(6226,6,12),(3364,7,7),(6776,7,8),(6727,7,9),(6930,7,10),(6789,7,11),(6426,7,12),(37859,7,22),(3297,8,8),(6531,8,9),(6785,8,10),(6493,8,11),(6523,8,12),(3232,9,9),(6689,9,10),(6543,9,11),(6591,9,12),(3513,10,10),(6466,10,11),(6486,10,12),(93162,10,25),(0x7bd05,10,45),(0x77f31,10,48),(0x171465,10,53),(3366,11,11),(7322,11,12),(3277,12,12),(0x3fee0,13,54),(0x74ed2,13,55),(0x4716b,14,45),(27582,14,55),(70455,17,55),(16792,18,43),(2012,19,43),(10954,21,45),(56390,22,25),(0x4b36a,22,34),(293,22,43),(48295,22,45),(0x6c909,22,50),(14022,22,56),(0x7051c,22,57),(49650,24,53),(45860,24,55),(0xdc21e,25,36),(2735,25,43),(43364,25,51),(0x76939,25,54),(0x30fdc,25,55),(0x21462,26,51),(0x89eca,29,36),(0x61f1e,29,45),(63127,29,53),(0x1c5e4,29,54),(15075,31,34),(15785,31,43),(0x302fc,32,55),(0x5993e,33,55),(0x222edc,34,36),(0x20e72b,34,44),(0x98e66,34,51),(0x7fe11,35,36),(0x2786c8,35,51),(0x97a68,36,40),(44240,36,43),(0x23b127,36,50),(0x504b8,36,54),(0x2878ef,36,56),(0x99841,36,57),(2722,42,43),(1438,43,43),(28791,43,45),(39738,43,51),(83818,43,54),(9548,43,55),(0xb9e71,44,48),(0x4362b,44,52),(60563,45,46),(0xd54bf,45,54),(0x36300,46,46),(97994,46,52),(0x635fb,46,54),(0x8505a,46,57),(34728,48,52),(0x9fb99,50,51),(0x60e45,50,55),(0x17cad2,51,56),(0x100548,51,57),(0x3f672,52,52),(0x59c50,52,53),(0x2223cf,53,57),(0xb2c37,54,55),(0x4ac97,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(698,![5,-10,6,-20,-12,8,18,7,18,12,10,-40,-22]),(589,![36,-30,40,26,-16,-10,-1,-18,-13,-8,-10,34,-1]),(1868,![3,-3,6,-13,-11,-4,1,-16,24,25,-1,-3,-40]),(49324,![4,1,-1,-4,0,2,1,-1,-1,-2,-1,0,0]),(1585,![28,40,-8,18,-5,-40,7,-4,6,7,-3,-10,8]),(3046,![16,9,10,2,-25,14,-40,24,8,3,24,-7,2])]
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
theorem conclusion : AffineWireTree.Solves t1684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1684

namespace W113Vega13.C04.N1687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x64d8e,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0x2b213,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e371932192e192d012b19280a1d021c021b021a160e32005519]⟩,⟨2,0x2f14c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,3970,0x1110012000111,[.raw 2 0x15f7fd5 25 0x1e3919373236192e012b6e2402200219180e0a0d5515013402]⟩,⟨2,0x18c88,0x1011010200110,[.raw 2 0x1d77fd7 14 0x138013701310222080135020004]⟩,⟨2,58020,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1936012b0129190701390134012e06]⟩,⟨2,53927,0x100101211001,[.raw 2 0x37ddd7d 14 0x135020004013801370131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1687.length) := [(8811,0,0),(16191,0,1),(15294,0,2),(14719,0,3),(15664,0,4),(15286,0,5),(15256,0,6),(15241,0,7),(15816,0,8),(13777,0,9),(15327,0,10),(16093,0,11),(16630,0,12),(0x27790c,0,22),(0x9d1c26,0,36),(0xb0067,0,51),(8159,1,1),(15539,1,2),(15366,1,3),(15957,1,4),(15783,1,5),(15109,1,6),(14708,1,7),(15087,1,8),(14938,1,9),(14712,1,10),(15904,1,11),(15875,1,12),(8288,2,2),(15405,2,3),(15514,2,4),(15870,2,5),(14496,2,6),(15247,2,7),(16468,2,8),(15589,2,9),(15243,2,10),(13927,2,11),(15880,2,12),(8080,3,3),(15713,3,4),(15787,3,5),(15619,3,6),(15434,3,7),(14781,3,8),(16678,3,9),(15334,3,10),(15530,3,11),(15123,3,12),(8079,4,4),(16023,4,5),(15077,4,6),(14631,4,7),(14813,4,8),(15888,4,9),(14585,4,10),(15555,4,11),(15724,4,12),(8021,5,5),(14903,5,6),(14798,5,7),(15061,5,8),(16231,5,9),(14732,5,10),(14974,5,11),(15659,5,12),(8488,6,6),(16456,6,7),(15156,6,8),(15358,6,9),(16482,6,10),(17108,6,11),(14797,6,12),(8488,7,7),(16325,7,8),(15330,7,9),(17032,7,10),(15736,7,11),(15169,7,12),(0x4f48b5,7,36),(8709,8,8),(14706,8,9),(16430,8,10),(14144,8,11),(15939,8,12),(8942,9,9),(15151,9,10),(14713,9,11),(14890,9,12),(8550,10,10),(15788,10,11),(15159,10,12),(5696,10,25),(0x6e60e,10,46),(9210,11,11),(14935,11,12),(86035,11,43),(0xcff9d,11,52),(8205,12,12),(38738,12,43),(0x13a686,13,34),(0x178d8a,13,36),(2915,13,43),(94916,13,56),(21490,14,43),(6654,15,43),(24524,16,43),(55940,18,45),(0x63737,18,53),(0x2b38d,22,50),(0xa1575,22,55),(0x1fef5,24,34),(0x6aa0b,24,36),(0x2e89a,24,52),(0xdc987,24,54),(0x3ca05,25,34),(77384,25,35),(0xbe7cb,25,36),(0x2d787,25,44),(0x3dd1d,25,51),(0x1c5a1,25,54),(0xbf973,25,56),(0x2d614,26,51),(0x9eda0,29,34),(1808,29,43),(0xd89de,29,45),(0x31163,29,48),(0x1b20b,29,52),(0x75b34,29,53),(48843,29,55),(1745,34,43),(0x1f01fe,34,44),(0x3b2b51,34,46),(0x1071f5,34,49),(40496,34,54),(0x42b0d1,34,56),(3144,35,43),(67892,36,43),(0x1c464d,36,44),(0x1c6853,36,50),(0x1ca141,36,55),(38204,37,43),(0x1f13e7,40,51),(16375,43,51),(57779,43,57),(0x43b8a,44,45),(0x31f782,44,48),(0x1d924b,44,52),(0x15fe08,45,46),(0x88f7d,45,51),(0x69876,45,53),(0xa6376,45,54),(0x20a397,45,57),(0x177139,46,48),(0xf8f9e,46,52),(0x28fb2f,46,53),(0x35859,46,55),(0x12dbfd,48,52),(0x1ca19b,48,56),(0x2dec0,49,55),(0x156483,50,51),(0xe7c0f,50,52),(0x5bf7d,50,54),(0x38476,50,56),(0x17a895,51,55),(0xd5916,51,56),(0x18875b,52,55),(0x235ac2,53,54),(0x11a089,53,56),(0x34f0b,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98623,![1,-1,1,0,-4,0,0,-2,1,1,-2,2,1]),(1632,![40,30,-13,-10,19,5,-6,-30,-25,-30,-29,33,16]),(66,![28,1,19,-23,-10,-8,-16,7,40,-34,10,-26,22]),(595,![9,-7,-23,-7,-17,-22,34,28,3,-25,30,40,-10]),(663,![40,-23,-27,31,1,7,-11,20,-12,25,14,-8,39])]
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
theorem conclusion : AffineWireTree.Solves t1687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1687

namespace W113Vega13.C04.N1690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2891475080d0eb98f773db82,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xe33584e117a8930e5c361a4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x820df996607c67577f9e54e,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x38e7ce1789579d25267be06,0x1011010200110,[.raw 2 0x1d77fd7 25 0x143914330531142e0f2c012b1216020f080d2d130135020004]⟩,⟨2,0x66cfd82702a94b7c3d0221a,0x111001010211,[.raw 2 0x357ddf5 31 0xf38193728361432192e0a2c012b0421141d020e020d1e0b1400281b013b02]⟩,⟨2,0x4029de0ab70ba891ea782e6,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0x60412c4aa9f7d7c54d9372,0x110110200100,[.raw 2 0x35d7fdf 25 0x12e026936052f052d022b0221141d021a1419161050036915]⟩,⟨2,0x734294fcdb398701718d30,0x1012010001111,[.raw 2 0x1df7f55 8 0x138020139020b04]⟩,⟨2,0x12ea739d3e3174715ca27be,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52e052c021d02190416020e0a0d013502]⟩,⟨2,0x2cb9cefd4344bcea1832e7a,0x1011010001211,[.raw 2 0x1d77f75 14 0x1380201390137012c020b02000a]⟩,⟨2,0x2d365114641c3b84c3022c,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020b06013902]⟩,⟨2,0x4c38c3ba416df9581bfb40e,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013302]⟩,⟨2,0x21220ff1d0ba70c686a41c2,0x110012001111,[.raw 2 0x35f7f55 10 0x1370203020006013102]⟩,⟨2,0x3e0982649eb70ff4dd8654,0x1011010001121,[.raw 2 0x1d77f5d 11 0x138021935012b01291907]⟩,⟨2,0x4eb9d0aad1ee67c106257ba,0x1102110000,[.raw 2 0x3f5f5ff 14 0x139020138013701360224020b0a]⟩,⟨2,0x56d6459880d5e7b18d7fc00,0x1011210000111,[.raw 2 0x1d77fd5 19 0xa3b0a38052e052c061d0219020e0a0f013502]⟩,⟨2,0x271c492b1cb8f6d55b4c536,0x1000100111201,[.raw 2 0x1fdf57d 10 0x12c0200040137020904]⟩,⟨2,0x11d9324abb92bd1509b564e,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x112d68c7606a680d6c3be78,0x1011210000110,[.raw 2 0x1d77fd7 33 0x643b2839643805372d330a31322e2d2c022b2a1d02180214140d691b0135020004]⟩,⟨2,0x16ed0040e7a7e9f4f1fd990,0x111012001011,[.raw 2 0x3577f75 23 0x12d020a390a370a36052e192c1424021d0219060e1413]⟩,⟨2,0x5ecdb2da85186df8d95d06,0x1011012000110,[.raw 2 0x1d77fd7 12 0x13801370131060135020004]⟩,⟨2,0xf887354d92519135aa38d8,0x111201010010,[.raw 2 0x357ddf7 26 0x19357d347d33062b0126781d0a14320f0a0d02ac13013b020004]⟩,⟨2,0x1cd01d4152fff7127224d96,0x1001201011011,[.raw 2 0x1f7dd75 29 0x4b3b053828360533052c022b0a24221d04170212100d5a033219012e02]⟩,⟨2,0x1895f191c865e35324e29d6,0x111011001021,[.raw 2 0x3575f7d 11 0x12d02192c012b01291907]⟩,⟨2,0x59af27edd824009d5d93f9c,0x1001001211011,[.raw 2 0x1f7dd75 25 0x6936052f052d022b0221141d021a1419161050036915012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1690.length) := [(0x19659074e13c11968c833b2,0,39),(0x163010f6b1b276e90180e004,13,14),(0x649a21b6aa5c38a0132d220,13,26),(0xd2eefdd6c145e18fb48c5c8,13,45),(0x241436def8c20c6708dd8e,14,43),(0xfd670ff6a7d6b0f31265e0a,14,54),(0x249c01371c7c071edde3ba4,15,15),(0x1a3722ce958df1df0cffa634,15,59),(0x72a10144864791c8b9f3fd0,16,44),(0x782a776b541ee97717121e,17,43),(0x5720110a3865d93183f38a4,17,53),(0x109ea94f1a2d4df7e26d012a,17,54),(0x2215159e7a757031e96285c,18,18),(0x67f7408895caeb77b97c4c,18,26),(0xabb144de7b688d9d4721d0,18,43),(0x1671d1fab0150b22345cd2,18,50),(0x493c984663f1210aa79a678,19,54),(0xbd8c78299400c4aacd1dde,20,43),(0xf5eeb5b93debfff97ad31c0,20,46),(0xc200c30e06c00e34b511744,21,45),(0x1e8568e579be608b5f6508e,21,55),(0x611e2000330e59c77caa6e4,22,22),(0x59cf44c7ccff5f80082f654,22,23),(0xc990e635c8cb785b5c4aca0,22,31),(0x3c89572360821d53b7afb4,22,43),(0xbbdde572153e363f35e71e,23,43),(0x9ffd7df1212c86b15ba44be,23,57),(0xcb174e160ab8e220925e98,24,24),(0x1688fb6fdc43391c234c7190,25,56),(0x4b698f65ec4f06467f3986c,26,26),(0x9d8d2a1337ee935bc14800,26,43),(0x2191c8f0d27cb745bf4c5504,26,54),(0xe90d4f4bbb06042694b6be,26,56),(0x40b2bf2e5265841efb9b9efc,28,29),(0x639db6ba2506f2dff37dbcc,29,43),(0x2db8e5d29532c6fae60fdb9c,29,57),(0x54355f02bc6abec70758eea,30,56),(0xa6cc3430eb4c92ebdac1610,31,32),(0x40308c0d81e6be3d66c9b24,32,32),(0x6eb166d624e3de8945985e0,32,33),(0x1d08586060038379a83c43bc,33,35),(0x24399512d82f1b001bcc2c,33,43),(0x115aaed90b4b61bcc271dce,34,39),(0x3aee734d427d5ae44851302,34,41),(0xcb4648350f85ad2f47931b4,35,38),(0x1920da301710a604896fd52,35,39),(0x481dad07d6f062e673cdb9c,35,41),(0x90941c620cfb6018dce38e,35,42),(0x41ad30c9f0f5bbe0d5eb3,38,43),(0x30e5f12f005798813ae5843,38,45),(0x2ba32a58c1570cd2d0429c2,38,53),(0x966f247bf985b3f4e7b8532,38,59),(0x47a8de5534d5c8d1502604,39,43),(0x11ef3213c2fadf0ecc744ff,39,45),(0x182652ee3c93934cfc2c101,39,50),(0x10dcf30cc943629ad981db4,39,54),(0x9ae6916ca1060335c1bb69,39,56),(0x31da2dd487e6ea4e3b6be1,41,43),(0x1d760ebaa78bd9e8b92a2fe,41,45),(0x64a103addcf4da9beab35d5,41,46),(0x9ec0b6015adbe3be1970f77,41,54),(0x16aeab158215394f2b2e75e,41,59),(0x4d814bd497101736e6b603,42,43),(0x1e3e36d4f77b17f378fd2f1,42,44),(0xcce99848cbaf8192ff47eb,42,54),(0xb0f411ff77879b8dbf7636,42,55),(0x237779b441d952b04e66ad93,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1690

namespace W113Vega13.C04.N1691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13170ec1,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e3b193719321e2e192d012b1e28021f0a1b021a180e28006e19]⟩,⟨2,0x2dec497,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x6be2dd9,0x111001020011,[.raw 2 0x357dff5 8 0x13b020132022404]⟩,⟨2,0x10b2348,0x1010010201111,[.raw 2 0x1df7f55 12 0x13802240223060139020b04]⟩,⟨2,0x4781f7d,0x1110010201111,[.raw 2 0x15f7f55 12 0x13802240223020b08013902]⟩,⟨2,0x3fafcaf,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013902]⟩,⟨2,0x1e90c21,0x110210001111,[.raw 2 0x35f7f55 8 0x130020004013102]⟩,⟨2,0xc60c4e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩,⟨2,0x42133fc,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020b06013902]⟩,⟨2,0x652d81,0x110101020011,[.raw 2 0x35ddff5 8 0x13b022404013202]⟩,⟨2,0x74a92ea,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x4f1d8ad,0x1001001210011,[.raw 2 0x1f7ddf5 13 0x1936012b01291907012e020304]⟩,⟨2,0x1f6a3d9,0x101101210000,[.raw 2 0x375ddff 12 0x139020b0401380224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1691.length) := [(0x3906d,0,0),(0x71fa7,0,1),(0x71edd,0,2),(0x71d6c,0,3),(0x71cb9,0,4),(0x71e7b,0,5),(0x71e74,0,6),(0x719e5,0,7),(0x71ea0,0,8),(0x71cc8,0,9),(0x71ccd,0,10),(0x71b50,0,11),(0x71a34,0,12),(0x4132fc11,0,22),(0xe7b0fd60,0,36),(0x1690b95a,0,43),(0xea7f949,0,46),(0x88874fb3,0,48),(0x1d2a868ac,0,51),(0x39241,1,1),(0x71636,1,2),(0x71e03,1,3),(0x71ff5,1,4),(0x71cfa,1,5),(0x71d24,1,6),(0x720d8,1,7),(0x72062,1,8),(0x71661,1,9),(0x71d22,1,10),(0x71b1a,1,11),(0x7234b,1,12),(0x39403,2,2),(0x71cd1,2,3),(0x7197b,2,4),(0x71eb9,2,5),(0x71d86,2,6),(0x717b8,2,7),(0x71b15,2,8),(0x72349,2,9),(0x71f1e,2,10),(0x71ed0,2,11),(0x7153f,2,12),(0x38ece,3,3),(0x71da6,3,4),(0x71d67,3,5),(0x71d96,3,6),(0x71df5,3,7),(0x71dc4,3,8),(0x71d12,3,9),(0x71d39,3,10),(0x71d41,3,11),(0x71de8,3,12),(0x38fe7,4,4),(0x71c19,4,5),(0x71c73,4,6),(0x71e77,4,7),(0x71e53,4,8),(0x71d04,4,9),(0x71d03,4,10),(0x71e67,4,11),(0x72092,4,12),(0x38f12,5,5),(0x71e2f,5,6),(0x71d9b,5,7),(0x71dea,5,8),(0x71d9f,5,9),(0x71c6d,5,10),(0x71cbc,5,11),(0x71bf9,5,12),(0x38f43,6,6),(0x71e7e,6,7),(0x71e2b,6,8),(0x71d3f,6,9),(0x71c2b,6,10),(0x71c92,6,11),(0x71cac,6,12),(0x39262,7,7),(0x71e25,7,8),(0x7194b,7,9),(0x71c7e,7,10),(0x71abc,7,11),(0x722f9,7,12),(0x38ee7,8,8),(0x719df,8,9),(0x71d70,8,10),(0x71cea,8,11),(0x71f8a,8,12),(0x390f6,9,9),(0x7210b,9,10),(0x72209,9,11),(0x71ad8,9,12),(0x38d09,10,10),(0x71f2a,10,11),(0x71c27,10,12),(0xd2127c5,10,45),(0x38f41,11,11),(0x71b57,11,12),(0x674fc572,11,45),(0x4edfcd2,11,54),(0x5e4ebddb,11,56),(0x391c2,12,12),(0x114959,12,43),(0x1c240758,12,48),(0x30857f64,13,54),(0x8446b89,14,34),(0x1520c27f,15,34),(0x11500670,18,35),(0x1397b3b,18,43),(0x8ae80c8,18,53),(0x18bda48b,18,54),(0x1ae7f61b,18,55),(0x131d9be9,19,34),(0x1078e380,22,59),(0x2147c88,24,34),(0x2e97e90,24,54),(0x94405dd,26,34),(0x10f9126d,28,45),(0x15fbc345,28,53),(0x58fea4b,29,35),(0xc6cd1e,29,43),(0x4824842,29,45),(0x7879f2,29,55),(0x4feae3f4,34,46),(0xb9a7ca0,34,50),(0x62be2c09,34,59),(0x15022506,35,44),(0x1f0bb26c,35,48),(0xad05db68,35,56),(0x874c75a,36,43),(0xc9ed555b,36,48),(0x12925d419,36,50),(0x6c5344a,36,53),(0x17203c351,36,59),(0x2b61c0,43,43),(0x3ace12b,43,46),(0x845c990,43,51),(0x56883f0,43,54),(0x31268d3f,44,45),(0x321e7f28,44,48),(0x57f1a83a,44,50),(0x4f32f8f8,44,53),(0x2978056b,44,55),(0x35d74607,45,46),(0x26fb8f67,45,51),(0x1eb1991e,45,56),(0x3a4d0412,45,59),(0x7f2a055,46,48),(0x2f01f78c,46,53),(0x12543b2d,48,48),(0x1a492435,48,54),(0x30e7a6e3,48,55),(0x4c938adf,48,56),(0x9c1aea6,50,51),(0x3e1d4228,50,56),(0x7bbe75,51,54),(0x764454eb,51,55),(0xd031b94,51,56),(0x46d9d847,54,58),(0x13eaa055,55,56),(0xda7d09e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x515fb,![14,-38,32,0,-40,14,14,21,16,20,-27,-18,-37]),(0x64c3f4,![40,-8,-10,0,-1,-2,-2,7,25,-23,6,3,11]),(0x3070f,![4,2,3,0,7,-13,-13,-2,-13,-1,-21,40,24]),(0x4b0f8,![16,-9,19,0,7,6,6,-30,-20,-23,40,13,0]),(0x826eb,![10,0,7,3,17,-7,-8,-6,-27,-25,3,40,28]),(0x2aa9f,![9,-24,36,-5,-7,2,-4,-40,-10,26,13,16,-29]),(0x11c850,![19,9,5,0,24,-19,-19,-36,-11,-5,9,40,16]),(0x4f8fa,![10,37,-40,0,10,-5,-5,15,22,-23,-12,-10,25]),(0x7fef0,![40,11,15,0,-10,12,12,-22,9,-27,9,-19,-22])]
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
theorem conclusion : AffineWireTree.Solves t1691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1691

namespace W113Vega13.C04.N1692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11850b7282100e0ec622c2,0x1110210001110,[.raw 2 0x15f7f57 10 0x130020c040139020004]⟩,⟨2,0x16880be76da372809cd11a,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020004012f02]⟩,⟨2,0x1247919e8a984bfc8135e,0x1110012001111,[.raw 2 0x15f7f55 14 0x13801370135020c02000a013902]⟩,⟨2,0xe583aa67fe8772d0a35c6,0x110101000211,[.raw 2 0x35ddff5 36 0x1fa3a19393238192e01962c012b062a0196243c1f461d0a1b141203c20003a91b013202]⟩,⟨2,0x17047ebf6312959be0527c,0x110101000210,[.raw 2 0x35ddff7 34 0x2c53a19391938193132307d2c012a042702ac24321d321b0a1203c2190132020004]⟩,⟨2,0x8287c9e984dcbf9d5c1d0,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020f3a05370f32052e0a2d021d021c081b021a0219040e1e002819]⟩,⟨2,0x43a9293f13f2766012aca,0x110110201100,[.raw 2 0x35d7f5f 15 0x1380135012e061936012b01291907]⟩,⟨2,0x2a6c68dd03ec28180ff30e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0xeb1671c49d28984d7fa56,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x5186b93348e5153c49f4a,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021936012b01291907]⟩,⟨2,0x8946a8bfc50dbe5cd400,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020004012c02]⟩,⟨2,0x9b5f1fd228d3693a829e2,0x111211000011,[.raw 2 0x3575ff5 12 0x13901330130040008012c02]⟩,⟨2,0xff20f2ad0c30f516e4788,0x110100200110,[.raw 2 0x35dffd7 41 0x7e83a193903f42e322c172b032a07b62410822201dc1d1e1c01b41401b41232100cd91b0136020704]⟩,⟨2,0xb56bece16d4bf043f94e8,0x110110200100,[.raw 2 0x35d7fdf 27 0x12e02283869362835052f052d022b0221141d021a141916106917]⟩,⟨2,0xebc0cbaef428ddad00ff8,0x1011010200110,[.raw 2 0x1d77fd7 27 0x193a19391933192e192c012b01290a181e160a0d4b150135020004]⟩,⟨2,0x269b1e9176b69dfadf48a,0x1001010111200,[.raw 2 0x1f7757f 36 0x1320201fa3a19393238192e01962c012b062a0196243c1f461d0a1b141203c20003a91b]⟩,⟨2,0x75e6141e0f5a8ff8f6650,0x1001010111201,[.raw 2 0x1f7757d 34 0x13202000402c53a19391938193132307d2c012a042702ac24321d321b0a1203c219]⟩,⟨2,0xda779d544c4db870ece26,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x1936012b0129190701380135012e06]⟩,⟨2,0xdc71a18f1b313c525b57c,0x101101210000,[.raw 2 0x375ddff 12 0x139020b0401380224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1692.length) := [(0x9d80bf9b1d083a48c1b6c,0,42),(0x14b512acc16397d13ff554,13,13),(0x9f78c6e0f6be9333f6e8c,13,16),(0x272e4b668c2cd9510d3730,13,22),(0x82f6954b9023878334c9c,13,25),(0x17a4fc11aa1ed2e5cdc350,13,29),(0x58017f7a36ffc59ec5cc,13,41),(0x8f0041c276ceabe23c0ac,13,45),(0x374b75a3f420ba56de672a,13,53),(0x1485d61f99fc89d3161600,13,54),(0x2e58250480c1eec480e79c,13,58),(0x3d7cc9b3d39ec7c3fcbe8c,15,36),(0x45cb1d1f86abbfc6c44158,15,44),(0x5e12f73d493ef9d3c8d0fc,15,48),(0x39a2574e149500f519e1fc,18,18),(0xb65ae15834086df14e160,18,24),(0x1324ef9ea79124796ff558,18,29),(0x187d1ab055d0658071dd4,18,43),(0x47530120589860489887bc,18,44),(0x21e957a528f999548dc170,19,34),(0xa303e14768453c671102da,19,58),(0x186181fcea85a44f3d9b2,20,53),(0x233be8d216af8f4363c808,21,36),(0x123aa605088f7ebcbd9b18,21,45),(0x14318f41760e1f4b7dc954,22,24),(0x688a4400af6747e034744,22,46),(0xa6c07928986582c439974,22,48),(0x56e81575e4d884d4da2d1c,23,57),(0x76c5b5d6f7e98882f9780,25,25),(0x76972ca4bc8e87aa5d70d0,25,36),(0x197c471506d1534f0b4336,25,45),(0x8fab21731cb0b9b9c022a8,26,34),(0x2475f013dae31daa44bbae,26,51),(0x675e1b3ffc5020547702c2,26,56),(0xd050c57cd16fbc3220b64,27,58),(0x831b8f32cc6d661eb3c58,28,28),(0x659bf2d38c4ccd6a30aa24,28,46),(0x10460a050540afb8c1bb38,29,32),(0x1addf826da9f2e012a68,29,38),(0x18135bafb2e53c340c5974,29,53),(0x338e364f252d62db126290,30,56),(0x5861e108380ae1ed89b60,31,31),(0x75e9dcc4bc5ed63363418,31,36),(0x3d6ba3b17045e8662257f6,31,56),(0x4d04cf743afe12836f84a2,31,58),(0x3230b0b0d68c8b91955af8,32,36),(0x5d31c0d5090dd662488d6,32,45),(0x9d939f6cc66ec2bd74f84,33,36),(0x1739371ccc06cbbd73ab54,33,45),(0xb409494ada5867683049a,33,51),(0x17abbf603e52d5bf6b8ae2,34,38),(0xd68307f22ed454e115d50,34,41),(0x1927b2ad65b845e75eb668,34,43),(0x1378a8519d76f83683b832,36,38),(0x5507abefc7188c57d2c38,36,43),(0x3d5c4f8fdcab1e88ccf0e,38,48),(0x1d36987740ebce8bc040b,38,52),(0x5db66213ded34862cfb61,38,56),(0x3a4d29555006a9b55914e,38,57),(0x8dd0e11af0df54a60727b,38,58),(0x746bf0eeddba02bfc70,39,48),(0xea378184e95cd61fb537e,39,58),(0xc6f3e41e9228590f0358,41,44),(0x117bc69ed616adfe880ff,41,48),(0xa0ca27c5ac9cf25f0b6ff,41,56),(0x56868dc14e7b05196e89d,41,58),(0x267ae41ce8f6111c3255b,42,48),(0xc122674395ddf80e5402,43,51),(0x7141eb7d26701ebd0cc81,43,58),(0xda40e2a91238187c117ac,46,46),(0xec190f301a87ff959ef026,50,51),(0x2a50b099a76db94fde80d1,52,52),(0x9ca103e4d7886f1e46497,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1692

namespace W113Vega13.C04.N1694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x332e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,25269,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0x3bc6d,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020f3919372832232e1e2d012b19280e1d061b0419180e32006919]⟩,⟨2,0x18d06,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩,⟨2,0x1bb80,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,36879,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021936012b01291907]⟩,⟨2,0x26d71,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1370222020c020008013402]⟩,⟨2,55251,0x100101210001,[.raw 2 0x37dddfd 27 0x138020004193419330532012b0220161602140210080f020d3c15]⟩,⟨2,13298,0x100101211000,[.raw 2 0x37ddd7f 17 0x13502052e052c021d02190416020e0a0d]⟩,⟨2,40554,0x1011010201110,[.raw 2 0x1d77f57 27 0x193419330532012b0220161602140210080f020d3c150138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1694.length) := [(6989,0,0),(13626,0,1),(13791,0,2),(14839,0,3),(14281,0,4),(14448,0,5),(14434,0,6),(14462,0,7),(14286,0,8),(14618,0,9),(14210,0,10),(14569,0,11),(14024,0,12),(0x17abd3,0,22),(0x3e25f4,0,34),(0x89bc77,0,36),(0xe4c81,0,48),(0x44ea12,0,51),(0x43b739,0,57),(6157,1,1),(15001,1,2),(13499,1,3),(13318,1,4),(15170,1,5),(15187,1,6),(13600,1,7),(13354,1,8),(15221,1,9),(13814,1,10),(14984,1,11),(14428,1,12),(6610,2,2),(15290,2,3),(15078,2,4),(14239,2,5),(14289,2,6),(14391,2,7),(14420,2,8),(13736,2,9),(14513,2,10),(13652,2,11),(13059,2,12),(6228,3,3),(13808,3,4),(14388,3,5),(14396,3,6),(13585,3,7),(13514,3,8),(14224,3,9),(0x200c33,3,10),(14586,3,11),(15555,3,12),(44516,3,43),(6741,4,4),(14264,4,5),(14278,4,6),(14220,4,7),(13933,4,8),(14871,4,9),(13854,4,10),(15172,4,11),(14964,4,12),(6867,5,5),(13726,5,6),(14452,5,7),(14743,5,8),(13997,5,9),(14208,5,10),(13871,5,11),(14144,5,12),(6866,6,6),(14427,6,7),(14772,6,8),(13964,6,9),(14181,6,10),(13885,6,11),(14123,6,12),(6728,7,7),(13962,7,8),(14487,7,9),(14004,7,10),(15076,7,11),(14718,7,12),(6890,8,8),(14493,8,9),(14325,8,10),(14229,8,11),(14612,8,12),(6709,9,9),(14718,9,10),(13229,9,11),(14129,9,12),(6898,10,10),(15000,10,11),(14460,10,12),(0xf3ee9,10,36),(0x1229b4,10,45),(0x322f02,10,48),(0xf8937,10,51),(6625,11,11),(14370,11,12),(0x2a98b4,11,57),(6820,12,12),(55571,12,43),(0x2fd238,12,57),(0x3abe5,13,22),(0x8502e,13,34),(0x18e644,13,36),(0x2e0a6,13,54),(0xabc2a,14,34),(0x43871,15,34),(5189,18,43),(0x40822,18,46),(0x29ae6,18,57),(13476,20,46),(0x30b69,21,34),(0x8477f,22,34),(12315,22,43),(42269,22,44),(0x2e09c,22,48),(0x754bf,22,50),(0xabb32,22,55),(0x29400,24,57),(0x98453,25,44),(0x19bbd,26,34),(0xbeabf,29,34),(40331,29,46),(0x36b49,29,51),(0x6c3df,29,56),(0x19680,29,57),(0x4ad63,34,34),(48547,34,41),(0x1d5d9b,34,44),(0x1581ea,34,46),(0x6084e,34,50),(34781,36,43),(0x14eea6,36,46),(0xd6ac1,36,48),(0x3b7b85,36,50),(0x35bb02,36,55),(1489,39,46),(0x12b93a,40,44),(0xf39ea,40,48),(688,43,43),(4603,43,44),(58449,43,46),(55553,43,48),(91384,43,51),(46521,43,57),(0x188c9e,44,44),(0xb3b74,44,46),(0x1550eb,44,48),(0xd0bbe,44,52),(0xf2c99,46,48),(0x3616f,46,51),(0x99594,46,52),(0xb087b,46,57),(0x4800f,48,48),(0x227145,50,51),(0x34440,51,54),(0x1b4f0c,51,55),(0x42ffa,51,57),(0x95d87,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(399,![5,26,-34,21,40,-5,-5,24,-2,-35,30,-36,-10]),(0x20df0,![0,2,-1,-1,3,-2,-2,-1,-2,-1,-1,4,4]),(3875,![4,0,1,-3,-2,1,1,3,0,-4,-1,-2,3]),(154,![35,-3,14,-26,-25,9,9,26,-5,-40,-9,-17,33]),(340,![11,-6,-18,17,40,-10,-10,27,-22,-27,26,11,24]),(672,![20,23,31,-40,-4,-15,-15,-6,-5,-18,4,-15,27]),(1040,![0,40,-5,24,3,-21,-21,9,25,-6,-7,-5,-16]),(39,![11,12,-21,-12,22,5,5,-40,4,-10,-4,16,-8])]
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
theorem conclusion : AffineWireTree.Solves t1694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1694

namespace W113Vega13.C04.N1697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a5e87d9d046e299d0919e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x2f67c0cd6be1c46a9e452,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e371932192e192d012b19280a1d021c021b021a160e32005519]⟩,⟨2,0x100d258f709bce6ca77d8,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013302]⟩,⟨2,0x32334bd38b52b9f30176,0x110021000110,[.raw 2 0x35fdfd7 10 0x1370201390203020006]⟩,⟨2,0x687cce82b50e416a4ae8e,0x110201001111,[.raw 2 0x35fdf55 35 0x48d3b193a048d361933162b022a282103b81f01c81d0a16141207e80c08fe19013902]⟩,⟨2,0xa2897ed57d0925fdf7efc,0x110012000110,[.raw 2 0x35f7fd7 23 0x13702193a3236192c012b012a0a1f0a1d14170a126413]⟩,⟨2,0x2884c1bcc443ce448a610,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020004012f02]⟩,⟨2,0xb3e9bf32ed17c04e0fde,0x1000102110100,[.raw 2 0x1fdf5df 12 0x1370131012c020008012d02]⟩,⟨2,0xa4113b2439028b164c62,0x1000100211101,[.raw 2 0x1fdfd5d 21 0x12c02000419341933192e192d012b01293223320f]⟩,⟨2,0x4c310bcddbe06927296aa,0x110102001111,[.raw 2 0x35dff55 39 0x48d3b193a048d361933162b022a282103b81f01c81d0a16141207e80c08fe1901390137013606]⟩,⟨2,0x4e1f3442ee2ccf7c94322,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x48eed8fd82844b9e52eb4,0x110110002110,[.raw 2 0x35d7fd7 6 0x13002013602]⟩,⟨2,0xaac7d2c94a94c22d33a8,0x110120001110,[.raw 2 0x35dff57 12 0x13002013901370136020008]⟩,⟨2,0x149a5454b2342d09a8f10,0x1001210110000,[.raw 2 0x1f775ff 35 0x13902048d3b193a048d361933162b022a282103b81f01c81d0a16141207e80c08fe19]⟩,⟨2,0x61069edb7033b7f29afc6,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020137020004]⟩,⟨2,0x875eee4cdbd02369ee2,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021936012b01291907]⟩,⟨2,0x1333b9dd687bb82337b67e,0x110100201100,[.raw 2 0x35dff5f 24 0x13b0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xe196de5b352a5a0c8138,0x1011010200110,[.raw 2 0x1d77fd7 30 0x7d3a64397d3319327d2e0b2b012664233c163215140d0390170135020004]⟩,⟨2,0x3135092d47983c4329c6,0x1011010200111,[.raw 2 0x1d77fd5 39 0x1963901af2e01af2c062b012a02ac22461d0a1a01c8160182153c0e460d02ac0006b91b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1697.length) := [(0x2dbe96fdf7aaaf24619b2,0,39),(0x5707aa87a54a500c7574c,13,13),(0x27a132fe8e4d5002ee3cc,13,14),(0x17640bcd9d2f129ca3db4c,13,18),(0x1bedd3d79df0018770d02,13,43),(0x1ccf54787421bd7f05e246,13,51),(0x167740bb584f81864aa810,13,54),(0x10cd3ad6097e52490d784,14,45),(0x1401621fc4f40e90cd110,14,51),(0x31d9cd376880af6a7a4712,14,59),(0x104c727205b448928c020,15,22),(0x9636b98f7e2713f80ace,15,45),(0x2c622072fc8e6639cca71c,15,48),(0x1f26683989ffcd92fbe246,15,58),(0x844932d9ba93d64de67fc,15,59),(0x1359e3692c445e0f55f2c,16,29),(0x34706998a3f84e86af74,16,43),(0xd37b208ba66b8077a4d30,16,59),(0x4187e0017a41732cfbe9e6,17,59),(0x30184adb19952fa9a26fc,18,29),(0x334ce9ceaca21ae4a8510c,18,44),(0x2be336f1cb97dd50b84610,18,54),(0x2ec4a549111b6293be5b14,18,59),(0x6b0effa2a57830bc0b028,19,29),(0x17c8381488c4f6ae35254,19,43),(0x101b2573c31ad052d41a2e,19,54),(0x22597cf10f9852c9f55fc,22,22),(0x9e9815c45a0af0be32710,22,26),(0x2ddc49ed1ad059cc4fae0,22,32),(0xbbbc7d401f096315bb4a,22,45),(0x9fba7148f01699090858,22,46),(0x38a645f35affa437ceede,22,55),(0xea62d3a6a6130cf611786,22,59),(0x954152ebf790d4b838600,23,25),(0xa27edd2c79283980a6776,23,52),(0x345c0d27597da958158d24,23,57),(0x119fc95f20274f08fa1860,24,36),(0x294c79256be740cda0c7e,24,43),(0x1ec125bc4cbf25a9fa1bc,24,56),(0xc9567ffd6aa43a63793ca,24,59),(0x213db135a5421f015da1b8,26,36),(0x62c27dcabde5b0fb9f868,26,48),(0x3d9a71bdf9ae8eddefd82,26,59),(0x71fd2fdfd0a4c87e3c812,27,45),(0xf87487849cf5fb5da112a,27,59),(0x100e351881b3bc0fe1514c,28,48),(0x97a3ce0e8591a93bd8932,28,58),(0x80c1fdd17965540315c0,29,34),(0x392656dd45c2ee1b6b918,29,53),(0x289432aa67883b08155dac,29,59),(0x790bab33b1b34cb9c6a6,30,43),(0x129b490948ed1d375771c,31,43),(0x348bdb0f8289858f54dbe,31,45),(0x8b3374ca73b4c52667430c,32,36),(0x203491b98211c0da757b68,32,45),(0x1cc29e8d2a39c40e8bda6c,32,57),(0x15e7d7aeda8c37350c847c,32,58),(0x734515b159798f9d18f90,33,34),(0x380b4df5ec19ad8cc1f4,33,43),(0x1bce9d135dff7cccc7d51c,33,45),(0x21ca9f0a2b85c63c4f4a,38,43),(0x1e2713d4fc999ad328ccb,38,45),(0x1ac99630744d7735a012,39,43),(0x2c0d42a76b338e267413c,39,54),(0x30f74891e5ffb52e7a70,41,43),(0x5830ea96f6c90ee4abb9,41,58),(0xb6a0c950ad4e75bafe7c,42,50),(0x2f1c775c20a008dbae655,42,55),(0x197f3b8d293b6b893afc,43,43),(0x14ba7a524438c47f49b4,43,48),(0x13d77eaed7190fab945b6,43,53),(0x7c7864fe80fcb46206e293,50,51),(0x2709274a5e264d52cb3a16,52,57)]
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
theorem conclusion : AffineWireTree.Solves t1697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1697

namespace W113Vega13.C04.N1700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe09f68c277a13db55d900,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e3719361932192e192d012b0a1d021c0c1b021a0c0e32005519]⟩,⟨2,0xc149d1ea73f2e85cff8fc0,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053d053805370532052d041d021a040d0a000f13]⟩,⟨2,0xce3514a8d04ec0dc1ab300,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13d02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2881f7370dd5217eb52470,0x10110201101,[.raw 2 0x3dd7f5d 29 0x13d0200040f3a14380a351e330a32022b2823021a06130a12080d3717]⟩,⟨2,0x272a8a630a8da5853f87a0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x2cbdcdade4e32d430d108,0x2000100111101,[.raw 2 0x3fdf55d 8 0x12c020004013302]⟩,⟨2,0x5e305566d70d2b9bf9d300,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0x63790daeb007d55b1432b0,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x4689db15a6e620c293ae50,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201370203020006]⟩,⟨2,0x23547f093f3b209ddd350,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020137020004]⟩,⟨2,0x3b15261fce6b5171a62f10,0x102111100,[.raw 2 0x3fdf55f 31 0x3c3d143c283b3c383c36142c032b08210e20081f0818061773190133020004]⟩,⟨2,0x12c1457ce47b722aaa27c8,0x102111101,[.raw 2 0x3fdf55d 33 0x733d0f3c1e3b733873360f2c042b2221061f141808170e0e02840001a51b013302]⟩,⟨2,0x1f24bf4c756ec68c0637f0,0x10110101200,[.raw 2 0x3dd777f 27 0x13d020a3c053b053905380a360a2c012b020e060d1e0b1e001417]⟩,⟨2,0xc4ec6d3844536cb4908c0,0x110102101100,[.raw 2 0x35df75f 10 0x13c0224022306013b02]⟩,⟨2,0xc8a9221d4312372a0cd600,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370222020c06012802]⟩,⟨2,0xb73411314f59c29c93450,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1484ed8721557fa36bf290,0x1011010200111,[.raw 2 0x1d77fd5 39 0x1963901af2e01af2c062b012902ac22461d0a1a01c816018215460e3c0d02ac0006b91b013502]⟩,⟨2,0x20590a876cafc5d93a5db0,0x1011012001110,[.raw 2 0x1d77f57 33 0x3c3d283c283b0f3a37364b330f32282c032b141f0816100d0a035f1b0138020004]⟩,⟨2,0x66c9f7dfab4e106a264e00,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020004012f02]⟩,⟨2,0x118627b298a9f86dad83f0,0x1110012000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0x788cfd6bc6bbdc5213bdf0,0x1101001010211,[.raw 2 0x177ddf5 27 0xa3c053b053905380a360a2c012b020e060d1e0b1e001417013d02]⟩,⟨2,0x12bccef3570908d65269a0,0x110120001111,[.raw 2 0x35dff55 12 0x13002000401390137013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1700.length) := [(0x1e6e93b4d809774ea4c780,0,42),(0x99cc2d6dbc337cedb06660,13,13),(0x14621beca9db4fa4c6bea0,13,16),(0x30735fa57a051f8783a3a0,13,22),(0xad6ba37b330917b7137390,13,45),(0x27151490bb9ac3c29777d8,13,51),(0x1234b5c30dcfecb4d076ac,14,43),(0x29e84eaede8ded0a72d2b0,14,54),(0x474704eb714625ec5e4dc0,15,36),(0x1177c2f3d71698e8b59470,15,44),(0xdc2f272171d978492d260,15,48),(0x17eb2985c89fb1cbe87ba4,16,43),(0x8950a85b0221e62f95dcd0,16,48),(0x297a3607e7ca3df65fbf0a0,16,50),(0xf1b2edbe115dd48b29462,17,43),(0x67b262019006fb7570e1a0,18,18),(0x50bab975d374d6fad18a40,18,28),(0x18aad3db3ae202962b512e0,18,35),(0x2f1e903fce727a946d24e2,18,43),(0x45ff4ec5a9f4d152d81cd0,18,53),(0xfd9e947cbcad3a74b55ba0,18,54),(0x14d2c3e501ec2e75ead8ce0,18,56),(0x204bd6ea1d2e446c3d96300,19,34),(0x7667c2167abc0d9ff80d50,19,56),(0x654dc48cbd5324c2345610,20,61),(0xd09de7804182d2166ad5f0,22,44),(0x1a72af4e15142188b0edc70,22,48),(0x375951841c8553fc53bee0,22,59),(0x69b09cd4825ab44dd0f2e0,23,29),(0x4f1a25b75757992002b3a,23,43),(0x2603dc8e6bf16b300f1dcd0,23,54),(0xd42fbe4c9c32d12a0db2c0,24,35),(0x962fa542d2a6745a31916,24,43),(0x3671eef643c355e22821620,24,54),(0x5e4da1101033c81e120cf0,24,56),(0x557faf781c2cf00e3b1ca0,24,58),(0x43b37075b6e0d09aa29560,24,61),(0x90cd9e5c0e7e4e50567aa,25,43),(0x1f7407f8789de54bef9b30,25,45),(0x151ac519f2a320f4cc1b220,25,59),(0x381a1387fa59a0b61365d0,26,45),(0x66e482d87a317bf8db50d0,27,54),(0x74933222e8cf6d430b3770,28,56),(0x3dc0466c10d9487016ca80,29,31),(0x33d3a064eecb74cce17f0,29,39),(0x30e44fc8d9e051aaeeb5e0,29,53),(0x2a9686dc45bd3a97d30f60,29,56),(0x1a421006da815de2861eb50,32,48),(0xa0b7fbc93ce12960aefc70,33,44),(0x1c551ec801ca3e817497970,33,48),(0x235738422148f346a9ccf0,34,41),(0x1c75b2f5842101f6f4c90,36,38),(0x4d9ebdb4959e300091420,38,51),(0xf28d0df35eb14fda4235,39,43),(0x8fa19c812ca5a3aeae830,39,56),(0x2ea1a5ed855bf85dd337f0,41,48),(0x1badd20933ad36545a3c1,42,43),(0x56b2ce19e2d7b870af648,42,60),(0x42a8abfd7cd69ac5a7bc8,42,61),(0xd97286df38d3a23704f7,43,43),(0x190e149cfc4264a75c346,43,44),(0xa47ef29915658bce41d37,43,50),(0x11817b3c1099a717386c9e,43,56),(0x382883e201525ae3b3a4b8,45,45),(0xa36d081b0040504a474d98,50,51),(0x16cfe838ae04fae77272ab0,52,56),(0x6674a9c53c5ffe5ece7488,53,53),(0x3eaedfa52baf3dd31df228,56,56),(0x1e203ece8baa18ca097838,60,60),(0x4591d3bb3513f3d73136168,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1700

namespace W113Vega13.C04.N1701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x316f1,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e3719361932192e192d012b0a1d021c0c1b021a0c0e32005519]⟩,⟨2,0x3545b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x20dc7,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13d02012e020304]⟩,⟨2,11393,0x110120101100,[.raw 2 0x35df75f 8 0x12e020304013b02]⟩,⟨2,44448,0x1011010200110,[.raw 2 0x1d77fd7 30 0x7d3a64397d3319327d2e0b2b012664233c163215140d0390170135020004]⟩,⟨2,61365,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,3434,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020137020004]⟩,⟨2,0x1fb1a,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1370222020c020008013402]⟩,⟨2,0x1fd12,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩,⟨2,7563,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13b02012e020304]⟩,⟨2,52582,0x100101211000,[.raw 2 0x37ddd7f 39 0x1350201963d01963902c52e01af2c062b0129461d0a1a0284160182150a0e3c0d02ac0006b91b]⟩,⟨2,3791,0x110120001110,[.raw 2 0x35dff57 10 0x13002013b0136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1701.length) := [(2532,0,0),(2157,0,1),(2335,0,2),(3134,0,3),(1113,0,4),(2111,0,5),(2088,0,6),(857,0,7),(1353,0,8),(1172,0,9),(1779,0,10),(2145,0,11),(862,0,12),(0x10db62,0,22),(0x674b3a,0,34),(0x96623b,0,36),(0x18d41,0,48),(0x7e3f61,0,51),(69961,0,58),(1431,1,1),(2472,1,2),(1891,1,3),(624,1,4),(956,1,5),(1065,1,6),(2496,1,7),(1567,1,8),(1456,1,9),(2798,1,10),(3142,1,11),(953,1,12),(1336,2,2),(1345,2,3),(1558,2,4),(1626,2,5),(1713,2,6),(1184,2,7),(3113,2,8),(330,2,9),(1342,2,10),(790,2,11),(903,2,12),(1414,3,3),(1335,3,4),(1881,3,5),(1836,3,6),(1989,3,7),(1464,3,8),(1781,3,9),(2283,3,10),(2365,3,11),(1426,3,12),(0xc7b32,3,58),(1487,4,4),(2270,4,5),(2267,4,6),(894,4,7),(1669,4,8),(1980,4,9),(644,4,10),(650,4,11),(3017,4,12),(0x460d2c,4,36),(1104,5,5),(2161,5,6),(1076,5,7),(1182,5,8),(2241,5,9),(1232,5,10),(1542,5,11),(2365,5,12),(1083,6,6),(1043,6,7),(1187,6,8),(2182,6,9),(1177,6,10),(1525,6,11),(2290,6,12),(1728,7,7),(1517,7,8),(2220,7,9),(3186,7,10),(3180,7,11),(1355,7,12),(976,8,8),(953,8,9),(1759,8,10),(2489,8,11),(2184,8,12),(1635,9,9),(1858,9,10),(1594,9,11),(1815,9,12),(1569,10,10),(2984,10,11),(757,10,12),(0x41b5cc,10,34),(1033,11,11),(71,11,12),(1436,12,12),(0x36af8,13,45),(0xc756a,14,34),(36842,18,43),(28918,22,43),(0x73116,22,50),(0x8b68b,22,55),(0x7499b,22,59),(0x4ea2e,29,34),(76109,29,44),(0x39aab,29,45),(66322,29,54),(0x296769,34,36),(90012,34,43),(0x333250,34,44),(0xe55ee,34,46),(78654,34,49),(0x105c10,34,57),(0xef4a4,34,58),(0x1cb37,35,60),(0xc25e8,36,40),(64157,36,43),(0x45798,36,45),(0x11c249,36,48),(0x3f37f7,36,50),(0x1eba42,36,55),(0x5c116,36,59),(0x1322ae,40,48),(74525,43,44),(64866,43,45),(25121,43,46),(30407,43,48),(0x21c02,43,51),(15351,43,57),(10974,43,60),(0x24ce12,44,45),(0x6a2a3,44,52),(41928,44,56),(0xcb83b,45,46),(0xc4cb1,45,51),(29374,45,55),(92207,45,56),(0x3333b,45,58),(96207,45,61),(0x178079,46,48),(0x4beb6,46,55),(0x61db6,46,56),(24926,46,58),(0x16ecbf,48,54),(0x61011,48,58),(0x54bf2,50,51),(0x424d2,50,54),(23885,50,60),(0xf2b33,51,55),(0x28b92,52,56),(0x64178,53,56),(0x58b67,53,58),(0x84d55,54,56),(0x234c9e,54,57),(0x87421,54,60),(0x3e034,54,61),(0x7b564,55,60),(0x45782,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x187e6,![0,1,0,0,2,-2,-2,0,-2,-1,-1,4,4]),(149,![7,-9,39,-4,-3,-12,-12,-15,-40,8,-1,36,26]),(968,![10,-4,-13,-2,7,-8,-8,22,0,-13,31,-9,40]),(3094,![40,3,15,21,-4,0,0,-12,15,-31,-1,1,-5]),(2122,![3,-12,-6,0,-5,13,13,-11,29,-1,-5,-6,-40]),(1393,![35,12,40,-7,-11,-2,-2,-28,-17,-7,-11,4,-10]),(4351,![40,-11,-34,29,0,19,19,-2,-33,35,4,8,-2]),(1744,![8,35,-2,13,-37,-18,-18,37,1,-2,40,38,-35])]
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
theorem conclusion : AffineWireTree.Solves t1701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1701

namespace W113Vega13.C04.N1702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd0a4858e7f478d9d540530,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e3719361932192e192d012b0a1d021c0c1b021a0c0e32005519]⟩,⟨2,0x190c52d8d7d94aa24bc7774,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020a3c053b0f371432052e0a2d021f0a1d041c040d0a002317]⟩,⟨2,0x4aa16e397d75dda678a886c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x1f6d7cf507bc848f895f608,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x5acf9e540c9a4fd07c36a0,0x111011000211,[.raw 2 0x3575ff5 29 0x1e3719361932192e192d012b0a1d021c0c1b021a0c0e32005519012c02]⟩,⟨2,0x26a3b45fb7cefcbd0f669a8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f020137020004]⟩,⟨2,0x2e90adf35afa83c2c1752c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1310201370203020006]⟩,⟨2,0x12db4f854bb92453da80ca4,0x1011010200110,[.raw 2 0x1d77fd7 30 0x7d3a64397d3319327d2e0b2b012664233c163215140d0390170135020004]⟩,⟨2,0x39b3b16aa2b5998b099968,0x1011010200111,[.raw 2 0x1d77fd5 32 0x323c193a19391936642e322c012b012a281d141a46161e15280e02931b013502]⟩,⟨2,0x2601f18b752525f32842420,0x1011010201110,[.raw 2 0x1d77f57 28 0x193c323a19331932192d032b012702260a1e28160196150138020004]⟩,⟨2,0x116bc06ae51edccddd65520,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1370222020c020008013402]⟩,⟨2,0x677b77fe5e4437e6c971a0,0x100101211001,[.raw 2 0x37ddd7d 30 0x1350200047d3a64397d3319327d2e0b2b012664233c163215140d039017]⟩,⟨2,0x2220cd87c6af527d8e4efb8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1702.length) := [(0x612dd8a99ab12af1538abc,0,39),(0x5a9456e9bb448d1e006d8,9,43),(0x11aa30cf25e8411b78104430,10,22),(0x80c41134efc0adc860b8e68,11,18),(0x51c2e89179417335a0a7548,13,51),(0x53ffe0512ecf619d516119c,13,60),(0x2dade170c2a625feaa3c90,14,43),(0x34cf85663c02162186fa00,14,54),(0x6b3023c2c7563140c15c08,15,48),(0xfc4b3e1184962967f09b94,15,60),(0x155b844eceea11167d7ca5a0,18,34),(0x6a7b594af71b8321b4f564,18,43),(0x2c923abf186d532dd3a0d60,18,44),(0xc161c2f1a75cf3a16f37d8,18,50),(0x8b4a08813a20d53df4fc744,18,54),(0x94cfba50d4ceb9acd090e8,20,46),(0x5a650442859b9585d0d1160,20,60),(0x159927d224bfe759a4427d0,22,22),(0x24ab9c62da9961823830f20,22,24),(0xf31ba32e8296a55e8f6d64,22,46),(0xa2f3d8e5e925a41a8b84e14,22,48),(0x509c70f00ad57e1016dfc8c,22,50),(0x8e72f466f6eda77d028e770,22,55),(0x7893c17f1ca9b892a4b5a56,22,60),(0x442e8233205182664fbbaae,23,60),(0x82fe76f8a3aa2548dd11eb0,24,34),(0x1cf5f5eeb805966211ae5358,24,36),(0x101e600fc850a19c21b7b4,24,43),(0x2c6fb3ce42cf34d233e3a70,24,44),(0x436c6c0a38c8ea077465fbc,24,53),(0x244641f72071431fa1defb0,24,54),(0x54e4db484fafb4a733d6880,24,60),(0x2947285b9f535f9dcad69e4,26,44),(0x139faaecad6e31659e38892,26,60),(0x726a4df23c527cb4a1eb4,27,43),(0x2c9f042e030be1a825929f8,28,57),(0xc17ae64e68083a85049cf2c,29,45),(0x6ff962c71d176631f811a28,29,46),(0x62eef2c675db26e932908f0,29,55),(0x172beeed3e5f5f1ad4b5cec,29,58),(0x8bf51188fd32d053fc31d3c,29,60),(0x14d672bd6092ce57d74da60,31,31),(0x43309e854542d949523fcd4,31,44),(0xec75a165b89b3912d4a7c0,31,52),(0x330419ec391abfc3ea05100,31,55),(0x9e5f6cfe0ddb24e44d3bad0,32,48),(0x1e168379cc5fe9320fe019a,32,58),(0xe888e8c1fbdd34ec9bd3178,33,36),(0x3ba258b8382cc60e50dc5f0,33,48),(0xd153c611cb12e89ba02724,33,51),(0x2f6f5c88a952aa45cc3ff98,33,58),(0x5bc9579150dfdf85784644e,33,60),(0x15f8efbf2550f847acfcebd8,36,50),(0x168bc99a9761b66e7d36da20,36,55),(0x12e5634dc0ea3dddda15f64,40,46),(0x72ed33080b3a101f6c99f30,40,52),(0x5c03b571b7c4acda551c6,42,43),(0x27c80516c33e51c38e4762,42,55),(0xe55d35de914b552b42736,43,43),(0x682e6ee73a8d2f486f3d72,43,46),(0xb96f64de31f98fa15f1c2,43,48),(0x115eb9c9562a1da248ee860,43,51),(0xa7cbcc95c4e89ef8dcf0bc,43,57),(0x16ed62b6a69e41994f2047c,43,58),(0x638a48edf3459f3551d646a,44,53),(0x7ee1458d34206052e7d06c0,45,57),(0x93e5e6ab30c59cfa5026720,45,58),(0x53b577747d6342b2e28ccd2,46,46),(0xbc1e9bb79137ca03587c8f4,46,52),(0x7c2f1329e0415b6b57215ac,46,57),(0x3df538685dd3e0b01d6df39,48,58),(0x5e7d0d2be84650d649d6c05,48,60),(0x2561a32596ee1976a64c5e68,50,51),(0x4d09e229146b75fd3f3dd58,51,54),(0xd164b42a8a61056a14a7e52,52,52),(0x122b146dbc5b1b7eadf0cf49,52,58),(0x5b6b12a90dc7dc8a7288b63,55,58),(0xbb7c6718ec1876c8729ab64,58,58),(0xb40ef03fad0f6e93001174a,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1702

namespace W113Vega13.C04.N1704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x21dd7,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053a05370532021d021c021b0216020e0f11]⟩,⟨2,0x1cb23,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020138020904]⟩,⟨2,0x193c3,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013102]⟩,⟨2,55711,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013402]⟩,⟨2,89659,0x1110012000111,[.raw 2 0x15f7fd5 29 0x143b053a05380f370f36052e0a2c2824021d04150a0e040d2d19013402]⟩,⟨2,0x36b62,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,25404,0x1110010001121,[.raw 2 0x15f7f5d 11 0x13b021934012b01291907]⟩,⟨2,92024,0x1011010200110,[.raw 2 0x1d77fd7 33 0x64397d3319327d317d2e0b2b012664236e16140d01fa0a039017013b0138012806]⟩,⟨2,22427,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341e33012b0220021a161602140a0f3c110138020004]⟩,⟨2,96182,0x100101211001,[.raw 2 0x37ddd7d 33 0x13b013801280664397d3319327d317d2e0b2b012664236e16140d01fa0a039017]⟩,⟨2,34883,0x1001001210011,[.raw 2 0x1f7ddf5 13 0x1936012b01291907012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1704.length) := [(5173,0,0),(10464,0,1),(10559,0,2),(10450,0,3),(10408,0,4),(10390,0,5),(10344,0,6),(10278,0,7),(10397,0,8),(10360,0,9),(10244,0,10),(10393,0,11),(10322,0,12),(0xed9491,0,36),(0x5383b0,0,56),(5436,1,1),(10435,1,2),(10096,1,3),(10584,1,4),(10330,1,5),(10560,1,6),(10978,1,7),(10215,1,8),(10200,1,9),(10694,1,10),(9859,1,11),(10464,1,12),(5432,2,2),(10073,2,3),(9447,2,4),(10493,2,5),(10463,2,6),(10183,2,7),(10384,2,8),(10755,2,9),(10321,2,10),(10896,2,11),(10531,2,12),(5281,3,3),(10614,3,4),(10481,3,5),(10467,3,6),(10444,3,7),(10542,3,8),(10435,3,9),(10502,3,10),(10509,3,11),(10434,3,12),(0x65656,3,51),(0x10ea27,3,56),(5934,4,4),(10272,4,5),(10568,4,6),(11394,4,7),(10383,4,8),(9778,4,9),(10982,4,10),(9393,4,11),(10412,4,12),(0x234c00,4,51),(5212,5,5),(10339,5,6),(10162,5,7),(10464,5,8),(10485,5,9),(10280,5,10),(10619,5,11),(10370,5,12),(5148,6,6),(10458,6,7),(10384,6,8),(10243,6,9),(10378,6,10),(10253,6,11),(10348,6,12),(5548,7,7),(10303,7,8),(9776,7,9),(10662,7,10),(9487,7,11),(10258,7,12),(5257,8,8),(10452,8,9),(10303,8,10),(10554,8,11),(10385,8,12),(5362,9,9),(10100,9,10),(11015,9,11),(10394,9,12),(0x2f58f,9,34),(0x6883f,9,44),(5330,10,10),(9995,10,11),(10330,10,12),(0x977aa4,10,36),(58355,10,45),(0x10d0e9,10,55),(0x4bdad6,10,57),(5734,11,11),(10465,11,12),(5170,12,12),(0xd5ae7,13,36),(9488,13,43),(22399,13,45),(0x49369,13,54),(3752,13,59),(0x70ae1,14,34),(9090,14,59),(4717,15,43),(0x279ce,15,45),(6802,16,43),(2436,17,43),(0x729d3,18,54),(40244,18,59),(6009,19,43),(0x4f34d,22,22),(0x90fa9,22,50),(0x13e5b9,22,55),(67797,22,57),(0x22e03,22,59),(0x23149,23,36),(0x2ba0e,23,54),(0x54967,24,34),(0xfd917,24,36),(0x2f1e0,24,44),(0x3679c,25,54),(0x7db85,26,59),(12764,27,43),(0x1fe2c,28,34),(0xcc21d,29,34),(0x109622,29,35),(9419,29,43),(0xb23f4,29,45),(0x2713e,29,48),(71074,29,52),(0x3374c,32,45),(0x359ec,32,48),(0x28f51,34,58),(0x306a3,36,43),(0x3e632,36,45),(0x18aca1,36,50),(0x14905b,36,55),(0x38ec72,36,57),(28429,38,48),(40030,38,52),(843,42,43),(67777,43,44),(0x19d80,43,49),(44510,43,56),(73306,43,57),(0x1245b5,44,51),(0x257d6f,44,53),(0x17fed5,45,49),(0x1cf715,46,53),(0x233a6,46,56),(0x5ffed,48,51),(0x9bc3a,48,52),(0x1d0e4,50,51),(0x41960,51,57),(0x228314,51,58),(0xcea87,54,56),(0x207d8c,54,57),(0x2b2c4,54,59),(35379,56,58),(0x14d1ba,57,57),(0x203cf,58,59),(0xd781a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(477,![2,-19,16,0,-40,8,-4,-31,5,23,-15,37,3]),(906,![22,-3,0,0,-19,-3,7,28,18,-11,-40,-10,-3]),(0x2a44c,![1,1,-1,0,0,1,-4,1,1,3,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t1704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1704

namespace W113Vega13.C04.N1706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x979962cfbd2ab7d075836,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053a05370532021d021c021b0216020e0f11]⟩,⟨2,0x1a5dcef02ecbac8951e4bde,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0xb8c940e880ae8a1be5d6c2,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0x8ab1965b585e25f1e68e52,0x1110210001110,[.raw 2 0x15f7f57 10 0x130020c04013b020004]⟩,⟨2,0x6bb7f7759ba5b88e2d38ae,0x110102001111,[.raw 2 0x35dff55 37 0x3a93c03a936112b012a01271e2102de1f01aa1d0a160a1206d20c079d1701390137013606]⟩,⟨2,0x31e525222ae6ab89ca239a,0x200110101100,[.raw 2 0x3fd775f 29 0x13c013a0139020308193c1e36052c012b0c1d0210020e160d280c3713]⟩,⟨2,0x145f9d9ea2466e2f64fa6a,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021936012b01291907]⟩,⟨2,0xea9deacf0114a9910cdddc,0x1001010200110,[.raw 2 0x1f77fd7 40 0x2c53c02f73a06a03902c53602f7333232222b022a0227642301aa1614120784190135020a020006]⟩,⟨2,0x80a7849e3aab5020ea94c,0x1001010201110,[.raw 2 0x1f77f57 32 0x233c2d3a5039233614353733042b08181e16041201a0036e170138020a020006]⟩,⟨2,0x1e70c48a50445fb713bb3e,0x110110200110,[.raw 2 0x35d7fd7 23 0xa30192e012b01290a22041e021c021a02102d13013602]⟩,⟨2,0x109b9c7e13884dfec58326,0x110120001110,[.raw 2 0x35dff57 12 0x13002013901370136020008]⟩,⟨2,0xe22d1b8d3e36fef74ee34,0x110120001111,[.raw 2 0x35dff55 12 0x13002000401390137013606]⟩,⟨2,0x34027f6609292aafc7890e,0x1102111000,[.raw 2 0x3f5f57f 23 0x13402053c053a05370536052c14240216040e040d0f13]⟩,⟨2,0x32b6ea5b2b5404a454978,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f02013a020a04]⟩,⟨2,0x1d7ba83da949f8a494796a,0x110012000110,[.raw 2 0x35f7fd7 21 0x1370205360531052c021f021d0217021602120f11]⟩,⟨2,0x8a5d05e3e1e36b215044c,0x110021000110,[.raw 2 0x35fdfd7 10 0x1370201390203020006]⟩,⟨2,0x414ba66e0056ce98c53398,0x110001200110,[.raw 2 0x35fdfd7 19 0x193c19371936012b0129190b01390203020006]⟩,⟨2,0xa6eeafabe2168e09ccd4a,0x100110200100,[.raw 2 0x37d7fdf 27 0x13c013a013906053605350533052c0221021d021904160a0a0a13]⟩,⟨2,0x965d1d62a60cb0ae57f8de,0x210100101100,[.raw 2 0x3ddf75f 30 0x13c02463a3c39053505330a30032b041a0218041720123e0d6403019b19]⟩,⟨2,0x200c59a72b57fa3dae78,0x110100201101,[.raw 2 0x35dff5d 23 0x13c0200040196347d33062b012778193c0f0a0d02ac0f]⟩,⟨2,0x127fac50f311a57bdc9b0,0x1211001010011,[.raw 2 0x1d7ddf5 29 0x193c1e36052c012b0c1d0210020e160d280c3713013c013a0139020308]⟩,⟨2,0xb419f667c589fafefc7a4,0x1001001210011,[.raw 2 0x1f7ddf5 13 0x1936012b01291907013c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1706.length) := [(0x2f9c17bfa3c4918a4ed8fc,0,39),(0x1cb3921e69d2d9e2d80e18,0,41),(0x489c6a5651f86fbc51bb7c,13,18),(0x1254c8915cb57ada41f294,13,29),(0x60998afcbc9af6d074bc3b2,13,51),(0x1141b30afc0d89c6383276,14,43),(0x850c75d907828d326d278c,14,45),(0x33dfdded8fd56ede0f45fec,14,54),(0x1551b85b4e41763c0abc7c,15,22),(0x1b61de7f1f8cadb0ee548c,16,24),(0xf90563aaf8ecea314e46c,16,43),(0xce234b414454ea1a3c62ae,16,50),(0x1f1774dca704e563b72bffa,17,60),(0x9cf03fabe70d1e10b2a20,18,29),(0x1d034088032fabffa7442a,18,43),(0x9a11b2c23b2cd331bbeb34,18,50),(0x10a171fb6527396490b6420,18,54),(0xd9965abb1d5a50dd120ac6,18,60),(0x561f611adfaef979533cc8,19,44),(0x5e4775a02457b2508ff04,20,43),(0x1f1d0d37d4018bbc44a0b08,20,50),(0x14ddd5f57c42d1c1399a94,22,22),(0x3a91b8edccd2748d2638d8,22,25),(0x158bad2a5400f374754060,22,26),(0x63cbc3b8e49b87084c3b44,22,30),(0x5ef0297808443bb0062920,22,31),(0x11c09355f8536be2cf9e1e0,22,46),(0xd5cea47c58bc660ea5754a,24,57),(0x3a48322963d95cdcf47eb0,26,29),(0xa39749e47ac6d080679a3e,26,44),(0x7fc85b49a9f75985d18298,26,48),(0x15b1874b60fd4e9e280828e,27,60),(0x57db01166cbba0f7232534,28,29),(0x3ad57da42b56345f2ebaa2,29,45),(0x84d8a43bff145309c7c42,29,53),(0x1a4d5674933d161d81006ba,29,60),(0xf454580fd828801a8cedc,31,31),(0xd12c571f62c1bf65173d84,31,36),(0xb72eb7e5ee871aba2cf82,31,43),(0x1c216361428a164b63cace,31,58),(0x83fed98506b7579828fffc,32,57),(0x173340c14b4dd6f5c9aeb8e,33,48),(0x1a2a3854b421d347dc412,33,51),(0x1ae6594b1f8da9de21a36b4,36,38),(0x7c7b58486ba1d3dbf1e582,36,43),(0x8f958228afa6f32b19af01,38,45),(0x21af78dafd1da8c44e7fc1,38,51),(0x340ba015d0205b5ac5e38d,38,54),(0x4e3f456a62d496eeeb0d3a,38,60),(0xd20916020dd1ab62dccae,39,44),(0x5fe8bb9bdc5cb16b02daf,39,50),(0x515819f1391c7af400545,39,54),(0x66299fb9b229f65a8fc7b,39,58),(0x24cf9d822fbb4e1db05760,39,60),(0x1761e2213843a2177d4d1a,41,48),(0x66ad55c608a9075f1ec6,41,60),(0x230b7b401e2ab8440fe6c,42,43),(0x4d6266e1a0c74c6cdd0ea,42,45),(0x83c6939759c3d5b2a6f98,42,54),(0x2c34d3326a786afba0bc98,42,55),(0x6c0a26ede342ae5cdc2ec,42,58),(0x2a3ff02e0e027b7357620a,42,60),(0x1f36e290b9271728c89a8,43,43),(0x207ab0db39e196243b65d0,43,48),(0xb28688d2b4a9eba5220ef0,43,51),(0x6ee03600994de47f0d41e,43,57),(0x5c3a1b2caae627bc1bd97fb,50,51),(0xb745f26897c0e5359f6a57,52,57),(0xf5af3652de940e2be59b67,57,59),(0x40d7d568f3caca9593177e7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1706

namespace W113Vega13.C04.N1709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3e9843ce4f41325b66a1032,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053a05370532021d021c021b0216020e0f11]⟩,⟨2,0x59984176d348b70fee3d48e,0x1010210101100,[.raw 2 0x1df775f 31 0x13e020a3c283a233905350f30052d022b0528261d021a021818121e03691b]⟩,⟨2,0x46c6d0e5a61e535c3cb829e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x110cd1c22928fc200ee3de,0x1112010001111,[.raw 2 0x15f7f55 6 0x13d02013b02]⟩,⟨2,0x27ba93588bf4a144588674,0x1011010200110,[.raw 2 0x1d77fd7 25 0x143b14330531142e0f2c012b1216020f080d2d130135020004]⟩,⟨2,0x821e8653f2f5dd1a0eafc8,0x1011010200111,[.raw 2 0x1d77fd5 39 0x1963901af2e01af2c062b012a02ac22461d0a1a01c8160182153c0e460d02ac0006b91b013502]⟩,⟨2,0x27f588de2535795b3744c88,0x1211010001111,[.raw 2 0x1d77f55 6 0x13d02013802]⟩,⟨2,0x692826f5bed20ce4a3f0e14,0x101201010011,[.raw 2 0x377ddf5 31 0xa3c283a233905350f30052d022b0528261d021a021818121e03691b013e02]⟩,⟨2,0x186511a3cdc1ca13ff5e0b6,0x1110010201110,[.raw 2 0x15f7f57 12 0x1300223020c06013b020004]⟩,⟨2,0x360560aead67163b68ed4e,0x1110010201111,[.raw 2 0x15f7f55 10 0x13d0224022306013b02]⟩,⟨2,0x521b9ec232e87c80196db0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c012e012c06012d02]⟩,⟨2,0x70a6df2d142565c7a41962,0x1000102110100,[.raw 2 0x1fdf5df 29 0x53e0a3b053a053805370536192c0a24021d0215040e020d1419012d02]⟩,⟨2,0x5a219453e685d9557bd4ce,0x110012001111,[.raw 2 0x35f7f55 10 0x1370203020006013102]⟩,⟨2,0x2824de04a7a928f1d112ea,0x1110210001110,[.raw 2 0x15f7f57 10 0x130020c04013b020004]⟩,⟨2,0x63a1a65a64096c1bff7634,0x110120100100,[.raw 2 0x35df7df 8 0x12e02013c020304]⟩,⟨2,0xd4000689ba3cf69677a626,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020004012f02]⟩,⟨2,0xd4d55f01713f6ea74765e0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩,⟨2,0x640f1e76080dd298a810a0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13b02013d01370136022408]⟩,⟨2,0x1fa12ccb5f300eb7a056d2,0x1101210000,[.raw 2 0x3f5ddff 10 0x13b02013d0224022306]⟩,⟨2,0x9cf04de197d08595636a06,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370222020c06012802]⟩,⟨2,0x24a0590bb824f3b1a87a00e,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x2cf05aac5c5bd5bb173eb0,0x1001102110001,[.raw 2 0x1f5f5fd 10 0x1310200040137020304]⟩,⟨2,0xa04ac605a575d65c9cb2ce,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13c02012e020304]⟩,⟨2,0xf6d00d714c2b2c5a01c630,0x1001001210011,[.raw 2 0x1f7ddf5 13 0x1936012b01291907012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1709.length) := [(0x13749895af42df2de6106e4,13,13),(0x61a69bb0adba7a358172b6c,13,54),(0x99cca60f4ff591144c920ba,13,61),(0x23f8c56052dde9da5f1752,14,43),(0x5a767582ab019e9525365f0,14,54),(0x20a11c596d8fac686d48286,14,58),(0x9442e981395f2128c23f124,15,36),(0x2799769463463a315b4eea8,15,44),(0x743bed68aef823685812e26,15,62),(0x17fc0e4926b2034f54214e0,18,29),(0x212c5b94dd1f2605b9e530fc,18,34),(0x21056e33ed136597f8a25ee,18,43),(0x983631311b2d6b986460360,18,53),(0x12c1dc898dc68735e640cfe0,18,54),(0x13a0a69134909f7fdeadbc0,18,61),(0xa1bc7de23fd1a791ddf6928,19,34),(0x3bd7888c0a5a98218fa4756,19,58),(0x400e6cc44d93f10f195713c,20,58),(0x35ea3604ceba9064eed508,22,24),(0x11378ed355719c8bcb731f8,22,43),(0x114686f0fa923565f5cf56ba,22,45),(0x11ff0b331c324d9b5526df8c,22,57),(0x67ea856e8d351e8d9afdb02,22,58),(0x519a77d48d30e518df22438,22,60),(0xb36cb7e94224a10c64747ea,23,54),(0x1a5f451b9a013a4de85cba8,24,25),(0x9b1f1701efa518f211a4f40,24,36),(0xfcd15a5c9fa972d6ed4e5b0,24,62),(0x732fc295078240138af6740,28,34),(0x5247803bb088c9557f2c826,28,48),(0x4fbb500fd9ff8da0b9d7024,29,29),(0xfa8a00c64655569e0073014,29,34),(0xdb9420fda18dc92fe5e1c8e,29,40),(0x6673549ab7cb5a72793d62,29,43),(0x85b3d1f54d879af928cd766,29,45),(0x52383cf8df9983f0316d2fc,29,58),(0x726792267f06e31dd11f3f2,29,59),(0x168d35cf1ed460e76d6691c,31,44),(0x4a0f47c47dd436c2d060050,31,54),(0x177b26415044fb87f2b59c8,32,36),(0xf113312253c99a578b49db6,32,48),(0x16e8765630aaf987d1d7880,32,57),(0x30b43664af7183a74eaa09a,32,62),(0xa021c19d91bd765c923ca02,33,58),(0x10734497e0f810caac43c86,34,43),(0x583b0c5aafead6fe9df728,36,38),(0x639451c0d3c1788dded72b,38,45),(0x188f3b27ba03cc5f015a7e0,38,54),(0x14d7476b7cb02690058d04,39,45),(0x94449d5bba8977724ac6e9,39,58),(0x9e969b71549b963e56d7a98,40,40),(0x7e3c0fe1feb2cbc6595db3,41,44),(0x14fd9423f529f592d8c8c4,41,45),(0x198937c4324702274d6f70,41,50),(0x98a0f3de32a748be122bb7,41,54),(0xf56b7b01a42d24f6cfb76c,41,58),(0x4d2aa8925ac4aab7da099,42,43),(0x73c0cfe49c06183b2fd33c,42,45),(0xb17770f6a36ede8d2fb093,42,58),(0x14a5fc6444f02152048713,43,43),(0x17d167c6b6622d891cea283,43,51),(0xeb87ca464153337986f31,43,57),(0x4a68d0e0a4e83833bdb566,43,58),(0xdfae12edc7d6b14f581433,43,59),(0x7ff21c38f5df344a97530d1,51,61),(0x1ab17aaff8bcaa12409e5f90,55,62),(0x1288413b1e5855de4d2099a5,59,59),(0x167da9350849d070a16a9c2,62,62)]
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
theorem conclusion : AffineWireTree.Solves t1709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1709

namespace W113Vega13.C04.N1710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9511a87e55b09bbf8ee2,0x1010110101120,[.raw 2 0x1dd775f 21 0x5370534052c1424041602140210020d0f11013e02]⟩,⟨2,0x462ae13d44c1f1b0b2ec0,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053a05370532021d021c021b0216020e0f11]⟩,⟨2,0x8502bf4c875f722b2af7c,0x101001010021,[.raw 2 0x377ddfd 21 0x13e0205370534052c1424041602140210020d0f11]⟩,⟨2,0x16912b428c51c5bae28ce,0x101001020011,[.raw 2 0x377dff5 10 0x13e0201320224020a06]⟩,⟨2,0x5793b822ff162a3ef40d0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x18635d321a2271740b93c,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013b01330130040008]⟩,⟨2,0x1810b351f966302634114,0x1110010201110,[.raw 2 0x15f7f57 12 0x1300223020c06013b020004]⟩,⟨2,0x4d0d09e20f5e88c8a8a2a,0x1011010200110,[.raw 2 0x1d77fd7 25 0x143b14330531142e0f2c012b1216020f080d2d130135020004]⟩,⟨2,0x126845d35db5e15146468,0x1011010201110,[.raw 2 0x1d77f57 23 0x19341e33012b0220021a161602140a0f3c110138020004]⟩,⟨2,0x9da3f60b197eb617e18e,0x1112010001111,[.raw 2 0x15f7f55 6 0x13d02013b02]⟩,⟨2,0x1f029bf03f4f6b82cfb6e,0x1211010001111,[.raw 2 0x1d77f55 6 0x13d02013802]⟩,⟨2,0x33038a1c3946256295cac,0x100100121100,[.raw 2 0x37df75f 14 0x13e012e012c020308013c020a04]⟩,⟨2,0x5fdbdfe29bf1342c188b2,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020137020c020006]⟩,⟨2,0x142e55faeba0a14416508,0x110101020011,[.raw 2 0x35ddff5 10 0x13e0224020a06013202]⟩,⟨2,0x1661b84b2592a235abb34,0x1110012000111,[.raw 2 0x15f7fd5 10 0x137020c020006013402]⟩,⟨2,0x10fed8538510e6d6691c,0x1110012001111,[.raw 2 0x15f7f55 12 0x13d01370136022408013b02]⟩,⟨2,0xa3a1f66f566d9b7e4fe0,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x28016d8fc612c56b515c4,0x110120001110,[.raw 2 0x35dff57 10 0x13002013c0136012e06]⟩,⟨2,0xb9f7e8196ce5538aa288,0x110112000110,[.raw 2 0x35d7fd7 28 0x643901c837052b022a01290227052601c824461f281d02f715013602]⟩,⟨2,0x6224206cc2875c93986,0x110110001120,[.raw 2 0x35d7f5f 11 0x130021936012b01291907]⟩,⟨2,0xc48e15702079ebecdfd4,0x200101110000,[.raw 2 0x3fdd5ff 6 0x13802013d02]⟩,⟨2,0x10faa71810bfa6237a418,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13e02012e020c020306]⟩,⟨2,0x18f0500f3b8e825ed9b8a,0x100101210000,[.raw 2 0x37dddff 25 0x13802012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x9672d87de68a33ec744,0x110101210000,[.raw 2 0x35dddff 29 0x138020a042d3a2839052d022b021a0218021726161412021046036417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1710.length) := [(0x1a7b7a3c97cda944feb10,0,41),(0x5388aa23c0164bd98ae1c,13,13),(0x10220aaba01198218979e,13,45),(0x28f80ad7b301bed6d60e0,13,54),(0x15054e288b5e762d5d14c,13,61),(0x108083d2435b92f9f2618,13,62),(0x3fa6a409b6aabf819b4c,14,43),(0x41fb553588d88996637ec,14,51),(0x83d853862860eb5b97a8a,14,55),(0x8b8067c4a3f4a30e92568,14,58),(0x5a8e48bc30168e0ee148a,15,44),(0xc66f6f024a6b5a93b1634,16,44),(0x24d44f2ac955055b4a3fc,16,48),(0x3fc94ec64c085045494,18,43),(0x25f1eb5807dd049a130838,18,44),(0x547316e3305b4a6442670,18,54),(0x97ab0509bd8c19d5e76b4,18,55),(0x129a160f664e32d9553060,18,58),(0x1bf1476d6dddef5ed1050,18,62),(0x6401e0595c58bd9ae7de0,20,22),(0x4db5cd89275f8e3926dce,20,46),(0xa8eb56e6d6ca95b67c78,22,22),(0x312a43de0267d28f4d97e,22,23),(0xdace5a2e4d8642738866,22,25),(0x1068f0901b1ee6ab85b4a,22,27),(0x4528e2a4afac16ecd404,22,31),(0x5a5c43f71d69a095bd84,22,42),(0x5037ef414036cd0d7215,22,43),(0x82e3fe4e0c8edc1a94341,22,45),(0xc17d378f113efa1ef0622,22,59),(0x4c751f8d7c8fb6217796e,23,45),(0x50635b91cf59cc45641fa,23,54),(0x141bd65d58e1847e7c9f2,23,57),(0x77dad26f148902b82bfb0,24,36),(0x848513723535ddfdae5da,24,54),(0x709b8efeeff0a8d1a6dc,24,55),(0x3558ff16593a2cf8b1ede,24,56),(0x32f48c725abf5e57a7c38,25,57),(0x24e61ef1da47b04342f4d8,27,36),(0x63d2ce32863b0616b7240,28,36),(0x8925a2646982039692be0,28,53),(0xf6443fad0356a1f1b2ec0,29,34),(0x12f84befca3c811a79520,29,45),(0x6a8eed20c092252e335e2,29,53),(0x4ed764843e2ddccc65512,29,54),(0x103b29a0dab5ffba02340,29,58),(0x6ccc76eedfd3f16efc7da,29,62),(0x5534eb360265fe8dcc70,30,46),(0x22e95546bd1c0a11037f4,31,31),(0x90f1296ccb5b4d389a582,31,46),(0x4ff390924acbf8d89378a,32,46),(0x90811e9d4856c9e4f0526,32,48),(0x19659265892729c6ab95c,33,36),(0x4cc1ee8661c1574e0000e,36,38),(0x2c76ef47bde8ef35fcf76,36,43),(0x181aa8d0ec9cd341e5e80,38,45),(0xc7bcae5a6eee8d26e6c5,38,54),(0xcc7184b8754cfc875d0e,41,45),(0x8f594f2a741c9938baa,42,43),(0x80bc28535a8c003944d,43,43),(0x25e8e4864d7883f8dba4,43,44),(0x8fd528ad96983570bc3d,43,46),(0x2bb194b1920f09149ae39,43,51),(0x26d90be7648c2da55fec02,44,58),(0x7a86bf5d88ce6795cd26d,50,57),(0x69d218dd05cf7c30c5662,51,51),(0x1cfe4648b6cefa04e0f87,58,61),(0x276ff8867079defcbf8214,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1710

namespace W113Vega13.C04.N1711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x26c829aa5caff5ec5cd8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020133020004]⟩,⟨2,0x4008ffd26b2cd7b66e,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a3d05390a330a30052d021d041b021602121e001415]⟩,⟨2,0x2a0459190b7fb7e3a98,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0219387d2e01fa2d042b052a042901fa230a1d281c32190a1602f717]⟩,⟨2,0xb08d8e13a71cd0d83e6,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f3d053a0f320f2e142d0421081d041a02160c0d2815]⟩,⟨2,0xab6eb906f68dcac4fc6,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c012e012c06012d02]⟩,⟨2,0x60317f2375c9057558a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13102013a020a020306]⟩,⟨2,0xc5a3ec76cf5a86b9d0c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12f02013a020a04]⟩,⟨2,0x18057538a024f9f8da34,0x120111100,[.raw 2 0x3fdf55f 14 0x13d013201300200080133020004]⟩,⟨2,0x1698afbe4fc12807488c,0x1111012000110,[.raw 2 0x1577fd7 22 0x1933062b052706263c0e320d02ac0d013d0203020006]⟩,⟨2,0x507bec8fa3f320c70c4,0x1111012000111,[.raw 2 0x1577fd5 29 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013d020304]⟩,⟨2,0xf35caf21e6dc587da2c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b0201300223020c020008]⟩,⟨2,0x769e5451b8bbdebab72,0x111012000110,[.raw 2 0x3577fd7 10 0x1370209040136022404]⟩,⟨2,0x4f37638e169a1e7df36,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13b02000401300223020c06]⟩,⟨2,0x11c2dc4fea3521a70c38,0x100101211001,[.raw 2 0x37ddd7d 35 0x135020004323d323b19397d3332317d2e4b2c082b032632220a1d018216320d02c51b]⟩,⟨2,0x236954dad94f1c52f822,0x1001010201111,[.raw 2 0x1f77f55 29 0x2d3a2839052d022b021a02180217261614120210460364170138020a04]⟩,⟨2,0x83a4d57f8746776d84,0x1011010200110,[.raw 2 0x1d77fd7 35 0x323d323b19397d3332317d2e4b2c082b032632220a1d018216320d02c51b0135020004]⟩,⟨2,0x18b983537b98555a7e6,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370222020c06012802]⟩,⟨2,0x36f85aff29ee4c143c8,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13a0222020c020a08013402]⟩,⟨2,0xcd36cf57b1637f0a108,0x1110210001110,[.raw 2 0x15f7f57 10 0x130020c04013b020004]⟩,⟨2,0x9c3426c664173ab13a,0x110101210000,[.raw 2 0x35dddff 29 0x138020a042d3a2839052d022b021a0218021726161412021046036417]⟩,⟨2,0x2f81a7079ce04a0efc0,0x110012000110,[.raw 2 0x35f7fd7 21 0x1370205360531052c021f021d0217021602120f11]⟩,⟨2,0xe3766417b7819b6a658,0x110120101100,[.raw 2 0x35df75f 8 0x12e020304013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1711.length) := [(0x245f514de6bdf59bee4,0,43),(0xd76f6682ead22db9a8,10,15),(0x53d26b9f8bfb932ebe6c,11,18),(0x13f5fc8abaf61254e102,12,43),(0x261a26dbc2fc6c4361b0,13,13),(0x3025b55a967967be71fc,13,22),(0x6cc19d0bccc98cb490c,13,29),(0x1b7df373bc3174564250,13,36),(0x16956918cac962f709a8,13,45),(0x5d73a370ee1ee8a9d406,13,54),(0x3c09da0c218bb5d2fba2,13,57),(0x7d97b2d595bc5645164,14,14),(0x34ff6bd34bf3c2196e44,14,51),(0x3194256bb4bfe9854ca6,14,58),(0x4fa28294afd1fd976372,15,44),(0x39565e0b2a9f2105b214,15,48),(0x86de98aab7e930fa5a8,16,29),(0x59c0a695dc887f48e3fc,17,44),(0x3c78e1d8ca53a3d236d4,18,34),(0x27987fc0a0cebcd9680,18,43),(0x24de13a6439386e4aea2,18,50),(0x4e220e4a916f25e4bd0a,18,54),(0xd58344a09cd3542dcdc,18,58),(0x363465cf68fd1354be6,19,44),(0x1df7289342f9ca6e62c0,21,48),(0x1786f4c4ebaaf4f59c62,21,61),(0xe72d7da19f46a4c0ea4,22,22),(0x507430fe26570da9b7fc,22,24),(0x26196c960c495556d6cc,22,25),(0x37b121fe6b8491a88b0,22,26),(0x126189221471fbf462c,22,41),(0x51b00e345c28e9e3af4,22,43),(0x66a9cd6d395f6390fa0,22,46),(0x4e7a048e2bd159ae40a,22,48),(0x1b2e7ee0f1be035fe720,22,55),(0x6638dbe75d1172e52854,23,61),(0x30d1a99b3d4f99878ab2,24,48),(0x79ab5bf8a02753e863ce,24,61),(0xa29925abc6fb50dc6e8,25,29),(0x122f8b7a79f21bb0b340,25,61),(0x3e0176ca4a76641a5964,26,44),(0x4769714575d4b8b1da04,26,48),(0x6342f63f9423b2636bf4,26,57),(0x11ccff186959bb92c808,28,34),(0x818bcb27edc0d45a7bec,29,34),(0x6d19310807169f97000,29,45),(0x2f80f74523a0e5f0c9fe,29,53),(0x2d373dfa6e0201768910,29,58),(0xd060474d21b2d189d008,29,61),(0x24145c8f4f3906a9a3dc,30,44),(0x5402bccfaeff7014bc0,33,36),(0x3db2e9ebee8c4033db6,33,44),(0x89a8d2432bd10aa93e32,33,48),(0x1996c5a06f15f824fb7e,33,57),(0x14509e3314aebb35f25a,36,43),(0x1a379fedee0e0265b44c2,36,50),(0xb85837b66b6155b0245,38,48),(0x5f32f3cd4d732c921f4,38,51),(0x13628727f83d3e0b9ee5,38,61),(0x2d436fd0f176d0711b7,39,46),(0x8d1626bf03c96fa3c2b,41,44),(0xbec9ef4894053b5855d,41,48),(0x4ff7ce224ddb50eda6,43,43),(0xa7fe5029f2b988a46eb,43,51),(0x79077a539ca1384e68c,43,57),(0x7d873866ace62ef254d,43,58),(0x296716ac43e1c06c2b2,43,61),(0x39d89ef1fa5e63c2c621,46,46),(0x17f5be2cdcbd1653c0f98,50,51),(0x5de177df282f764763a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t1711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1711

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1711 : AffineWireTree.Solves t1711 goal := N1711.conclusion
theorem solve1710 : AffineWireTree.Solves t1710 goal := N1710.conclusion
theorem solve1709 : AffineWireTree.Solves t1709 goal := N1709.conclusion
theorem solve1708 : AffineWireTree.Solves t1708 goal := AffineWireTree.combine t1708 l1708 goal solve1709 solve1710
theorem solve1707 : AffineWireTree.Solves t1707 goal := AffineWireTree.combine t1707 l1707 goal solve1708 solve1711
theorem solve1706 : AffineWireTree.Solves t1706 goal := N1706.conclusion
theorem solve1705 : AffineWireTree.Solves t1705 goal := AffineWireTree.combine t1705 l1705 goal solve1706 solve1707
theorem solve1704 : AffineWireTree.Solves t1704 goal := N1704.conclusion
theorem solve1703 : AffineWireTree.Solves t1703 goal := AffineWireTree.combine t1703 l1703 goal solve1704 solve1705
theorem solve1702 : AffineWireTree.Solves t1702 goal := N1702.conclusion
theorem solve1701 : AffineWireTree.Solves t1701 goal := N1701.conclusion
theorem solve1700 : AffineWireTree.Solves t1700 goal := N1700.conclusion
theorem solve1699 : AffineWireTree.Solves t1699 goal := AffineWireTree.combine t1699 l1699 goal solve1700 solve1701
theorem solve1698 : AffineWireTree.Solves t1698 goal := AffineWireTree.combine t1698 l1698 goal solve1699 solve1702
theorem solve1697 : AffineWireTree.Solves t1697 goal := N1697.conclusion
theorem solve1696 : AffineWireTree.Solves t1696 goal := AffineWireTree.combine t1696 l1696 goal solve1697 solve1698
theorem solve1695 : AffineWireTree.Solves t1695 goal := AffineWireTree.combine t1695 l1695 goal solve1696 solve1703
theorem solve1694 : AffineWireTree.Solves t1694 goal := N1694.conclusion
theorem solve1693 : AffineWireTree.Solves t1693 goal := AffineWireTree.combine t1693 l1693 goal solve1694 solve1695
theorem solve1692 : AffineWireTree.Solves t1692 goal := N1692.conclusion
theorem solve1691 : AffineWireTree.Solves t1691 goal := N1691.conclusion
theorem solve1690 : AffineWireTree.Solves t1690 goal := N1690.conclusion
theorem solve1689 : AffineWireTree.Solves t1689 goal := AffineWireTree.combine t1689 l1689 goal solve1690 solve1691
theorem solve1688 : AffineWireTree.Solves t1688 goal := AffineWireTree.combine t1688 l1688 goal solve1689 solve1692
theorem solve1687 : AffineWireTree.Solves t1687 goal := N1687.conclusion
theorem solve1686 : AffineWireTree.Solves t1686 goal := AffineWireTree.combine t1686 l1686 goal solve1687 solve1688
theorem solve1685 : AffineWireTree.Solves t1685 goal := AffineWireTree.combine t1685 l1685 goal solve1686 solve1693
theorem solve1684 : AffineWireTree.Solves t1684 goal := N1684.conclusion
theorem solve1683 : AffineWireTree.Solves t1683 goal := N1683.conclusion
theorem solve1682 : AffineWireTree.Solves t1682 goal := AffineWireTree.combine t1682 l1682 goal solve1683 solve1684
theorem solve1681 : AffineWireTree.Solves t1681 goal := N1681.conclusion
theorem solve1680 : AffineWireTree.Solves t1680 goal := AffineWireTree.combine t1680 l1680 goal solve1681 solve1682
theorem solve1679 : AffineWireTree.Solves t1679 goal := AffineWireTree.combine t1679 l1679 goal solve1680 solve1685
theorem solve1678 : AffineWireTree.Solves t1678 goal := N1678.conclusion
theorem solve1677 : AffineWireTree.Solves t1677 goal := N1677.conclusion
theorem solve1676 : AffineWireTree.Solves t1676 goal := N1676.conclusion
theorem solve1675 : AffineWireTree.Solves t1675 goal := AffineWireTree.combine t1675 l1675 goal solve1676 solve1677
theorem solve1674 : AffineWireTree.Solves t1674 goal := N1674.conclusion
theorem solve1673 : AffineWireTree.Solves t1673 goal := AffineWireTree.combine t1673 l1673 goal solve1674 solve1675
theorem solve1672 : AffineWireTree.Solves t1672 goal := AffineWireTree.combine t1672 l1672 goal solve1673 solve1678
theorem solve1671 : AffineWireTree.Solves t1671 goal := N1671.conclusion
theorem solve1670 : AffineWireTree.Solves t1670 goal := N1670.conclusion
theorem solve1669 : AffineWireTree.Solves t1669 goal := AffineWireTree.combine t1669 l1669 goal solve1670 solve1671
theorem solve1668 : AffineWireTree.Solves t1668 goal := AffineWireTree.combine t1668 l1668 goal solve1669 solve1672
theorem solve1667 : AffineWireTree.Solves t1667 goal := N1667.conclusion
theorem solve1666 : AffineWireTree.Solves t1666 goal := N1666.conclusion
theorem solve1665 : AffineWireTree.Solves t1665 goal := N1665.conclusion
theorem solve1664 : AffineWireTree.Solves t1664 goal := N1664.conclusion
theorem solve1663 : AffineWireTree.Solves t1663 goal := AffineWireTree.combine t1663 l1663 goal solve1664 solve1665
theorem solve1662 : AffineWireTree.Solves t1662 goal := AffineWireTree.combine t1662 l1662 goal solve1663 solve1666
theorem solve1661 : AffineWireTree.Solves t1661 goal := AffineWireTree.combine t1661 l1661 goal solve1662 solve1667
theorem solve1660 : AffineWireTree.Solves t1660 goal := N1660.conclusion
theorem solve1659 : AffineWireTree.Solves t1659 goal := AffineWireTree.combine t1659 l1659 goal solve1660 solve1661
theorem solve1658 : AffineWireTree.Solves t1658 goal := N1658.conclusion
theorem solve1657 : AffineWireTree.Solves t1657 goal := AffineWireTree.combine t1657 l1657 goal solve1658 solve1659
theorem solve1656 : AffineWireTree.Solves t1656 goal := N1656.conclusion
theorem solve1655 : AffineWireTree.Solves t1655 goal := N1655.conclusion
theorem solve1654 : AffineWireTree.Solves t1654 goal := AffineWireTree.combine t1654 l1654 goal solve1655 solve1656
theorem solve1653 : AffineWireTree.Solves t1653 goal := AffineWireTree.combine t1653 l1653 goal solve1654 solve1657
theorem solve1652 : AffineWireTree.Solves t1652 goal := AffineWireTree.combine t1652 l1652 goal solve1653 solve1668
theorem solve1651 : AffineWireTree.Solves t1651 goal := N1651.conclusion
theorem solve1650 : AffineWireTree.Solves t1650 goal := AffineWireTree.combine t1650 l1650 goal solve1651 solve1652
theorem solve1649 : AffineWireTree.Solves t1649 goal := AffineWireTree.combine t1649 l1649 goal solve1650 solve1679
theorem solve1648 : AffineWireTree.Solves t1648 goal := N1648.conclusion
theorem solve1647 : AffineWireTree.Solves t1647 goal := N1647.conclusion
theorem solve1646 : AffineWireTree.Solves t1646 goal := N1646.conclusion
theorem solve1645 : AffineWireTree.Solves t1645 goal := AffineWireTree.combine t1645 l1645 goal solve1646 solve1647
theorem solve1644 : AffineWireTree.Solves t1644 goal := AffineWireTree.combine t1644 l1644 goal solve1645 solve1648
theorem solve1643 : AffineWireTree.Solves t1643 goal := N1643.conclusion
theorem solve1642 : AffineWireTree.Solves t1642 goal := AffineWireTree.combine t1642 l1642 goal solve1643 solve1644
theorem solve1641 : AffineWireTree.Solves t1641 goal := N1641.conclusion
theorem solve1640 : AffineWireTree.Solves t1640 goal := AffineWireTree.combine t1640 l1640 goal solve1641 solve1642
theorem solve1639 : AffineWireTree.Solves t1639 goal := N1639.conclusion
theorem solve1638 : AffineWireTree.Solves t1638 goal := AffineWireTree.combine t1638 l1638 goal solve1639 solve1640
theorem solve1637 : AffineWireTree.Solves t1637 goal := AffineWireTree.combine t1637 l1637 goal solve1638 solve1649
theorem solve1636 : AffineWireTree.Solves t1636 goal := N1636.conclusion
theorem solve1635 : AffineWireTree.Solves t1635 goal := N1635.conclusion
theorem solve1634 : AffineWireTree.Solves t1634 goal := N1634.conclusion
theorem solve1633 : AffineWireTree.Solves t1633 goal := AffineWireTree.combine t1633 l1633 goal solve1634 solve1635
theorem solve1632 : AffineWireTree.Solves t1632 goal := AffineWireTree.combine t1632 l1632 goal solve1633 solve1636
theorem solve1631 : AffineWireTree.Solves t1631 goal := N1631.conclusion
theorem solve1630 : AffineWireTree.Solves t1630 goal := N1630.conclusion
theorem solve1629 : AffineWireTree.Solves t1629 goal := AffineWireTree.combine t1629 l1629 goal solve1630 solve1631
theorem solve1628 : AffineWireTree.Solves t1628 goal := N1628.conclusion
theorem solve1627 : AffineWireTree.Solves t1627 goal := N1627.conclusion
theorem solve1626 : AffineWireTree.Solves t1626 goal := N1626.conclusion
theorem solve1625 : AffineWireTree.Solves t1625 goal := AffineWireTree.combine t1625 l1625 goal solve1626 solve1627
theorem solve1624 : AffineWireTree.Solves t1624 goal := AffineWireTree.combine t1624 l1624 goal solve1625 solve1628
theorem solve1623 : AffineWireTree.Solves t1623 goal := AffineWireTree.combine t1623 l1623 goal solve1624 solve1629
theorem solve1622 : AffineWireTree.Solves t1622 goal := AffineWireTree.combine t1622 l1622 goal solve1623 solve1632
theorem solve1621 : AffineWireTree.Solves t1621 goal := AffineWireTree.combine t1621 l1621 goal solve1622 solve1637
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
    have v1621 : Valid t1621 x := by
      refine push_valid 38 t1571 ⟨negLinear l1571, true⟩ x v1571 ?_
      change 0 < evalLinear (negLinear l1571) x
      rw [evalLinear_neg, e1571]
      exact neg_pos.mpr (hneg 317 (by decide))
    exact solve1621 x (fun j => hw.nonneg _) (weights_mass w hw) v1621
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
