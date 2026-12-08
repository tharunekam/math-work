import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2888 := AffineClosure.positive t2887 l2887
def l2888 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3004 := AffineClosure.negative t2888 l2888
def l3004 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3005 := AffineClosure.positive t3004 l3004
def l3005 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3006 := AffineClosure.positive t3005 l3005
def l3006 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3007 := AffineClosure.positive t3006 l3006
def l3007 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3008 := AffineClosure.positive t3007 l3007
def t3009 := AffineClosure.negative t3007 l3007
def t3010 := AffineClosure.negative t3006 l3006
def l3010 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3011 := AffineClosure.positive t3010 l3010
def t3012 := AffineClosure.negative t3010 l3010
def t3013 := AffineClosure.negative t3005 l3005
def l3013 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,1]
def t3014 := AffineClosure.positive t3013 l3013
def l3014 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3015 := AffineClosure.positive t3014 l3014
def l3015 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3016 := AffineClosure.positive t3015 l3015
def l3016 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3017 := AffineClosure.positive t3016 l3016
def l3017 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3018 := AffineClosure.positive t3017 l3017
def t3019 := AffineClosure.negative t3017 l3017
def l3019 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t3020 := AffineClosure.positive t3019 l3019
def l3020 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3021 := AffineClosure.positive t3020 l3020
def t3022 := AffineClosure.negative t3020 l3020
def t3023 := AffineClosure.negative t3019 l3019
def t3024 := AffineClosure.negative t3016 l3016
def l3024 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3025 := AffineClosure.positive t3024 l3024
def t3026 := AffineClosure.negative t3024 l3024
def l3026 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t3027 := AffineClosure.positive t3026 l3026
def t3028 := AffineClosure.negative t3026 l3026
def l3028 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3029 := AffineClosure.positive t3028 l3028
def t3030 := AffineClosure.negative t3028 l3028
def t3031 := AffineClosure.negative t3015 l3015
def l3031 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3032 := AffineClosure.positive t3031 l3031
def l3032 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3033 := AffineClosure.positive t3032 l3032
def l3033 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3034 := AffineClosure.positive t3033 l3033
def t3035 := AffineClosure.negative t3033 l3033
def l3035 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t3036 := AffineClosure.positive t3035 l3035
def t3037 := AffineClosure.negative t3035 l3035
def t3038 := AffineClosure.negative t3032 l3032
def l3038 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3039 := AffineClosure.positive t3038 l3038
def t3040 := AffineClosure.negative t3038 l3038
def t3041 := AffineClosure.negative t3031 l3031
def l3041 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3042 := AffineClosure.positive t3041 l3041
def l3042 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3043 := AffineClosure.positive t3042 l3042
def t3044 := AffineClosure.negative t3042 l3042
def l3044 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3045 := AffineClosure.positive t3044 l3044
def l3045 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3046 := AffineClosure.positive t3045 l3045
def t3047 := AffineClosure.negative t3045 l3045
def t3048 := AffineClosure.negative t3044 l3044
def t3049 := AffineClosure.negative t3041 l3041
def l3049 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t3050 := AffineClosure.positive t3049 l3049
def t3051 := AffineClosure.negative t3049 l3049
def l3051 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3052 := AffineClosure.positive t3051 l3051
def t3053 := AffineClosure.negative t3051 l3051
def t3054 := AffineClosure.negative t3014 l3014
def l3054 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t3055 := AffineClosure.positive t3054 l3054
def l3055 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3056 := AffineClosure.positive t3055 l3055
def t3057 := AffineClosure.negative t3055 l3055
def l3057 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3058 := AffineClosure.positive t3057 l3057
def l3058 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3059 := AffineClosure.positive t3058 l3058
def l3059 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3060 := AffineClosure.positive t3059 l3059
def t3061 := AffineClosure.negative t3059 l3059
def t3062 := AffineClosure.negative t3058 l3058
def t3063 := AffineClosure.negative t3057 l3057
def l3063 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t3064 := AffineClosure.positive t3063 l3063
def t3065 := AffineClosure.negative t3063 l3063
def t3066 := AffineClosure.negative t3054 l3054
def l3066 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t3067 := AffineClosure.positive t3066 l3066
def l3067 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3068 := AffineClosure.positive t3067 l3067
def l3068 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3069 := AffineClosure.positive t3068 l3068
def l3069 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3070 := AffineClosure.positive t3069 l3069
def t3071 := AffineClosure.negative t3069 l3069
def t3072 := AffineClosure.negative t3068 l3068
def t3073 := AffineClosure.negative t3067 l3067
def t3074 := AffineClosure.negative t3066 l3066
def l3074 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3075 := AffineClosure.positive t3074 l3074
def t3076 := AffineClosure.negative t3074 l3074
def t3077 := AffineClosure.negative t3013 l3013
def l3077 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3078 := AffineClosure.positive t3077 l3077
def l3078 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t3079 := AffineClosure.positive t3078 l3078
def l3079 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t3080 := AffineClosure.positive t3079 l3079
def t3081 := AffineClosure.negative t3079 l3079
def l3081 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3082 := AffineClosure.positive t3081 l3081
def t3083 := AffineClosure.negative t3081 l3081
def t3084 := AffineClosure.negative t3078 l3078
def l3084 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3085 := AffineClosure.positive t3084 l3084
def t3086 := AffineClosure.negative t3084 l3084
def l3086 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t3087 := AffineClosure.positive t3086 l3086
def l3087 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3088 := AffineClosure.positive t3087 l3087
def t3089 := AffineClosure.negative t3087 l3087
def t3090 := AffineClosure.negative t3086 l3086
def t3091 := AffineClosure.negative t3077 l3077
def l3091 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3092 := AffineClosure.positive t3091 l3091
def t3093 := AffineClosure.negative t3091 l3091
end W113Vega13.C04

namespace W113Vega13.C04.N3008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c890,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4516f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1ea70,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1b480,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x1b408,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020131020904]⟩,⟨2,54265,0x110010001121,[.raw 2 0x35f7f5d 11 0x13502192f012b01291907]⟩,⟨2,1093,0x100101210001,[.raw 2 0x37dddfd 28 0x131020004193401af32192f01c82d012b06273c1a5a160a10039013]⟩,⟨2,64779,0x1011010201110,[.raw 2 0x1d77f57 28 0x193401af32192f01c82d012b06273c1a5a160a100390130131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3008.length) := [(3954,0,0),(7876,0,1),(7942,0,2),(8088,0,3),(8037,0,4),(7892,0,5),(7914,0,6),(7918,0,7),(7934,0,8),(7909,0,9),(7951,0,10),(7938,0,11),(7883,0,12),(0x40092,0,22),(0x78fd85,0,34),(0xfb79ce,0,36),(0x242e78,0,45),(4467,1,1),(8978,1,2),(7318,1,3),(7231,1,4),(7875,1,5),(7887,1,6),(7610,1,7),(7786,1,8),(7889,1,9),(7733,1,10),(7898,1,11),(7777,1,12),(0x1871bc,1,50),(4248,2,2),(7370,2,3),(7677,2,4),(7808,2,5),(7824,2,6),(7885,2,7),(7756,2,8),(7741,2,9),(7778,2,10),(7646,2,11),(7912,2,12),(4108,3,3),(8171,3,4),(8060,3,5),(8054,3,6),(8129,3,7),(8100,3,8),(8045,3,9),(8138,3,10),(8114,3,11),(8054,3,12),(3935,4,4),(8156,4,5),(8130,4,6),(7924,4,7),(8140,4,8),(8190,4,9),(8064,4,10),(8289,4,11),(8007,4,12),(3950,5,5),(7895,5,6),(8017,5,7),(7947,5,8),(7872,5,9),(7953,5,10),(7865,5,11),(7956,5,12),(3950,6,6),(8037,6,7),(7914,6,8),(7908,6,9),(7946,6,10),(7865,6,11),(7960,6,12),(3899,7,7),(8055,7,8),(8061,7,9),(7950,7,10),(8125,7,11),(7899,7,12),(3976,8,8),(7923,8,9),(7973,8,10),(7893,8,11),(7980,8,12),(3943,9,9),(7962,9,10),(7851,9,11),(7958,9,12),(3993,10,10),(7965,10,11),(7959,10,12),(0x1d3cc0,10,36),(3891,11,11),(8000,11,12),(77176,11,43),(3953,12,12),(64668,13,13),(0x29303,13,22),(36720,13,51),(52897,13,53),(0x1d84c,14,34),(70008,14,53),(3988,15,43),(16634,16,43),(0x68eb0,16,50),(87717,16,53),(79425,18,18),(41575,18,48),(0x22286,18,50),(2885,19,43),(0x5b63f,20,49),(0x58612,20,53),(0x4abec,21,53),(0xa646e,22,24),(0x23db2,22,25),(7994,22,29),(0x5ff73,22,46),(70620,22,50),(0x1e53b,22,53),(0x2255d,23,45),(0x21f7b,24,29),(0x1f0d14,24,36),(6772,24,43),(0xbf4ab,24,45),(0x284bc,24,49),(25951,25,29),(0x8bf16,25,36),(4778,25,43),(0x1b7b9,26,50),(0x6f921,27,45),(0x5bc47,27,53),(0x5cdea,28,34),(0x42b41,28,47),(0x2863b,28,50),(0x398d7,28,53),(89705,29,29),(0x9be1e,29,34),(0xb09c9,29,36),(0x3eb85,29,40),(0x6fc4e,29,44),(0x59ba8,29,45),(0x5156b,30,50),(0x6106e,31,45),(0x401db,31,53),(0x2d7b0,32,34),(72940,34,40),(15213,34,43),(0x37f63,34,48),(0xd8267,34,49),(6566,35,43),(0x2ce80,35,50),(0x8b0fd,36,40),(0x3e0245,36,46),(0x168939,36,52),(40608,39,50),(0xf9d83,40,45),(4505,42,43),(55760,42,47),(160,43,43),(55796,43,45),(15944,43,48),(2207,43,49),(0x912ff,44,53),(0x12d434,45,46),(0x91818,45,50),(56863,47,48),(0x6f3b3,47,49),(0x4e39f,47,50),(0x8bb47,48,49),(0x1d97e,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1137,![0,25,-30,-2,40,-15,-12,25,-11,-19,1,-30,7]),(77879,![1,-2,1,-2,-1,1,0,4,3,0,1,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t3008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3008

namespace W113Vega13.C04.N3009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1f44d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x330fe,0x1210010001111,[.raw 2 0x1df7f55 10 0x1330201350130012c06]⟩,⟨2,0x28550,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350133012c06]⟩,⟨2,93428,0x1011010201110,[.raw 2 0x1d77f57 28 0x193401af32192f01c82d012b06273c1a5a160a100390130131020004]⟩,⟨2,0x28cc1,0x2110010001111,[.raw 2 0x35f7f55 6 0x13302013502]⟩,⟨2,0x31788,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,34407,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3009.length) := [(3314,0,0),(6964,0,1),(7225,0,2),(0x191b7,0,3),(6936,0,4),(6090,0,5),(6116,0,6),(5672,0,7),(5859,0,8),(6460,0,9),(6096,0,10),(7007,0,11),(6922,0,12),(0x9713b4,0,34),(0xeb7d64,0,36),(0x5bb880,0,45),(0xd4f1c,0,51),(2725,1,1),(5483,1,2),(6449,1,3),(6214,1,4),(7078,1,5),(7034,1,6),(7128,1,7),(7113,1,8),(7062,1,9),(7002,1,10),(6833,1,11),(6828,1,12),(2800,2,2),(6551,2,3),(6442,2,4),(6839,2,5),(6766,2,6),(6933,2,7),(6529,2,8),(7211,2,9),(7105,2,10),(7243,2,11),(7529,2,12),(3459,3,3),(6494,3,4),(6411,3,5),(6292,3,6),(6902,3,7),(6023,3,8),(6564,3,9),(7093,3,10),(6613,3,11),(6916,3,12),(0x139381,3,14),(0x8bdb1,3,24),(57744,3,42),(0x163cf4,3,48),(0x2124e0,3,49),(0x4c0ec6,3,50),(3689,4,4),(6371,4,5),(6454,4,6),(5286,4,7),(6366,4,8),(6642,4,9),(5702,4,10),(7423,4,11),(6864,4,12),(0xd405c,4,50),(3251,5,5),(6557,5,6),(6696,5,7),(6790,5,8),(6178,5,9),(6370,5,10),(5864,5,11),(5874,5,12),(3323,6,6),(6528,6,7),(6986,6,8),(6194,6,9),(6168,6,10),(5893,6,11),(5770,6,12),(4164,7,7),(6597,7,8),(6134,7,9),(7826,7,10),(5075,7,11),(5640,7,12),(0xb4b7a,7,50),(3853,8,8),(6017,8,9),(5841,8,10),(5389,8,11),(5003,8,12),(3194,9,9),(6352,9,10),(6645,9,11),(6676,9,12),(3874,10,10),(5849,10,11),(6600,10,12),(0x54a9fb,10,45),(3844,11,11),(7623,11,12),(3822,12,12),(0x23223,12,40),(74376,12,43),(0x3a833,13,22),(8993,13,43),(0x79368,14,36),(7067,15,43),(0x28a61,18,49),(949,19,43),(0x70f14,22,24),(0x26a37,22,45),(0x52913,22,46),(0x1bbd7,22,49),(76091,22,51),(0x3bdc4,22,52),(10540,24,29),(0x112b3a,24,36),(20226,24,43),(0x347c9,24,45),(0x714a8,24,49),(97422,24,50),(91682,24,51),(0x1c58e,26,50),(0x29cda,27,34),(0x66c3e,28,34),(0x5f1a2,29,34),(0x56dde,29,36),(68068,29,40),(99689,29,48),(0x18cfd,29,49),(0x2beff,30,50),(0x7b4a8,31,45),(0x33e00,31,50),(0x7f7d9,34,34),(67330,34,36),(0x6e0ee,34,40),(6921,34,42),(66284,34,43),(0x13da46,34,49),(0x2246ea,34,50),(12540,35,43),(0x3455d3,36,46),(0x70f51,36,48),(0x407022,36,50),(0xdd2a0,36,51),(0x2b120d,36,52),(60259,40,49),(0x9300a,40,50),(0x8e420,40,53),(5611,42,43),(7196,42,51),(1014,43,43),(0x1b051,43,45),(18498,43,48),(37975,43,49),(64859,43,50),(0x82150,45,46),(0x229f5f,45,48),(0x55f84,45,50),(0x45769,46,51),(40623,47,49),(0x3aa63,48,48),(0x17f7d2,48,50),(0x1e143,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13510,![0,2,-3,0,4,-1,-2,2,0,-1,1,-2,-1]),(36535,![1,-1,1,0,0,0,0,1,1,0,3,-1,-4]),(80637,![4,1,0,-2,0,2,0,-1,-1,0,1,-2,1]),(2555,![3,1,14,20,-17,-8,-16,28,-37,6,40,6,29]),(1452,![5,-28,26,18,-36,21,7,-24,-1,4,7,30,-40]),(1122,![18,-4,8,0,24,-12,-11,-40,-23,8,-19,37,30]),(31632,![3,2,-1,-3,0,1,-1,-2,1,0,4,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t3009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3009

namespace W113Vega13.C04.N3011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4084fde188f7bf520366,0x1210010001111,[.raw 2 0x1df7f55 19 0x1330205350a31052d021d0418021602120a0f]⟩,⟨2,0x17b47badb5702db7b87e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xd9e359ea7aa6fd68d6cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x24650637d374388346d0,0x110001000211,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1a1eeb8d584112d519ac2,0x110002000111,[.raw 2 0x35fffd5 21 0x135021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0x26b04e12174511cf68be,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x13fc5d0b158d7288e9a64,0x110101000021,[.raw 2 0x35ddffd 30 0x1340204a62f048d2d162b02260a1e0a1d03cc1a0a1001d20f0a0d08e515]⟩,⟨2,0xa037b2bf576cddfb26ba,0x1110010200110,[.raw 2 0x15f7fd7 27 0xf350a3305320a310f2d0a241422021906180216140c0f17012802]⟩,⟨2,0x2d0268b22b23f6ad96d6,0x1020100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x111165a702dade62ee8c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0xd493eafe8c2ffc6959a0,0x1011010200110,[.raw 2 0x1d77fd7 27 0xa35053405320a2d0a220219061802160a0c0a1301330131012806]⟩,⟨2,0x63599ce92ccd8dda6d4c,0x110001001211,[.raw 2 0x35fdf75 21 0x1350203040a350a3405310a220e180215040d0f0f]⟩,⟨2,0x9acf3fa1d2a13e1b738c,0x210001000111,[.raw 2 0x3dfdfd5 23 0x13502053405330531052d0a2206180212020d0a030a13]⟩,⟨2,0x1242f1f167830d93df778,0x210101000011,[.raw 2 0x3dddff5 21 0x13402053505330530052d0a2306180212020d0a11]⟩,⟨2,0xeadfd782497dbc3460ae,0x110101001021,[.raw 2 0x35ddf7d 25 0x1340203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0xec9361fd03738d7dd00,0x1101110200,[.raw 2 0x3f5d5ff 29 0x2335053405320f31052f0a2d0a28041d02191418021602151919013302]⟩,⟨2,0x167bcb9ae2b2b9d4cd2a,0x1000100111121,[.raw 2 0x1fdf55d 33 0x58a3405a3321a2b012a0a94241421049c1a0a170a130284120a100ac617012d02]⟩,⟨2,0x197c77d6fc66aa1ddfd4,0x100101210001,[.raw 2 0x37dddfd 23 0x1310200041932192f322d012b01260a1a1e160a106411]⟩,⟨2,0x293c35bea65b33346c30,0x100201110000,[.raw 2 0x37fd5ff 17 0x1310205350a3406180216020d0a03050d]⟩,⟨2,0x2642f945b106a55d07dc,0x100201111000,[.raw 2 0x37fd57f 17 0x13102030405350a3406180216020d050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3011.length) := [(0x8ff34dafaa266818dc1a,3,38),(0x33d0962cbcb00d9aa664,3,39),(0x83860ac42ea373de3230,3,41),(0x1a477ae67178b7ffea308,12,43),(0x13c2371ac0a0cab9ab5c4,13,13),(0x10d8faae7d1841ebde468,13,16),(0x5417e19b77973f0395d0,13,25),(0x9acf711033125b67a520,13,26),(0x16fc9658b215f4d9614,13,43),(0xec2ed81369e154b16f38,13,47),(0x327839716430e7dde4ac0,14,51),(0xddc2f9050ecc6b72e5bc,15,15),(0xb0a40fb397e18f3f4f8c,15,22),(0x139d954161c0c49c42468,15,26),(0x9d6a3d5370aca0f98174,15,28),(0x17759a66eea438e60738,17,43),(0x2dad69e1a5573cc593ce,17,49),(0x183932fcdde1141fd986e,17,51),(0xf90bfba7adcb179b1e1c,18,18),(0x716709a14511494866,18,43),(0x100cb963eead3ae19f762,19,49),(0x7ad42588296bd2f0562c,20,45),(0xba9d8d0898cd1355818a,20,53),(0x44cd2e150bc92ecfa7bc,21,50),(0x4e92512125009193a6d4,22,22),(0x4fc9db1c838ab66f7acc,22,33),(0x4ba1d7d4b79ad431004,22,46),(0x6ba85cce081c6a5360ec,23,45),(0xec636a1ee268aaef94c,23,49),(0x20e184512cd8ab3bedc4c,23,52),(0x5009353f203f7060ba4a,24,39),(0x12a17e375626187e7fae,24,42),(0x1fb03d84638a74225a4e,24,45),(0x7fff7b571ace998e7324,25,25),(0x72892c6603c2ebb462a30,26,35),(0x28c3792c500f44ff5800e,26,45),(0x106ba225526f94ed16c7e,26,50),(0x28ef7a54c0fb3b1d03790,27,34),(0x6cf97823463eb7c1f172a,27,45),(0x1418a0719b038dbafdb4,28,32),(0x35ae58d634347ff416702,30,50),(0xc36b71ec2c51b2c399e4,31,34),(0x3374071e0928f381393aa,31,52),(0xdb720330645e6a6b4b54,32,34),(0x22283d1fadc451b883004,32,48),(0x43bb9de47086f5599124,33,34),(0x9f119207d17112ab61d0,33,35),(0x39d288b84289ea7b703e4,33,45),(0x24356ecaa21fa09513c2e,33,51),(0x1a29621f22df6a058aeae,33,52),(0x12898fd81c1c4a0edd6c8,34,43),(0xbeb9d5988532bfa7ae,35,43),(0x2170a521ea9d061dae,38,43),(0x3049b435f65516494dbc,38,45),(0x33e72cb0ad53805cdf0e,38,47),(0x2713e4e7618a7a6c3267,38,49),(0x392c336da570b631299b,38,50),(0xd07b7bbc52463d43bd4,38,51),(0xc1dcede5aab6379ecb30,38,52),(0x1a874c1178ee2027e5bc,39,45),(0x36b1ee7a18c344e4abb7,39,51),(0x18e8c2b21c5f02e1d99b,39,53),(0x4b9972f6c90a7a9f760c,41,45),(0x819a050a5debe2c10537,41,50),(0x58b273b42ccc0f0b61bc,42,49),(0x1d14829929f763ccfbe2,42,50),(0x70bf8d0657ce02051009,42,53),(0x6df0e087b512635a05b3,43,45),(0x757de21078ee1e6467a,43,48),(0x50fd629464be2ccc8c12,43,50),(0x9870667b2d480de52f82,43,53),(0x18c07a56b7a3e05431d,47,47)]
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
theorem conclusion : AffineWireTree.Solves t3011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3011

namespace W113Vega13.C04.N3012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6ee305efd9b02c98893d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2c23e0609e5345455ed69a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x14b5f2747689f27a111be4,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020131020904]⟩,⟨2,0x1ccff7add044866f91ebea,0x110201000110,[.raw 2 0x35fdfd7 13 0x1934012b012619070135020004]⟩,⟨2,0xd858981e8eb75a37f5392,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013502]⟩,⟨2,0x3e6682443842a1bc9ed1a,0x100100211100,[.raw 2 0x37dfd5f 27 0x130021e340f32142d0a2514230a1908170c160815020d0a0c4117]⟩,⟨2,0x123bd9c93214dc0c5d62c0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x58edbf935b59334c4a056,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0xe09fe765b7293be20a6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x6373bfab2dba68ea673ea,0x1001210111001,[.raw 2 0x1f7757d 13 0x1350200041934012b01261907]⟩,⟨2,0x8cc659a5d9aeca95157ee,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1b399cc01d3819d636848,0x110101000021,[.raw 2 0x35ddffd 26 0x1340219357d2f7d2d062b01260a20781a0a10280f0a0d02ac15]⟩,⟨2,0x139772c88e1356fabe9690,0x110101001021,[.raw 2 0x35ddf7d 25 0x1340203040d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x70fff49744a495dd48d7e,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3012.length) := [(0x116e0882132201019556c8,0,41),(0x803064a2d23059477516,0,42),(0x5c9b3d9518c35982406dc,3,13),(0x29b47badee8a2d3e3ab0ec,3,33),(0x178dc3e3d26874b6b9e8d2,3,38),(0x1793b27c2a7fa0df08bfd4,13,13),(0x8281bf20bd7293ab9f0bc,13,25),(0xbc0a9556da0db87108ec,13,47),(0x152f1ffb54ee5ac9246b7c,14,18),(0x24d4402a9a0ae89747ece8,14,24),(0x407e162f10ba2729c9670,14,43),(0x1a500ed371df61a1be7f6c,14,51),(0xd6bcdb8c80a98ef4b57bc,14,52),(0x53199218d9200442b818,15,22),(0x3760c312f172e292d4980,15,24),(0x1705b5ed0ddb69338e7700,16,46),(0xf46be1df6e779738b048c,17,51),(0x7e3c9dd0662744cc0c2c0,18,18),(0x50ac7d29e5c6fd2756eda,18,43),(0x1e4174d48a016f983ffd4,18,51),(0x23168c7c07121ea0367e18,20,50),(0x1d0f8e5943676be59a1cca,21,52),(0x249166e40115c92b3ec4a0,22,24),(0x1068b8136d6700f81a5ac4,22,29),(0x394cf93220be74906bd4c,22,31),(0x66beb2e8a254d17c45fb4,22,32),(0x30ade5dcaf97cba51dc1fe,22,45),(0x76949d62b8b121e262fe5c,22,46),(0x212839e71f7aa49d60e6e,23,45),(0x16a4fbeca1c0e4b37b0ae0,23,50),(0x14a5b431a48079c391227c,23,51),(0x9d06ca6d4280c6d3ade74,23,52),(0xc238666a249355e9193f8,24,34),(0x129bf4977d45382d9bc0a,24,42),(0x5603e724571b689d43368,25,29),(0x364375a68f5283708681a0,25,35),(0x2c5dac3a71fcebc54f5b6a,25,45),(0x64a72b8df4defd5d9150c,26,45),(0x7a902c6459e3ed9411c78a,26,50),(0x9621045a48dbe30b02854,26,51),(0x38a50880ae89cf621feb92,27,45),(0x3b0e8babe85e7282ae6d4,28,28),(0x3abb7ac96b1cf7eaa73ba0,28,34),(0x1a9f5cd9709706a74a7a54,28,35),(0x1c9960622003b2a9062ce4,28,40),(0x46a915effe397a712382,28,45),(0x4f1f7b5a787030390e650,28,48),(0x4206435993e8ecd00078a4,28,49),(0x34f996eb3c900997b2d86,29,45),(0x31760a9f3a4ca0d7b0536a,30,50),(0x804ad493f9cf988100750,31,45),(0x44844aadd51bcf76ea282c,32,34),(0x33fec4c1651f195ce0d7a8,32,48),(0x344b1df89b3d3e1ad9f398,32,49),(0x279da1d61446f25446d672,32,50),(0x1a0eabe88feca6c6be9956,32,53),(0x23d6e40bb17b1f82a7f950,33,35),(0x8221dbd73816d3afd77502,33,45),(0x1806c2355e486a80b34d16,33,50),(0x1bbefa5f6a1a9e01299034,33,51),(0xb484aae3494dcfebcacb5e,33,52),(0xcf26638a58a662520b08a,34,43),(0x59b1a114435f3ae9d69db8,34,46),(0xf851725f4cfbcb1d8ce36,35,43),(0x8833a1e3bf56070f933ce,38,45),(0x1799c8b60c57a759b2ec3,38,48),(0xca27a513d7228318f5fdd,38,52),(0x13237b21195cb895748a,39,43),(0x4b1461b640c0afc755fb,40,41),(0x79c74db4032c53c4c0f4,43,43),(0xad66df5130bed178aeea6,43,45),(0x64566e84dafb22a021ce,43,48),(0xd9f9d77f07a6b53fdd4a0,43,49),(0x4853c83d6944e71e0796d,43,50),(0x9a7e76c363b6e7386977,43,51),(0x77fb51329ab31c0f2ca04,43,52),(0x2d0bb563c3679f3eb1600c,46,52),(0x645e584167353ec446e9fb,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3012

namespace W113Vega13.C04.N3018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x95b63bb0ca97bd82adfe,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x75a6a91c595a586b6136,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x6c922d4832d3fc772528,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xfc8012776e15cee187c4,0x10110201100,[.raw 2 0x3dd7f5f 30 0x1380219351f2b01270cf22314201e1a02f21302c0120a0e02d40d0dbd15]⟩,⟨2,0x49603ebc299507fd3940,0x110001001211,[.raw 2 0x35fdf75 19 0x1350219341931192c012b012a28180a0d4b0f]⟩,⟨2,0x70ec263b2bb1e7c5e5d0,0x110210000110,[.raw 2 0x35f7fd7 8 0x13602012f020004]⟩,⟨2,0x6e92c7406fd6c2b7c48,0x110210001110,[.raw 2 0x35f7f57 12 0x1360203040133020c020006]⟩,⟨2,0x466037f1e12b6af7c1a4,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360223020c06012802]⟩,⟨2,0x1c85b2bab0f213eb00c6,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x3095546ec97cfeb81942,0x1011010200110,[.raw 2 0x1d77fd7 33 0x283405321931502d022b0a250a230a22021910181c16460c5a1901310203020006]⟩,⟨2,0x31e433c7a9a86069e5ec,0x100100211100,[.raw 2 0x37dfd5f 27 0x1300205380a370a34052f192d142406190217081604120a0c1917]⟩,⟨2,0x2d65b5c3e99f2d9698e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x2b36f21b2b5019c8fc18,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0x23e12110888cc004cc8c,0x1001110110200,[.raw 2 0x1f575ff 19 0x19341931192c012b012a28180a0d4b0f013502]⟩,⟨2,0x233a5d39446fbb30d42e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x445f13d1aea4fb741c2e,0x1101001010211,[.raw 2 0x177ddf5 31 0x1c83705340a31092b0621021d081a5218581206110c0e580d01f019013802]⟩,⟨2,0xe05bae8f7fbf70f3c6c,0x1101001210011,[.raw 2 0x177ddf5 30 0x19351f2b01270cf22314201e1a02f21302c0120a0e02d40d0dbd15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3018.length) := [(0x199d675aa11385560b3ac,3,13),(0x1974132b193898e4e0f84,3,15),(0xd339e889648bba5959c8,3,22),(0x43fd41b2d15d7a113058,3,38),(0x152f54e15b54d42e320a,3,41),(0x6880689f931151dc1c20,12,26),(0x7ab893f63d47ce93ff4c,13,13),(0x111c1cde55dd8c59e2cc,13,16),(0x39a6aef25ea7158b3c8c,13,26),(0x5aef0aef13d47ed92f88,13,31),(0x32ebaf2892f9d305416e4,13,54),(0x14a8a5a73611fea36f54,14,43),(0x52d5c49246602778454,15,22),(0x8ad017e827748a691398,15,34),(0x245919d0aa6ff49babec,15,54),(0x643654beeaf4f0c1cb30,16,24),(0x190e6f5049d02bd2f12a,16,43),(0x11c4a1fa02f9b80a92c4e,16,48),(0xb2d814e1eecac3514eca,16,50),(0x12d941a43ccfd14cb1d90,18,18),(0x890d9cf71f1531dbc078,18,29),(0x3f406fc1c961230bc18e,18,43),(0xd081052cd3562f7da4c4,18,48),(0x9a93806a48e9d1d4665c,18,52),(0x783fa2be1e1766daa174,19,48),(0x113741ee755611f5f6f18,20,50),(0xcd8ab9723f81e3eee2c8,22,24),(0x21dc49ffd4c17257e554,22,33),(0x66dbcbcaa61f81eae5b4,22,36),(0xaf7224bf77b40d88e67e,22,53),(0x10b971829cf97dd39c81a,22,54),(0x2363ea338645b8b44ff0,24,29),(0x16e99b3e4cf8fc1ff47c8,24,34),(0x191783975be30cd0a260e,24,45),(0x15ab3890325216c9332dc,24,55),(0x593e0a958d2ead500b40,25,26),(0x11b7dff80db330e36fec,25,43),(0xbd34498a140b28ca8db8,26,34),(0x5e681927ee80101db6d2,26,45),(0x2e1030968ef44d51f510,27,53),(0xa5428e0ad4e375fa8120,27,55),(0x2b19c7e6b2e0eacdefee,28,48),(0x3d3d9d40633a1c54a224,29,29),(0xba2de81ca235779f6a8c,29,45),(0x22202f0c0de34ae6f786,29,53),(0x8c5c4e52ef6d9836c6c4,29,54),(0x143a5486df236f2fadd20,29,56),(0x23021b10b69e9d479ec70,31,34),(0x8fbce722bd1aeb22684c,31,45),(0x14e2eee056d6cdb1ea3bc,31,53),(0x166a147d23567a0db974a,31,55),(0x3796049ab2a7019ed50a,32,54),(0x160c287e150741c74d74,33,54),(0xa66861a6f24580f5f58,34,38),(0x2c3d2f59201f3a948160,34,43),(0x220d5399d04e2752389dc,34,48),(0x2569f3f6ff2045352452c,36,50),(0x98c3a80be8b216c7f9f4,36,52),(0xb32811122c4fc7fc363,39,55),(0x882a21aae3d7d2b5a6,42,43),(0x13c17640087720d7d1d,43,43),(0x306f27341f34be97394,43,44),(0x15c6aeb4e501a07f8129,43,45),(0x67c1103e42b89f61b18,43,48),(0x93d04a80e7581c7e569,43,49),(0x4a4f018adc0a240da5c7,43,54),(0x45e278ff41e4fc22ce5a,45,46),(0x9d367a863135c401f5bd,45,54),(0x292db5dd838b9c724c4d4,48,49),(0x3e1bffb2a2c02a504c42,50,50),(0x81846f41a878820d3fb3,51,51),(0x1f9aad6393e1c810173ef,53,54),(0x7e4c0902c9ff5f7634d8,54,54),(0x39acae55983ea77475ffd,54,56),(0x3408f7c2703cd6247badb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3018

namespace W113Vega13.C04.N3021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbe41df57d06aa1b3653c,0x110002000111,[.raw 2 0x35fffd5 28 0x13702193914364b2f1e2d01260a240a1e0a190c181e170a0f019b17]⟩,⟨2,0xa77668b550e743dc07a,0x110002001111,[.raw 2 0x35fff55 32 0x13502143a053432330531232d0126142564241c191e1804170a0e140c01821b]⟩,⟨2,0x5e84cbe2d280cdb79aa,0x110001001211,[.raw 2 0x35fdf75 19 0x1350219341931192c012b012928180a0e4b0f]⟩,⟨2,0x1b3bde4922ead4c6ae48,0x1110210001111,[.raw 2 0x15f7f55 12 0x136020c0203020008013302]⟩,⟨2,0xf3af9f61c857447d2e,0x1110210001110,[.raw 2 0x15f7f57 12 0x136020c0203060133020004]⟩,⟨2,0x43e960246bbe67fb0390,0x110101000120,[.raw 2 0x35ddfdf 19 0x193a193719361933012b0127320d0139022204]⟩,⟨2,0x16193d8b35fa07a887a,0x110210001110,[.raw 2 0x35f7f57 12 0x1360203040133020c020006]⟩,⟨2,0xd8dacc1e6bcc6febb86,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x27d4f82ee60b2aa55052,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x5da75fb31aa26ec3404,0x1110010201111,[.raw 2 0x15f7f55 12 0x1350222020c020708013302]⟩,⟨2,0xb5a4b87bbcad7640e42,0x1101210000,[.raw 2 0x3f5ddff 12 0x1330201350222020c020708]⟩,⟨2,0x16883bb76d22d012c842,0x1011010200110,[.raw 2 0x1d77fd7 33 0x283405321931502d022b0a250a230a22021910181c16460c5a1901310203020006]⟩,⟨2,0x36f03af3d3b553dcc30,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060133020304]⟩,⟨2,0x633df04746feb0e9f74,0x1012100110,[.raw 2 0x3f777d7 30 0x4b37193519336431192e7d2d062b012a3223321832172816019619013a02]⟩,⟨2,0x145cee7e7570549605a6,0x1110102011001,[.raw 2 0x15dfd7d 30 0x13a024b37193519336431192e7d2d062b012a3223321832172816019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3021.length) := [(0x2cc2225bf0cc6cc6eaa8,3,38),(0x555ebccfa96f0963b20,3,39),(0x40d616099fc6dfa0466,3,41),(0x665f8f8cd4c4a1db46c,13,57),(0xf1122037e57c8ce44d6,14,43),(0xc59240c99b221cef646,14,55),(0x3f5ab5b423415008468,15,22),(0xc76200447e888c016f6,15,43),(0x3618f55e0612c423b106,16,50),(0x4b8e3f78b476169f998a,18,48),(0xea028321b5e723f2c18,20,36),(0xee2269afde7d96f0178,20,51),(0x5311a017b0ee8b68e6f0,21,34),(0x3061af7206f0eccfe6fc,21,45),(0x31b252bee01f7b1bd526,21,54),(0x3e2ed3a7bc85228df80,22,25),(0x6ba666b2c8bd3dd93e8,22,26),(0x17125cb2ba342f0ab94,22,43),(0x27fb01acaaaaadb5a666,22,46),(0x37128d66fc58fc007ae6,22,57),(0x1836c3df94f9b3d856d8,23,34),(0x133d8fcdc08170d761f48,23,36),(0x15fde009e63200701e268,23,45),(0xb59aeea30819233d797c,23,58),(0x1802ea97493f510a0226c,25,34),(0x7d3049f59a53ea3de4cc,25,36),(0x8bfde1ca3b0b4936a054,25,57),(0x40ab61d4405e70928f958,26,34),(0x429abe7a64076346442,26,43),(0x14c91752a166bbcb58580,26,45),(0x1a67fb9d6e1859fe0d602,26,58),(0x13af5faa533ac5b209e34,27,34),(0x4ce03c15fbc0e4e822,27,43),(0xd713b8e7e3c7d53fdfe2,27,45),(0x82f49b66c37100b9b5d2,27,54),(0x4674784d0092cf53a88,28,43),(0x237cfc7f3dfe715888a0,28,53),(0x57085762af90b5c6336,28,54),(0x88a4e27804a5dc1443e4,29,53),(0x43216c77ba92ff488f38,29,54),(0x110043008576778d4196,29,55),(0x4ec4e65011307be11610,30,34),(0x50d6e43ca6fca010cfc,30,36),(0xa033dd7aa48a4a2222,30,43),(0x8c587a432d817471bf54,31,34),(0x3d55c7547c504b626aa,31,43),(0x3b12605caf38ae962b16,31,45),(0xb0fba520f7af08928ca,31,50),(0x5435c5f2ef4bec68c8a0,31,58),(0x4ebc033d87ec5ae418ac,32,54),(0x1e04f6588390447382220,33,34),(0xc7b4f41b21c234a6d5fc,33,45),(0x5539e19f149a217fabf4,33,54),(0xe421269e70adfb1d30fa,33,58),(0x63b2985e7c5223743ae8,34,38),(0xa5e6733a5125512cda6,34,41),(0x1d62711a46fe845257ea,34,42),(0x40940c3cb7aa78ea96e,36,41),(0x15e40f5caa7bf9163c4,38,43),(0x2737eb245ae2abea5f22,38,45),(0x19557408e9785a826ed,38,54),(0x246e3bde40ebd1cd82aa,38,58),(0x16c94bfcc5d745dff6f,39,48),(0x20f0f90dd251ba2e26,39,50),(0x1126c7b690aca84c77a,39,51),(0x6081cef55bfb2e418e4,39,58),(0xde318044192d3a684b6,41,45),(0xfaf465da4102aa03165,41,58),(0x4e886d51a58157cbc3,42,43),(0x1313f66665114bc07bd8,42,58),(0x1d9f020a1c0b667cca2,43,43),(0x16cc548fd11aeff0a2b,43,46),(0x35adadff06aac752509,43,48),(0x141c6f83830c8cce2815,45,52),(0x1c3eeed262cb16a468fb0,51,51),(0x5cc34bc7110bf05bc760,56,56),(0xc2a81ef755f1cabfe161,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3021

namespace W113Vega13.C04.N3022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,23566,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,14595,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020706013302]⟩,⟨2,0x1ce97,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,60498,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,11285,0x110001001211,[.raw 2 0x35fdf75 33 0x135027d3a193601fa3401fa31042b09290a1d281b0a190390186e0e280d06eb19]⟩,⟨2,0x19c3c,0x110210000110,[.raw 2 0x35f7fd7 8 0x13602012f020004]⟩,⟨2,64635,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x37986,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,11037,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,56606,0x100100121100,[.raw 2 0x37df75f 10 0x1300201390134012d06]⟩,⟨2,91722,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13a020c0401320131012c020302000a]⟩,⟨2,0x198dc,0x1001010201110,[.raw 2 0x1f77f57 16 0x13a020c02030601320131012c020008]⟩,⟨2,30999,0x110101211001,[.raw 2 0x35ddd7d 16 0x1320131012c020302000a013a020c04]⟩,⟨2,78716,0x1101001010021,[.raw 2 0x177ddfd 14 0x13802013a0132012c022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3022.length) := [(1804,0,0),(2270,0,1),(3217,0,2),(2453,0,3),(2284,0,4),(3556,0,5),(1943,0,6),(1843,0,7),(1697,0,8),(2709,0,9),(2240,0,10),(1673,0,11),(2711,0,12),(0xdc156,0,45),(0x316782,0,55),(1604,1,1),(2919,1,2),(2393,1,3),(1808,1,4),(2312,1,5),(2551,1,6),(3131,1,7),(2017,1,8),(2587,1,9),(2346,1,10),(1501,1,11),(2825,1,12),(1690,2,2),(2443,2,3),(2775,2,4),(2664,2,5),(1203,2,6),(2296,2,7),(1823,2,8),(2467,2,9),(1951,2,10),(2336,2,11),(3286,2,12),(1268,3,3),(2459,3,4),(2473,3,5),(2457,3,6),(2524,3,7),(2470,3,8),(2501,3,9),(2527,3,10),(2498,3,11),(2518,3,12),(0x241a5,3,13),(0x3abd4,3,25),(0x29e2c,3,38),(0xf097b,3,45),(0x215d0,3,57),(1460,4,4),(3175,4,5),(2514,4,6),(1211,4,7),(2517,4,8),(2395,4,9),(1934,4,10),(2719,4,11),(1901,4,12),(1550,5,5),(1766,5,6),(1332,5,7),(2299,5,8),(2135,5,9),(1864,5,10),(2929,5,11),(2886,5,12),(1563,6,6),(2975,6,7),(3008,6,8),(2792,6,9),(2957,6,10),(3336,6,11),(1775,6,12),(2401,7,7),(2373,7,8),(2905,7,9),(3789,7,10),(1584,7,11),(2748,7,12),(1352,8,8),(3051,8,9),(2903,8,10),(3133,8,11),(1435,8,12),(672,9,9),(2581,9,10),(2061,9,11),(3453,9,12),(1738,10,10),(2323,10,11),(2407,10,12),(0x87dc1,10,54),(1343,11,11),(1592,11,12),(32477,11,50),(1185,12,12),(0x387282,12,34),(0x3f08b,12,43),(0x2a4d09,12,50),(0x84548,13,36),(0x193e8,14,36),(56314,15,36),(10769,15,53),(0x278af,15,55),(0xb3295,18,50),(5992,18,55),(0x5566c,22,34),(0xab59d,22,36),(2659,22,43),(0xaa2de,22,48),(12249,22,50),(0x4f7eb,22,53),(0x42a0b,22,54),(0xbc6ff,22,55),(0x51b6f,22,57),(35190,23,34),(4119,23,50),(0x4b20e,23,54),(0x3994b7,24,34),(0x258d33,24,36),(72189,24,50),(0x2a506,24,53),(75280,28,36),(20616,28,55),(65586,29,36),(74796,29,45),(0x5c217,31,54),(63524,34,43),(0x23c82e,34,50),(0x76db8,34,52),(0xc974c,34,55),(0x1d408,34,57),(0x5cddfb,36,48),(0x365d9c,36,52),(0x276772,36,53),(0xc72de,36,54),(0x305800,36,55),(0x52077,37,53),(0x1b756,37,55),(76322,43,45),(4430,43,58),(0xe047d,45,48),(0x21acf0,45,52),(0x20b510,45,54),(0x466a7,45,57),(0x2cfe8d,48,55),(79253,50,54),(0x6f88b,50,58),(0x6c115,51,54),(0xb7096,53,54),(0xa1d14,54,57),(0x107c78,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85,![15,32,-25,0,-26,9,9,32,12,0,-14,-40,-8]),(90267,![4,0,-2,0,3,-2,-2,2,0,0,3,2,2]),(2421,![9,-17,-37,0,22,15,15,-40,11,11,-15,34,-29]),(875,![29,-21,-20,0,-17,32,25,-4,0,0,40,-39,3]),(358,![39,-5,36,0,16,32,-32,-40,-17,-17,-26,-10,26]),(518,![19,-40,3,0,-7,-3,-3,-1,23,23,35,5,-14]),(381,![6,-10,-13,0,24,-5,-5,28,-25,-25,36,23,40]),(1627,![32,26,-40,0,-11,2,2,19,8,8,2,-3,-7]),(595,![15,-31,-6,0,-1,4,4,18,0,-2,40,3,5]),(167,![40,24,-33,0,19,-15,-15,6,19,-21,-8,27,27]),(693,![1,10,-30,0,-2,-3,-3,6,-8,40,5,19,-31]),(547,![21,33,5,0,-29,-6,-6,37,-22,17,3,-40,20])]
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
theorem conclusion : AffineWireTree.Solves t3022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3022

namespace W113Vega13.C04.N3023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x73d79c9ba657574e7e0,0x210110101100,[.raw 2 0x3dd775f 10 0x1390207020306013802]⟩,⟨2,0x662c143a2e4799659ec0,0x110002000111,[.raw 2 0x35fffd5 21 0x137021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0x1319e9f809b63336d60,0x110001001211,[.raw 2 0x35fdf75 23 0x13502193919341931012b012a0a1b0a193c18140d7d13]⟩,⟨2,0x55c35860b9866e99d60,0x110210001110,[.raw 2 0x35f7f57 12 0x1360203040133020c020006]⟩,⟨2,0x12046281e28f9bf6ad80,0x1110210000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x4d9ca39800a088149840,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xf5cea626c70dccc9a80,0x1110210000111,[.raw 2 0x15f7fd5 12 0x136020c0200060133020304]⟩,⟨2,0x55f6212f62a8681f580,0x210110100100,[.raw 2 0x3dd77df 10 0x1390207040138020304]⟩,⟨2,0x76d338993c1cead2a0,0x1000100110120,[.raw 2 0x1fdf5df 29 0x5390f3805330f32052d012b28241422041904180a0c1e17012c020304]⟩,⟨2,0x633903c2466e4fdef60,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1380201390207020306]⟩,⟨2,0x1482eecf7cd2be113e20,0x110110000120,[.raw 2 0x35d7fdf 25 0x136020f380a350a330532052f0a240a220619041628031915]⟩,⟨2,0x9c039e2f3b70e39dce0,0x110110001120,[.raw 2 0x35d7f5f 23 0x1360203040f3805350a33053205310a24041906161411]⟩,⟨2,0x1ddd4e23a55847fd2a80,0x1201001011011,[.raw 2 0x1f7dd75 10 0x1380203040139020704]⟩,⟨2,0xc8052bba30a09f5d4c0,0x210100100100,[.raw 2 0x3ddf7df 10 0x1390201380207020306]⟩,⟨2,0x80a1f84e33ccd4d9920,0x110100200100,[.raw 2 0x35dffdf 29 0x139020a350a2f052d0221021e021c081a0c1906170410040d1e032d19]⟩,⟨2,0x242143286ad2bebeb20,0x1011010201110,[.raw 2 0x1d77f57 23 0x1932192f322d012b01260a1a1e160a1064110131020004]⟩,⟨2,0x2b0b9c4e8a6d09256ee0,0x110100100200,[.raw 2 0x35df7ff 30 0x13902048d35162b012701261421141a01d21801e6170a0e01dc0d04bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3023.length) := [(0x8c9948e772cd05fe560,0,39),(0x106eba9b2edbb97060f00,3,17),(0x22f90306ea35da93e20,3,38),(0x11e3c2a371da86f66980,3,39),(0x24249a1e6eb6cbf91964,12,43),(0x47d2b79922b0fe725f00,13,22),(0x326f623ace067284a820,13,45),(0x120620c9b68875c4cbb8,13,50),(0x36854acc7aa023608e0,13,54),(0x56589efe8d7c61fadf4,14,43),(0x141d7a9265b624954ba0,14,50),(0x3458ae39febd47bb260,14,53),(0x5664ca5d77e36d8955c0,15,36),(0x7c4aa84436f06bdd6c60,15,50),(0x5e660e61bf376c52304,16,43),(0x7ba905d1c4e38b5bec0,16,50),(0x215ac7d64aa0577c5d60,16,52),(0x1965dc75e83846af324,18,43),(0x656533289c99b56c1ff8,18,50),(0x669ed3b586b360d21440,18,57),(0xf7c1abd6552a1fe4f40,19,50),(0xff5ab35965b5321de20,20,52),(0x13b21839362e580e01e,21,43),(0x47aa2d73a6f2bc280580,22,24),(0x101d425e0afd5bd24e80,22,26),(0xaaa10064c166b680680,22,32),(0x4c113bd56c83f44abc0,22,33),(0x4340439306ed69aea9e,22,43),(0xa363000894e95d77160,22,48),(0x2ab14d6faf0cc4759e0,22,50),(0xd46e2086c3493d3dac0,22,52),(0x309851f83da80a433020,22,56),(0x1816fceff2dba32a87c00,23,34),(0x5bcaaa60431a2f9eae40,23,36),(0x21afbb9e513a06165dc,23,43),(0x44039217d33801c02e40,24,29),(0x83aec61a366073f2dc40,24,34),(0x3dd581076f443202f22,24,43),(0x12849e2ec9d98a2679ec0,24,45),(0x1482c8e0eac1e61239e0,24,50),(0xae82a72046f78a76bf80,24,56),(0x81b278a8ba68c09ed20,24,57),(0xba0272efcf305e4e5d40,25,36),(0x16bb905c52dc4ea5fb40,25,51),(0x161122515a010ba1f3f00,26,36),(0x53ca9404686da2e9320,26,45),(0x51c5bd8b5c6b53f15600,26,53),(0x4cc2e625b832c4979d00,27,53),(0xd1f1981fb4421c4f900,27,57),(0x2dc0b76f3aa15ab57200,28,57),(0x28d812e90c6b21d11880,29,29),(0x2b56b561fcc0fa8b6e00,29,31),(0x9130d96fa6232da8ece0,29,44),(0xe7616879d4c789d5600,29,48),(0x712555cfa3a0f6ac2f00,29,53),(0x29f91b3b6de011dddf00,29,54),(0x23119006dd41ab8d2bc0,30,36),(0x2a7b88a2bd6d50b8c1c0,31,54),(0x4063c746f10379b26cc0,33,45),(0x40782181f0fb5adae740,33,54),(0x368d912ea5c6180b1f00,33,57),(0x1f9986989675e3ba127a,35,43),(0xd74ae7b1928e6d58120,36,38),(0x2a81935ebf80f64a53,39,43),(0x8ddde2c1d6f69ece9,42,43),(0x6cfcf86250e5bba8e60,42,57),(0x5ddec3fb43fff67e03,43,43),(0x249dd1a968ebe0c3c3e7,43,57),(0x12e90ccb2ee2549cb3760,45,46),(0xc310f39f492660265890,48,57),(0xed270bf388df893ec514,50,56),(0xf7b7aa2a55dd45f6c960,51,51),(0xca68bb8b7f4e5721a80,52,57),(0x52acc60ba3765ae07f00,54,54),(0x270d57ae398c9d8f7bb10,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3023

namespace W113Vega13.C04.N3025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,21236,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x73644,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,23371,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135013306]⟩,⟨2,76687,0x1110210001111,[.raw 2 0x15f7f55 14 0x13701360135020c02000a013302]⟩,⟨2,0x28a17,0x110201000110,[.raw 2 0x35fdfd7 37 0x1e13855365f354b345f334b3101a02d0c2b032a01aa24161e381d041004971b0137020004]⟩,⟨2,0x1edd0,0x110210001110,[.raw 2 0x35f7f57 14 0x13701360135060133020c020006]⟩,⟨2,0x1ba47,0x1110010201111,[.raw 2 0x15f7f55 14 0x1370135012e0222020c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3025.length) := [(1526,0,0),(2893,0,1),(3940,0,2),(3520,0,3),(3198,0,4),(4054,0,5),(3969,0,6),(2771,0,7),(3548,0,8),(3386,0,9),(3211,0,10),(3287,0,11),(3224,0,12),(12359,0,43),(0x1c3227,0,56),(969,1,1),(3869,1,2),(3635,1,3),(3197,1,4),(4537,1,5),(4498,1,6),(2480,1,7),(3651,1,8),(3115,1,9),(3466,1,10),(2888,1,11),(3681,1,12),(1349,2,2),(3658,2,3),(3822,2,4),(3173,2,5),(3078,2,6),(4173,2,7),(3664,2,8),(3986,2,9),(3477,2,10),(4137,2,11),(3224,2,12),(1759,3,3),(3456,3,4),(3439,3,5),(3488,3,6),(3487,3,7),(3454,3,8),(3452,3,9),(3527,3,10),(3505,3,11),(3480,3,12),(1674,4,4),(3777,4,5),(3838,4,6),(3119,4,7),(3574,4,8),(3357,4,9),(3426,4,10),(3234,4,11),(3262,4,12),(1418,5,5),(2776,5,6),(4242,5,7),(3349,5,8),(3788,5,9),(3585,5,10),(4013,5,11),(3727,5,12),(1420,6,6),(4439,6,7),(3519,6,8),(3833,6,9),(3667,6,10),(3875,6,11),(3366,6,12),(1281,7,7),(3671,7,8),(3037,7,9),(3472,7,10),(2742,7,11),(3147,7,12),(1738,8,8),(3301,8,9),(3811,8,10),(3211,8,11),(3764,8,12),(1557,9,9),(3670,9,10),(3117,9,11),(4250,9,12),(1646,10,10),(3471,10,11),(2455,10,12),(1613,11,11),(4413,11,12),(0x1adbe6,11,53),(954,12,12),(0x1b8b1,12,43),(0x20fc16,12,50),(0x394f0,12,56),(0x1c776,13,22),(0x58fc9,13,34),(0x23dc0,13,53),(0x6b59b,13,55),(0x719ca,14,55),(0x3a0a5,15,22),(0x11d029,15,36),(0xd5337,15,53),(0x456bb,16,53),(0x27142,18,34),(0x92576,18,50),(0x3ab99,22,24),(2232,22,48),(0x5e2f6,22,50),(0xdcd7b,22,53),(0xb1f8b,22,54),(0x27bb7b,24,34),(0x1ecfbd,24,36),(4366,24,43),(0x91659,24,45),(0x12ddd4,24,55),(0xdbc90,24,56),(0x16fd19,25,34),(0x1fdd4,25,50),(0x18791,25,54),(0x1103bd,26,34),(0x3ca4a,26,53),(0x2304b,26,56),(0x31ddc,27,53),(0x721e9,28,53),(0x3e1d9,29,45),(0xa1dd7,29,48),(0x74689,29,54),(73160,34,43),(0x5d4a48,34,48),(0xa70ec,34,51),(0x3d5b6d,34,52),(0x2bb3db,35,36),(0x30047,35,43),(0x3722e4,35,55),(0x2d3014,35,56),(0x22690f,36,36),(52512,36,43),(0x1a4e88,36,48),(0x2644de,36,50),(0x175b83,36,54),(33990,36,56),(0xc04bf,37,53),(66447,38,55),(68525,41,53),(3882,43,43),(79803,43,46),(13300,43,48),(40048,43,55),(0x1deec,43,56),(0x1100f3,44,53),(0x27fae1,44,54),(0x196001,45,48),(0x229889,45,50),(0x6ac3f,45,51),(0xc6311,45,54),(0x5894f,45,55),(0x1703b7,46,55),(0xe184d,48,55),(0x22252c,48,56),(0xb9cae,49,50),(0x5776f,50,51),(0xd83db,51,55),(0xc2d19,52,55),(0x98405,52,56),(0x4e6bd,53,54),(0xf5f57,53,55),(34361,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2122d,![1,-2,2,0,-3,0,0,-1,3,3,0,-2,-4]),(42751,![2,-1,-2,0,2,1,1,0,0,-1,4,-2,-1]),(544,![14,40,-28,0,12,-27,-27,37,9,24,-6,25,-38]),(1478,![2,-13,12,0,-10,18,-2,-30,-18,0,-18,18,40]),(1548,![20,21,-4,-1,11,-20,-16,23,-10,-6,20,-1,40])]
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
theorem conclusion : AffineWireTree.Solves t3025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3025

namespace W113Vega13.C04.N3027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x57e135e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x909d065,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135013306]⟩,⟨2,0xa08dce8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x8d00ba3,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1d7b00c,0x110201000110,[.raw 2 0x35fdfd7 14 0x13601350133020c080137020004]⟩,⟨2,0x423b7c4,0x110210001110,[.raw 2 0x35f7f57 14 0x13701360135060133020c020006]⟩,⟨2,0x4c8ea83,0x1101210000,[.raw 2 0x3f5ddff 14 0x1330201370135012e0222020c0a]⟩,⟨2,0x8385307,0x110201010011,[.raw 2 0x35fddf5 25 0x5380a35053205311e24061d040d190f013901370135020c08]⟩,⟨2,0x1e833ef,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1330201370135012e020c08]⟩,⟨2,0xc2ec6d,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x3d387bc,0x1001210101100,[.raw 2 0x1f7775f 25 0x13901370135020c0805380a35053205311e24061d040d190f]⟩,⟨2,0xbeb03f,0x1110010201111,[.raw 2 0x15f7f55 14 0x1370135012e0222020c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3027.length) := [(0x1068c0,0,0),(0x20ce49,0,1),(0x20cdb5,0,2),(0x20cfaa,0,3),(0x20cff0,0,4),(0x20d119,0,5),(0x20cf1b,0,6),(0x20cbe8,0,7),(0x20cea8,0,8),(0x20ce53,0,9),(0x20cf24,0,10),(0x20ce54,0,11),(0x20d0b0,0,12),(0x979b5c5a,0,34),(0x989423d0,0,36),(0x11986df8b,0,45),(0x1066ed,1,1),(0x20cf28,1,2),(0x20cf29,1,3),(0x20cedb,1,4),(0x20cec6,1,5),(0x20ceae,1,6),(0x20cea1,1,7),(0x20cf4f,1,8),(0x20cef2,1,9),(0x20cf29,1,10),(0x20cf4b,1,11),(0x20cfab,1,12),(0x1069a9,2,2),(0x20cce1,2,3),(0x20cd99,2,4),(0x20ce52,2,5),(0x20cd62,2,6),(0x20cfab,2,7),(0x20cd61,2,8),(0x20cdca,2,9),(0x20ce8d,2,10),(0x20cd63,2,11),(0x20d1f3,2,12),(0x1067f0,3,3),(0x20cf96,3,4),(0x20ce7d,3,5),(0x20cecf,3,6),(0x20cf86,3,7),(0x20cf68,3,8),(0x20cf43,3,9),(0x20cf3e,3,10),(0x20cf38,3,11),(0x20cd6c,3,12),(0xd58bffc0,3,45),(0xdfdb895d,3,50),(0x435ade9c,3,52),(0x23d00ae2,3,57),(0x1067af,4,4),(0x20cf91,4,5),(0x20cf71,4,6),(0x20cdc2,4,7),(0x20cf39,4,8),(0x20cecc,4,9),(0x20ceac,4,10),(0x20cee6,4,11),(0x20ce72,4,12),(0x3cbd3f1b,4,36),(0x10691b,5,5),(0x20cfae,5,6),(0x20cabd,5,7),(0x20cd96,5,8),(0x20ce4d,5,9),(0x20cdf3,5,10),(0x20cd97,5,11),(0x20cf85,5,12),(0x1067c5,6,6),(0x20cdf3,6,7),(0x20cee9,6,8),(0x20cf2c,6,9),(0x20ce91,6,10),(0x20cf09,6,11),(0x20cd97,6,12),(0x1069f0,7,7),(0x20d03d,7,8),(0x20cfca,7,9),(0x20d014,7,10),(0x20d074,7,11),(0x20cd94,7,12),(0x1067cc,8,8),(0x20cf50,8,9),(0x20cf3e,8,10),(0x20cfaa,8,11),(0x20ccf1,8,12),(0x1067c9,9,9),(0x20ce99,9,10),(0x20cf65,9,11),(0x20cd1a,9,12),(0x1067b3,10,10),(0x20cec2,10,11),(0x20cf76,10,12),(0x1067d5,11,11),(0x20cda2,11,12),(0x106a94,12,12),(0x570eee0,12,43),(0x9c3755fc,12,48),(0xfff93a33,12,50),(0x12c840f3,12,54),(0x43321634,12,55),(0x315b98db,12,56),(0x1bace04a,13,34),(0xd8ab748,15,22),(0x25c553,15,43),(0x25be69cf,15,53),(0xe0663c4,15,54),(0x7b38fb5,18,50),(0x13241461,19,53),(0x7232822,20,53),(0xd5d01f,22,48),(0x3bf8e5d,22,49),(0x892b7ec,22,53),(0xb15b86c,23,36),(0x7e3b6da,23,54),(0x77985816,24,34),(0x4704d2a,24,36),(0x9fba812,26,53),(0x6d44ef5,27,53),(0x931a0b5,28,53),(0xb5edc4c,29,34),(0xdc5d216,29,36),(0xcfe986e,29,45),(0x30c36b,29,49),(0x3844321,29,53),(0x20c83991,33,36),(0x10d2f232,33,53),(0x507473cb,34,40),(0xb1aef4c,34,43),(0x5de0481e,34,48),(0x75d06adb,34,52),(0x82366587,34,53),(0x91e344,34,56),(0x6f962771,35,54),(0x6b460f53,35,55),(0x7e486c6,36,43),(0x82ea9e84,36,48),(0x892e7437,36,50),(0x38c5e11c,36,52),(0x3c1da84,36,55),(0x1646c056,36,56),(0x6f6d016,43,45),(0x16d47d,43,52),(0x358d525,43,53),(0xe0299fc,44,50),(0x6a82699a,44,54),(0x61ea1e25,45,50),(0x14554762,45,54),(0x2097f8e0,45,55),(0x2c8c1613,45,57),(0x15a33cd,46,54),(0x386ea972,49,50),(0x3b399bb2,49,54),(0x3934b5b9,49,55),(0xb261f5f,50,56),(0x6ee41690,50,57),(0x1f6bc0d2,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa2df9,![7,21,22,0,-26,-11,-5,40,-1,-15,-13,-34,11]),(0x273be0,![4,-12,-40,1,19,28,24,-33,3,0,0,2,-39]),(56428,![40,20,-40,-18,31,-13,-5,-10,4,-1,19,19,24]),(0x21c90a,![8,-5,-24,12,7,11,7,-8,10,11,-6,-2,-40]),(0x245088,![25,16,-13,8,7,-19,-16,40,4,-8,23,-9,11]),(0x15cbe7,![12,-4,-40,22,19,6,6,-15,11,10,4,21,-12]),(0xdfb13,![40,6,0,-6,12,31,-5,-32,-17,-15,2,-20,37]),(0x7654811,![0,0,3,1,-3,-1,-1,4,0,0,1,-3,1]),(0x3ebdae,![4,2,-2,-1,2,0,-1,1,-1,-1,1,-1,2]),(0x42676,![40,24,-16,-10,18,1,-15,9,-11,-11,15,-13,20])]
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
theorem conclusion : AffineWireTree.Solves t3027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3027

namespace W113Vega13.C04.N3029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9153d70cf1a54600,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135013306]⟩,⟨2,0xad4239b166c5119c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xee5057aa2a08f0c,0x110201000110,[.raw 2 0x35fdfd7 14 0x13601350133020c080137020004]⟩,⟨2,0x3b922b1ab30e202c,0x110201000111,[.raw 2 0x35fdfd5 14 0x13601350133020c02000a013702]⟩,⟨2,0x97260259407c9548,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x13ee4f3e58c3cc75c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xd6ea188418caf028,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x9b4aab2318bb5b2c,0x1011010200110,[.raw 2 0x1d77fd7 36 0x193a3c341432782d032b0f252823282208190e181616500c018719013701350131020008]⟩,⟨2,0xf631b81595dbdcfc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302013a0139012e06]⟩,⟨2,0x28d6fbcf6258a150,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302013a0139012e022208]⟩,⟨2,0x195afbcddd320e1f4,0x110101010020,[.raw 2 0x35dddff 16 0x1390136013306013a01380135020c08]⟩,⟨2,0x89d3266c5fb11c24,0x110201010011,[.raw 2 0x35fddf5 23 0xa39053805340531052e052d1e240221081d2313013a02]⟩,⟨2,0x2fd36809114442f8,0x1001210101100,[.raw 2 0x1f7775f 23 0x13a020a39053805340531052e052d1e240221081d2313]⟩,⟨2,0xe4072e212b342e68,0x1110010201111,[.raw 2 0x15f7f55 12 0x13a0139012e022208013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3029.length) := [(0x15f097bdeee41fcd0c,0,44),(0x13a932636237d03658,0,57),(0xb2e0effe3feb2c8f0,3,50),(0x31024115ff44d02b90,12,12),(0x1cbe0570ae8936dd4,12,43),(0xbe82eeb74017525c8,12,48),(0x3dc324293ef1066b6,13,54),(0x324f161fb57ce845c,13,57),(0x41313bc436917000,14,53),(0xa71de5502b0595ee,14,54),(0x25a3159c127b16e60,15,36),(0x1dd0c574ffaa9fb78,15,53),(0xf573918fc0b0ca5c,16,53),(0x19c845b6384c88e0c,18,48),(0xe3341acdf97b2e48,18,57),(0x121c8fdc499dd6fb8,22,22),(0x4b1faa54836310518,22,45),(0xd621dc0d60c8ab94,22,46),(0x3aa6cd9032223b25c,22,52),(0x357fce79dbc1489a,22,54),(0x10a091af31f41488,22,56),(0x39b4c571eda6bd254,23,36),(0x64599b1204df7bd0,24,34),(0x7878a7963b01202cc,24,36),(0x5a7ce7335d2335300,24,45),(0x6f41bebaedda3c1c,24,57),(0x13f12f2145b0507bc,28,36),(0x320f03fa4e4342948,29,36),(0x6eb70078ba8ff4a4,29,44),(0x1c6722c2a4cc69440,29,45),(0x45b060bc4693c41fc,29,49),(0x3f8a1466f25f3340,29,52),(0x2795bb987f197ee4c,29,53),(0x1cb80a56e623932d0,29,57),(0x54a3133ce8d23629c,31,54),(0x24f332e3d5fa960ec,31,57),(0x1faf2478c6eee94c8,32,36),(0x1590fc29d03a4cb4,32,53),(0x5d08c2a1f3c67ab0,34,43),(0x1a41b2187dd2c048f8,34,48),(0xbed6f70caf52f3c,34,50),(0xaac2636245c649a4,34,52),(0x3a59d91917b163d4,35,43),(0x71e048b4e659b6e1a,36,50),(0x100a3abb3522e6035e,36,52),(0x81519649f904b338e,36,56),(0x5fa1af9deba74090,39,53),(0x91ca11228a0d6e074,40,45),(0xdc9f71868d3375e,42,53),(0x9331e44b1185de,43,43),(0x4891a11fa2431a56,43,45),(0x3416e0e00115d148,43,49),(0x22ab6665e2abd658,43,53),(0x33fd73a34cf2ec1d,43,54),(0x2a7b0f435d31c40c8,44,44),(0x2b9b09cfcca2eb19a,45,50),(0xca2b2b752559c6146,45,54),(0xc5dbb4014588f47de,45,55),(0x69b77eb5ceab2ec0,45,56),(0x4dc1f1dbd0dc283e5,46,54),(0x291e8f0c03892b36c,48,53),(0xccfa2a47ccbbfdea0,49,50),(0x703b6a0ac250845ac,49,51),(0x1ab6234c7c94cf890,49,53),(0x1dfd6064bcddbf106,49,58),(0x2044caa61def3704,50,50),(0x12393458935386e48,50,51),(0x5e38732dca31a55a4,50,53),(0x19ed5cd1fe6edb8f6,50,54),(0x562229232b8997652,50,58),(0x8c8135adab0d7054f,52,54),(0xa2af1c747707f6d4a,52,55),(0x187a1990163b70a02,52,56),(0x181b161ebda89bbb3,53,54),(0x2019b9e5d6bc678ce,54,57),(0x2fc0e05d5c7c6fc6e,55,55),(0x62e72aa9c5f416fc,55,57),(0x62cf743fbc5fc43e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3029

namespace W113Vega13.C04.N3030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x49feedbba4e90c8dfc2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x128b89d2ea5fdec6356,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401370135013306]⟩,⟨2,0x1001d7f55cb53dc66b2,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020706]⟩,⟨2,0x1923127a2c39b0eeb36,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370135013306012e020c04]⟩,⟨2,0x401dc2241acd3bb98f2,0x1101210000,[.raw 2 0x3f5ddff 12 0x1330201350222020c020708]⟩,⟨2,0x250202c8c7e5c869ace,0x110201000111,[.raw 2 0x35fdfd5 14 0x13601350133020c02000a013702]⟩,⟨2,0x3f7e74ab47501c7389a,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013702]⟩,⟨2,0x3bea74bd706660eec5e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2386890b49f9dcf656e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4c524b03db4927cc50,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x1a228fa011389ed12,0x110110000120,[.raw 2 0x35d7fdf 34 0x1360202933901e13801e13503db2f0b2b192801270a1c0a1a6e1964166412068719]⟩,⟨2,0x306be6f1e3784711a44,0x1110210001110,[.raw 2 0x15f7f57 14 0x13701360135020c080133020004]⟩,⟨2,0xe17bce431ec84b4ee,0x100101211000,[.raw 2 0x37ddd7f 36 0x137013501310602933802f734642d0b2b0d2a0b2907266423281802f21601820e0a9417]⟩,⟨2,0xcd7bfa620fab4b392c,0x100101211001,[.raw 2 0x37ddd7d 35 0x13701350131020008283405321931502d022b0a250a230a22021910181c16460c5a19]⟩,⟨2,0x4e5410d30ff3f3ff1b8,0x110001020011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x166e827a81fadd12de,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0xab7c7380b07127b1be,0x1001110120100,[.raw 2 0x1f577df 39 0x2933801af3604a63401af3304a6310f2b1a290426281b07de1803900e119817013a0137013506]⟩,⟨2,0x268d49eb323b26bc398,0x1011010200110,[.raw 2 0x1d77fd7 35 0x283405321931502d022b0a250a230a22021910181c16460c5a19013701350131020008]⟩,⟨2,0x16ac33ed281f39b4d6,0x1011010200111,[.raw 2 0x1d77fd5 36 0x2933802f734642d0b2b0d2a0b2907266423281802f21601820e0a941701370135013106]⟩,⟨2,0x6931ade899197b2c0e,0x1001110101120,[.raw 2 0x1f5775f 25 0x3a937112b062a06273c1f0a1a32160a143c1203c213013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3030.length) := [(0x1652ccd0535fac9624a8,12,14),(0x248f1493fd06aa8c58c,12,18),(0x1806e0545b3112efc490,12,24),(0xac221272a77e5c57776,12,43),(0x433ce2dacbb673aa9a,13,54),(0x66d04e2fc7e150dd7da,14,54),(0x8dfe0c45780471fc1ea,14,57),(0x262ee08c5a852e46174,15,22),(0x8534aac888b57b6043c,15,54),(0x229025c792ef4c200f8,15,55),(0x4bc3fde1db5d8c1c8a4,15,57),(0x187f4cd0c48a93d52edc,17,34),(0x14f4cda5b0e26594a3c,17,53),(0x2b19702289b5d7fb7d8,18,18),(0x7c961fe374738a55608,18,34),(0x2cffe85668adda0033c,18,48),(0x62e7608e645f0bfbb14,22,22),(0x357afa876a0678f0894,22,23),(0x449192abab19a52e58,22,31),(0x1416706f0dde3f123f88,22,54),(0xd6b8c25e7d3abd7b0c2,22,55),(0x44a68f28d53988c2698,22,56),(0x1847b46e1552e4a2288e,22,58),(0xac355a504bb92929f8,23,55),(0x9d94ef822c04b639374,23,58),(0x9169bada5128e3e3434,24,45),(0xf907afdf74fddb69ae4,26,54),(0x441c8bf627fb90303ae,26,58),(0xb6ac505f38c03c1e81e,27,58),(0x4058e761a6fccaf5b68,28,34),(0x9ca7894816d9842ae56,28,53),(0x13768742b3970b3999ec,29,34),(0x18ca6aa9c9fa1d115200,29,36),(0x164d95facf72bfae72ca,29,45),(0x8e8206577d3db8f808e,29,49),(0xcb7b6ab3280eea87092,29,53),(0x97bf271266d9304efd8,29,58),(0x4990821af6ccf92e944,31,54),(0x61d048f1bedb6b958c2,31,55),(0x5c206e120d5b06fe694,32,53),(0xd626d3013554c6a74,33,53),(0x310958f76ecd01ebbd2,34,43),(0x2418f88c366663753aca,34,48),(0x2679c6620ca6fe1f233e,34,50),(0x1825ba806a93aedacf30,34,52),(0x5d79b2e97f7084c3e064,36,36),(0x291c4e2cde47c25bb29e,36,50),(0xae37c24ac68344a1758,36,51),(0x5b3186df90414053c0,38,53),(0x7df9d8dbdbb08b4b82,38,54),(0x11602542e7cc1a270b,39,53),(0x47cbd91bdc6c91409f,41,53),(0xbec75250dcab55617e,41,58),(0x1213315f9f92aff490f,42,53),(0x26f63c70978824ddc,43,43),(0x1b5a27ee1034bc767af,43,45),(0x7f3df47727981b8530,43,48),(0x7e8a6862531af88cf7,43,49),(0x608689da27954ace8e,43,50),(0x1f035bdee9483df5dd6,43,53),(0x7f9e863e9e89331b63,43,54),(0x19a1616cc7efbe4a1dbc,45,50),(0xc513da04ec605c7cee6,45,51),(0x414aa3b2a3d2fb17060c,46,54),(0x52c96d6aafe924900bd,47,50),(0x2791ab9e573a2a99b97,48,48),(0x1a8218ae20a5adb8c60e,49,50),(0x37b30dd5fbe5e2e15c2,50,50),(0x8c16dfcdeed26fdb43f,51,51),(0x1695ce2bbd36f27f04bd,52,55),(0x105848f2c1ca63013ea,52,57),(0x1bd21951f1feb7e663a0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3030

namespace W113Vega13.C04.N3034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x91a3599823860c258a96,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x12c218dfc524dc99e31ca,0x1002100111100,[.raw 2 0x1fdf55f 21 0x233914320f30012b0f28021c181802123c11012c02]⟩,⟨2,0x7488f0a7e112d55140a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x1ac6d3030935d8776d6,0x112011000011,[.raw 2 0x35f5ff5 21 0x12c02233914320f30012b0f28021c181802123c11]⟩,⟨2,0x1b9f8e278aad11347da8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xfde81c3728cb8f671048,0x110001001211,[.raw 2 0x35fdf75 19 0x1350219341931192c012b012a28180a0d4b0f]⟩,⟨2,0x5bb34fac9ac2a8a65d36,0x110001001210,[.raw 2 0x35fdf77 22 0x1370219341931192c012b012a28180a0d0196004b11]⟩,⟨2,0x353a7f19e18ece299022,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4b8d089cb3acc0a95a12,0x1211001000011,[.raw 2 0x1d7dff5 8 0x139020130020704]⟩,⟨2,0x25841232a4fee3980f24,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x4852587439a06118d786,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3034.length) := [(0x2f9a4b46618dddf6390c,3,15),(0x1a6661bdce47a4b864c5e,3,50),(0x707120123981bd1cb3c9c,3,52),(0x7d0653f437c862e2a80a,12,43),(0xcdff245a63fa5f947b40,13,13),(0x2cabe8826d6133d818e84,13,34),(0x7976dd3e219ecefc138a2,13,36),(0x266999564f7fc403631a8,13,45),(0x234310c99a1ec0a7fdcb2,13,54),(0xa565da24e91db42e0d18,14,55),(0x1f3c038dc3be31b0ffd16,14,57),(0xde73a7bdb73eb1ed2150,15,34),(0x89fef562dc9f134373ba,15,54),(0xf888d7b22dcc048ad946,15,57),(0xbdb72b528eb7770bc3c,16,43),(0x1f4b2b377ceb4716eed44,17,34),(0x1cbdfd219e5f7779c508e,17,36),(0x65dcf74b69a53f15009e,18,48),(0xa5c2bb51ced5fe8fd0e,18,55),(0x4d4fd4bf62ef976e3906,22,45),(0x65572d9230d8ddc34caa,22,46),(0x111e675447267d9201b36,22,49),(0x1d422531a0ccf4c6c2f0e,22,52),(0x1fe602f1e881fa325e858,24,24),(0x233fbff7260b66144e7da,24,50),(0x1a15fecc08ebbd4e4d86e,24,55),(0x3fb016219d9875cd3a1c4,24,57),(0x2720f8329ff016a3a84,25,34),(0x2dcfaf1165662f88e54,25,43),(0x4f8f9e9ef43be22d43470,26,34),(0x1731c3bcbefe0f4832202,26,36),(0x1c73238d6e417f6111186,26,50),(0x15e3344c83d730d78b8e4,27,34),(0x16f45ef52aa21d3c33092,27,55),(0x1880c3d9b80bf950b0646,28,36),(0x48691c85e55e63e3ce84,28,55),(0x4c2f00b54f9bf4e8a13c,29,29),(0x124c7d2f2a33237abbe6c,29,45),(0xe5656f5d23012fa4fb4e,29,48),(0x20a8a9f77e7353aa3976,29,50),(0x4319a3bc2eaa6fbefbea,29,51),(0x39c061579bdf7a13e87e,31,52),(0x8ad5ec025df8ce4b62b00,32,36),(0x448a0a0688e1a6e038588,33,34),(0xa19923ffbfa58335cb4e,33,36),(0x1216ff2505a66ee7722a,33,55),(0xa89f44fde455905608f6,34,38),(0x3d4540b9a4825b4b5d30,34,41),(0x280c0b20169fcd4ec090,34,42),(0x177078edf17b3d0503aa,34,43),(0x4f1c2f36941d6a95dfc,35,43),(0x1957738c42345ae8fbbb,36,38),(0x8568c89eb948a16795a,36,41),(0xf9e0678ae9b64efd280,36,42),(0x7ab19667d211c7052366,36,43),(0xc4cbd9155352efe873e7b,36,52),(0x745e3e9161239f48f6d1,38,55),(0x1aa601a7e12f629e9e3,43,43),(0x1b7089195c05b00a3481,43,45),(0x247053447b575ab50820,43,46),(0x27ce7d9cb5b3a8cc8ba3,43,49),(0x346d041f0e2cf5052d6,43,52),(0x24ab0cd262866977874b,43,56),(0x5776c7b16ca9117cb113,43,57),(0xd9aec2199f2f95fda5de,44,45),(0xceec9f90142a70195fdd,44,52),(0x21a741b2e45284966991f,45,45),(0x523e85c55ccda0f0f5086,45,52),(0xcd5a1ab2940fd712a2b2,48,48),(0x3b1982f851e2f950555d9,48,50),(0x1e3e146eb3fe6b8e9a845,48,56),(0x35acd7ff7a87a811fc9e8,48,57),(0x372b0edc739362cb3ba38,49,54),(0x2190d1d54e4c76814a08d,50,54),(0x300a69e283342fa28e42b,51,51),(0x84530f2ce4e300833aa2,52,56),(0x4ade9d4b0720f5b50f444,52,57),(0x14b4bd8e52a50d6e50bda,53,55),(0x3001f5a6e6d2dce70ce3a,53,57),(0x579b9b936b2c068584d38,54,55),(0xa895f1c4ed8cf5559d02a,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3034

namespace W113Vega13.C04.N3036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,92086,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020c04]⟩,⟨2,0x214fd,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x44494,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,30430,0x110002001110,[.raw 2 0x35fff57 33 0x13702019634019631322c012a042932240a1d281b3c19461801aa173c0e04bf19]⟩,⟨2,7045,0x110001001210,[.raw 2 0x35fdf77 22 0x1370219341931192c012b012928180a0e0196004b11]⟩,⟨2,0x1dfa1,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,6274,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x27269,0x1210101100,[.raw 2 0x3f7775f 30 0x13a022d3719361934012b01e62428221c1d0a120210260d01820c018c17]⟩,⟨2,75220,0x110110200110,[.raw 2 0x35d7fd7 27 0x323919341931192e322d012b012a64220a1d0a1b1e107d17013602]⟩,⟨2,89655,0x1110010201111,[.raw 2 0x15f7f55 12 0x1350222020c020708013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3036.length) := [(4940,0,0),(10290,0,1),(10851,0,2),(10445,0,3),(11067,0,4),(11280,0,5),(11294,0,6),(9094,0,7),(10669,0,8),(10731,0,9),(9725,0,10),(10353,0,11),(11180,0,12),(5108,1,1),(11009,1,2),(10957,1,3),(10895,1,4),(10733,1,5),(10739,1,6),(10548,1,7),(10623,1,8),(10421,1,9),(10507,1,10),(10839,1,11),(11510,1,12),(5130,2,2),(10094,2,3),(10578,2,4),(10873,2,5),(10843,2,6),(10141,2,7),(11137,2,8),(10941,2,9),(10514,2,10),(10690,2,11),(9537,2,12),(5453,3,3),(11076,3,4),(10590,3,5),(10590,3,6),(11281,3,7),(10525,3,8),(10589,3,9),(10976,3,10),(10400,3,11),(10143,3,12),(0x1e6cf4,3,45),(0x193984,3,50),(0x1634a0,3,54),(5292,4,4),(10230,4,5),(10208,4,6),(11981,4,7),(10493,4,8),(10547,4,9),(11392,4,10),(10786,4,11),(10612,4,12),(0x3d9236,4,36),(5245,5,5),(10462,5,6),(11049,5,7),(10770,5,8),(10815,5,9),(10937,5,10),(10910,5,11),(10657,5,12),(5267,6,6),(11027,6,7),(10749,6,8),(10832,6,9),(10981,6,10),(10956,6,11),(10638,6,12),(5167,7,7),(10166,7,8),(10232,7,9),(10263,7,10),(9915,7,11),(11012,7,12),(5332,8,8),(10717,8,9),(10396,8,10),(10701,8,11),(11030,8,12),(5387,9,9),(10414,9,10),(10735,9,11),(11091,9,12),(5169,10,10),(10292,10,11),(11127,10,12),(5238,11,11),(10494,11,12),(0x421b2d,11,34),(4280,12,12),(0x249b27,12,22),(0x50375c,12,34),(84345,12,43),(0x5200c,12,52),(0x2cb04c,12,53),(0x6556d,12,54),(0x9eb2f,12,57),(0x3966b,13,34),(0x9a41e,14,55),(0x240b0,14,58),(0x762fc,15,36),(3108,15,43),(0x395d2,15,55),(0x2875a,16,55),(0xb042b,17,34),(0xd19a3,17,36),(0x564ef,18,34),(2579,18,52),(0x3f401,18,55),(3337,19,55),(0x9610a,22,34),(5184,22,43),(30284,22,45),(0xac005,22,46),(44445,22,48),(72999,22,49),(0x10ab56,22,57),(0x1ed6b,24,50),(0x18e27,24,54),(0x3360b,26,34),(0x659ed,27,55),(0x27c41,29,34),(15264,29,52),(0x3cb01,29,54),(0x27630,29,55),(69721,29,57),(73784,29,58),(0x329e3,31,55),(0x13a189,33,34),(0x115c29,33,36),(0x6f208,33,55),(91288,34,43),(0x3283a8,34,50),(0x2e78e,34,52),(91504,36,43),(0xea27c,36,48),(0x755ca,36,49),(0x734c9,36,50),(0x301965,36,52),(0x1c99b4,36,54),(0x1eda77,36,57),(20376,43,44),(44525,43,45),(496,43,52),(2227,43,54),(32281,43,56),(0x68953,44,53),(0x2f345,44,58),(0x8413f,45,50),(0xdc494,45,52),(0xaa348,45,57),(0xf682a,45,58),(0x1f36f,48,54),(0x659ed,48,55),(5210,48,58),(0x62fc8,49,58),(0xc544b,50,54),(77284,52,55),(0xce347,52,56),(0x727bf,54,54),(0xd7ac0,54,56),(0x6f8ff,56,57),(0x131a32,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![25,-2,22,-29,-30,7,7,-40,16,16,-17,12,-2]),(642,![13,-14,27,12,-14,-10,-10,17,-5,-5,7,14,40]),(2757,![40,16,-11,-8,-23,-15,-15,37,10,10,28,13,-36])]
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
theorem conclusion : AffineWireTree.Solves t3036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3036

namespace W113Vega13.C04.N3037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa4693cffbaea7b12640,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x439e2951882dee619a8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1df0ea1d293d987b678,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x184eb2c8679d6ed42a8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020c04]⟩,⟨2,0x7a5ea3bfb869436e158,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020706]⟩,⟨2,0x14dc3ce73dfdabf828,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13302000401370222020c020708]⟩,⟨2,0x2359120285bd42b85cc,0x110001001210,[.raw 2 0x35fdf77 22 0x1370219341931192c012b012928180a0e0196004b11]⟩,⟨2,0x129d475ac41a6b9ffa8,0x110001001211,[.raw 2 0x35fdf75 19 0x1350219341931192c012b012928180a0e4b0f]⟩,⟨2,0x11da5c839296ba39318,0x110002001110,[.raw 2 0x35fff57 33 0x13702019634019631322c012a042932240a1d281b3c19461801aa173c0e04bf19]⟩,⟨2,0x4fc8e240d57aaee6650,0x1111001020011,[.raw 2 0x157dff5 25 0x143a05370536052d0a22061d061802160212040e1915013902]⟩,⟨2,0x51274dad1a54ccae368,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x7e289098bf607fff10,0x2001110101100,[.raw 2 0x3f5775f 6 0x13802013a02]⟩,⟨2,0x4bdd97be69b1df05440,0x1001210101100,[.raw 2 0x1f7775f 19 0x138020a3a053905310a24021f061d0216140f]⟩,⟨2,0x2a96386fbfec788e5cc,0x110201010011,[.raw 2 0x35fddf5 19 0xa3a053905310a24021f061d0216140f013802]⟩,⟨2,0x1761ed4848339d0a274,0x2110001010011,[.raw 2 0x35fddf5 6 0x13a02013802]⟩,⟨2,0x5566150cf8d14ad50,0x100101211001,[.raw 2 0x37ddd7d 34 0x131020302000619383c341432782d032b0f252823282208190e181616500c018719]⟩,⟨2,0x34a7d84a8c7efcaf43c,0x110110200110,[.raw 2 0x35d7fd7 27 0x323919341931192e322d012b012a64220a1d0a1b1e107d17013602]⟩,⟨2,0xdbaf9b18350d66b820,0x1110010201110,[.raw 2 0x15f7f57 14 0x1370222020c0207080133020004]⟩,⟨2,0x1fd1eb2871c21e43900,0x1110010201111,[.raw 2 0x15f7f55 12 0x1350222020c020708013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3037.length) := [(0x18d6b6ddd74bf6f682c0,3,15),(0x8043791ba53dbb13a028,3,58),(0x131ae4f0631d00b83cf0,12,24),(0x1b5e85efb5232df3960,13,22),(0x392c1e89ed70b52e620,14,22),(0x468aa4b8c2b66a297a,14,43),(0x94bbfeabc9704ae5810,14,55),(0xb6e9295236db5f1e518,15,34),(0x5f1672ebcd5c3da117c,16,52),(0x218c15fe779627c6a0b0,17,34),(0xb746475d2ba5e35ff6c,17,55),(0x68bae74bdbf4f6e574,18,48),(0x3541459d7445a5642a4,18,52),(0x30e027a566182a6ac30,18,54),(0x5a5dc887b2c78171148,20,34),(0x1359d56d96275e91980,22,22),(0x834219080e63ec6b810,22,45),(0x4fb850f862fb60ad88,22,46),(0x5189e424e797657885c,24,54),(0x46c36b2b48c9678bdc,24,56),(0x29e6d840ddf3ee35400,25,52),(0x148779b711b78b4cdc60,26,36),(0xf43b63eec783406436c,27,55),(0x286d7ecad20389a09540,28,34),(0x31f6abc587ae81e1a978,29,36),(0x4885d896225ab29f68,29,43),(0x10649fb65aa8728ff580,29,49),(0xc5f40b3018e993c5c20,29,53),(0xacce747b9e484104540,29,54),(0xb2f02e015e5c2e4ed0c,29,55),(0x324e8ffb4a8aa82e3f4,29,58),(0xcac6c79687b0820e77c,31,44),(0x111a6d43751bd01aa184,31,53),(0x43586b32317bf82f1f0,32,34),(0x2f3bec606d8c9fadf718,32,36),(0x81e3ed9799af65ade3c,32,55),(0x22cb8742c3910af3f040,33,34),(0x14d2519802076d4b1198,33,36),(0x8b1eeb13e4be84330c,34,38),(0x50f72677c170857095c,34,41),(0x7f1aab567812895d378,34,43),(0xa4373442b80db2feaa4,34,50),(0x11f556f8d69e6a017dc8,34,52),(0x195c5658f529ef4f420,36,38),(0x26879c1dbffdd1e013c,36,43),(0x43f95e50bc2eb4b82528,36,52),(0x37880afb340b1adfc07c,36,57),(0x8bee3c32a4eb62e970,38,55),(0x74e92e8ca5d25c928c,39,55),(0x654fbd6708fe9c543,42,43),(0x2ae849fccab427200,43,43),(0x144c529e849023ccc0c,43,44),(0xe13b46d4bfcb94a507,43,45),(0x98402fca1d28ec28aa,43,49),(0x7a69c666066fe766eb,43,55),(0x4773ae137a177dc1274,43,56),(0x438e8678a74a22db5c1,43,58),(0x1f3e9a9452cdad0fbfb8,44,44),(0x1c9fc047585522233c76,44,45),(0x3187507a96a11b85ad6e,44,52),(0x4ea7eb1e15cd5172c5c,45,51),(0x394a46e9bcaccccf1cc,45,53),(0x18bdcc2e573721302426,47,54),(0x5d6bf9aaabe4a627480,49,51),(0x1aed2f1406d6c1c48da,50,58),(0x19a6fc8008378bb06820,51,51),(0xcf1457d237ddd17829a,51,54),(0x3d6a30b97ffd31d56d4,51,56),(0xdfa7735be14cd88fbd0,52,56),(0x1daf57e08b3a10e3b4,54,54),(0x350b09234b30d257c,55,55),(0x2741dd16ea6f92d84c14,56,57),(0x1fb4a3dc6af26a4f240c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3037

namespace W113Vega13.C04.N3039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2bdf4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4bcf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,38223,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,37058,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,78225,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,97506,0x110001001211,[.raw 2 0x35fdf75 19 0x1350219341931192c012b012a28180a0d4b0f]⟩,⟨2,80131,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,3723,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,90678,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩,⟨2,45245,0x1110101021001,[.raw 2 0x15ddf7d 25 0x1390214381933142e142d052c012b28220a1a1018020f2d15]⟩,⟨2,38999,0x1001110101120,[.raw 2 0x1f5775f 25 0xf2d052c012b1e240818021706160214081202101915013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3039.length) := [(8742,0,0),(17240,0,1),(17854,0,2),(17638,0,3),(17527,0,4),(17281,0,5),(17295,0,6),(17511,0,7),(17341,0,8),(17337,0,9),(17564,0,10),(17589,0,11),(18110,0,12),(0xa5b2c,0,22),(0x9e3d96,0,36),(32322,0,43),(0xa6900,0,44),(0x658cc7,0,45),(8966,1,1),(17140,1,2),(17718,1,3),(18205,1,4),(17002,1,5),(16978,1,6),(17895,1,7),(17119,1,8),(17061,1,9),(17490,1,10),(17533,1,11),(18530,1,12),(8835,2,2),(17188,2,3),(17038,2,4),(17844,2,5),(17811,2,6),(17141,2,7),(17874,2,8),(17771,2,9),(17352,2,10),(17466,2,11),(16316,2,12),(8771,3,3),(17796,3,4),(17284,3,5),(17279,3,6),(17701,3,7),(17458,3,8),(17439,3,9),(17394,3,10),(17466,3,11),(17400,3,12),(0x365443,3,34),(0x1563d1,3,52),(9232,4,4),(16812,4,5),(16790,4,6),(17973,4,7),(17086,4,8),(17117,4,9),(17339,4,10),(17393,4,11),(18252,4,12),(8926,5,5),(17877,5,6),(17074,5,7),(17575,5,8),(17588,5,9),(17591,5,10),(17444,5,11),(17355,5,12),(8950,6,6),(17059,6,7),(17580,6,8),(17610,6,9),(17563,6,10),(17443,6,11),(17378,6,12),(8979,7,7),(17349,7,8),(17372,7,9),(17485,7,10),(17529,7,11),(17495,7,12),(8756,8,8),(17528,8,9),(17595,8,10),(17525,8,11),(17507,8,12),(8778,9,9),(17633,9,10),(17561,9,11),(17510,9,12),(8711,10,10),(17465,10,11),(16930,10,12),(0x476cdc,10,36),(8756,11,11),(17104,11,12),(19201,11,43),(8184,12,12),(0x1eb214,12,24),(0x1f1d05,12,34),(0x3e73e,12,43),(0x16076d,12,48),(0x1e031b,12,56),(0x41e4df,12,57),(0x1cd2c,14,55),(0x17b3b7,17,34),(0x85c7f,18,34),(0x3b303,18,51),(0x704eb,18,55),(0x239bd,19,34),(16874,22,22),(0x3d6ef,22,24),(0x4afc6,22,34),(0x21322,22,44),(0x8b506,22,46),(0x1aad6,22,48),(0x393a7,22,56),(11322,23,34),(0x3b2819,24,36),(0x1972aa,24,45),(0xdf364,24,54),(0x12721c,24,55),(0x3c329,24,56),(24607,25,57),(0x140096,26,34),(0x1a054,26,57),(0x69b30,27,55),(26152,29,29),(0x79cab,29,36),(0x722dd,29,45),(0x30d56,29,48),(40198,29,51),(0x1591bb,31,36),(0x6d42d,31,45),(0x2abe06,34,50),(0xc29df,34,52),(0x25345d,34,53),(0x21af6f,34,57),(0x1d8f5,35,43),(0x175a04,35,57),(7593,36,44),(0x287d7a,36,48),(0x3bb83,36,51),(0x22c996,36,52),(0x255374,36,53),(0x38237b,36,56),(12131,42,55),(31468,43,44),(35981,43,46),(19664,43,49),(27115,43,53),(109,43,54),(21138,43,56),(0x5325c,44,52),(0x1cd1e3,44,56),(0x7f4b0,44,57),(0x101d5f,45,52),(0x21932e,45,53),(0x1adf2e,45,56),(0x6876b,48,51),(0x1e7a14,53,57),(0x268e5d,54,57),(0x15a2ad,55,55),(0x69e9d,55,57),(0x1113a7,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1717,![20,-19,36,17,5,-30,-30,40,13,13,12,28,-31]),(345,![3,33,-25,12,40,-24,-24,21,-13,-13,-6,-2,22]),(1267,![16,15,-20,-6,6,4,4,-3,7,7,-11,-7,-40]),(3211,![40,-6,25,-3,16,-3,-3,-25,-3,-3,-19,-11,12])]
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
theorem conclusion : AffineWireTree.Solves t3039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3039

namespace W113Vega13.C04.N3040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd4b9acbdf2fbd2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xe3b8cd156e10d4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x35723c26be4f6,0x110001001211,[.raw 2 0x35fdf75 33 0x1350201963901fa3401fa31042b092a32240a1d281b039018140e018c0d06eb17]⟩,⟨2,0x179985eec407d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xaaa94e2f1abcc6,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0x1f493a3f8b12f2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xe45c77352e9c02,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2c9be46fde08f0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0xc5ef0ec2a35a06,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x1b2973e944421c4,0x110101010021,[.raw 2 0x35dddfd 19 0x1e3801293c240a210c1d550b0139020c020306]⟩,⟨2,0x581ac8087f8032,0x1011010200110,[.raw 2 0x1d77fd7 27 0x3c3905343732232d012a0c160a0d460c5a1101360130012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3040.length) := [(0x62be56cdbc108b8,0,13),(0x1283049bd5014e0,0,15),(0x47eb7ae68c50ebc,0,24),(0x1048bf2e330a400,0,31),(0xc881f0a68d6a38c,0,45),(0x111f98ddff6ee064,0,56),(0x5ddd31c8c7fb868,3,3),(0x25526bf12d54b26,3,53),(0x417b26e09f31ae8,3,56),(0x29ba96359e7fd430,12,12),(0x131160d6db70490,12,18),(0x7c32f98e8a32c0,12,43),(0x2c21dc6814ba788,12,48),(0xee3c6bf4faa2496,12,56),(0xa999d95e5e68ea,14,45),(0x5e9da96f459312,14,52),(0x893028006642fc,14,57),(0x19623b6588a594,15,29),(0x36198adacaa3834,15,36),(0xf632dfe643a338,15,53),(0x224ad40f30a9a08,18,34),(0xcabbf90a5981a,18,43),(0x2507eb202855194,18,48),(0x1177dc9e9cecc84,18,51),(0x17c3b499e01787c,18,52),(0x48edd7e77210e4c,18,54),(0x272034d21611882,18,55),(0x1373ac0dfabe330,18,56),(0x27f3fd9b8851152,20,49),(0x17992c6112ac2c4,20,52),(0x8b49105cc397a8,22,22),(0x1cbf6617ce953a8,22,34),(0x4681c119f80c94,22,36),(0x31e0808a3980416,22,44),(0xe8f5ce09528efe,22,46),(0xe12918f84251e6,22,53),(0x4d899304e9785c,22,55),(0x168e39f2cb4bc0c,22,57),(0x3b6a4147fcb2838,24,34),(0x442ab63d988e850,24,36),(0x6bd101ddb4f7f46,24,44),(0x119ab0e0a07f336,24,49),(0x7eefb4e350adfa,24,52),(0x1090d77337307f0,24,53),(0x17629fdafd48e1c,26,36),(0x59546042dad50e,27,52),(0x72cb6f84cd77d94,28,36),(0x5719b46ba62f666,29,44),(0x6c2d8ccb4c828a,29,45),(0x4b11c2fccfb58ce,29,49),(0x89cb960094124,29,54),(0x322a3287eb894ca,29,56),(0x17629fdafd48e1c,31,36),(0x2d1978a3cdeb566,31,44),(0x11547576c66afa0,32,36),(0x5f93eecb720cee8,33,36),(0x95ae2b8465172,34,38),(0x452afc512bfc02,34,39),(0xb3a5d81327930,34,42),(0x7e683798b7b1ea4,34,48),(0xd0ae92c95aa95c0,34,54),(0xf8a0961ec792c,36,43),(0x2ab1de1d38f8a6,36,46),(0x64bca9585e562a8,36,48),(0xcfcc8b2d8ff6c22,36,52),(0x3979ceab98ddc0a,36,57),(0x2b5605d669b916,39,55),(0x335ecde60df09a,42,55),(0x10d54e20eb5489,43,48),(0x23f1d7a2a6da55,43,55),(0x29c13efe44ae03,45,52),(0x12fe48f378c4750,48,50),(0xb70d3a94658e5a,48,55),(0x4c76270558ee5a6,48,56),(0x5e0c7d408ef2ec,49,55),(0x1b9d0302055e255,52,55),(0x15b8a37d7a81a38,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1248860acee1a78,![1,-1,4,-3,-1,0,-1,2,-1,-1,-1,2,0])]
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
theorem conclusion : AffineWireTree.Solves t3040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3040

namespace W113Vega13.C04.N3043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19962de9b1c81304bd80,0x110201000110,[.raw 2 0x35fdfd7 14 0x138013501330224080137020304]⟩,⟨2,0x802901adea5f24a8360,0x110102000110,[.raw 2 0x35dffd7 14 0x138013501330224080136020704]⟩,⟨2,0x59ac678e79218207418,0x110001001211,[.raw 2 0x35fdf75 11 0x135021937012b01261907]⟩,⟨2,0x4c06228ab1fb7d0d500,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x1e3151f37575ca28d08,0x112001000110,[.raw 2 0x35fdfd7 12 0x13801350133060137020304]⟩,⟨2,0x4b41e278f7c54b15f54,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3e511b9cac0ff9406bc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x2c509121f1053db424,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,0x6b14ef9559ab2fe016c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x422736d70c26a57ce8,0x1110210001111,[.raw 2 0x15f7f55 12 0x13802240203020008013302]⟩,⟨2,0x18176161cda454c7c64,0x1001210111001,[.raw 2 0x1f7757d 14 0x137020304013801350133022408]⟩,⟨2,0xe5d2fe856046d299a0,0x1101210001,[.raw 2 0x3f5ddfd 14 0x133020004013802240223020308]⟩,⟨2,0x519213e022300321c3c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380200040133020304]⟩,⟨2,0xdb4bc7d56e29388f18,0x1011010200110,[.raw 2 0x1d77fd7 37 0x1e3814340a330f322331322d012b142404190a181e1604151e0c551b01360130012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3043.length) := [(0x102a9650dd79a362c2d48,3,52),(0x25d5ff7f2a761269920,13,43),(0xede60d9fe9ab48d976,13,57),(0x8cccd6c772108b2e9518,14,34),(0x5163bd90b20649304a8,14,36),(0x25d58df07d0c9b01a9c,14,43),(0x500dbe40c7b1190b8102,14,57),(0x8c4501465b4735fc210,15,22),(0x1a76762980ad6b72a5b4,15,57),(0x28e14e31f0f53a5d73c,16,43),(0x647901dc95cad7adbf8,16,53),(0x15432ef7e32219877ad8,17,34),(0x37da85c86dccf7aa158,18,48),(0x52021e281b13793e73c,20,53),(0x6bc932c6509c3bff28,21,43),(0x305e79af9bde64784218,21,45),(0x4e34b689bde8b6d7576,21,57),(0x7faf53d6f5f7b350f0,22,24),(0x21586960e29b7a2325e4,22,46),(0x85dc05a304981edccd8,22,48),(0x4e4c181d14acc19d8f8,22,50),(0x227a4ca5be1a7c09ce8,22,52),(0x22d99c2da503bb0b520,24,24),(0x984f7365e4881be56e8,24,56),(0x57a41f15e2520b5bc370,25,34),(0x10cd389b8d1bf68a64b0,25,36),(0x4ba791f5c33887d71e0c,25,45),(0x440cafebad193a977baa,25,57),(0x223b5001732c90071730,26,34),(0xf03c10a7155d589c554,26,45),(0x108ccc45ec0691584b74,27,56),(0x378721a4c08f77e9858,28,34),(0x75649a6521e6a235820,29,45),(0x146800c6c888fcf5b3c4,29,48),(0x3ff1f45d0192785479c,29,52),(0x37482c9fd73d1953e73c,29,53),(0xf394c4cfef85acbf5b0,31,53),(0x9c6492fa42dbb3b634,31,56),(0xe356b08ed5c1e71d5fa8,32,34),(0x5937df3379d5af350028,32,36),(0x18607d86ddc3082ffb0,32,43),(0xcc3aadb369f752d44b0,32,45),(0x540408dd5f0b035d9c32,32,57),(0x47bccc275e7dfc5dc110,33,45),(0x5033ab60aac6033a7d8,34,38),(0x283658242b51f8ea8710,34,54),(0x6ac5639dc672063f30c,35,43),(0xd9bb1fa7cda0cecc51c,36,46),(0x1eb555e03f1ef0718880,36,49),(0x3c6e941d523a667a183c,36,52),(0xd49c8898a6c1ba094010,36,54),(0x42cc07f943f8b2d9ebe,38,45),(0x12428e4de6d973c7baa,38,57),(0xca9d5c8a172db9a9a,39,43),(0x1a51ca06a0019f29739,41,57),(0x4c873224edb85d37c4,43,43),(0x58314f270684a520a6e,43,49),(0x13d724511327d406986,43,50),(0x6fbead8c8d29db641ea,43,52),(0x50b2a24c281b8395bc4,43,54),(0x16e75c43bf887674048,43,57),(0x5279539415255081144a,44,55),(0x15ae1e37e56680731ac8,45,50),(0x396a5af0ac3097873a62,45,51),(0x7662f94c69159b71ab4,45,52),(0xa279c0c62f900d6ceba,45,54),(0x227db0cb733c1d6cef6,46,57),(0x23cb1c23d0bdce132c8,47,54),(0x198a96a53dbf3448c838,48,56),(0x111649bfc480a124a3d,49,57),(0x5466f7da2819fc0c2bc,50,50),(0xedc9f1e898dbb0447de,50,54),(0x1809255422ed47cda612,51,51),(0xae7cbde2afa2f50f056e,52,55),(0x20f2618cd86c40ec0b36,53,56),(0x7f4ecb0ec3c3d1319de4,54,54),(0x197c0717acfc58399a1c,56,56),(0x9e57d6375e4305b8600,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3043

namespace W113Vega13.C04.N3046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b17b6c3758ec181a5c,0x110201000110,[.raw 2 0x35fdfd7 14 0x138013501330224080137020304]⟩,⟨2,0x81ae32f0ed99011be8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2d49c9a71767dca1914,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x36e901ff62b5a76b60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x118fe309485c56414,0x110102000110,[.raw 2 0x35dffd7 14 0x138013501330224080136020704]⟩,⟨2,0xc99df5df227a5b630c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x233937505f08305998,0x110110200110,[.raw 2 0x35d7fd7 21 0xa3905340531052c021f021d0410020f0f11013602]⟩,⟨2,0x2307c182a3d159bfc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x1473282233c0e3f8dd4,0x1001010200110,[.raw 2 0x1f77fd7 14 0x139020c0401340131012c040308]⟩,⟨2,0xaf40a2b971ababc918,0x112101010001,[.raw 2 0x35dddfd 14 0x13b0134012d060139020c020306]⟩,⟨2,0x3c75871e4da84bdfd4,0x112101011001,[.raw 2 0x35ddd7d 12 0x13b0132012c060139020c04]⟩,⟨2,0x215e7bc8be84a3b22c,0x1002010100110,[.raw 2 0x1ff77d7 12 0x139020c04013b0132012c06]⟩,⟨2,0x6025a62aeda6af6e58,0x201101011001,[.raw 2 0x3f5dd7d 10 0x13b0201380224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3046.length) := [(0x82723cef44664f7e214,3,13),(0xbee52cc8d4a9a53940,3,43),(0x5677923138f4901107c,12,13),(0x2676aa4b260a2621c80,12,43),(0xdc84ff31fbe42b6630,13,13),(0x410585bac5f2384298,13,22),(0x327b4d9a857bd801788,13,34),(0x53b62dddc884edab3c4,13,36),(0x15574b10f35df67aac,13,44),(0x32fb2b27727d5546b34,13,45),(0xd8915910e6c5c45af6,13,58),(0x1891066bc8198c51ee4,14,53),(0x265f10e816a59bb8314,15,36),(0x1f8f3f817bfa831f810,15,53),(0x1736342059f7f0c345e,15,59),(0x1c10b2dc819b56c6dc0,16,50),(0x351c194f9ff21cc8768,18,50),(0x1a786b8b4e92aaf7674,19,59),(0x1846f8078e79d46fd40,22,24),(0x71b4d08a3db0ee03e4,22,45),(0x47b6b81bcc689ee7c34,22,46),(0x80e5fb44aaf5147598,22,50),(0x438ba265ded55168d44,23,45),(0x96181eb5876ee377ea0,24,34),(0x3133b2b94fd04747bc0,24,45),(0x14a6a89129748aa1578,24,54),(0x875f307601c7250fc0,25,34),(0x60e1e59376b1e24a3a,25,54),(0x1adf3cb53a3f2f34de8,26,36),(0x292f3a5a999cc96b02,26,59),(0x1d8f9e20f5369306e48,27,36),(0x1b1481efd7bff91a4,28,36),(0x662a65084608da49bc,28,50),(0x54c79e25bca528276b8,29,45),(0x190c639d609f2ab9140,29,53),(0x96b2720d826f1d866,29,54),(0xafb895b65e1ea162de,30,59),(0x7838594b51eeca22a0,31,59),(0xdbb085913fd698517c8,32,34),(0x4aa331f1d13e0d49920,32,36),(0xbc82acc310c851530,32,54),(0x466654740d3f3192368,33,36),(0xcd346a4a5b9b043af0,33,45),(0xcf5b9ec7c216bdf320,33,53),(0x10a3aad5ee9e01c6832,33,59),(0x13f6b7068554c6a05d8,34,43),(0xd843df647aace72b6a0,34,46),(0x4ecafbe0125686dad60,34,49),(0x229a7b160c7ddb1a56a,36,38),(0xb582e24a69431b12d0,36,41),(0x2304a205859c08c82ac,36,43),(0x61c71223a7a3acada7e,36,52),(0x987f82f656095673ac,38,45),(0x113ec4c46957897d00,38,53),(0x11c900603ff460a6b8,38,59),(0x3052ea56af676d2ab8,39,50),(0x2059af302dfd3fb864,39,53),(0x3025f03c87f5760d42,41,50),(0x1d6654d1d482d9bc82,41,59),(0xaadcdc8e847642120,42,53),(0x268a451440aeca9fdf,42,59),(0x6f1b9ed7e397f9dae,43,43),(0x14513f2ea543bab78ea,43,45),(0x3790f72a03edde6e46,43,49),(0xa9d38a95cd944e714,43,53),(0x57018aed1f264c81e9,43,54),(0x5a40fee80fb7bbd070,43,57),(0x3e3f5577e1971dfcd6,44,52),(0x60f79a12f1994a704ec,47,54),(0x7fa9b3cb983731b38cc,48,54),(0x1454c1cbb185d10b618,49,49),(0x342ad13ac4e7563f21,49,54),(0x31bf24132f1d6a3c832,50,54),(0x35a6f0d99e741092deb,51,54),(0xb87297b1e3e3a9234c,52,52),(0x1b8b5e9f831024b5b42,53,58),(0x3da33d937c6884518f4,55,55),(0x35e9fbb26f557876880,56,58),(0xe9957e140f445bab02,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3046

namespace W113Vega13.C04.N3047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,60695,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x1c96c,0x110102000110,[.raw 2 0x35dffd7 14 0x138013501330224080136020704]⟩,⟨2,59660,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1c449,0x110201000110,[.raw 2 0x35fdfd7 14 0x138013501330224080137020304]⟩,⟨2,0x51d9a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2f789,0x1001010200110,[.raw 2 0x1f77fd7 14 0x139020c0401340131012c040308]⟩,⟨2,0x1c945,0x101101010021,[.raw 2 0x375ddfd 33 0x193a0f37053114300a2d192c022b14240e1d0419041704123c033c1b013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3047.length) := [(10216,0,0),(22463,0,1),(22097,0,2),(21652,0,3),(21242,0,4),(21391,0,5),(22011,0,6),(21008,0,7),(21318,0,8),(21309,0,9),(20383,0,10),(22459,0,11),(23149,0,12),(0xb355a,0,53),(10737,1,1),(20824,1,2),(21929,1,3),(22573,1,4),(21290,1,5),(21278,1,6),(22261,1,7),(21869,1,8),(21794,1,9),(22296,1,10),(22284,1,11),(22542,1,12),(10571,2,2),(21936,2,3),(21854,2,4),(22082,2,5),(21917,2,6),(21909,2,7),(22033,2,8),(21943,2,9),(22100,2,10),(21535,2,11),(21314,2,12),(10833,3,3),(21647,3,4),(21656,3,5),(21654,3,6),(21640,3,7),(21623,3,8),(21632,3,9),(21645,3,10),(21646,3,11),(21639,3,12),(0x43a2b,3,13),(0x1ae0b2,3,24),(0x1ff76,3,43),(0x42b789,3,45),(0x51b20a,3,46),(0x4b82e,3,49),(0x25eaac,3,50),(0x5ab2e8,3,54),(0x8cd2a,3,58),(10897,4,4),(21111,4,5),(21530,4,6),(21478,4,7),(21360,4,8),(21378,4,9),(21103,4,10),(22485,4,11),(23103,4,12),(0x232192,4,34),(0x2c668f,4,45),(0x8055d,4,56),(0x2b7bab,4,58),(11160,5,5),(22139,5,6),(21446,5,7),(21824,5,8),(21827,5,9),(21538,5,10),(21041,5,11),(20673,5,12),(10899,6,6),(21826,6,7),(21882,6,8),(21925,6,9),(22138,6,10),(20942,6,11),(20391,6,12),(10664,7,7),(21449,7,8),(21486,7,9),(20957,7,10),(22217,7,11),(22655,7,12),(10810,8,8),(21636,8,9),(21333,8,10),(21602,8,11),(21604,8,12),(10841,9,9),(21370,9,10),(21626,9,11),(21629,9,12),(10175,10,10),(22330,10,11),(22912,10,12),(11004,11,11),(22178,11,12),(11230,12,12),(72705,12,43),(0x1e1c79,12,50),(0x43ac4d,12,54),(0x1365cb,12,59),(25619,13,22),(0x9da0f,13,34),(15066,13,36),(0x479b9,13,54),(0x2dc9a,16,50),(0x3e04d,16,53),(10576,18,50),(0x5642c,22,48),(0x515a2,22,53),(0x3cb4b3,24,34),(0xa232a,24,36),(0x5cb0a,24,45),(0x59488,24,56),(0x101343,26,36),(0x27f27,29,45),(28653,32,36),(0x79c85,33,36),(0x5a349,33,45),(0x1a55e8,34,48),(0x22b06c,34,49),(0x519df,34,50),(0x3f2bac,34,53),(0x116c0c,34,54),(0x1d9edf,34,59),(0x30833,36,38),(46259,36,43),(0x80632,36,46),(0x481791,36,48),(0x1c8088,36,52),(0x1bc8fd,36,53),(0x2af08,36,56),(7041,39,50),(4096,42,53),(2091,43,43),(33994,43,45),(8301,43,49),(36756,43,54),(14696,43,57),(7721,43,59),(0xef3f1,45,48),(54747,45,55),(0xe9d06,48,50),(0x1f9759,48,53),(0x10f978,48,54),(0x2129b6,48,58),(0xa1189,48,59),(0x86be4,49,50),(0x3cb38,49,54),(0x1b0756,50,54),(0x698fa,50,57),(0x71ee3,52,53),(0x3caf7,53,55),(0x1a2a08,53,56),(12594,53,57),(0x5b3cb,53,59),(0x5b0cb,54,54),(20686,54,59),(0x40b2f,56,57),(0xd501d,56,59),(0x24c78,57,58),(0x11595f,58,59),(0x101e2c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90031,![4,-1,-1,0,2,0,-2,2,1,1,4,-2,-3]),(115,![40,-9,-9,0,21,-1,-18,23,8,8,40,-16,-31]),(895,![12,22,-9,0,23,-25,-20,10,-6,-6,6,24,40]),(55551,![0,4,-1,0,-1,3,-2,1,-2,-2,-2,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t3047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3047

namespace W113Vega13.C04.N3048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x69d69a949c18cae18,0x110102000110,[.raw 2 0x35dffd7 14 0x138013501330224080136020704]⟩,⟨2,0xf64cbafe0ae1fe90c,0x110201000110,[.raw 2 0x35fdfd7 14 0x138013501330224080137020304]⟩,⟨2,0xadec9e73fafa2f082,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x546a84259850a2894,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x39e60ca57b9e4f9ca,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x196a1433fe848e5c24,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x875d55f4d10f8f74a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x192a916181fff39ae,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x5a83b15cb27545dc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x6542b3214d4128498,0x1001010200110,[.raw 2 0x1f77fd7 25 0x139020c04053a0536053505311424061c020f020d0a001413]⟩,⟨2,0x1433ce29b7f3ea89dc,0x1001010100120,[.raw 2 0x1f777df 23 0x139020c04053a0536053505301e24061d040d1e031411]⟩,⟨2,0x141f29ab352ef2de8,0x110101011021,[.raw 2 0x35ddd7d 23 0x53a0536053505301e24061d040d1e0314110139020c04]⟩,⟨2,0x3c39062c6f311f914,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380200040133020304]⟩,⟨2,0xd232d77664e233230,0x101101210001,[.raw 2 0x375ddfd 29 0x5390537053305310530052e021d021c0412020e0a001417013a020c04]⟩,⟨2,0x678f28b47379ca5c,0x1110101010021,[.raw 2 0x15dddfd 36 0x32365a3505342d322d31022b03cc2450224a1d021204104c0d03b80c02c51b0139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3048.length) := [(0x11ea0ab83ea3150200c,0,44),(0xaee99d7e7e1dde0328,3,13),(0x289720f694eb87d1b8,3,24),(0x59a4c43ad6b8e5e3b8,3,29),(0xb6fa542fb43c8f359c,3,50),(0x19353c0b5817bca82c,12,43),(0x3e87b5500b6929e754,12,48),(0x2287dd3b061a5a8984,12,56),(0xa35817f8c4e056310,13,13),(0xb5b0bce7472ced588,13,29),(0x330b877dbd861aef50,13,36),(0x72509f7dd42350b18,13,50),(0x3a8125c4e1ec4ae9c,13,53),(0x2583a6fee4e908e720,13,55),(0x46676504bfa75ff040,14,36),(0xe6d2fdab3421e717c,14,53),(0x22dc4f72fd44d55fb8,14,56),(0x1ad8e3d3282417b98,15,29),(0x1746a9888b9ec414b8,15,36),(0x3b942c858ff90af90,15,52),(0x1b21cf7b45759a8d68,15,55),(0x21d76cca2e8f1a50d4,15,56),(0x47d8d27ea9fef1eb8,18,53),(0x16e69b622ea24a24d4,18,54),(0x101363da7ed1151b60,22,24),(0x84b173d4f2a86a152,22,53),(0x2b5c11543413466ebc,22,58),(0x15a3411176170596440,24,34),(0xad2fb136f3a4a67d60,24,36),(0x7e332ba6476a7b3844,24,45),(0x2424099a0dbe677ac0,24,54),(0x5a23513215a0d1914,26,53),(0x5dec605e08c7067740,29,45),(0x583c892f6c2f81b6c,29,48),(0x42e7b89cb3b4f7f98,29,53),(0x2ec6f87fd612b5f6c,29,54),(0x7c32f19c0a10404dc,31,53),(0x71aba195fe867bd9d0,33,36),(0x9cba321caf5a37e38,34,43),(0x1dd8dfe1c9ab5e82394,34,49),(0x45f33ded7da1f056bc,34,51),(0xe2469f7df1d25e8afc,34,52),(0xf7a22a6f0e9f06a7de,34,53),(0x677fe23c28c226c2bc,35,56),(0x1250bf6467517678a4,36,38),(0xbd119343cf9513b04,36,43),(0x3b3877e99d69a28010,36,48),(0x8bd6a951f35b364d0c,36,52),(0x51fbd8ffeaa1d8a33,41,53),(0x2c7fcb588edc1636,43,43),(0x5a1946e451b82b4dc,43,45),(0x275329f80f5802cc,43,49),(0x18db8bd0ad6369422,43,50),(0x96262e8de8f33e8a,43,51),(0x13f1f5fd3ea0c1ad4,43,56),(0x19100945e28fd5104e,44,52),(0x2d9e16faf4854773a2,44,53),(0x8298231f44caccaf8,45,48),(0x7e7625cbdd815749ec,45,58),(0xfa3a2cc243b19d8aa,46,55),(0x4ff639c4c8a6ef44ae,46,56),(0xb4f2bf7ac12a9ed2c,47,54),(0xbf6b4e99dfc17c9f2,48,50),(0x10628a714bece8c4425,48,53),(0x55880e07682d22267a,49,51),(0x59622b0a68ced6196,49,56),(0x3aec2e336538de8782,50,54),(0x38816ae491ffc1ff76,51,54),(0xc5aa03dbe6032cb80,52,55),(0x19e6cc65716735cd88,52,56),(0x25a7795194e8ea4470,52,58),(0x2ebeafebd7085b3a7a,53,55),(0x4ac5359da6ec9ee532,54,56),(0x3ebaa000ecb56805b0,55,55),(0x4603a916a23ca0356,56,56),(0x30c57295927de476,56,58),(0x1e20c89a05b3b56404,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3048

namespace W113Vega13.C04.N3050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7657c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2fac1,0x110001001211,[.raw 2 0x35fdf75 11 0x135021937012b01261907]⟩,⟨2,0x30c8d,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,3219,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,69109,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,47853,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3050.length) := [(4969,0,0),(10253,0,1),(10287,0,2),(10125,0,3),(10275,0,4),(9962,0,5),(9942,0,6),(9985,0,7),(10112,0,8),(10061,0,9),(9951,0,10),(9957,0,11),(9713,0,12),(0x4643b,0,34),(0x35f717,0,45),(5185,1,1),(10318,1,2),(9630,1,3),(9594,1,4),(10157,1,5),(10215,1,6),(10074,1,7),(10191,1,8),(10152,1,9),(10178,1,10),(10238,1,11),(10168,1,12),(5095,2,2),(9450,2,3),(9757,2,4),(10222,2,5),(10275,2,6),(9964,2,7),(10276,2,8),(10168,2,9),(10092,2,10),(10271,2,11),(9872,2,12),(0x115bf5,2,34),(5044,3,3),(10599,3,4),(10230,3,5),(10235,3,6),(10024,3,7),(10314,3,8),(10210,3,9),(10030,3,10),(10197,3,11),(0x212f4,3,12),(0x5248c,3,22),(0x6c68bc,3,36),(0x185bfd,3,45),(0x207c24,3,51),(0xd6ad2,3,52),(5084,4,4),(10103,4,5),(10070,4,6),(10411,4,7),(10136,4,8),(10233,4,9),(10326,4,10),(10098,4,11),(10539,4,12),(5031,5,5),(10048,5,6),(10058,5,7),(9937,5,8),(9981,5,9),(10011,5,10),(9984,5,11),(10265,5,12),(5004,6,6),(10067,6,7),(9915,6,8),(9970,6,9),(10021,6,10),(9981,6,11),(10260,6,12),(4962,7,7),(10172,7,8),(10094,7,9),(9946,7,10),(10087,7,11),(9588,7,12),(0x39c29,7,50),(5029,8,8),(10094,8,9),(10115,8,10),(9968,8,11),(10052,8,12),(5047,9,9),(10060,9,10),(10007,9,11),(9908,9,12),(4973,10,10),(10016,10,11),(9712,10,12),(4976,11,11),(10133,11,12),(4680,12,12),(0x18bfeb,12,34),(0x3e821,12,43),(0x90f79a,12,50),(40518,12,56),(0x6feb8,13,57),(0x51269,14,50),(0x24309b,15,34),(379,18,43),(33854,22,22),(0x2be24,22,24),(0x45ac5,22,29),(0x23399d,22,36),(0x110591,22,45),(15393,22,48),(0x11ab41,22,53),(0xc0f6f,23,34),(0x23fef5,24,34),(18581,24,43),(0xaaafc,24,45),(0x1894f,24,50),(0x2b670,24,54),(0xf16b8,24,56),(0x22aec,24,57),(0x3e0c2,25,57),(0x65c85,26,34),(0x183b96,29,36),(0x77e92,29,44),(0x130a77,29,45),(53501,29,52),(59203,29,55),(0x34fa4,34,43),(81841,34,46),(0xb0296,34,48),(0x35ac69,34,52),(0x2f241c,34,54),(0x3a9145,36,36),(0x291ab2,36,45),(0x2f5dc5,36,53),(11443,37,43),(3064,42,43),(16372,43,49),(47024,43,51),(27293,43,52),(28324,43,54),(914,43,55),(4383,43,57),(0xa33a1,45,52),(0x2096d,45,53),(0x2af60c,45,56),(0x16aac8,46,57),(0x31f27,48,49),(64437,48,50),(0x1bd447,48,51),(0x1c6175,48,53),(35194,48,56),(0x421eb0,48,57),(0x110589,49,50),(0x2a901,49,57),(11713,50,54),(0x1be6e,50,55),(0x1de57,51,53),(0x5826d,51,56),(0xc5c7c,51,57),(0x369bf2,52,56),(0x9ffe5,52,57),(0xcdcd2,53,53),(0x10b97c,54,54),(0x1e9fdb,54,57),(0x76b10,55,56),(85788,55,57),(0xda533,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25603,![0,2,-2,1,4,-1,-1,1,-2,-2,0,0,1]),(1134,![28,3,12,18,10,-28,-28,23,30,24,20,-4,-40]),(0x78115,![4,1,-1,-1,0,0,0,-1,0,0,-1,0,1]),(5718,![8,0,15,23,-20,-8,-8,18,-7,2,13,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t3050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3050

namespace W113Vega13.C04.N3052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1cee5f5e0d29d94ce07776c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x7f83f3464e283c168ef7c8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224020c020308012c02]⟩,⟨2,0xe8a2b31b06c18b3b9c9134,0x1102110000,[.raw 2 0x3f5f5ff 10 0x133020135020c020706]⟩,⟨2,0x226881331b43ba5fb805f80,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13a022d312d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,0x15b5370f7b42d59287ed0d0,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201390224020c020308]⟩,⟨2,0x105d3bfd9583f96102d380c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xf5e17806a77df60fc33530,0x1101210000,[.raw 2 0x3f5ddff 12 0x1330201350222020c020708]⟩,⟨2,0x157fa61d4ad5532f76d2e94,0x110101001211,[.raw 2 0x35ddf75 29 0x1e13a02ac3532320b2b012a018c1f6e1d0a14781204f1130139020c04]⟩,⟨2,0x454ce6e04b13cc57e7f9ba,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xb41126cdc301cbc691990a,0x110012001111,[.raw 2 0x35f7f55 10 0x1350207040133020c04]⟩,⟨2,0x7aea72a469d97960046282,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x1a8018f702897a45501ea,0x1110012001111,[.raw 2 0x15f7f55 10 0x135020c020706013302]⟩,⟨2,0x2254ccd81b99a75b4483c8,0x110101021011,[.raw 2 0x35ddf75 36 0x32382d3514321430142d012b01aa242822261d0210020f240d028e0301a01b0139020c04]⟩,⟨2,0x90262431a9eb34ead8686c,0x1110010201110,[.raw 2 0x15f7f57 20 0x1390135012d02240222040c02030e0133020004]⟩,⟨2,0x1621fb10f3b0e49318c0cb0,0x1001010120100,[.raw 2 0x1f777df 36 0x139020c0432382d3514321430142d012b01aa242822261d0210020f240d028e0301a01b]⟩,⟨2,0x77581be1b8475f184d06a4,0x1011010200111,[.raw 2 0x1d77fd5 38 0x5bc39068734222b1f2a412903261e1c1e1b3c1a09d8161e151e0f02b60e1eee1b0131020304]⟩,⟨2,0xa314203a7e389109cf944c,0x101001210011,[.raw 2 0x377ddf5 25 0x2d312d2c022b50230e1d041c121a02131012020d5a15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3052.length) := [(0xe14b999db982401e8529340,3,13),(0x98cbc89d6bd26724187ef0c,3,50),(0x654e7fe3815ef9589435768,3,52),(0xed6c7c8439ea593441b2248,12,13),(0x25b9002cdaab44682c49074,12,43),(0x9a0d2bd35984f64ba91548,13,13),(0x11f8dd79e1ed1c34321168,14,43),(0x27b5a8d23803a8d87e038d4,14,44),(0x2af7f75779a5d141dae238c,14,53),(0x8e4e4f2e0fcfc405ca12728,15,34),(0xa1b89ff5f2000b126aecd0,16,29),(0x798023dcf7500e711813f4,16,48),(0x21890e1f4d439ede92bc9a8,17,34),(0x18cc6119c6b753a0f72ffe8,18,18),(0x5adda1fcbea379d31398b4,18,43),(0x9610137b3c7efc320a0921c,18,49),(0x41a3f754353c0a269cc0098,18,54),(0x39dea6f95e08f6e69d0268,18,55),(0x1f2c2b4797cbca6254b41c,19,43),(0x2040418ab74e2e05784f8fc,20,48),(0x3257c56f53ead214bd20ebc,20,53),(0x23cb104f057b2f763c47c24,20,56),(0x9bd5d813b5e608bf4bdd10,20,57),(0x21c2520d74dc226272e2690,22,24),(0x767fb8240ea26d8bc8d490,22,48),(0x144921284b0c99840441b70,24,45),(0x2a21c66b7e5d2cd189d812c,24,58),(0x247d8c3a2ee22bde056238,25,43),(0x257f430c8a2368f4a7a13f0,25,55),(0x7642f4dc99bdd8fb63c0ac0,26,34),(0x2259f7fc0cb7ad0ba448c92,27,45),(0xf0e88495996243d7b46300,28,34),(0xf933e94af7b21599976f70,29,29),(0x187569f21d63d53f8f13880,29,34),(0x32d12e02d474862ddac26a8,29,36),(0x3529f8b592d721767531e64,29,45),(0x1cdf289eeaa0c4b2fa12064,29,53),(0x8631c864c8f551852cba260,29,56),(0x35bc7d80298c3463458ba74,29,58),(0x751aaa3479f9b0ef44c6784,31,53),(0x24d6bd78d163d77370faa10,32,36),(0x3b4195f63e8c53d8ee7a,32,45),(0x641c47c0af44bb6331a6190,33,34),(0x47edaffc4ca32337077dc84,33,45),(0x8082e051489a760911250,34,38),(0x3525e9d2531cb0c6881708,34,41),(0x932b428f0b5254c2aa1b94,34,43),(0x191e3fe5332abf2db748c520,36,52),(0x131f6a932255ba53038c6b54,36,57),(0xe2f31efe49cbab6acb5a6,38,45),(0xc93398ff89ab912c437c2b,40,45),(0x5d3c761375356456f3478,42,43),(0x3583c7fd0012f11f69dc04,42,53),(0x22f955f5253b6aee65dde6,42,55),(0x792374e6449595c05c9a4,42,56),(0x1b7d0596f4c3f5d9009f6,43,43),(0x501131063636f6b1aacd25,43,45),(0x7b2ebcaf563997ef78c120,43,49),(0x134a54726312a859a81e70,43,54),(0xe77d345304741cf3971ba,43,55),(0x79d5585e1d775940fe7908,43,57),(0x2970d85d5624a0505bb86a0,44,44),(0xe38d3a575d90370f9ea15ba,44,55),(0x67426d677ade242514fb687,45,51),(0x6e0c15408a8c461cbd95865,45,57),(0x658f1b3f108b59277412b8,48,50),(0x1e62ce97e9411a68b8b4512,50,58),(0x3c3d916724b81ed71c03776,51,51),(0x2f9a7810c079d373c5357d4,51,56),(0x7734749fadbea39f09671c4,51,58),(0x1a428f1cd3461d2716f5d94,53,55),(0x6604a2e49befeb833a406ba,54,55),(0x42793d2ba24d4e82067f022,55,57),(0x4e8c70de8a5de7b0d1243fc,57,58),(0xc3b40a1c227fbb714355d4c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3052

namespace W113Vega13.C04.N3053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xade5b98d55cd2db7f4,0x111001020011,[.raw 2 0x357dff5 29 0x53a053905360a350532052d0a22061d040d191301390224020c020308]⟩,⟨2,0x2d39d35a11e103406a,0x101001010021,[.raw 2 0x377ddfd 25 0x13a021e32192d012b3224021f02190a170a1602140c103c15]⟩,⟨2,0x21fcf8bb8e0f1d9bac,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201390224020c020308]⟩,⟨2,0x69b7b1701754870e08,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x49dd5aea2a88facf4,0x110001001211,[.raw 2 0x35fdf75 11 0x135021937012b01261907]⟩,⟨2,0x224d4e674a44b619ba,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0x49eec286fb562ef0b0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c040135020704]⟩,⟨2,0x1d8ea5ad0e6e9ab3ce,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x2471f8830ab708ade,0x110101001211,[.raw 2 0x35ddf75 21 0xa350a24011d011b0118011401120a0f0139020c04]⟩,⟨2,0x2b75db2e3bfe776662,0x1110012000110,[.raw 2 0x15f7fd7 14 0x1390135012d0224040c0a012802]⟩,⟨2,0x1dbfd3f8b403093b0e,0x1000110121100,[.raw 2 0x1fd775f 29 0x1390224020c020308053a053905360a350532052d0a22061d040d1913]⟩,⟨2,0xbf19a88342c3fbf6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xf47d26bce6ea9bf18,0x1101210001,[.raw 2 0x3f5ddfd 20 0x13302000401390135012d02240222040c02030e]⟩,⟨2,0x7aa2ad569024f9b1b2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1390224020c020308012c02]⟩,⟨2,0x1be5a01532bd695b78,0x1010110101120,[.raw 2 0x1dd775f 25 0x1e32192d012b3224021f02190a170a1602140c103c15013a02]⟩,⟨2,0x7b484d8d14ec14bba,0x100101211001,[.raw 2 0x37ddd7d 34 0x138020b0432392d3719344b32283101912d062b37250a220219421601be0c01e119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3053.length) := [(0x498f2e4793b904f69d8,3,3),(0x51a613924f0ce952c,3,13),(0x4f2b14a63b962e5700,3,22),(0x5c7eff2f822de5dfe4,9,43),(0x581bbae0604dd970260,12,13),(0x7379fda66690ac0818,12,16),(0x704835357ee940f46c,12,43),(0x21383b05b6671cb06c,13,29),(0x25543a8fa9c1f56ed8,13,34),(0x9e9a21503239f27d42,13,55),(0x5e57833e4651c4f848,14,14),(0xcf564b2ce3b07c57e,14,43),(0x2935b3a9f38f1053f8,14,45),(0x14f80dca730c95c8a6,14,55),(0x4a83abac963b66fc4,14,57),(0x88c1d9cc49f02926d0,15,36),(0x357f6a6d57a0aa52ec,15,48),(0x180599073e4c81fedd4,15,53),(0xc5e7e9fe37416d5808,15,55),(0x2b5cf158cd6d31470c,16,34),(0x4b53f9f4ca9e8c6fe4,16,48),(0x955498b7d2f649132c,18,34),(0xeb5de81e20cf7b058,18,43),(0xd9c0cfb50dd77dcfbc,18,50),(0x4bcf47059c5eb8b8fe,18,51),(0x1d18a1c8824bd498e80,18,54),(0x11d3c65b1f48a85dd10,18,56),(0x18ccb9ef4877d69be18,19,34),(0xbf7699dd33597fd20,20,36),(0x50ad637ff3869cc36,20,43),(0x113ffa2c221ab74c430,20,51),(0x617303a5481f32b01a,20,53),(0xc8bd4d5af0e1f945e2,20,56),(0x6682f66074f3b4ea8c,22,22),(0x2389e71da8bfb33234,22,29),(0x1a33373b34dc169874,22,31),(0x8c94909db45e3a7b6a,22,44),(0xc8f0997aae915f0a38,22,45),(0x7a6828e27e74615680,22,56),(0x2e05e52aa87a3b381c,24,36),(0x62df60ba7b3857ad44,24,55),(0x3a0f11fc965fa6be2a,24,56),(0x2cf4318badafaa619b4,27,36),(0xb922d8efc11f34dd54,28,36),(0xa1245baf0bd824624c,28,45),(0x2cf47967776924bfa70,29,34),(0x567a39c325fe22722,29,43),(0x31436aafae32aded2f2,29,45),(0x1487a25c3121f55de16,29,50),(0x1e0236b253b5d50c746,29,53),(0x221ce87af2fab78c7c,29,54),(0x34ec2a9f71142619622,29,56),(0x1575d167c2c2ef274a0,29,58),(0xf80f79b878a0aea2f6,31,53),(0x879ee973732a82a5c0,33,34),(0x273d911bf4afa1fdc6,34,39),(0xdf3658cd49512eade,34,41),(0x17285c4c183fe795656,34,47),(0x3683e0fd8d625b5054e,34,50),(0x11edbdf5fd4a8b1c76,36,38),(0x2641d254c2fc11c2d58,36,48),(0x83b603da7bdaef62e4,36,52),(0x1eb7c5b8bd0dab718b,41,53),(0x7c8df00299368e7f7,42,45),(0x2f4711786456e15ef,43,48),(0x3a4c5f2c402999e18,43,53),(0x5c35b6a1267514332e,44,44),(0x884b1733fa4a95c023,45,45),(0x9c4cb4ee3d176c5b2a,45,51),(0x20096500ae3d4cbb5f,45,52),(0x10ad9da083fac70fe3c,45,53),(0x1cdc7153c6ab15a42b4,45,54),(0x114dd0cf484e6330f09,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3053

namespace W113Vega13.C04.N3056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4fc38,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,29593,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,17976,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,5813,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,0x32a7a,0x10210101100,[.raw 2 0x3df775f 25 0x137020f361435012b021f081d0a12080d280c1e031e002815]⟩,⟨2,0x19a4e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,96047,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b072a012602ac23018216320e0a0d04f11501310203020006]⟩,⟨2,4387,0x1011010201110,[.raw 2 0x1d77f57 23 0x1932192f322d012b01260a1a1e160a1064110131020004]⟩,⟨2,46165,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060133020304]⟩,⟨2,29439,0x1001210110001,[.raw 2 0x1f775fd 14 0x13502000401360132012c020308]⟩,⟨2,42582,0x110201001110,[.raw 2 0x35fdf57 14 0x1360132012c0203080135020004]⟩,⟨2,73845,0x110021001111,[.raw 2 0x35fdf55 8 0x12e020304013502]⟩,⟨2,5165,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,9755,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3056.length) := [(0x2f1f0,0,0),(4887,0,1),(4637,0,2),(5158,0,3),(4574,0,4),(4689,0,5),(6006,0,6),(5727,0,7),(5328,0,8),(5966,0,9),(4818,0,10),(5479,0,11),(0x720ba6,0,12),(0x4923c,0,13),(0x33915b,0,34),(0x269faa,0,35),(0x72e23,0,44),(0x31808c,0,54),(2567,1,1),(5174,1,2),(5167,1,3),(4975,1,4),(5355,1,5),(5134,1,6),(5594,1,7),(4905,1,8),(5253,1,9),(5023,1,10),(5138,1,11),(5339,1,12),(2663,2,2),(5187,2,3),(4961,2,4),(4705,2,5),(5044,2,6),(5535,2,7),(5225,2,8),(5491,2,9),(5585,2,10),(5382,2,11),(5254,2,12),(2574,3,3),(5192,3,4),(5130,3,5),(5211,3,6),(5149,3,7),(5187,3,8),(5149,3,9),(5190,3,10),(5205,3,11),(5173,3,12),(0x1388a3,3,15),(0x1a8de,3,19),(50039,3,25),(0xa3aaf,3,27),(0xbc622,3,33),(64498,3,38),(86754,3,43),(0x7fc53,3,50),(0xfc9fb,3,51),(0xbc99b,3,52),(0x4c875,3,53),(2446,4,4),(4825,4,5),(5511,4,6),(5365,4,7),(5393,4,8),(5422,4,9),(5244,4,10),(5491,4,11),(4576,4,12),(2877,5,5),(6130,5,6),(4841,5,7),(5070,5,8),(5101,5,9),(4096,5,10),(4455,5,11),(4630,5,12),(2324,6,6),(5561,6,7),(4742,6,8),(4793,6,9),(5149,6,10),(4098,6,11),(5514,6,12),(1840,7,7),(5532,7,8),(4852,7,9),(4803,7,10),(5864,7,11),(5295,7,12),(2506,8,8),(5213,8,9),(5361,8,10),(5688,8,11),(5759,8,12),(2369,9,9),(5387,9,10),(5708,9,11),(5167,9,12),(0x20317,9,54),(2645,10,10),(7197,10,11),(5998,10,12),(2046,11,11),(5011,11,12),(1367,12,12),(0xa532a,12,13),(0x19498,12,14),(0x45140,12,43),(0x6b23a,12,48),(0x46748,13,36),(0x47151,13,44),(0xd3967,14,36),(0x3b09f,14,54),(0x2e8b8,18,18),(24991,18,43),(0x53416,22,24),(17826,22,43),(0x2abf1,22,46),(0xd01f4,22,48),(0xe3234,24,34),(0x12841d,24,35),(0xa8166,24,36),(40240,24,45),(0x3f2eb,24,54),(56568,24,55),(0x308dd,25,48),(1611,29,33),(22306,29,43),(31698,29,50),(0x3c115,32,36),(0xb32c7,33,34),(0x1e489,33,45),(43141,34,43),(0x26aac,35,36),(0x1aeb6,35,43),(0x3f7b8,35,48),(0x4f68c,35,54),(0x248e6,36,40),(0x18f06,36,43),(0xa9ca2,36,48),(0x1d6707,36,50),(0xb5a03,36,51),(0x56b5a,40,54),(0x1b8a7,43,45),(3812,43,49),(9569,43,50),(71935,43,54),(0x8c182,45,46),(0x96ab8,45,50),(0x1279df,46,55),(0x1f4a47,48,49),(0xcf3e8,48,54),(0xc00c5,50,53),(0x649d8,50,54),(0xd4e20,51,53),(0xd1f1e,52,54),(0x3a8ba,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c966,![0,0,2,0,0,-4,-2,0,1,1,4,3,1]),(273,![0,3,-16,0,-5,39,21,-4,-13,-11,-40,-34,-8]),(355,![9,-14,6,0,-9,18,-13,40,-25,-23,-7,35,-25]),(15,![17,1,7,0,12,6,-1,-23,-9,-12,-24,30,40]),(575,![27,11,10,0,-3,-4,11,-34,13,-16,1,11,-40]),(1888,![40,4,8,0,17,15,-31,6,-5,-12,23,-32,9])]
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
theorem conclusion : AffineWireTree.Solves t3056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3056

namespace W113Vega13.C04.N3060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,6996,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,40325,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,29116,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x32a48,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,41361,0x110201000110,[.raw 2 0x35fdfd7 14 0x1360132012c0601350203020006]⟩,⟨2,52475,0x1000110121100,[.raw 2 0x1fd775f 12 0x139022404013a0134012d06]⟩,⟨2,0x1c3f5,0x110101000210,[.raw 2 0x35ddff7 12 0x1360132012c060139020004]⟩,⟨2,35150,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,72177,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,85258,0x101001011021,[.raw 2 0x377dd7d 31 0x13a020a3623350f341432052e232d012b64240a230c16081508100a0c4b1b]⟩,⟨2,27943,0x1110010201111,[.raw 2 0x15f7f55 12 0x13802240223020308013302]⟩,⟨2,62524,0x111001020011,[.raw 2 0x357dff5 12 0x13a0134012d060139022404]⟩,⟨2,24727,0x1010110100120,[.raw 2 0x1dd77df 31 0xa3623350f341432052e232d012b64240a230c16081508100a0c4b1b013a02]⟩,⟨2,38649,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020133020304]⟩,⟨2,17104,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,22489,0x100101211000,[.raw 2 0x37ddd7f 34 0x1310203040196391938193501af3401af2c072b062a06293222018c16141504bf17]⟩,⟨2,46530,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b062a0129012602ac230182163c0e04f11501310203020006]⟩,⟨2,38273,0x1011010200111,[.raw 2 0x1d77fd5 34 0x196391938193501af3401af2c072b062a06293222018c16141504bf170131020304]⟩,⟨2,35769,0x100101211001,[.raw 2 0x37ddd7d 35 0x131020302000602ac3502ac3202ac2d0d2b062a0129012602ac230182163c0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3060.length) := [(6120,0,0),(10568,0,1),(8558,0,2),(9114,0,3),(9690,0,4),(8996,0,5),(10121,0,6),(10312,0,7),(9814,0,8),(9975,0,9),(10668,0,10),(10122,0,11),(8538,0,12),(0x14a94a,0,34),(0x95896,0,45),(0x1b9157,0,50),(89870,0,53),(5778,1,1),(8592,1,2),(9654,1,3),(10260,1,4),(8294,1,5),(10053,1,6),(9852,1,7),(10018,1,8),(9837,1,9),(11824,1,10),(8830,1,11),(10190,1,12),(5757,2,2),(9808,2,3),(8812,2,4),(10461,2,5),(9191,2,6),(10778,2,7),(9775,2,8),(9313,2,9),(9304,2,10),(9934,2,11),(10316,2,12),(5658,3,3),(9988,3,4),(9661,3,5),(9825,3,6),(10246,3,7),(8696,3,8),(10186,3,9),(9208,3,10),(10124,3,11),(10740,3,12),(0x32314,3,15),(74538,3,34),(24056,3,43),(0x4151b0,3,49),(0xb9089,3,50),(54712,3,53),(5535,4,4),(9808,4,5),(10237,4,6),(8122,4,7),(9880,4,8),(10021,4,9),(9780,4,10),(9478,4,11),(9594,4,12),(5534,5,5),(9549,5,6),(9569,5,7),(9689,5,8),(9837,5,9),(8150,5,10),(10358,5,11),(9679,5,12),(5028,6,6),(9363,6,7),(9846,6,8),(9833,6,9),(10073,6,10),(9837,6,11),(9631,6,12),(5691,7,7),(9177,7,8),(9815,7,9),(9312,7,10),(10368,7,11),(9714,7,12),(5290,8,8),(9463,8,9),(10378,8,10),(9330,8,11),(9495,8,12),(5081,9,9),(9299,9,10),(9929,9,11),(9879,9,12),(6074,10,10),(9034,10,11),(9630,10,12),(5276,11,11),(9308,11,12),(5239,12,12),(92298,12,43),(0x26c0a,12,58),(0x138b1c,14,36),(13347,18,43),(46615,21,36),(0x22d71,22,36),(25554,22,43),(83904,22,48),(0x3d3d3,22,50),(0x316d7,22,53),(29612,23,34),(0x777e9,29,35),(17440,29,45),(82892,32,36),(0x1f48b,33,45),(0x987a6,34,40),(8128,34,43),(0x1312e5,34,46),(0x200ae3,34,50),(0x13e7ab,34,57),(0xb5521,34,58),(0x78335,35,48),(0xfd53b,35,50),(0xd6093,35,53),(0x1c7ea,35,54),(0xd47b4,35,56),(0x10b9fc,36,40),(11030,36,42),(0x7187b,36,46),(0x384956,36,48),(0x142577,36,49),(0x12fc8d,36,51),(0x1d5fc9,36,52),(0x39d4e,36,54),(0x112b6e,36,57),(63066,43,45),(3863,43,54),(0xab5e9,45,46),(0x39143,45,51),(0xc195b,45,52),(0x1c450,45,58),(0xa09a6,46,54),(0x41dd5,49,50),(0x6247a,49,51),(0x779ca,50,54),(0x3a472,52,54),(5963,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(193,![4,40,-34,0,25,-23,9,-23,7,7,32,-28,6]),(444,![12,-2,6,20,23,-33,-7,13,-15,-15,14,40,22]),(21456,![2,0,0,0,-1,1,-1,1,0,0,4,0,-4]),(51,![5,26,28,14,-8,-4,-5,-40,-8,-8,-11,10,-17]),(30,![3,-35,-39,19,40,20,26,-32,2,2,-15,28,-33]),(1218,![40,-2,1,-24,8,1,-6,-5,1,1,-11,0,4]),(45564,![0,1,4,1,-3,0,-3,2,0,-3,1,3,-4]),(1116,![19,5,3,8,23,7,-1,-40,-17,-1,-18,20,-13]),(683,![35,3,-17,-40,-2,-1,4,-1,19,-1,14,-4,-26]),(271,![34,1,-25,19,-9,-3,-1,40,-27,25,-20,13,-2]),(334,![12,0,30,-1,-3,-6,-7,-16,-17,-15,-26,40,29]),(3279,![30,29,3,10,-12,-37,4,15,-7,-13,40,12,-6]),(2402,![16,-6,-40,15,31,-11,19,-12,-6,15,-6,14,14]),(0x1ac55,![3,-2,1,4,0,2,-3,3,-1,1,0,-2,3]),(902,![21,2,-4,-40,1,0,-4,3,-4,11,1,-12,15])]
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
theorem conclusion : AffineWireTree.Solves t3060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3060

namespace W113Vega13.C04.N3061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x288bb4287eb85e298,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xb243222d6c5ce5ce4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x61d7e441e37853514,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x32a1fa9376da7708c,0x2010110101100,[.raw 2 0x3dd775f 8 0x13a020304013702]⟩,⟨2,0x936a024d5cf6b5fec,0x110201000110,[.raw 2 0x35fdfd7 14 0x1360132012c0601350203020006]⟩,⟨2,0x1f2cd9aea96ec634,0x1001010111201,[.raw 2 0x1f7757d 12 0x13902000401360132012c06]⟩,⟨2,0xcb28fd5225328214,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13802240223060133020304]⟩,⟨2,0x236f5c506ec2cafe4,0x1110010201111,[.raw 2 0x15f7f55 12 0x13802240223020308013302]⟩,⟨2,0x25d82bb1d844e1df0,0x210110100100,[.raw 2 0x3dd77df 12 0x13a0130012c060137020304]⟩,⟨2,0x19f7772dd455ecf68,0x210110101100,[.raw 2 0x3dd775f 12 0x13a0130012c020308013702]⟩,⟨2,0x3972db006b9aabd02,0x101201010011,[.raw 2 0x377ddf5 27 0x5370a3605350530052c061d021a02170a030a001415013a020304]⟩,⟨2,0x4e8f9d185689b0bfa,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702013a020304]⟩,⟨2,0x109965f7c19947f96,0x101201011011,[.raw 2 0x377dd75 25 0x5370a3605350530052c061d021a021732030a001415013a02]⟩,⟨2,0x105432f27b74eb9e,0x2101110000,[.raw 2 0x3fdd5ff 8 0x133020138020304]⟩,⟨2,0x68edc28288a376f8,0x2101111000,[.raw 2 0x3fdd57f 8 0x133020304013802]⟩,⟨2,0x4901886adca1d96e8,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302013802240223020308]⟩,⟨2,0x180e4dca7b781fba,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,0xecc75260f464090c,0x110101000210,[.raw 2 0x35ddff7 12 0x1360132012c060139020004]⟩,⟨2,0x537335c92ed062bae,0x1211010001111,[.raw 2 0x1d77f55 8 0x138020304013102]⟩,⟨2,0x3d675707138f2624,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13a01370133012f0209012e020304]⟩,⟨2,0x207718abc6074e6de,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x25788adab493a4896,0x110101000211,[.raw 2 0x35ddff5 12 0x1360132012c020008013902]⟩,⟨2,0x2310add33defc3cdc,0x1011010200110,[.raw 2 0x1d77fd7 46 0x9b03a07843704d83501963402ac3303c2320bdc2d5b2b1f29372604d82304d82208c2161ca91b01310203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3061.length) := [(0x22f327ef9626927ae0,0,16),(0x1743b41b32aaf594,0,18),(0x2755fb12bc816a680,0,19),(0xf706c295cf8890f70,0,22),(0x8b7daa97593b87ae8,0,31),(0x3062ba5e46caffa54,0,42),(0xb7371f10d596f28d4,3,32),(0xf0142154b47106954,3,38),(0x7f7a3834b0b5aad8e,3,41),(0xbc9250ead7fcf41c6,3,43),(0x288a12eb4a912137e8,7,58),(0xca2b49bcddef7f732,12,43),(0x267306d7bf111a32b6,12,57),(0x41c5b0246b045b388,13,58),(0x2ab023abb439c069c,14,36),(0x773d1fcbb32c5ef40,18,49),(0xdc0f3e34118145c68,22,36),(0x7f0eda7f5df68afb6,22,40),(0x147086e79e3181096,22,43),(0x1885f28176a81295ea,22,48),(0x81ff58436d7e3538c,22,53),(0x37f95ed5b5f9ebca2,23,54),(0xc74452025b99fdbb0,24,35),(0x8ebae17661f465462,24,58),(0x1ca797dbc6661ba62,25,54),(0xffb32d675ca4a9c4,28,43),(0x46533902ad6de2e88,29,35),(0x14cc234b34e2fb26fe,29,46),(0x6239b477250c1c72,29,48),(0x2001819c6820681718,32,34),(0x5daffa0cb6f9be6878,32,36),(0x208fb8a06a6c3ffcc,32,45),(0x29543ee1cdbe4b0a8,33,34),(0x53a1252c9d6325d4a,34,43),(0x500a67d1c9ccc25b12,34,46),(0x3eb82956862bcc0d80,34,48),(0x27f91032bf8a3f7822,34,52),(0x47c5ecd0ef142e2d3a,34,57),(0x20e5ca3f7fc779d90,35,43),(0x109336503f738efe7c,35,48),(0x19ac61ca4852e99ea4,35,53),(0xaa544ad0fe5910014,36,46),(0x313286ac4d8356cb26,36,48),(0x484592420fdde5a1ec,36,52),(0x113b8e39ff88add521,40,49),(0x182f937a21b85c7cd,43,44),(0x3a682cbc4f0c31eba,43,45),(0x2ff658a1bb7dcf18,43,50),(0x6464757e9e38afe09,43,54),(0x31de28af137fffd64,43,58),(0x89f557864482f6b52,44,44),(0x1d1bcc89699e2e54a,44,46),(0x1af39e1fbaad2e0273,45,45),(0x3b770da8a6dc0dedb4,45,46),(0x27970384f3b6847cb3,45,50),(0x103ebeafd2e0b54ba2,45,52),(0xe19821e4bee6cf483,45,58),(0x1f8a7e89d52dd9ae9,46,58),(0x34a808b5d73563ff22,48,49),(0x6138018e15d09fe8e,48,50),(0xdf52bb6a3c43772ea,48,55),(0x1d5eff3f7c0a057c92,49,54),(0xc3e33e1b6a7254f46,50,50),(0xc3e33e1b6a7254f46,50,53),(0x3f479e6592a1b1c830,51,51),(0x1c3a6d49bb5910f5be,53,58),(0x389fc34e2087f4021d,55,55),(0xd04e07e0557db2f73,57,58),(0xc3a6cd428a91f6c7f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3061

namespace W113Vega13.C04.N3062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xde8ffd2760185f178d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1b4c2fe4a5aad98acc6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x4cee9c476b541d84eb2,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020135020304]⟩,⟨2,0x7a9b24abf53b8d5b314,0x110201000110,[.raw 2 0x35fdfd7 15 0x1939012b0126190701350203020006]⟩,⟨2,0x202520276481e7069e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020133020304]⟩,⟨2,0x1d168d781db87088540,0x100100211100,[.raw 2 0x37dfd5f 27 0x130021e390f32142d0a2514230a1908170c160815020d0a0c4117]⟩,⟨2,0x142709774b7f5b189ac,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,0x4e8522bdd38e36ede50,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x4650ce679267b756712,0x110201000011,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x20f64bac0322defb6a2,0x110101000021,[.raw 2 0x35ddffd 30 0x1390204a62f048d2d162b02260a1e0a1d03cc1a0a1001d20f0a0d08e515]⟩,⟨2,0x1e89d8fe4f89e6ecf4,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02013202]⟩,⟨2,0x4ca95eae007a890082e,0x110101001021,[.raw 2 0x35ddf7d 25 0x13902030402ac35192b07290d2602ac2301821a3c0d04f10f]⟩,⟨2,0x2861175ce88281a9ea8,0x1001210111000,[.raw 2 0x1f7757f 29 0x135020304019639019636019634062b012a0a213c1f3c1c3c0e03db13]⟩,⟨2,0x2a282a51cc56dd1ecbe,0x2101111000,[.raw 2 0x3fdd57f 8 0x133020304013802]⟩,⟨2,0x13bd242181f19e49ae4,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1330201380224020306]⟩,⟨2,0x532d505e1c07ff3b8,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13502012e020304]⟩,⟨2,0x113cfe3deac127d9fd0,0x1001210110000,[.raw 2 0x1f775ff 25 0x135020a3905360532053005280221021f0216040e14031415]⟩,⟨2,0x17e85acddfb1ae69224,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b072a012602ac23018216320e0a0d04f11501310203020006]⟩,⟨2,0x2100f61241a61b7520a,0x1011010200111,[.raw 2 0x1d77fd5 39 0x1af3801af3502c53402c52c0d2b062a0629062602de223c1a028416018c150aad190131020304]⟩,⟨2,0xfaa73e8b7e633996,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0x7dec421e537738f8e0,0x1001010110120,[.raw 2 0x1f775df 25 0x2ac35192b07290d2602ac2301821a3c0d04f10f0139020304]⟩,⟨2,0x16ea878a96ea18fe05c,0x101211000011,[.raw 2 0x3775ff5 14 0x1360135012c020302000a013202]⟩,⟨2,0xbeefcb5fbfb6dc6e64,0x1010200111100,[.raw 2 0x1dff55f 14 0x1320201360135012c020302000a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3062.length) := [(0x22434dbaa60954b59d4,3,13),(0x438bfc20103442af1d0c,3,33),(0x6f39ff6366e7224eba2,3,38),(0x5cb9d3dc53a85a9866c,12,43),(0x8faf12f8f34d188c010,13,13),(0x127489a765e1ca6b980,13,22),(0x9ca74b6f58c51c38a3e,13,45),(0xec2e804b28e2270b838,14,54),(0x544a0b82ac4595a716c,14,56),(0x18c4dc77932dec939e8,15,33),(0x24e27b2224e593ea9c4,15,48),(0x33a0729563c711f10fa,15,50),(0x4651b4cc43473db3e6c,16,52),(0x1576377afec46c63016,17,48),(0x814d281f596f4c7f2e4,18,48),(0x4a23d5cab836515bc40,18,55),(0x75412b9f1f71fb8bb42,20,50),(0x4fb4f53608c181eb040,22,24),(0x4bf902c6ef3f5e9e580,22,26),(0x46c803f46c57c417960,22,29),(0x19dfd552c7d73cffefc,22,31),(0xfefcc4518956c5eadc8,22,44),(0x6678aa2914f8f76d8e6,22,46),(0x296946c2ce531bbde8,23,28),(0xfa76bb7349fa8e976c6,23,45),(0xf11a8736358a9dee8,23,50),(0xa510b0aa79af579ca72,23,57),(0x6d2a3b04ab2bd82cf70,24,45),(0x4151ad5742684c01004,25,29),(0x185528523fab8d001da,25,45),(0xe03cb8cf1cf3dd8d840,25,50),(0x637d894a008e24cc56c,26,34),(0x131fa4a0ff978a322064,26,35),(0xc91a2bfdc49e36ce94,26,57),(0xa23f958cff278f31758,28,36),(0xe59ff655f69778dfc54,28,49),(0x25fc9a7f3208e439a2,28,53),(0x5d8307d8e6103d3687c,29,35),(0x1038d0e5336cd522bb8a,29,45),(0x3ea9bab8bcbe47cf4a4,30,48),(0x508f093a74fa514e5a0,30,50),(0x14a62450cd13509c6e9e,31,45),(0x3e405b66f9817f38f50,31,56),(0x3544b0e0b52549bac6a4,32,34),(0x6fbf0e7697593f593c4,32,48),(0x194ac506374ef80f3ea,32,49),(0x36437763899395661a,32,53),(0x162678062d63bb1642c8,33,35),(0x4f86f21e98291e8d3d0,33,45),(0x56c1ccc3c7ebb9976ce,33,50),(0x38b3c8e4cfd5a3a6a45e,33,57),(0x3db0f86797d7ac896f74,34,46),(0x6261d5608a28e50ebf4,35,43),(0x14c270402a0f1db7bf5,38,45),(0xb8207a3c7bd3e85e98,38,50),(0x260d7bc1b4fbf0b9b43,38,57),(0x12e38a30710f5348e845,40,57),(0xa3304d27f077d8e5c,43,43),(0x4cf7eb7052c1361a186,43,45),(0x288741e43289bcf6f74,43,48),(0x6d5246bd6dc3161111,43,49),(0x134adcbc52521d43d15,43,50),(0xbc882e234209532325,43,54),(0x3acb345c84b4ffe50dc,43,57),(0x1a981df321b1d650fb0a,46,57),(0x12880b5a6ddc9095abed,51,51),(0x48703bd27ba85e2b55e,51,53),(0x207238a3b22785ca3c8,52,53),(0xdb9968c49ca4cb8a3a9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3062

namespace W113Vega13.C04.N3064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x36af1b105d343547ddd6106ac,0x1002100111100,[.raw 2 0x1fdf55f 28 0x783905353c34373305323730032b041c4c180212021101c317012c02]⟩,⟨2,0x35059d35a2dac0fb8935738ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x87b860eb7feb4112f7239fd6,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c02783905353c34373305323730032b041c4c180212021101c317]⟩,⟨2,0x4a13d8b194a633b6452e15ec,0x121011000010,[.raw 2 0x3775ff7 8 0x12d020132020004]⟩,⟨2,0x3961445c4f3b1cd13aae57a2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x4445ca6f22534e2f69a109e72,0x110201000110,[.raw 2 0x35fdfd7 27 0x53923360f340f32192d0220041f021d02162d1301350203020006]⟩,⟨2,0x3c486019952ea36d45717d54e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x18c92641878db82c08002eb62,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020135020304]⟩,⟨2,0x925120680e460b810783d980,0x1001210111000,[.raw 2 0x1f7757f 32 0x13502030401963903a93603a934192e01fa2c062b012a781f0a1d3c1c05ee15]⟩,⟨2,0x125152838e2fd28539aeb4,0x110011000211,[.raw 2 0x35f5ff5 28 0x12e02783905353c34373305323730032b041c4c180212021101c317]⟩,⟨2,0xbf97c2bd0b7dfbc1ecb5c88,0x110201001110,[.raw 2 0x35fdf57 38 0x1af393738019b3601be32373001912d042b1020581f081d0a1c16180814038b1b0135020004]⟩,⟨2,0x190d999892a27ad261c83fc14,0x1001210110000,[.raw 2 0x1f775ff 26 0x1350246392336233419320a30032b0a283a1f141c061201b415]⟩,⟨2,0x1443402519d463354a9260818,0x1001210110001,[.raw 2 0x1f775fd 38 0x13502000401af393738019b3601be32373001912d042b1020581f081d0a1c16180814038b1b]⟩,⟨2,0x9f071e89b9f86349845b9820,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,0x80ed7a1c14051985afddb28,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0x8ffb1e602dee2e7e1dd399d4,0x1211001001011,[.raw 2 0x1d7df75 10 0x1390201350130012e06]⟩,⟨2,0x25d5db7e0ceb38861360a0da0,0x1101001010021,[.raw 2 0x177ddfd 30 0x1370255383c350a342832412d032b7822341f041d201606140a0f019119]⟩,⟨2,0x8e06d04edd4ad4a253dc39de,0x101011200011,[.raw 2 0x3775ff5 16 0x1360135012c0223020302000c013202]⟩,⟨2,0x856b4049782d5ce89033ba80,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b072a012602ac23018216320e0a0d04f1150138020b020006]⟩,⟨2,0x1c386f118cdb87b5d9174307e,0x1011010200111,[.raw 2 0x1d77fd5 35 0x2de3504f13404f12c192b192a04290b2602de236e1a03f416460d0ed3170138020b04]⟩,⟨2,0xbfd3e07a771473c74a525d0,0x1011011200011,[.raw 2 0x1d75ff5 25 0x53905380534052d052c05250a240419041602151415013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3064.length) := [(0x64f0faec2ba3929ce1a2e30c,0,42),(0x336cc5213f531b37230c2e1b8,13,13),(0x4003161d70591e19ae6e01164,13,34),(0x487748011c65062509e59be0c,13,53),(0x1939379821be11425388d2740,13,56),(0xa7360568794288515bacb61e6,13,57),(0x4fe948b5e0d74cb8d27051d0,15,15),(0x117c76ef8826c9fc58e4d5178,15,48),(0xb9de6c4729bc5d9837d03ef0,16,43),(0x8594785217696c9bdc1351786,16,46),(0x22e96f3fc7cea4a4fced8a568,16,48),(0x3b45d567ed51182c070c5f204,16,50),(0x3c512f588d9a9b2e197bf4812,16,52),(0x49ed3f132757aa2471f2ed874,17,56),(0x5bba75f7de9c73d0c04219e74,18,48),(0xad5123d701442446101a5e96,18,52),(0xa33dd279b8dbba2f8a43415e,19,48),(0x1821155f1f4ca9c1072505ff4,20,22),(0x2606934c46257c071d12514d0,20,52),(0x47505762a60e7d5eddbc8ef68,21,53),(0x12ac2083d9ea9e5fb843eaf30,22,23),(0xc1e2d6dfec6d0826fa52987c,22,31),(0x5b0f565fc3c8b505216ec998,22,42),(0x44e8f6f845669ddf1d49bd360,24,24),(0x2d526d3c3b7113e51328a384,24,42),(0x16e1f93c994c1aa8b1c761b70,25,34),(0x1149929b86a0b3619d068ab2dc,26,34),(0x405b5bc52fb8df5f0c06f86c4,26,52),(0x9718b9439caacebee3960a720,26,53),(0x415d6651c374120fd73955b52,26,56),(0xff43b2f308e0613d147e34a18,26,57),(0x4d2757bed02ef173797530d8a,27,44),(0x43ed944ec1168e01b4d2ed3b6,27,45),(0x1472e51764875ecdf6ff461490,28,36),(0x5a941b74f212c4f42841fe74e,28,56),(0xc2f0c30580cbea57a11a304,29,29),(0x28ce1133566362e2ba81632,29,41),(0x419b7bcd40691b9493c3a112,29,43),(0xd2f38292831895bec822a03c8,29,44),(0x5e629fa001077e7b86c69f970,29,52),(0x2323fd5d333b6cb594be57c8,29,53),(0x5589ecf1268a2b2359cf68ebc,29,56),(0x3867855a8531e171af017df98,30,48),(0x7a7942233c6b7f402c48735c,31,31),(0x531fb87ec903c5286f475d82,32,43),(0x5098e0b3dd803d7a9d9e9f0ea,32,57),(0x132bb11cd889bcc2b261431c58,33,34),(0x19c2398460c0fa9d0e21cd898,33,36),(0x5b44f83fd71a5ceb6e461afec,33,56),(0x35fde5f2dc8ca8fff1eddb86e,33,57),(0x3f2e4595bdb7e7c48f4803e70,34,38),(0x16601edb1fdbaf616beffa4a6,36,38),(0x68fe0f21adff3b871057e4f6,38,53),(0x1362f641243497cfb038f1c5b,38,56),(0x198f48da12c313e81838013c7,38,57),(0xce0bd79f77d26b7c21ae5b74,39,56),(0x59dea4c86a52e87a7a2e1e0,41,45),(0x32e0dbcbf249a4a046386819,41,48),(0xea067e43ff1bae1ba1cbc256,41,56),(0x7f6d9122873e01a4712a163,42,43),(0xcdcb1adab741b51e24447f7b,42,48),(0xa608effb8658ad2a4a5f2b9,43,43),(0x2a3a544e6722479cbee3530e,43,45),(0x2c63e189ae89a232f9170654,43,49),(0x16e48960abf5aae5598db6b9,43,52),(0x3aea1191153974a2938cd0d7,43,54),(0x132627b76f51811c6c75f0278,43,56),(0x1698d57f8f7b683309cc28980,43,57),(0xb961ff19d66b0daa1c9ff20d2,45,45),(0x63ad904ae4f0a46fdd53e5bcb,50,57),(0x67b209c2121adabe45df6d693,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3064

namespace W113Vega13.C04.N3065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf10d3c29538d3d,0x1000120111100,[.raw 2 0x1fdf55f 10 0x139020c020306012c02]⟩,⟨2,0x3f343ca178e6db,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x5a3de6d172df58,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0x5ccf33575d5d34,0x111021000011,[.raw 2 0x357dff5 10 0x12c020139020c020306]⟩,⟨2,0x2ce95b123538b4,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020904012e020c04]⟩,⟨2,0x6eb27a15ec143a,0x1101001020011,[.raw 2 0x177dff5 12 0x1370201390132012c020308]⟩,⟨2,0x543ade89b9e78a,0x1101001010021,[.raw 2 0x177ddfd 32 0x137025039503819321430462d012b5024161f161d3c160a141810320301b41b]⟩,⟨2,0x9f81bfadc9bc4,0x1111001020011,[.raw 2 0x157dff5 12 0x1370132012c060139020304]⟩,⟨2,0x1d67781315ef72,0x1000120110100,[.raw 2 0x1fdf5df 10 0x139020c04012c020304]⟩,⟨2,0x6ef82da237fb4,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13502012e020304]⟩,⟨2,0x1355f460f76e86,0x110121100,[.raw 2 0x3fd775f 12 0x13902030401370132012c06]⟩,⟨2,0x2547ef7f0af100,0x110201000111,[.raw 2 0x35fdfd5 14 0x1360132012c0200080135020304]⟩,⟨2,0x67bcbff9301e4c,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040138020904]⟩,⟨2,0xbf7a9f1bad2c22,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b072a012602ac23018216320e0a0d04f1150138020b020006]⟩,⟨2,0xc53f976efee88,0x1011010200111,[.raw 2 0x1d77fd5 38 0x1e13901c83501e1341933112b162a01c8233222501c03c216320e01b40d0ac6190138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3065.length) := [(0x166d116660a6f30,0,14),(0xbcbf0e93d9849c,0,16),(0x79b7aea9eb0f01c,0,18),(0x1e1f5aaf0c3644,3,13),(0x887bfa8a7ecbe0,3,14),(0xd0806671d4e2ec,3,15),(0x76650354c35d9c,3,18),(0x803385c2cea5e4,3,24),(0x13b3a53ef4df0f8,3,33),(0x7896334bf581924,3,55),(0xa44f92fa49c0c22,9,56),(0x6ebf6328150234a,10,36),(0x2e0ae045f5abd84,12,13),(0x1be61e2a9bcb468,12,43),(0xb6d0d6798809bfe,12,55),(0x20d43e734fefb64,12,56),(0x49e5d37bb0d398,13,29),(0x12702b04293914,15,50),(0xdfe69c1e204f0,16,22),(0xdca45194ed8c0,18,43),(0x4dfe8e5c49f2fa,18,53),(0x34ef2fc668f7da0,18,56),(0xa7cdf11f8d9b64,20,22),(0x281f1bb468ae68,22,29),(0x6cdfb8e9135d8c,22,30),(0x3afbc0e1219d54,22,31),(0x2fda0d51d6f96c,22,40),(0xf5beca6f2d24,22,41),(0x25c56519e01b58,22,43),(0x10551e6d0714300,22,44),(0x2482c31c43beb4e,22,53),(0x14403e594be2f68,22,54),(0x7cec83070d08a6,22,56),(0xb1860f76909d32,22,57),(0x20775c3010f0eb8,24,34),(0x33c99a30d6d0dc4,24,36),(0x158393efa6b6b3a,24,53),(0x951ef8ada8cb86,24,54),(0x1e38d66303adb7c,24,56),(0x2f201739149c870,28,34),(0xa730543b2bcd40,29,36),(0x2264ef18b87f16,29,43),(0x80070c86f938fe,29,45),(0x5c15aa30fd9156,29,55),(0x26bd8d66106d906,29,56),(0x36ece0f673765c,31,31),(0x8db095138bdfcb,31,44),(0x1050cad19a6e86,31,45),(0x14f2ab32de2821c,34,35),(0x4da456bd6d1d2e,34,38),(0xb35fe351462d8,34,43),(0x265d362fe606ca0,34,52),(0xa11dce1b728b18a,34,55),(0x796909bb6b44f9e,36,48),(0x57db2acd7712997,36,50),(0x70abe0e61aaf606,36,52),(0x92bcf2064332376,36,57),(0x7315091391312,43,45),(0x191f01b67ea16d,43,54),(0x37807c07533d4cb,44,44),(0xb0017dd29707bbd,44,54),(0x94f98642005297,45,45),(0x2c7a2f05860d366,45,52),(0x662dd1da550213,45,54),(0x49598dc35fc087a,45,56),(0x24547f33a5e0b7,48,53),(0x63f41ae62100e22,48,54),(0x7fd382e28514f8,50,53),(0x1b387ff80416e7f,50,56),(0x16e6bce13acf67c,50,57),(0x5dfc30c3b6da502,53,55),(0xa6685d70049be7,53,56),(0x2c5975fb5422a7e,54,54),(0x4add0de965d3ca5,54,56),(0x1e56dc2cdb388a7,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3065

namespace W113Vega13.C04.N3070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,85255,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,38708,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0x1c372,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,55833,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,76755,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,1951,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,0x2c464,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x2fb2d,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x139022d312d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,7712,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,37384,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,67063,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,197,0x1101211000,[.raw 2 0x3f5dd7f 12 0x133020304012e0222020c06]⟩,⟨2,58573,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060133020304]⟩,⟨2,37247,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩,⟨2,41031,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3070.length) := [(2044,0,0),(4505,0,1),(3797,0,2),(3890,0,3),(4112,0,4),(3203,0,5),(3261,0,6),(3603,0,7),(3245,0,8),(3452,0,9),(3510,0,10),(3348,0,11),(3853,0,12),(0x7e5adb,0,34),(0x383560,0,36),(0xde76c,0,45),(2494,1,1),(3096,1,2),(2371,1,3),(3637,1,4),(3885,1,5),(3805,1,6),(3606,1,7),(3624,1,8),(4337,1,9),(3013,1,10),(3351,1,11),(4086,1,12),(1867,2,2),(2565,2,3),(2593,2,4),(3719,2,5),(4131,2,6),(4542,2,7),(3984,2,8),(3677,2,9),(4837,2,10),(4419,2,11),(4176,2,12),(2171,3,3),(4127,3,4),(3931,3,5),(3896,3,6),(3920,3,7),(3921,3,8),(3897,3,9),(3965,3,10),(3972,3,11),(3871,3,12),(0x229643,3,15),(0x98807,3,17),(0xaad3f,3,25),(0x7226d,3,32),(0xa0bb4,3,33),(0x1d42f8,3,52),(0x18371c,3,56),(2299,4,4),(3996,4,5),(3582,4,6),(3147,4,7),(3485,4,8),(4264,4,9),(2774,4,10),(3676,4,11),(3609,4,12),(1872,5,5),(3494,5,6),(3147,5,7),(3513,5,8),(3844,5,9),(3200,5,10),(3450,5,11),(3145,5,12),(1770,6,6),(3557,6,7),(3721,6,8),(3318,6,9),(3714,6,10),(3260,6,11),(3397,6,12),(2112,7,7),(3666,7,8),(2815,7,9),(4327,7,10),(3277,7,11),(3990,7,12),(2076,8,8),(3133,8,9),(3845,8,10),(2981,8,11),(3208,8,12),(2095,9,9),(2522,9,10),(3500,9,11),(3351,9,12),(2283,10,10),(3870,10,11),(3899,10,12),(2651,11,11),(3161,11,12),(2179,12,12),(0x139267,12,48),(0x207ad6,12,54),(18970,15,43),(26282,16,43),(0x18730,18,48),(0x4e5a2,18,49),(0x52747,18,54),(1202,19,43),(0x109832,22,48),(0x252ed,22,54),(0x3f34e,22,56),(3800,23,43),(0x332e6,24,35),(8666,28,43),(35335,29,45),(0x4377e,29,48),(38489,29,49),(88340,29,54),(0x26cec,29,58),(0x5b0fc,32,36),(9256,32,43),(0x20608,33,34),(7545,33,45),(51905,33,57),(0x8afb3,34,40),(9991,34,43),(0x11f797,34,55),(0xd6f83,34,56),(0x1b196e,35,53),(25947,36,43),(0x3a8cef,36,48),(0x18e408,36,51),(0x1d85aa,36,54),(0xb1073,36,56),(0xe051a,36,58),(2917,37,43),(1774,41,43),(2140,42,43),(15936,43,52),(59143,43,53),(0x2371b,45,46),(0x4a74b,45,48),(0xd004a,45,54),(0x207d76,45,58),(78319,47,48),(0x194ab0,48,49),(0xaa0bf,49,50),(23635,49,51),(0x244274,49,53),(0xa1a70,49,55),(0xe7312,50,53),(0x295b4,50,57),(0xe0085,50,58),(0x3782f,51,57),(0x171a1a,53,54),(0x960b0,54,57),(0x8e023,55,58),(0xf076e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22540,![1,0,1,0,-1,-1,0,1,-1,-1,-1,4,1]),(1852,![18,-1,1,0,-9,16,9,-4,1,3,-40,-12,18]),(1784,![8,17,-21,0,13,10,4,-7,7,13,-29,-40,7]),(54703,![4,2,0,0,0,-2,-1,2,0,-2,2,-1,3]),(2221,![40,20,-5,0,3,-23,-5,24,-1,-21,21,-9,25]),(50517,![1,2,-1,0,0,-3,-1,3,-1,-1,3,4,-1]),(197,![17,25,-25,0,36,9,-14,-32,-28,33,-40,30,-10]),(2375,![9,-1,10,0,-5,-2,-4,11,-24,9,-2,0,40])]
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
theorem conclusion : AffineWireTree.Solves t3070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3070

namespace W113Vega13.C04.N3071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60683,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x21638,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,83085,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,64168,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,25088,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,58941,0x2010110101100,[.raw 2 0x3dd775f 8 0x13902013a020004]⟩,⟨2,83097,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,3674,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,64525,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,51955,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,25751,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,64115,0x1101211000,[.raw 2 0x3f5dd7f 12 0x133020304012e0222020c06]⟩,⟨2,0x2452f,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a020004013902]⟩,⟨2,63074,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13a0139012e022208012802]⟩,⟨2,35902,0x1011010200110,[.raw 2 0x1d77fd7 42 0x2ac3a02ac3904d83503c23401963207842d2b2b0c2a0729132604d82303ea160ea11901310203020006]⟩,⟨2,2405,0x1011010200111,[.raw 2 0x1d77fd5 13 0x1936012b012a19070131020304]⟩,⟨2,27994,0x1011010201110,[.raw 2 0x1d77f57 13 0x1936012b012719070131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3071.length) := [(3654,0,0),(6963,0,1),(6788,0,2),(6964,0,3),(7047,0,4),(6978,0,5),(7174,0,6),(7294,0,7),(7095,0,8),(7138,0,9),(7347,0,10),(7367,0,11),(7132,0,12),(0x79471,0,13),(0x65d0e,0,25),(57124,0,26),(86740,0,29),(0x32d7f,0,31),(0x12311b,0,36),(81274,0,44),(3660,1,1),(7010,1,2),(7680,1,3),(6725,1,4),(6713,1,5),(6779,1,6),(7511,1,7),(6954,1,8),(6673,1,9),(7594,1,10),(7010,1,11),(6750,1,12),(4228,2,2),(7497,2,3),(7109,2,4),(6688,2,5),(7005,2,6),(6233,2,7),(6475,2,8),(6743,2,9),(5986,2,10),(7218,2,11),(7458,2,12),(3372,3,3),(6965,3,4),(6985,3,5),(6947,3,6),(6951,3,7),(6988,3,8),(6987,3,9),(6944,3,10),(6938,3,11),(7000,3,12),(0x1070a9,3,13),(0xaccfc,3,28),(0x223cd6,3,48),(0x106517,3,50),(0xc3a3d,3,52),(0xb04fe,3,54),(0xe8af4,3,56),(3515,4,4),(7053,4,5),(6902,4,6),(7652,4,7),(6894,4,8),(6756,4,9),(7549,4,10),(7871,4,11),(7093,4,12),(3762,5,5),(7352,5,6),(6911,5,7),(7827,5,8),(7739,5,9),(7519,5,10),(5865,5,11),(6058,5,12),(3419,6,6),(7186,6,7),(7093,6,8),(7164,6,9),(7667,6,10),(7613,6,11),(6479,6,12),(3656,7,7),(6962,7,8),(6822,7,9),(6429,7,10),(7079,7,11),(8495,7,12),(3952,8,8),(7766,8,9),(7462,8,10),(5788,8,11),(5927,8,12),(3932,9,9),(7609,9,10),(6203,9,11),(5725,9,12),(2482,10,10),(5822,10,11),(8848,10,12),(4818,11,11),(10164,11,12),(3729,12,12),(15333,13,43),(115,15,43),(33433,16,43),(0x55421,18,49),(0x58771,18,54),(6256,20,43),(10127,22,43),(0x48ac4,22,48),(0x5ace8,22,54),(1496,23,43),(0x8b46f,24,35),(0xfb2c8,24,36),(6179,27,43),(0x23c60,29,35),(0x4cefe,29,36),(0x1d83f,29,46),(0xafb1f,29,49),(0x3c03e,29,57),(0x1e7e6,31,36),(20872,33,34),(0x2f464,34,40),(0x2da37,34,50),(0xa5b6f,34,52),(0x19f71b,35,48),(0x15d0bf,35,53),(0x39d01,35,58),(0xe84e5,36,40),(0x63d9e,36,44),(0x3d88fe,36,48),(0x1759da,36,54),(0x3e87f6,36,57),(36722,37,43),(407,41,43),(2643,43,53),(21072,43,54),(49660,43,55),(28446,43,57),(0x5dddc,44,54),(0x9ff59,45,54),(62765,45,57),(91911,48,50),(34278,48,57),(0x7e159,49,53),(0x6edee,49,55),(0x3fd4f,49,58),(0x7c86c,50,53),(0x22933,52,53),(0x125fdc,53,54),(0xfe33a,54,55),(0x1c5df3,54,57),(0x7f851,54,58),(0x24297,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1156,![0,4,-7,0,-4,9,13,-4,10,11,-40,-29,21]),(168,![0,9,-14,0,-21,15,0,-6,21,20,17,-25,-40]),(754,![0,16,-6,0,7,-22,-2,13,-19,-23,4,40,37]),(2260,![0,1,2,0,-12,-22,6,26,3,-4,40,-2,-23]),(1430,![2,9,-6,0,21,-15,14,-9,-5,-3,-25,-11,40]),(95967,![3,2,0,0,-1,-4,0,3,-1,-1,3,3,1]),(440,![29,17,-1,0,-11,-40,4,30,-13,-9,26,26,12]),(845,![1,-19,21,0,0,-1,3,-23,-13,3,-10,40,5])]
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
theorem conclusion : AffineWireTree.Solves t3071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3071

namespace W113Vega13.C04.N3072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3f11da7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x567e154,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0x1ea2012,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x53d867a,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0xed356d,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,0x49fd058,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x344c0a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x142c293,0x1001010121100,[.raw 2 0x1f7775f 12 0x1380201390132012c022408]⟩,⟨2,0x7474748,0x101001010021,[.raw 2 0x377ddfd 25 0x139021e32192d012b3224021f02190a170a1602140c103c15]⟩,⟨2,0x4357680,0x101001020011,[.raw 2 0x377dff5 23 0x1390205360f32052e052d0a24021f02190418020f1413]⟩,⟨2,0x3ea805f,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020135020304]⟩,⟨2,0x2bf7b1f,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,0x22aa732,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x1a2a27f,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,0xfdd7d9,0x100101211000,[.raw 2 0x37ddd7f 13 0x1310203041936012b012a1907]⟩,⟨2,0x63be9ae,0x1011010200110,[.raw 2 0x1d77fd7 35 0x2ac3502ac3202ac2d0d2b072a012602ac23018216320e0a0d04f11501310203020006]⟩,⟨2,0xaf0b82,0x1011010200111,[.raw 2 0x1d77fd5 13 0x1936012b012a19070131020304]⟩,⟨2,0x193c906,0x1010110121100,[.raw 2 0x1dd775f 23 0x5360f32052e052d0a24021f02190418020f1413013902]⟩,⟨2,0x17f0d3e,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩,⟨2,0x15f534,0x1010110101120,[.raw 2 0x1dd775f 25 0x1e32192d012b3224021f02190a170a1602140c103c15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3072.length) := [(0x8f81a,0,0),(0x11ed2c,0,1),(0x11ee3c,0,2),(0x11eda1,0,3),(0x11eba2,0,4),(0x11ee9b,0,5),(0x11ebf0,0,6),(0x11f0ec,0,7),(0x11ed66,0,8),(0x11ed49,0,9),(0x11ee29,0,10),(0x11eb3f,0,11),(0x11f06d,0,12),(0x1c02c043d,0,36),(0xda60cd5,0,44),(0x46cce93b,0,45),(0x3d141467,0,48),(0x2ca62507,0,57),(0x8f7b2,1,1),(0x11ed78,1,2),(0x11ed69,1,3),(0x11ee58,1,4),(0x11ebe3,1,5),(0x11ee00,1,6),(0x11ed22,1,7),(0x11ed31,1,8),(0x11ed8c,1,9),(0x11ed05,1,10),(0x11edfd,1,11),(0x11ee0b,1,12),(0x8f80a,2,2),(0x11ed6b,2,3),(0x11eb38,2,4),(0x11eee7,2,5),(0x11eba8,2,6),(0x11efe4,2,7),(0x11ecd9,2,8),(0x11ecf8,2,9),(0x11ee61,2,10),(0x11ebfd,2,11),(0x11ef05,2,12),(0x8f6b7,3,3),(0x11ed8d,3,4),(0x11ed62,3,5),(0x11edb1,3,6),(0x11ed79,3,7),(0x11ed7f,3,8),(0x11ed9e,3,9),(0x11ed78,3,10),(0x11ed9a,3,11),(0x11ed7e,3,12),(0xa35813c,3,14),(0x170d0452,3,32),(0x809cd2ee,3,35),(0x3821cb1b,3,46),(0xca1fa9db,3,48),(0x1e30b23d,3,49),(0x318afec,3,50),(0x8f85a,4,4),(0x11eb44,4,5),(0x11efd9,4,6),(0x11e9f4,4,7),(0x11edef,4,8),(0x11ee26,4,9),(0x11ecaf,4,10),(0x11f00c,4,11),(0x11eb4a,4,12),(0x8f99d,5,5),(0x11ea22,5,6),(0x11ee1f,5,7),(0x11edfa,5,8),(0x11ee0c,5,9),(0x11ec6e,5,10),(0x11e99d,5,11),(0x11f018,5,12),(0x8f8d5,6,6),(0x11eafc,6,7),(0x11ed95,6,8),(0x11ed61,6,9),(0x11ebd3,6,10),(0x11f19b,6,11),(0x11ebaa,6,12),(0x8f9bc,7,7),(0x11ecf3,7,8),(0x11ec9c,7,9),(0x11f055,7,10),(0x11eaa9,7,11),(0x11efeb,7,12),(0x8f6e8,8,8),(0x11ee09,8,9),(0x11ed3e,8,10),(0x11ed62,8,11),(0x11ed1b,8,12),(0x8f6ed,9,9),(0x11ed6b,9,10),(0x11ed38,9,11),(0x11ecbb,9,12),(0x8f9ef,10,10),(0x11ecfe,10,11),(0x11e950,10,12),(0x36e2b97,10,43),(0x8f920,11,11),(0x11ea99,11,12),(0x8fb0e,12,12),(0x2b60a299,14,36),(0x211a523,14,43),(0x4f848c3,14,54),(0x737e4b,15,43),(0x2e06e8,16,43),(0x681d64,17,43),(0x914e97,18,43),(0x1b08f74f,18,54),(0x215c5d,19,43),(0x76bb2af,22,31),(0x3b08c3dc,22,36),(0x16d4f5f,22,43),(0x2b70cef,22,45),(0xaf8911,22,46),(0x3e223a0,22,48),(0x368dbe61,22,54),(0x976ca3e,24,35),(0x3087047a,24,36),(0x686445a,24,54),(0x56f17dd,27,54),(0x13ecc2,28,43),(0x11ab7da5,29,49),(0x2f12bf02,31,36),(0x1f588708,31,45),(0x7b48a42,34,43),(0x82d8aca,34,50),(0x3497850b,34,51),(0x6e65713e,35,48),(0x866c527e,35,53),(0x85ccb232,35,55),(0x136727df8,36,48),(0x3d55d6b6,36,51),(0x4d9168ed,36,52),(0x6c7dd497,36,55),(0x24002b,37,43),(0x1626b15,40,48),(0x24d8ac8,43,45),(0x8a182,43,55),(0x1a94db0b,44,54),(0x266b22d9,45,52),(0xd5029ee,45,54),(0x24da936b,48,54),(0x4c969b,49,50),(0x285366f,49,51),(0x2abbc6b,50,51),(0x12091639,50,53),(0x15308ad1,53,54),(0x23db0104,54,55),(0x1b4d7636,55,57),(0x1de05f5a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ee797a,![2,-1,2,0,1,-2,-2,2,-2,-2,1,4,0]),(0x1e900b0,![2,-2,3,0,-1,-1,0,0,-2,-2,1,4,2]),(0xc8235,![20,-17,29,0,-5,-15,-1,-1,-15,-15,13,40,25]),(0x2191bd,![1,-7,5,0,-9,-9,3,14,0,0,31,3,-40]),(0x16fe58,![26,28,-18,0,14,-40,1,24,0,0,11,-12,14]),(43798,![22,-10,18,0,-27,35,-40,35,0,0,19,-40,23]),(0x16ee6d,![0,2,7,0,-2,-36,3,27,-11,-10,40,22,-6]),(0x56a37,![19,-2,13,0,-23,-2,8,28,-6,-10,-22,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t3072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3072

namespace W113Vega13.C04.N3073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe1d2dc9a6019206f045d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x27c7a08c62be8f9335097,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040133020304]⟩,⟨2,0x60327497722ab5d58a18f,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x13e825af4125396e32d03c,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020135020304]⟩,⟨2,0x1f131ee261af7b9845c4ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x882a6213d8cb66aa63ba4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x72f4106bc7ec2a65c5c34,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,0x5ce62f0720b77e8cf8104,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0x2ce76b241499d5613d904,0x110201000110,[.raw 2 0x35fdfd7 15 0x1938012b0126190701350203020006]⟩,⟨2,0x137e5ef632b5bcfa0af06,0x110201001110,[.raw 2 0x35fdf57 15 0x1938012b0126320319090135020004]⟩,⟨2,0x8b8fbcb641476111a4dd3,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x1ccdac4fb58a2cf8a3854,0x1001120110000,[.raw 2 0x1f5f5ff 8 0x13502012e020304]⟩,⟨2,0x77c11c18dfd9fda03960a,0x1001210111000,[.raw 2 0x1f7757f 29 0x1350203042d380f340a30012b0a280420061f021b021802110c0e4117]⟩,⟨2,0xdf729b9f557238d406808,0x110101001021,[.raw 2 0x35ddf7d 25 0x13802030402ac35192b07290d2602ac2301821a3c0d04f10f]⟩,⟨2,0x2f89fcaa435fe9a98118c,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x35bada340a77f60860494,0x1001210111001,[.raw 2 0x1f7757d 15 0x13502030200061938012b01261907]⟩,⟨2,0x5b88cc5e6592b6501ced6,0x1011011200011,[.raw 2 0x1d75ff5 30 0x783850360a350f32232d0327282326190c170c162c15280c01eb19013002]⟩,⟨2,0x32c7c6b1e6ab859e663d6,0x1011010200111,[.raw 2 0x1d77fd5 13 0x1936012b012a19070131020304]⟩,⟨2,0x6e920b446291360d249f0,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0xb8cb9678add9863a2ee60,0x120101000011,[.raw 2 0x37ddff5 11 0x138021936012b01261907]⟩,⟨2,0x3ec1abcf6b6c2b93fea12,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3073.length) := [(0x2fdf12dfc2efe44aa18f64,3,33),(0x9fe3cc5e27b6649f78bbe,3,38),(0x1f52f2c04c7c342c1288f8,12,18),(0x129097e26e1114db17d964,13,13),(0xdeb18fcce1060cb36d2b0,13,18),(0x303240eef550f735d2be0,13,43),(0x112943b626089602d8d934,14,14),(0x128c21180a1736307e090,14,43),(0xa6a1ed0bf36a2f18f0730,15,24),(0xd9f9399b6bffe3e6b3040,16,33),(0x153e3d196cb09b8be4b04,16,43),(0x9e2e88175d7080d4e1124,16,46),(0x2fefb35349ecf4b158e5a,16,48),(0x144d5fddac68764f630974,16,52),(0xaafbf540575b74b5def58,18,18),(0x9a60856752936d5ade4,18,43),(0x1a6ee2c8e31cf857451116,18,49),(0x17d3a20958fdcc1678aee,19,43),(0x56d7504fd5bb4d5e9654a,20,46),(0x317b6eac95f42a1efc4a,20,50),(0x278581af3a4fb6b93d6f6c,22,24),(0xdd69ce5a9dd545abfdf00,22,31),(0x14a7c7749e5ff92e288c,22,33),(0x18d5146af9c84a6ce8cb92,22,46),(0x19af14f0d9479ce0d58b50,22,54),(0x36f409c7fa391ee30a12fc,23,45),(0x16f4a01ba5b2add7c7e1c0,23,50),(0x5f23cd3e54a5a1b2ca526,23,54),(0x433490f524f1148c1a7a20,23,56),(0x12c28529238622bf565428,24,24),(0x385cdc52f1ae67f634dec,25,29),(0x2149f5c6954f7018bd0b84,25,50),(0x1183e3eb64ff6106fdd6a0,25,51),(0xadd7ec6b4668caf176e14,25,54),(0x4eabfc00904cddf5a4e,25,55),(0x856d4e5d6e91d60da4fd8,26,54),(0x2a45ddd7a8ba9b1abe5544,27,45),(0x122b48b67f6b73e06cc282,27,56),(0x3b8197c7dc71da3b658558,28,35),(0x365d82aa86a90d0f87e6c,28,49),(0x3c6abfb03f9bdadc5225c,28,50),(0x159ea38a5b42f3a104e2e,29,43),(0xb8ae7a4a9f8f0cef4a946,29,46),(0x25fae739bdfcd08a6e02ce,30,54),(0x1c4bb0fc5d28345cc0c4b8,31,45),(0x7a56d9b932d162b2434c2,31,48),(0x18059fc26acab03895eb0e,31,56),(0x98ddca3cd9f88b280da8,32,43),(0x45e8cad1dfba7978735d14,32,48),(0x145e5bf7559903e1c0e04c,32,49),(0x1a6f83c932eb17fc95c58c,32,50),(0x108bdba78886c0fd497ab8,32,56),(0x184dce864d7d91317882f8,33,35),(0x18e6c1b7588334bea1f9a4,33,45),(0x2a2811ba3b58c65f8f9044,33,54),(0x5cd4f8a986be2627aad492,33,56),(0x1294bafc287ec3c8d7d5ac,35,43),(0x445523f9ad2c9ba6ce964,38,45),(0xa5d761bce4440188c178e,38,56),(0x5569a8b299f210f9ee1c,39,43),(0x23940dca30bb0ba0fe151,39,48),(0x3318b2ed982f3677ad681,39,50),(0x9e32ed69ae5b5a6bcdf2b,41,54),(0x183f61d35e94b533a5a6f,41,56),(0xc6310e1c1dadb426d38,42,43),(0x4dfea8629c6bfd0eda014,42,49),(0x2ec4f79f404779a97389,43,45),(0x530dd3a054fb7a341c0ec,43,49),(0x5f2c17898b31edf8db0ea,43,56),(0x3a5ef40966dd294f8656c,50,51),(0x454300124b3ba7ad050ae3,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3073

namespace W113Vega13.C04.N3075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,74606,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020133020304]⟩,⟨2,37023,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,99356,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x30953,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,23394,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,68578,0x1001120111000,[.raw 2 0x1f5f57f 8 0x135020304012e02]⟩,⟨2,0x3dff0,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13801370133020c080131020a0203020008]⟩,⟨2,0x20208,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,38851,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,7181,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,238,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1370134012f022c020c0a013002]⟩,⟨2,66247,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3075.length) := [(3696,0,0),(7064,0,1),(7312,0,2),(7566,0,3),(7400,0,4),(7345,0,5),(7549,0,6),(7379,0,7),(7492,0,8),(7479,0,9),(7866,0,10),(7330,0,11),(7335,0,12),(0x1b75b0,0,53),(3376,1,1),(8344,1,2),(7436,1,3),(6700,1,4),(7639,1,5),(7325,1,6),(7329,1,7),(7108,1,8),(7123,1,9),(7950,1,10),(7770,1,11),(7282,1,12),(4174,2,2),(7432,2,3),(6826,2,4),(7400,2,5),(6951,2,6),(7382,2,7),(6713,2,8),(6928,2,9),(6262,2,10),(7749,2,11),(7759,2,12),(4243,3,3),(7362,3,4),(7240,3,5),(7519,3,6),(7348,3,7),(7009,3,8),(7554,3,9),(7554,3,10),(7491,3,11),(0x1039aa,3,12),(0x881fb,3,44),(0xbbe15,3,45),(0x1c3412,3,46),(0x9c7d9,3,49),(0x2bc8e,3,54),(0x2b5cbc,3,55),(3864,4,4),(7489,4,5),(7653,4,6),(7290,4,7),(7815,4,8),(7757,4,9),(8020,4,10),(7144,4,11),(7191,4,12),(3755,5,5),(7372,5,6),(7045,5,7),(7389,5,8),(7445,5,9),(6785,5,10),(7400,5,11),(7417,5,12),(3745,6,6),(7406,6,7),(7507,6,8),(7568,6,9),(7431,6,10),(7249,6,11),(7472,6,12),(4021,7,7),(7461,7,8),(7163,7,9),(8101,7,10),(7411,7,11),(7235,7,12),(3923,8,8),(7647,8,9),(7642,8,10),(7079,8,11),(7071,8,12),(3851,9,9),(7667,9,10),(7173,9,11),(7320,9,12),(3891,10,10),(6800,10,11),(7474,10,12),(3809,11,11),(7640,11,12),(0x4ce426,12,12),(0x192ab,12,13),(0x48099,12,23),(0x288ddb,12,24),(0x53146,12,43),(0x14d907,12,47),(0x8d6c5,12,49),(0x1e85e7,12,50),(0x385a80,12,54),(4566,13,18),(73497,13,22),(42871,13,29),(0x324df,13,34),(0xbc6fc,14,36),(69520,14,50),(68570,14,54),(0x46522,14,55),(0x3014f,18,48),(0xb8ac7,18,50),(0x1d78c,18,54),(15776,22,43),(0x2fbe4,22,48),(0x654cd,24,29),(0x7e6e0,24,34),(0x171ff4,24,36),(44930,24,44),(0x73efe,24,45),(55316,24,52),(0x568d6,24,54),(0x17185c,24,55),(0xb2e4c,28,36),(0x4ffaa,29,36),(0x238b3,29,48),(24319,29,53),(0x52bfc,31,36),(0x42fc3,31,54),(0x355a6,31,55),(0x97dd8,32,36),(0x34cb4,33,36),(0x574bc,33,56),(1000,34,43),(0x24c12,34,48),(0x3120d,34,50),(0x2aec8,36,43),(0x5bfd3,36,45),(0x21e302,36,46),(0x3b132,36,48),(59,39,54),(0x91620,40,55),(4219,42,50),(0x2ac34,43,45),(37534,43,55),(25854,43,56),(0x43cc4,45,48),(0xba61d,45,54),(0x107a0e,46,56),(0xc378b,48,50),(62801,48,52),(0x60641,49,50),(0x108b45,50,52),(0xf9c67,50,55),(87965,50,56),(0x1e3152,52,55),(0x2bf4e,52,56),(0x5b59e,54,56),(0x58a9e,55,55),(0x20356,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1062,![12,35,-28,-1,22,-3,-4,-8,3,9,-40,-14,8]),(1283,![7,0,0,40,-1,-3,4,-3,-14,7,5,3,23]),(2822,![0,9,-9,-2,12,15,0,-32,2,10,-40,-4,4]),(3521,![11,-8,-40,-1,25,-4,8,2,18,19,18,-20,-6])]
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
theorem conclusion : AffineWireTree.Solves t3075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3075

namespace W113Vega13.C04.N3076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd453f39440e9fb6889746c74,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020304012e020c04]⟩,⟨2,0xe4609db277144b1789a246aa,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2119de59c584dffc7a92de0a2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xfaf7a89ae74b9e87e2844f1e,0x1001120111000,[.raw 2 0x1f5f57f 8 0x135020304012e02]⟩,⟨2,0x2ef62c85f6d9f0e97004249e,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,0x792d6c14cf91de303100d412,0x111012000111,[.raw 2 0x3577fd5 28 0x1962e01962c062b01263c1c0a1b0a1a32183c0e02c5130138020c04]⟩,⟨2,0x9e94a4e5ad0b011cf295f070,0x1111010200110,[.raw 2 0x1577fd7 25 0x192d062b0527062604d8223c0e320d320c02ac110138020004]⟩,⟨2,0x308d473bf2432c81d1efea20,0x1111010200111,[.raw 2 0x1577fd5 17 0x1930012a0a220a16020e0a0d1e0d013802]⟩,⟨2,0x1e6faa969864fe13a1c1ba40,0x1011010200110,[.raw 2 0x1d77fd7 37 0x2ac3501af347d3202ac2d0d2b0727012602ac23018216320e0a0d04f1170138020b020006]⟩,⟨2,0x2dec73497265ffad53f645136,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130137020c04]⟩,⟨2,0xd33001b42c7132ee09bf4466,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x12b0a118eb964cadb79c2902,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,0x69393723ba39ebea2e3397bc,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020135020304]⟩,⟨2,0x419e9ecc8441009b8b69ce8,0x1010010201111,[.raw 2 0x1df7f55 29 0x137020c020a02000805350f3305310f300a2d021c02130212040e1e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3076.length) := [(0x27b10f9f41fc71d91c2e7abec,0,28),(0x4d4ff7852ad89b0f95604a3f4,0,29),(0x1ddc574790ab9380a39ad26a,0,38),(0x3b564a175e852cd1b5e29ac,0,39),(0xbcc524a2b1bb141ee877ffe8,3,13),(0x45b077d0fda29e8f98bb7d44,3,41),(0x33b0a2fdb889b175c987e1cdc,3,49),(0x3b74b56fe1142815820ab10a,9,43),(0x1c680be19d596c020eeba8f40,12,14),(0x5ecf2bd21b12dc6782589204,12,17),(0x38554011c69cec8ede04eb8fc,12,18),(0x3a96d1ffe7cae45d8a04ac3ac,12,24),(0x6530cdfb060b111a831d7a62,12,43),(0x2854199e52e5c68936e35fbc8,13,18),(0x4f63ea7d58f28f6f7d7fa624,13,20),(0xf1ce6f1810f6c9f1ceebb91c,13,22),(0x12e95c9cde3fa431866d91938,13,24),(0x44a7ee6a03e490a9bbe06da70,13,29),(0x5783d5ce4f509c90787277880,13,36),(0x25f525bc7e5e99e87812b5b0,14,43),(0x11506c07a68c121a0b1bc67a0,15,36),(0x15adef1bc8c1a9c675100fff2,16,48),(0x99180c99dbb0b32718635c78,16,52),(0x1ae0a41027c9ba0a69da1d0c,18,18),(0x77c080dbb958ba3a2e2dd34e,18,43),(0x3e4965ae7e945632a68569e16,18,48),(0x22c2c58e18485a8b60b2994f2,18,52),(0x90d23a3dd4911558ddb30484,18,53),(0x642a44447c12b4ed9ef1a2d0e,18,54),(0xb8ee01250b8bbbe9f3b381748,18,56),(0xc22e869b9abb18c32cf7cc4,20,43),(0x1dced20190ac25dec9c7a5928,20,52),(0x5922d38413a3b969052725894,20,56),(0x3b3b6d0007aca10fcb75e034c,22,55),(0x21683aefae52d4a5b6977c510,22,56),(0x1634f74dc05f74ecdfa209c84,24,29),(0x1d30f6d337e9f6a284c555790,24,49),(0x63687cfa8cb90e8b1329b5d06,24,55),(0x11896175112198a87b21efeda,24,56),(0x5eb6b6ea2c9995c46b3f28e2,28,48),(0x5c912ba21026099ff776b85c,29,29),(0x12ee014651e32f6e81f8ce744,29,31),(0x8ba9720a4fd7744c926542b30,29,36),(0xd31a1fcab63ac0a7e370d36,29,43),(0x6766f865cf1c1c07699296af0,29,48),(0x225f3658ce078980b4ed69478,29,53),(0x1f923269f173d6b1834d59658,29,55),(0x4fa90ff08855572cf2f723b6e,29,56),(0x28f9eebce5cfd9ea34c90f62c,31,54),(0x89a9133144674bd742d9a4954,32,36),(0x8d1ce0bb38abaed2e4f6aa50,33,34),(0x1e6649fdf52e9310939db6e9e,33,45),(0x600552afb96982ab7a9d4d78,33,53),(0xd1e7048f4582bb31333d8f4e,34,43),(0x5250762d5dd74ad7fde9bf24a,34,48),(0x10522744a6346ee03733c70b98,34,50),(0x79301dd0552857031f48ac54,36,38),(0xf2a70c364db81b32cd4d4110e,36,50),(0x15b2b963a3488e185e7acdf5a,36,54),(0x5482cda9d39d0fd28e0fd2c5,42,48),(0x6299fd1e4d4d9f1575dc9df3,43,45),(0x4d7011cb7e458e8cf25bb9b,43,48),(0x16ebd1b1555ccb46a56d046d5,45,50),(0x16966f9a2f13d8f292b630139,45,52),(0x217cb31ed220b671e124fe50c,48,49),(0x242e49afab3dac3ad836fe45,48,52),(0x944eb584706eb8685f0d88232,48,56),(0x255b4955aa481af27dde4f76,50,53),(0x321fa49160c4f055197c6835c,52,53),(0x4198807fcb464192a9458e432,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35375a8fc7ceaa2105cec8d70,![0,0,1,2,0,1,-1,-1,-2,0,0,1,4]),(0x949ec4e3254e7a29cb01430c,![4,0,-2,1,3,-2,-2,4,1,0,0,2,-1]),(0x452e0840497dfb3fbcb6c33bc,![0,2,3,1,-3,-1,0,1,0,-4,2,2,-1]),(0xfc93cfab0fd957295a9b0ddc,![1,0,2,1,-1,2,-3,2,-4,2,0,-1,2]),(0x118708f15750f3ebc476028,![15,-27,20,29,24,26,-13,-40,23,-36,-27,35,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3076

namespace W113Vega13.C04.N3080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23de3,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x58aa5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x20c91,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,15966,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12e020c0401340133013201280209]⟩,⟨2,38994,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,23645,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,29483,0x1110010201111,[.raw 2 0x15f7f55 23 0xf3705340a2e14230a22021902170216040f1413013302]⟩,⟨2,5222,0x1110210001111,[.raw 2 0x15f7f55 8 0x137020704013302]⟩,⟨2,11618,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,36873,0x110101210001,[.raw 2 0x35dddfd 38 0x1320131012c02000801fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a617]⟩,⟨2,0x2f51d,0x1001010201110,[.raw 2 0x1f77f57 38 0x1fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a61701320131012c020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3080.length) := [(4084,0,0),(9150,0,1),(9058,0,2),(8786,0,3),(9174,0,4),(9187,0,5),(8675,0,6),(8943,0,7),(9247,0,8),(9128,0,9),(7995,0,10),(8273,0,11),(0x2040a4,0,12),(0x2594d,0,15),(0x369321,0,34),(0x26f9bf,0,35),(0x328992,0,36),(0x5e68cb,0,45),(0x72177,0,55),(3972,1,1),(8511,1,2),(9623,1,3),(8967,1,4),(9990,1,5),(9348,1,6),(9034,1,7),(9271,1,8),(9056,1,9),(9482,1,10),(9238,1,11),(8211,1,12),(3879,2,2),(9272,2,3),(9325,2,4),(9831,2,5),(9707,2,6),(8331,2,7),(9568,2,8),(9443,2,9),(9531,2,10),(8584,2,11),(8302,2,12),(4390,3,3),(8631,3,4),(8297,3,5),(8535,3,6),(8587,3,7),(9507,3,8),(9508,3,9),(8103,3,10),(8314,3,11),(9516,3,12),(0x2df5bb,3,36),(0x6ac7d,3,45),(0x25c94,3,49),(4379,4,4),(8273,4,5),(8762,4,6),(8972,4,7),(9134,4,8),(9297,4,9),(8851,4,10),(9312,4,11),(9297,4,12),(0x7abbb,4,36),(4080,5,5),(8625,5,6),(9761,5,7),(8442,5,8),(8738,5,9),(9690,5,10),(8651,5,11),(9224,5,12),(4339,6,6),(8647,6,7),(8798,6,8),(8802,6,9),(8400,6,10),(9248,6,11),(9182,6,12),(5251,7,7),(8501,7,8),(8814,7,9),(9586,7,10),(8123,7,11),(8725,7,12),(4172,8,8),(8297,8,9),(8195,8,10),(9926,8,11),(10118,8,12),(4111,9,9),(8256,9,10),(9845,9,11),(9829,9,12),(3810,10,10),(8406,10,11),(9227,10,12),(4004,11,11),(8328,11,12),(3865,12,12),(0x2efd3,12,43),(0x7fe88e,12,50),(20508,13,22),(0x44aea,13,34),(0x434b8,13,36),(0x39019,13,52),(0x5816d,14,52),(85349,18,50),(0x46c67,22,24),(30723,22,43),(0x413be,22,46),(0xa1461,22,48),(0xfcb24,22,50),(0x72250,24,34),(0x18cde1,24,35),(0x332ee6,24,36),(2789,24,43),(0x228a1,24,45),(0x7ee56,24,52),(0x7923e,24,55),(0x189e3a,28,36),(37179,29,34),(0x2d1f0,29,52),(0x2a1ef,33,34),(0x21961,34,43),(39,34,46),(4171,34,48),(0xa6655,34,50),(0x162a8d,34,51),(0x16c012,34,54),(0x91a5d,35,48),(0xca03f,35,50),(0xbdb39,35,55),(0x99d17,36,40),(0x3eef2,36,43),(0x609c7,36,44),(0x389697,36,46),(0x1432ca,36,48),(7933,37,43),(670,42,43),(75305,43,45),(3311,43,51),(45248,43,52),(0x12bf4a,45,48),(0x11e520,45,52),(0x18b2c5,46,55),(0xc189c,48,49),(0x9e44e,48,55),(0x342340,49,50),(0x5144f,49,52),(0x227f3,50,51),(0x18058c,50,52),(0x3a28b,50,53),(0x8302a,50,55),(2563,51,52),(25909,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12839,![0,3,-4,0,4,-2,-2,2,1,1,1,-2,1]),(870,![0,11,-7,5,-1,2,16,-24,-9,-9,-40,-5,40]),(1071,![26,-33,-40,30,17,18,8,-35,22,22,3,16,-11]),(994,![3,23,-35,0,23,-3,-5,-6,-11,-1,-7,-1,40]),(126,![6,-11,-40,8,17,9,21,16,14,13,36,-28,-24]),(35138,![2,-2,0,4,0,0,1,1,-2,-2,2,3,1]),(478,![21,-18,1,40,0,3,6,7,-15,-23,23,31,12]),(194,![7,6,1,10,18,17,0,16,-40,-38,-33,7,30]),(1872,![16,5,-40,-5,28,-9,-11,13,11,27,-10,-12,20]),(1107,![10,-4,6,29,1,-15,0,-40,14,6,-20,21,16]),(839,![39,32,18,1,-24,-40,-7,16,-14,-2,35,2,28]),(0x59f67,![1,0,0,1,0,2,0,-1,-1,-1,-4,0,2]),(1533,![29,7,-3,33,-14,-1,-7,40,-16,-16,32,-8,21])]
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
theorem conclusion : AffineWireTree.Solves t3080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3080

namespace W113Vega13.C04.N3082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xff66abf37e6a9b6e2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x31eb42bfb34f8acb8,0x1010210101100,[.raw 2 0x1df775f 35 0x1380202933601fa3401fa311930152b0b2901d21d0a1b0a1a5a180a1707b60006a019]⟩,⟨2,0x38e26841c7d146ece,0x1010210101101,[.raw 2 0x1df775d 32 0x1380200043236193532344b31192f322d062b01293224321d1e180a0d01c819]⟩,⟨2,0x3dc6725b637d7210e,0x101201010011,[.raw 2 0x377ddf5 35 0x2933601fa3401fa311930152b0b2901d21d0a1b0a1a5a180a1707b60006a019013802]⟩,⟨2,0x19cbbeabd17f591e2,0x101001210010,[.raw 2 0x377ddf7 35 0x1937693519345031502d0a2b0182230a202a1c2019041306121a0d01eb1b0138020004]⟩,⟨2,0x229dfdb1ced179da0,0x101001210011,[.raw 2 0x377ddf5 25 0x2d312d2c022b50230e1d041c121a02131012020d5a15013802]⟩,⟨2,0x420239396822f1502,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x9790dfaa4ba05aae,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,0x99c5e99c9b46b301c,0x1001010201110,[.raw 2 0x1f77f57 29 0xf380a350f34012b0a230419041806160212020e23150131020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3082.length) := [(0x1cecef79b50fe1def8,0,22),(0x72afa03129e23717c,0,25),(0x46feb56164101038,0,31),(0x2d7f60a4fa166fbe14,0,33),(0x73d3746a1979a43cc,3,18),(0x321f22293337edba0,12,24),(0xb0dd6c703845e96b8,12,26),(0x2224130d50b898fa2,12,43),(0x36b90aa0e5d72d66fa,12,54),(0xcc6aee6c06415e0c,13,13),(0x735fb94951478cea6,13,52),(0x22794fffd68880882,13,55),(0x23f186a7929598fd6c,14,36),(0x94c56948053abd1a,15,50),(0x7d06968bd8edee4,17,52),(0x5346969c15817494c,18,36),(0x29eb19d19c676824a,18,43),(0xbfe7d6ad4eda639c0,18,54),(0x10540d7a5e2bf6890,20,52),(0x5c7314086bf3f474,21,52),(0x2cb4e573d9c54a2de,21,54),(0xad827f1af16e5a060,22,24),(0xd9bb41550637e8c88,22,36),(0x2b6c59ba5c648bf60,22,43),(0x21e7931014bff1aba,22,48),(0xc011b9f9b2229be60,22,53),(0x8681a0b032a4f520,22,54),(0x1b5e7b96fc6303d734,22,55),(0x366551686db4d71c8,23,52),(0x1317ff4fd5895f70c,24,29),(0xbafe0048b3f4187f4,24,35),(0x5aaaec17f439dd6774,24,36),(0x57295a43ffbc77e4a,24,45),(0x5fd9ea92118f1904,25,25),(0x10b6f4064aa08e24,25,34),(0x2bf1e19ee4c034a9c,25,54),(0xca73dcc609fd0daa,28,48),(0x882ad49886b0f011c,29,29),(0x5c28611f8df8878,29,43),(0xbc4fc93ebd6f35f0c,29,54),(0x6fcdfc971de246e66,29,55),(0x2c0221d3a89460e4a,32,50),(0xa531c575260b6a6ec,32,56),(0xff89100d39de5e132,33,52),(0x8f744e99f95f4bef2,33,56),(0x1f0550ff18b16e491e,34,40),(0x154313f2bd798fc6e6,34,55),(0x8c333a30ba6502a4c8,35,36),(0x64e3e6d4b1d42b27dc,35,48),(0x71c8353747c285ce00,35,54),(0x3b1c98f140f3b2bcfc,35,55),(0x548ef85bf3ba00628,36,43),(0x39843bc146487f5e9c,36,48),(0x23192b753462e5a07e,36,54),(0xe7241713ef587656a,36,55),(0x6e1c87268e65dada,38,50),(0x134f6f06b9037aa3f,38,52),(0x2769b0e84c049aeac8,40,49),(0xea8afee9fdafc19a,41,52),(0x464e5e8974e00daf,43,43),(0x8f332d617b19b276,43,44),(0x71c71cf5923d8b1da,43,45),(0x3f7b6328680ece14b,43,49),(0x8387080f67c166b4,43,52),(0x11fbfbcd6db349942,43,53),(0x51a361f25a17469c3,44,48),(0x8806424cd39700e2d,45,48),(0x25d51efde9d3a2966a,45,54),(0x17982e23fa67abed7b,45,55),(0x208e89830ba02f6ab3,46,46),(0x1a3890b9604431e7f,46,50),(0x215cfcc6eb62ef2f6f,46,56),(0xaab76945811bff5ed,47,52),(0x1bd7e15a67124048b,47,54),(0x3e82a748fa6117b53f,48,49),(0x17c470b7b7132e650c,49,50),(0x17901f2fd19f9b9026,49,54),(0xdcd7c5e10ceb41718,49,55),(0xc26b676e135ffe823,49,56),(0x60cfd522be689d46e,50,52),(0x1417f461109fbb73bd,50,56),(0x1d2cda6be8efff6776,51,51),(0x54ad53c06eaf60a20,51,53)]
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
theorem conclusion : AffineWireTree.Solves t3082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3082

namespace W113Vega13.C04.N3083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,26705,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x3cf92,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x20cb4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,67761,0x1102111000,[.raw 2 0x3f5f57f 15 0x1340133013201280209012e020c04]⟩,⟨2,29020,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,5402,0x110101210001,[.raw 2 0x35dddfd 36 0x131020a02000601fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a617]⟩,⟨2,30381,0x110101010021,[.raw 2 0x35dddfd 36 0x1380224020a0601fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a617]⟩,⟨2,7112,0x101001010021,[.raw 2 0x377ddfd 25 0x138021e32192d012b3224021f02190a170a1602140c103c15]⟩,⟨2,0x26794,0x101001020011,[.raw 2 0x377dff5 21 0x1380205370a320a24021f02180216020f020d0f11]⟩,⟨2,170,0x110101210000,[.raw 2 0x35dddff 35 0x131020a040196346431062b012a322432230a1a3c186e160a1201fa0c04a60002c519]⟩,⟨2,0x28856,0x1001010101120,[.raw 2 0x1f7775f 36 0x1fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a61701380224020a06]⟩,⟨2,21943,0x1110010201110,[.raw 2 0x15f7f57 16 0x1340132012e0222020c0a0133020004]⟩,⟨2,82879,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,13301,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12e020c0401340133013201280209]⟩,⟨2,6461,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,1234,0x1010110101120,[.raw 2 0x1dd775f 25 0x1e32192d012b3224021f02190a170a1602140c103c15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3083.length) := [(14173,0,0),(28372,0,1),(28364,0,2),(28351,0,3),(28400,0,4),(28333,0,5),(28376,0,6),(28324,0,7),(28364,0,8),(28323,0,9),(28344,0,10),(28381,0,11),(0xe0c5f,0,12),(0x1ec2cb,0,13),(0x29a7c,0,22),(0x25cae,0,25),(0xa32d7,0,34),(0x1fd7c3,0,36),(0x93a64,0,45),(0xf0e70,0,50),(0x2961ff,0,51),(14065,1,1),(27401,1,2),(27620,1,3),(29348,1,4),(28229,1,5),(28777,1,6),(27224,1,7),(28650,1,8),(29046,1,9),(28106,1,10),(28565,1,11),(27973,1,12),(14733,2,2),(29631,2,3),(27836,2,4),(28439,2,5),(28593,2,6),(28427,2,7),(28404,2,8),(27820,2,9),(28557,2,10),(28775,2,11),(28522,2,12),(14887,3,3),(27494,3,4),(28494,3,5),(28483,3,6),(28708,3,7),(28291,3,8),(27684,3,9),(28484,3,10),(28671,3,11),(28497,3,12),(0x28cbb,3,22),(14170,4,4),(28303,4,5),(27858,4,6),(28969,4,7),(28131,4,8),(28483,4,9),(28374,4,10),(27792,4,11),(28418,4,12),(14271,5,5),(28407,5,6),(28120,5,7),(28375,5,8),(28351,5,9),(28137,5,10),(28293,5,11),(28451,5,12),(14052,6,6),(29008,6,7),(28114,6,8),(28090,6,9),(28381,6,10),(28224,6,11),(28477,6,12),(13648,7,7),(28815,7,8),(28519,7,9),(28548,7,10),(29086,7,11),(27927,7,12),(14126,8,8),(28221,8,9),(28484,8,10),(28112,8,11),(28592,8,12),(14285,9,9),(28154,9,10),(27998,9,11),(28328,9,12),(14348,10,10),(28443,10,11),(28547,10,12),(0x111e9e,10,36),(14197,11,11),(28431,11,12),(14056,12,12),(40810,12,43),(12834,12,48),(0x70b776,12,50),(0x4e922,12,55),(0x5ee2b,12,56),(0x30126,13,52),(7762,14,43),(35732,14,52),(0x3aa3b,18,50),(0x1a675,22,22),(0x1be15,22,24),(21615,22,43),(0xc5a54,22,48),(66346,22,50),(0x23eb4,22,55),(0x1898d,23,55),(0x1768e5,24,35),(0x1a21e4,24,36),(29677,27,36),(0x68a89,29,36),(86319,29,52),(0x5fdc9,31,36),(0x14cc37,34,49),(0x137264,34,50),(0x108b37,34,54),(14220,35,43),(0x12b964,35,53),(0x102b54,35,54),(58975,36,43),(0x257b72,36,44),(0x13db55,36,46),(0x35c58c,36,48),(0x2fda75,36,54),(0x161276,36,55),(59606,43,44),(9686,43,45),(75588,43,49),(16417,43,52),(26686,44,45),(0x65a2c,44,55),(25272,45,52),(0x117892,45,55),(0x7af23,45,56),(0xb0e73,48,49),(0x1266da,49,50),(80100,49,51),(0xddd09,50,51),(0xe9e88,50,52),(0x24807,51,51),(0x7f25e,51,55),(0x40b53,52,53),(0xbcd29,52,54),(0x96b5c,53,55),(0x832a2,53,56),(0x55a7b,54,55),(0x869b9,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58,![0,7,11,4,-37,34,5,-40,-1,-1,-34,6,6]),(49459,![0,3,-4,-1,1,1,-1,0,1,1,-1,-3,1]),(0x276c8,![0,3,1,-3,0,-4,1,-1,-1,-1,-1,2,2]),(1665,![0,17,6,-15,-11,1,-6,-8,1,1,19,-2,-40]),(320,![0,24,17,8,-30,4,-18,40,-15,-15,-1,-14,12]),(2996,![0,5,-2,8,-10,31,1,-15,-6,3,-40,-16,9]),(1135,![0,16,-37,-40,27,-4,0,-19,4,21,-5,-7,-9]),(22,![0,35,-4,-2,-29,-23,13,23,-38,12,-33,40,-39])]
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
theorem conclusion : AffineWireTree.Solves t3083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3083

namespace W113Vega13.C04.N3085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x189f3,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x25154,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,7647,0x1200100111101,[.raw 2 0x1fdf55d 10 0x130020c020006012d02]⟩,⟨2,12609,0x110012001110,[.raw 2 0x35f7f57 14 0x1340132012e060133020c020006]⟩,⟨2,0x20cc1,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,7648,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12e020c0401340133013201280209]⟩,⟨2,12214,0x1011010201110,[.raw 2 0x1d77f57 34 0x3736323564346432052f042b022704261220121978162614280d03901b0131020004]⟩,⟨2,0x21d8e,0x10210101100,[.raw 2 0x3df775f 33 0x13702053523341e31022b1e24201d021910180812040e040d01c80c0182005a1b]⟩,⟨2,80840,0x10120101100,[.raw 2 0x3ddf75f 29 0x13702193414310530012b0a2402190a180212020e160d280c5a003719]⟩,⟨2,67583,0x10120101101,[.raw 2 0x3ddf75d 27 0x13702000446344631032b1c180217021102103c0d01820c019113]⟩,⟨2,528,0x1001102110001,[.raw 2 0x1f5f5fd 14 0x133020c02000601340132012e06]⟩,⟨2,99050,0x1102111000,[.raw 2 0x3f5f57f 15 0x1340133013201280209012e020c04]⟩,⟨2,0x1be1d,0x1001010201110,[.raw 2 0x1f77f57 37 0x1c83601fa340b2b012732230a196e186e165a120a1003c20c04a61701320131012c020008]⟩,⟨2,25856,0x1011011200010,[.raw 2 0x1d75ff7 14 0x136012f012c020c080130020004]⟩,⟨2,4923,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c020c02000a013002]⟩,⟨2,41178,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3085.length) := [(17365,0,0),(34344,0,1),(34334,0,2),(34710,0,3),(0x1c200c,0,4),(34723,0,5),(34712,0,6),(34724,0,7),(34715,0,8),(34736,0,9),(34761,0,10),(34757,0,11),(34757,0,12),(0x471af,0,15),(0xc08b6,0,23),(0x57792,0,25),(0x5150a,0,26),(20375,0,41),(17972,1,1),(35085,1,2),(34431,1,3),(34783,1,4),(34302,1,5),(34456,1,6),(34359,1,7),(34280,1,8),(34334,1,9),(34850,1,10),(33644,1,11),(34016,1,12),(18109,2,2),(34400,2,3),(34086,2,4),(34406,2,5),(34243,2,6),(34349,2,7),(34493,2,8),(34313,2,9),(33911,2,10),(34985,2,11),(34409,2,12),(17320,3,3),(34710,3,4),(34722,3,5),(34685,3,6),(34865,3,7),(34630,3,8),(34604,3,9),(34823,3,10),(34761,3,11),(34543,3,12),(0x1f6a1,3,13),(0x93ed4,3,24),(0x80073,3,36),(0x9f56d,3,53),(17556,4,4),(34635,4,5),(34675,4,6),(34883,4,7),(34395,4,8),(34468,4,9),(35273,4,10),(34485,4,11),(34483,4,12),(17732,5,5),(34764,5,6),(34594,5,7),(34366,5,8),(34403,5,9),(33838,5,10),(34814,5,11),(34974,5,12),(17385,6,6),(34729,6,7),(34796,6,8),(34798,6,9),(34760,6,10),(34490,6,11),(34662,6,12),(17351,7,7),(34588,7,8),(34717,7,9),(34847,7,10),(35061,7,11),(34990,7,12),(17647,8,8),(35297,8,9),(34718,8,10),(34594,8,11),(34874,8,12),(17557,9,9),(34986,9,10),(34416,9,11),(34509,9,12),(18067,10,10),(34476,10,11),(34680,10,12),(0x39f4e,10,43),(17990,11,11),(34926,11,12),(17093,12,12),(42658,12,14),(0xc01ef,12,24),(0x2eb66f,12,48),(0x4a4a9d,12,50),(27195,13,14),(72781,13,29),(0x22c82,13,33),(0x4693b,13,50),(26312,13,52),(0x616ec,14,36),(11392,14,43),(10794,14,50),(0x1fcc0,14,52),(65930,15,52),(8450,16,43),(0x2be11,17,52),(0x2544c,18,40),(50730,18,43),(7128,18,48),(0xea36a,18,50),(0x439a2,18,51),(85801,20,52),(0x2f640,22,24),(0x73962,22,36),(4725,22,48),(61294,23,52),(0x21f08,23,53),(66097,24,29),(0x2e328,24,35),(0x60cf5,24,36),(1902,24,52),(0x1ac084,24,54),(0x4e3fd,25,50),(0x5424a,25,52),(0x3959a,26,52),(5420,28,43),(9379,29,43),(0x2946b,33,52),(0x1403de,33,55),(0x118643,35,36),(0x1a1d9,35,43),(0xc08f4,36,40),(0x24c55,36,43),(0xf6013,36,48),(0x1868b0,36,50),(49219,36,52),(0xd5e8a,40,49),(0x14b318,40,53),(5080,43,43),(9409,43,44),(30465,43,49),(0x11b8f8,48,53),(0x53dce,49,50),(11712,49,51),(0x52e00,49,53),(0x83749,49,55),(0x90f2c,50,52),(0x1fc23,51,55),(0x106579,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(761,![0,15,-27,3,13,40,7,-6,-25,-18,-27,-29,-2]),(33629,![0,0,0,1,3,0,-1,2,-4,-3,3,4,0]),(156,![0,4,4,7,29,-2,-11,17,-40,-34,26,36,1]),(1186,![0,26,-23,1,18,-22,4,-1,2,10,40,-32,-9]),(1474,![0,10,1,12,10,-9,4,-16,-8,13,-7,4,40])]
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
theorem conclusion : AffineWireTree.Solves t3085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3085

namespace W113Vega13.C04.N3088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x745ce73,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xc5b4b87,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3253b47,0x210110101100,[.raw 2 0x3dd775f 10 0x1390130012d06013702]⟩,⟨2,0x1673a2e,0x1010110201101,[.raw 2 0x1dd7f5d 29 0x13902693528340f336931412d0b2b012601a023341c2419200d01fa17]⟩,⟨2,0x63bc34f,0x101201010010,[.raw 2 0x377ddf7 38 0x1fa374b3501fa34193301e131322f7d2d0f2b0227032603902401f01d018c1806a01b013902]⟩,⟨2,0x18cf641,0x1101001010021,[.raw 2 0x177ddfd 31 0x137022d36193419320a282824282204210c1f041d0418041702160a144b1b]⟩,⟨2,0xca0d24,0x101001210010,[.raw 2 0x377ddf7 29 0x693528340f336931412d0b2b012601a023341c2419200d01fa17013902]⟩,⟨2,0x26c9ef,0x1110010201111,[.raw 2 0x15f7f55 16 0x139013701340132012e02220c013302]⟩,⟨2,0x234332a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xc1d6230,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xc621495,0x1001010201110,[.raw 2 0x1f77f57 38 0x1fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a61701320131012c020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3088.length) := [(0x1441a3,0,0),(0x287823,0,1),(0x2878d6,0,2),(0x287d7f,0,3),(0x287f98,0,4),(0x287fa6,0,5),(0x2883f9,0,6),(0x2880ed,0,7),(0x28842c,0,8),(0x287f24,0,9),(0x287da0,0,10),(0x288223,0,11),(0x287e26,0,12),(0x3ea8e1c4,0,14),(0x891e593,0,15),(0x1ad5d53f,0,24),(0x3249ac025,0,36),(0x1ab2904c,0,45),(0x1901c8f16,0,50),(0x60a7b85,0,52),(0x143ed9,1,1),(0x287eb8,1,2),(0x288523,1,3),(0x287eda,1,4),(0x28810e,1,5),(0x287e42,1,6),(0x287ffb,1,7),(0x287deb,1,8),(0x288242,1,9),(0x2883a2,1,10),(0x287869,1,11),(0x288226,1,12),(0x1441f8,2,2),(0x28858a,2,3),(0x287f51,2,4),(0x288037,2,5),(0x287c71,2,6),(0x287ebd,2,7),(0x287b2c,2,8),(0x287dff,2,9),(0x2882aa,2,10),(0x287e8c,2,11),(0x28816f,2,12),(0x5ba1624c,2,52),(0x143ff5,3,3),(0x287ec9,3,4),(0x287ee5,3,5),(0x287b7a,3,6),(0x287d07,3,7),(0x2879e8,3,8),(0x287c17,3,9),(0x287d11,3,10),(0x287fa5,3,11),(0x28808b,3,12),(0xf67842,3,43),(0x106f33ab,3,57),(0x143fa2,4,4),(0x287f3c,4,5),(0x287efb,4,6),(0x287eaa,4,7),(0x287f5d,4,8),(0x287e9a,4,9),(0x287e72,4,10),(0x28807e,4,11),(0x287df6,4,12),(0x1440cd,5,5),(0x287d63,5,6),(0x287cc4,5,7),(0x287e8e,5,8),(0x287de7,5,9),(0x287a86,5,10),(0x287f32,5,11),(0x287c8a,5,12),(0x144152,6,6),(0x28805e,6,7),(0x2880a8,6,8),(0x287d87,6,9),(0x287c5c,6,10),(0x2881f9,6,11),(0x2880df,6,12),(0x14403d,7,7),(0x287ec4,7,8),(0x287eb7,7,9),(0x287fbd,7,10),(0x287f63,7,11),(0x2881ae,7,12),(0x1441b1,8,8),(0x288072,8,9),(0x287d1b,8,10),(0x2880f3,8,11),(0x287a4c,8,12),(0x144177,9,9),(0x2880fc,9,10),(0x287aee,9,11),(0x287c3b,9,12),(0x144297,10,10),(0x287d83,10,11),(0x287f1e,10,12),(0x5e611c2,10,43),(0x14449b,11,11),(0x287cfa,11,12),(0x14451c,12,12),(0xe1e3031,12,43),(0x23697e5e0,12,50),(0x122ae1f50,12,52),(0x759545,18,24),(0x42de60e,18,48),(0x457090c,19,52),(0xaaaf5b8,22,24),(0xa94f1a0,22,48),(0x947bab,23,57),(0x4f52120,24,29),(0x5924046,24,34),(0x8500f252,24,36),(0x12449c2e,24,52),(0x5275b6ea,24,54),(0x20a90e6b,24,55),(0x705a9bd,24,56),(0x905dd0c,24,57),(0x2af67a0,26,52),(0xe2cf3a,29,29),(0x1a3e320,29,33),(0xafd5acd,29,51),(0x14acfa89,29,52),(0xe113f0,29,54),(0xf1937ad,31,54),(0x199bd367,33,36),(0x933e7e4,33,45),(0x4ab1148,33,52),(0x7be0bb9,33,54),(0x63b18c7,34,43),(0x153d0a6,36,43),(0x2d601ef3,36,46),(0x8477cd2e,36,52),(0x5425aa56,36,54),(0xb27ed81a,36,56),(0x390adca,40,53),(0x27815c9,43,49),(0x2237a11,43,52),(0x7a174b,43,53),(0x80adf1,43,54),(0x5d14038,43,56),(0x13409bb,43,57),(0x168963ed,45,46),(0xbc74d08,46,54),(0x1a26d925,46,57),(0x3e52350f,48,49),(0x2f06c14f,48,50),(0x5f9a94e6,48,52),(0x7059a4c,48,53),(0x636c0542,48,57),(0xa46c8046,49,50),(0xcef9d18,49,51),(0x106431b,49,56),(0x22a9fda5,49,57),(0xc4b8c41,50,52),(0x4620bd33,50,53),(0x5815ab00,50,57),(0x3a18aa0,51,51),(0x47cbfc9e,51,53),(0x19b27565,51,56),(0x509addfb,53,55),(0x1472c749,54,56),(0x15558c5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14bb116,![0,0,1,0,3,-4,-2,3,0,0,4,2,-1]),(0xa0cd0,![1,31,-32,-2,22,-11,-5,0,14,14,-3,-40,6]),(0x1e6bcb,![29,40,18,-36,-3,-19,-6,-8,-12,-15,-22,15,-2]),(0x2702c2,![2,7,-12,6,-2,25,4,-8,-1,-4,-40,-23,10]),(0x6f032,![6,-5,19,13,1,-6,13,6,-22,-37,-15,34,40]),(0x2215f,![14,10,-20,-21,-7,-23,20,21,3,11,12,-25,40]),(0xd8c67,![40,-26,-29,-27,4,-1,23,2,29,-6,-22,33,-22])]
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
theorem conclusion : AffineWireTree.Solves t3088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3088

namespace W113Vega13.C04.N3089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x324b7,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,2268,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1d566,0x1102111000,[.raw 2 0x3f5f57f 15 0x1340133013201280209012e020c04]⟩,⟨2,0x25fa1,0x101001020011,[.raw 2 0x377dff5 21 0x13902000405360a32021f02180217020f020d0f0f]⟩,⟨2,53062,0x101001010020,[.raw 2 0x377ddff 27 0x139021932012a012901aa240a210a1f0a1a0a172c160a10018715]⟩,⟨2,1913,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,57776,0x1001102110001,[.raw 2 0x1f5f5fd 14 0x133020c02000601340132012e06]⟩,⟨2,4533,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x211a6,0x1001010101120,[.raw 2 0x1f7775f 40 0x1fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a61701390132012c022402000a]⟩,⟨2,14333,0x1011010201110,[.raw 2 0x1d77f57 38 0x2933902933602933404a63218270b26142001821a03cc1601821401820d0dd6170131020004]⟩,⟨2,18524,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013302]⟩,⟨2,0x32ba7,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,3745,0x110101210000,[.raw 2 0x35dddff 35 0x1320131012c0601963464313230062b012a0a1932180a17781602ac0c04a60002c517]⟩,⟨2,18746,0x1010110101120,[.raw 2 0x1dd775f 27 0x53605340f321424041f04190216061404100a0c23150139020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3089.length) := [(21016,0,0),(42060,0,1),(42078,0,2),(42118,0,3),(42092,0,4),(42107,0,5),(42115,0,6),(42105,0,7),(42108,0,8),(42124,0,9),(42056,0,10),(42103,0,11),(42078,0,12),(0xc453a,0,13),(0x401ca,0,20),(0x1654c8,0,24),(0x3b993,0,29),(0x6403f0,0,36),(16495,0,38),(0x1ce0e,0,41),(0x10fb22,0,45),(0xbcf58,0,50),(21112,1,1),(42029,1,2),(42049,1,3),(42055,1,4),(42280,1,5),(42128,1,6),(41942,1,7),(42041,1,8),(42068,1,9),(41718,1,10),(41982,1,11),(42171,1,12),(21366,2,2),(42314,2,3),(42048,2,4),(41683,2,5),(41965,2,6),(42099,2,7),(41946,2,8),(41925,2,9),(42363,2,10),(42559,2,11),(42141,2,12),(21266,3,3),(41941,3,4),(42315,3,5),(41938,3,6),(42075,3,7),(41953,3,8),(42065,3,9),(41989,3,10),(42040,3,11),(42095,3,12),(62965,3,49),(0xd0518,3,53),(21073,4,4),(41953,4,5),(42145,4,6),(42133,4,7),(42166,4,8),(42115,4,9),(42257,4,10),(42179,4,11),(42050,4,12),(21498,5,5),(42076,5,6),(41844,5,7),(41990,5,8),(42205,5,9),(41222,5,10),(41462,5,11),(42182,5,12),(21064,6,6),(42112,6,7),(42146,6,8),(42115,6,9),(42116,6,10),(42034,6,11),(42082,6,12),(21132,7,7),(42205,7,8),(42136,7,9),(42572,7,10),(42172,7,11),(41954,7,12),(21091,8,8),(42145,8,9),(42297,8,10),(42048,8,11),(42047,8,12),(21072,9,9),(42122,9,10),(41955,9,11),(42051,9,12),(21685,10,10),(42500,10,11),(41807,10,12),(75408,10,43),(21376,11,11),(42182,11,12),(21096,12,12),(0x91f8e,12,22),(0xdcb61,12,24),(13758,12,43),(0x693ec9,12,50),(0x58f9e,12,52),(0x88ddd,12,55),(0x2168b,12,57),(21050,13,52),(0x1ef4f,13,57),(0x4928a,14,54),(24461,18,22),(0x2906a,18,50),(0x20cbb,18,52),(0x1ea5b,22,35),(6854,22,43),(0x46d5a,22,48),(16564,22,49),(17345,22,57),(1476,23,53),(0x18ff4,23,56),(61958,23,57),(0x6e552,24,35),(0xad21c,24,36),(33324,24,44),(0x2dfc7,24,49),(0x5fcdc,24,52),(0xff565,24,54),(0x36e98,29,52),(0x2b294,29,54),(91101,29,57),(0xa0a6f,31,36),(0x51afc,31,54),(0x1a6e64,34,50),(0x183138,35,53),(0x6a079,36,46),(0x309ea1,36,48),(0xfbf2d,36,52),(0x15f02c,36,56),(0xb5e84,36,57),(2507,38,52),(0x5593d,40,53),(53161,43,44),(5631,43,45),(9339,43,53),(29950,43,56),(0x8e1a0,44,57),(0x2925a,45,46),(0x2f80f,46,46),(74863,46,54),(0x56ff3,48,54),(0x1265ca,49,50),(0x6db65,49,56),(0xd861f,50,51),(0xabb47,50,52),(0x70a78,50,53),(0xe7028,51,53),(0x424c8,51,56),(0x30089,52,55),(0x2b08a,52,57),(0x5ba92,53,57),(0x79e1a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(117,![0,9,2,0,-37,40,1,-37,-2,-4,-33,6,5]),(3227,![0,10,-15,4,-6,35,0,-14,-4,2,-40,-22,7]),(2073,![0,4,40,23,-10,-3,-12,-15,-18,-14,-21,33,17]),(3649,![0,13,-10,-40,12,-18,10,-14,4,-5,-19,20,11])]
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
theorem conclusion : AffineWireTree.Solves t3089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3089

namespace W113Vega13.C04.N3090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6d39d8c1e695baa3dfa7c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x30acd7a686a1eb0ca41ca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x28e5299fe52542493215e6,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1938012b01261907012c02]⟩,⟨2,0x3c41f45e7edc19a789098,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf3805350534053305320a2d021d061802160a0c1915012e02]⟩,⟨2,0x10691439ed49b077a4a2ec,0x1102111000,[.raw 2 0x3f5f57f 15 0x1340133013201280209012e020c04]⟩,⟨2,0x46024e4d4bc4467c13752,0x1011010200111,[.raw 2 0x1d77fd5 31 0x3238193614331932012b01a022161d0c181e161815320e01b9170131020304]⟩,⟨2,0x74279123aa892e0100db2,0x1011010200110,[.raw 2 0x1d77fd7 35 0x19b3650354b331e32012b02190a181e161614360e140d5a0c01eb1901310203020006]⟩,⟨2,0x47824fc2d0ad84184d174,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x133020c04012e020304]⟩,⟨2,0xa158974dad1daab898546,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0xcf5d835114ff58695521c,0x1101001010021,[.raw 2 0x177ddfd 34 0x1370201b43801e13655341e333c320f30052b1a20441f161d221c5e14061003a41b]⟩,⟨2,0xc6cb9d77b657e6cd41932,0x1001010201110,[.raw 2 0x1f77f57 43 0x4b3802de36323504a6341b2b012a062701fa23141901f01801fa1601961207b60c09fb1b0131020a020006]⟩,⟨2,0x79aaa48d1fb5e487ec788,0x1110010201110,[.raw 2 0x15f7f57 14 0x136020c020b0203080133020004]⟩,⟨2,0x17cec9aa28cdac61405016,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2f93b556ab0109c3436,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040133020c04]⟩,⟨2,0x2e47e98f2bb66b53104b6,0x111021000011,[.raw 2 0x357dff5 11 0x12c021938012b01261907]⟩,⟨2,0x6084b0c6363371a7ac2e,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12e020c0401340133013201280209]⟩,⟨2,0xfaf584fdb6d9a0909184,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e020f3805350534053305320a2d021d061802160a0c1915]⟩,⟨2,0xe285bfc8fa58e93afea20,0x101101010021,[.raw 2 0x375ddfd 36 0x503850372d34193314312330042b3e1d241b041a04180417161201eb1b0136020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3090.length) := [(0x5103eb90059c8e6998f48,0,39),(0xd9a450578e5228146a64c,0,42),(0xe236c7f05d14b6027cb04,3,24),(0xdcfb3bede7e13417c73a,3,38),(0x4f085b079f7fd5025af388,12,13),(0xa452f7c95a36ab0f7c854,12,43),(0xbdab86f9565a0f3c0847c,13,22),(0xd382463cd9695cabca6d8,13,29),(0x11b7e2b4d02ab1d6c5fd8,13,43),(0x12e5b962f1a6c58e02b0ec,13,55),(0x1fc4df5ecbd901f793e2,14,43),(0xe677f84157077033981b2,14,46),(0x53cb404199093d8d3658fe,14,54),(0x2227fae5d9a57ba9f331b6,15,50),(0x17a0270dcea9eb377eb44,16,50),(0x2a2a2078c59d81e1e3554,18,51),(0x15aafb39f2c94153abbc56,19,50),(0x647aba67a83c572ad2fb6,19,56),(0x1814f00daf675575cd7b0,20,43),(0x233db7300fb0e3dab50ace,20,50),(0x65f06b37d395311d4fdd4,20,52),(0x105250e3656e461b12d416,20,56),(0xb27a5ebd723266b746cba,21,52),(0x7076d0f127e6ebeb10614,22,22),(0x8a1bb1bbc69faea500794,22,25),(0x3d44fb71c21c9eb4cfde8,22,26),(0x1bfd3dfe03deae9bbe05f6,22,51),(0x1f46601b7602fd5c195fe2,22,52),(0x31cdad6693854fec3ead88,22,54),(0x1b5663a0239618aad1d0c,23,52),(0x126705930af2cb0b8428a4,23,56),(0xee61dde54c005fd2867ecc,24,36),(0x88c4aaaaf0b70c7d150c,24,43),(0xa8d766425f0495477be80,24,49),(0x8049ccf5c5a6db4817fda,24,52),(0x3beaa406a25a9490b8fad6,24,54),(0x5981854482315a86569b3e,24,55),(0x2a4f46823e18e06608151c,24,56),(0x311101120370f05a78fc8a,26,50),(0xb28dea23408e5d038e4ae,26,53),(0x249c4c2e830f05f525b25a,26,56),(0x2ae66ebeda5a9108a38510,27,54),(0x23734f822d657f1d25c7b2,28,50),(0x11ab307aa73582d2e74eb2,28,52),(0xeb5ed7b17c3e7a504926,29,43),(0x537db554c22d05eaffdc4,29,52),(0x5198b6a3eeb7b531d8ced6,29,56),(0x221bd2ceb5056b60e62228,31,46),(0x758f9edc11d8842323d0e,31,48),(0xc12ce5e7b505d24bca884,31,54),(0x6e99dc12d62e3737835f08,32,36),(0x144d766accfb27461be09a,32,53),(0x36775fe1898fcc619beb88,33,36),(0x26dd2b8247f79a4405bc0,33,50),(0xaf8f9a5717c2423c24f4ee,35,53),(0xacef3acdde0dbb084daea,36,43),(0x7a56d363a7972ec2ccb374,36,48),(0x1c00059c23eb97b18a1cc,38,52),(0x1086991be833d593eff0,39,43),(0x17215bac0ef70251c07d5,39,48),(0xa9215f116db3c03b470b0,40,53),(0x101a5a74cd9594e4e319f,41,50),(0x3b734286d2db9feb5832,41,56),(0x2ee494d81c8d1d8a681b,42,43),(0x2230d7281f75ee4461f66,42,52),(0x35c6af8c7bd152854596,43,43),(0x5c73816b1feea79977b58,43,45),(0x5c39020841649fa8b29de,43,53),(0x17d475c208e50a3456b431,48,48),(0x3487e6aff7c82dd5c50277,48,49),(0xa7816c9e5e063535f08cde,51,51),(0x55b67be10f49e8dc62123b,51,53),(0x72c2bf1ffc468f2f43c810,55,55),(0x158d8efc0651be5896027a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3090

namespace W113Vega13.C04.N3092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1c5975047e929fc0e5f5aa604,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x15b0be956c6c7c1effdde912c,0x1000120101100,[.raw 2 0x1fdf75f 29 0x136020f35053405310530052d0a2c061d041c061a0218040f080d2319]⟩,⟨2,0x86c301ce1309f4148b9a6c42,0x100100111200,[.raw 2 0x37df57f 19 0x130020a35052f021d02180216040e0a0c0f0f]⟩,⟨2,0x15b3f9fb5eaa95a8b30b9f9b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x343bf23bac28bcd565dc4604,0x100100211100,[.raw 2 0x37dfd5f 23 0x13002053505330531052d0a2406160212020d0a0c0a13]⟩,⟨2,0x2bc87bb75bed735ebd29bc42,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1350130012d0222040c0a012802]⟩,⟨2,0x9e00893b3b246e7040bd0ec0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14360a3505340f3205310f301424041a06180217080d2817012c02]⟩,⟨2,0x19558b1e8fc66b17e06273710,0x1010010201110,[.raw 2 0x1df7f57 41 0x135013401320222020c0a73336e315530552c012a3c22161d0a1c0a1a16182212220e02d40002981b]⟩,⟨2,0xa09dd3d16b8029b276db5ca0,0x1001010201111,[.raw 2 0x1f77f55 31 0x2ac36193402932c0c2b022a0a1f01961a018c1601821205bc130131020a04]⟩,⟨2,0x831a8ab8d7a7dd97b96eaaac,0x1011012000111,[.raw 2 0x1d77fd5 21 0xa35052f021d02180216040e0a0c0f0f0131020304]⟩,⟨2,0x1a7092fda981e5dab92ec5f8c,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x395d0f191a8ef2ed67bc1358,0x1010010100121,[.raw 2 0x1df77dd 38 0x1350222020c0601ff34643223303c2f052b0182240c21581d0c1a1a1826120a0f0e0d029d1b]⟩,⟨2,0xd55796eb9f31ca7c505a5592,0x100200111100,[.raw 2 0x37ff55f 19 0x130020a360535052d061d02170216140c0a0f]⟩,⟨2,0x82d60a2751807b7e72e517bc,0x101101010020,[.raw 2 0x375ddff 36 0xa3641344131052f032b381d1a18021202110210060d640c018c1901350222020c020308]⟩,⟨2,0x24a8664878c1450544e8fda2,0x10010100121,[.raw 2 0x3df77dd 31 0x1350222042d3632342d32052f022b0221141d021814120210140d0a0c3719]⟩,⟨2,0x3915dfe7fcfa85834a3a76de,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13602482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x7656c924525ba0ab361fa78,0x11012000111,[.raw 2 0x3d77fd5 12 0x1350209040131020c020306]⟩,⟨2,0x957cd371c32530eeec7eead6,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302012e0222020c020308]⟩,⟨2,0x24fdc090522b2d9e1b00dbb0,0x1101211000,[.raw 2 0x3f5dd7f 17 0x1340133013201280209012e0222020c06]⟩,⟨2,0x67584ad5c24578b2c15705b0,0x110101210000,[.raw 2 0x35dddff 31 0x131020a0402ac36193402932c0c2b022a0a1f01961a018c1601821205bc13]⟩,⟨2,0xa7e83d081c35100d11b1b732,0x1101101010020,[.raw 2 0x175ddff 35 0xa3641344131052f032b381d1a18021202110210060d02fc0c018c1901350222020306]⟩,⟨2,0x5a767b2725829970e79d87a,0x1101101011020,[.raw 2 0x175dd7f 31 0x2d3632342d32052f022b0221141d021814120210140d0a0c37190135022204]⟩,⟨2,0x430074d9fa0922ec60e0b668,0x10021000111,[.raw 2 0x3dfdfd5 21 0x13502053605340a22021d02180212020f020d0a11]⟩,⟨2,0xd70d7cbcc7cab00a7a8d03fc,0x110012000110,[.raw 2 0x35f7fd7 14 0x1350130012d020c080128020c04]⟩,⟨2,0x33b28dc9cb9dd1597230680a,0x100102110000,[.raw 2 0x37df5ff 21 0x131020a35052f021d02180216040e0a0c1e030f11]⟩,⟨2,0x3a5908c331f0b4eff75a6ac2,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x2694fb7fdc49e6894cec0f04,0x1001011200011,[.raw 2 0x1f75ff5 18 0x135013401330222040c02000c0130020a04]⟩,⟨2,0x4713392dc97ef796fcdf64d6,0x10011001120,[.raw 2 0x3df5f5f 32 0x13501340132066936042b01d2222e1d041a04132a120210020f020e280d7317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3092.length) := [(0x8fc1cd6123f9f0c6a1ce01c0,3,38),(0x12fc36d3837fae2dfe902f738,13,13),(0x105474781f28dd5492db0a5d0,13,14),(0xb4740483c980a39e678bb678,13,18),(0xcba52068320bdafd26a07284,13,22),(0xacd4ff02928602efc1bbe40,13,43),(0x20324ede82fd7cfd567c54400,13,52),(0x2e69ea57cbc379871ef766aa,14,43),(0x1157d010387667fa7da00d2f0,15,15),(0x1ae44c34cb50d236fce46376e,15,48),(0x2fda51067944d13e72b0dc0da,15,54),(0x282415e4154533196d0ecdec,16,43),(0x1314611696256c5a9bf8724d8,18,18),(0xa74d4702523f951b5884a660,18,19),(0x144228840589d47759a1b27b8,18,24),(0x537644f621ff185651e7c968,18,25),(0xdda8a692c1fc54defe87bb20,18,29),(0x68738fb1d375136ef08aba0,18,43),(0x92b8717d9a7d191b239980aa,18,51),(0x1976d5b501afa1970c929f76,19,43),(0x6790915c7e25aeb92218e480,20,22),(0x1b35193ec37b8d2cab3132654,22,22),(0x778718a217227a7a680f03c0,22,25),(0x1b0a4b555620005aa5d259380,22,52),(0x1e3a35b999c5c8f44fcef8390,22,53),(0x131b03d57cb84c703a520f098,24,25),(0x20a38f1b8bb6f019654033f8,24,43),(0x127739b8f9598f99dea8e82d6,24,49),(0x7610ea0903cc61be13a9603c,25,26),(0x327804fa03d597d4dad3d190,26,52),(0xcf0a7536a53cd4a6908be41c,27,52),(0x29301f00811f0c9be1102e4ac,28,29),(0xde2298c8f1d4c421f96440d4,28,32),(0x312f61081f753b4db3ba0730,28,51),(0x1e8c8727a9a9d73f8d1aaf8be,28,53),(0x8147fc17abdee2d204d262e,29,42),(0x4fff9c6dd1db3cfcfd18c9d0,29,43),(0x8538f84f24d25940ea636ec,29,51),(0xc349ba2f00b0a934a78b6d66,29,52),(0x1684de64f0c9736fc7977758a,30,50),(0x21a0a76f5b6ea0bad4306bdc,31,31),(0x6a3782f140215e6769f12bc8,31,32),(0x5a4c0a8038a58a6c7c6f7a98,31,33),(0x14cbe7bb339b06f6ef7cbb178,33,52),(0x35b39c02f0bafeda9fb039a,35,38),(0x1b1f51281f87b7f16808c3f9,38,49),(0x551cbb3c1154223378160651,38,52),(0x128e6d9159154a651ba36875,38,53),(0x6e51469a35fdd05c7ce2b580,38,54),(0x209d5810117f90c0f09b8f1,39,43),(0x65e8778cfde3d5df422ab49f,39,50),(0x91e75326d09a8019c5a845c2,39,53),(0x2b9dc8bf1b187e1fabf321e5,41,48),(0x125dc76facd2f810dbbc2a54,41,50),(0x80f9b7d544e7e6a6a78d9c3,41,52),(0x37c5a708555a9e276f109cad,41,53),(0x13230426d87c0138b289dcf,42,43),(0x3822af0860003f1ebf142857,42,48),(0x936271f48b803eb53584c1,42,49),(0x1b2ff98ec38c91926a03b4d2,42,52),(0x53b198eecf18b9e2aed8040e,42,53),(0x3ba8b4ff3d9667a1cab817c2,42,54),(0xd4110964c1a5a203ec44b2c,43,52),(0x7f906664513ae783cf9d340cd,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3092

namespace W113Vega13.C04.N3093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x52ac6eb53f8e5db9a863c2431d40ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x56aa9bc9c97be2dd74c424d20db67c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xc2bdc0e8ea151537698e38ebccdc3c,0x100100111200,[.raw 2 0x37df57f 19 0x130020a35052f021d02180216040e0a0c0f0f]⟩,⟨2,0x13ef8c40337061f418712ab6febee8,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c040135020904]⟩,⟨2,0x67afc48d13fe3b2a328f003793c5c,0x1011010200111,[.raw 2 0x1d77fd5 30 0x233505331932012a0182220c1d0a190c181816180e140c78170131020304]⟩,⟨2,0xd7271ef7530d15d18016b0470d6832,0x1001010101120,[.raw 2 0x1f7775f 34 0x1fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a6170136022404]⟩,⟨2,0x35b2a01a02fd508fa5a362734e9320,0x110101010021,[.raw 2 0x35dddfd 34 0x13602240401fa3401c8310b2b012732230a196e1801be160a120a1003c20c04a617]⟩,⟨2,0x1beda8354a0ecc696072400ec376d0,0x111001010021,[.raw 2 0x357ddfd 23 0x1360214341431012b50240818021710160210280c2d13]⟩,⟨2,0x1dfb7e5eb5dc42ec109b57a5b70704,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x4f7c54ee736ca8169d4c70d255bf8c,0x101101010021,[.raw 2 0x375ddfd 38 0x28342331022b1424221d121802130612020e040d280c0196005f190135013401320222020c0a]⟩,⟨2,0x4129a684b3d5d5a8c07f273a0925a8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x370bb3c1d152333a33b5eab4788ac0,0x1000110101120,[.raw 2 0x1fd775f 23 0x14341431012b50240818021710160210280c2d13013602]⟩,⟨2,0x150046b3930a3a834b4b6c57041a7a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13302012e020c020306]⟩,⟨2,0x5fa55640c0525a433de4c61eee5a5e,0x101101210000,[.raw 2 0x375ddff 33 0x1936283323312330232d012a0a22021d0c180e12040e691701350222020c020308]⟩,⟨2,0x58bec167e7c20ef13ba369a00a01a0,0x101101210001,[.raw 2 0x375ddfd 41 0x73336e315530552c012a3c22161d0a1c0a1a16182212220e02d40002981b0135013401320222020c0a]⟩,⟨2,0x6f316ed960eac20aba4472c59e8dc,0x110012000110,[.raw 2 0x35f7fd7 14 0x1350130012d020c080128020c04]⟩,⟨2,0xb4685c009a6d2a48e1b2ddec43e4e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x55e235e8cd122cbd428f4744aefff0,0x1110012000111,[.raw 2 0x15f7fd5 15 0x12e020c0401340133013201280209]⟩,⟨2,0x95c16573dc46b9bde10860ab84b36,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013302]⟩,⟨2,0xb8665dbdfb44925dae6341621b8e2,0x1011011200011,[.raw 2 0x1d75ff5 23 0x53505330531052d0a2406160212020d0a0c0a13013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3093.length) := [(0x842303280b083b3a16f5a1e941a0d8c,0,13),(0x495478cc91d8fa038db5c37716b10,0,22),(0x11bb8c4c7ad886f9fdbd34df6ca688d4,0,34),(0x37ffa48d43abcefd4d77c9432c5cae4,0,44),(0x1a72969d982c47b2316399708afb6c80,3,34),(0x4e91cdd740d44df3f529e1d6017d8c,12,16),(0x40dbe9ed0b8379a84e7f8cab4eedd84,12,22),(0x288bd26b59dfb38fcd5e7efb4cb98f0,12,24),(0xa703f9955f6a00d007cbe808ef0414,12,43),(0x2bca9c3d1749fb27d260378a6e1dbf8,12,50),(0xbac57784438d3225c361d14117de94,13,29),(0xbc4d84f7b3d30aa41d13e97b9a7ef8,13,34),(0x1e0ec6b20ad718d356a3eedea713a78,13,36),(0x251b5077c49aa61503aff0c82c5cfc,14,14),(0x76a5d6ea129545e86780076ca4f1b54,14,36),(0x1b6d9e5e9f6dc501046efbc45723bc,14,45),(0x16375dd98087ebe60b552a8e77c3524,14,52),(0x12b44320904915dfe32c47e2444ab88,15,36),(0x1b346a880c36229a98ef262ab45568,16,48),(0x1fd48f808f446c6ea304d498723b80,17,52),(0x3b8ce665800152deb5e6a03522b44,18,43),(0x44af426ec084a383e65eaad50cfc318,18,50),(0x138ff024823c3a12fbfbe23bfbc2c20,18,51),(0x16ce9e283f58c8df12b7983e1fd539e,18,52),(0x11674798790beb3014e4ca5f3654482,18,53),(0x1a471b0a068d5cea751e39e7891240e,20,53),(0x3cd91301f46ec58ce10127bf0459fc,22,22),(0x14fb503d241839a1468ec02b2689f58,22,48),(0x251ee17b1b5e7418d8307924e1b8bee,22,53),(0x7b5c2a3042ba0c4cedf1dd332690c4c,24,34),(0x4c2d226e8893bb832276750201980c8,24,35),(0x9089f5ddd1c19d7b2c2a087a01f54b4,24,36),(0xa9e62274feb410b342a92f1cda86,24,43),(0x11b50a1e13c1ec431fd81fd1b50824,24,49),(0x2676856ef05ca1f0efd066062e48406,24,52),(0x782f9453f8f1e25a311cb495304b8,24,53),(0x1c713ec4e7c5f698bf6d99c39043a42,24,54),(0x16789c589d8669c84e25d70b7638aa8,27,53),(0x95600a30e9e446895bc704c9636a2c,28,52),(0xc47ea772c193c42501a3e8510a8ce,29,29),(0x6cd77b0dcc2b8f1acc6b8f34883c4e0,29,36),(0xed25e5b57b88a8d55cf2fc15b978,29,43),(0x20a8407ba83065536bd9d6156921010,29,49),(0x409e9adae8c85a4ef4e7f6ea63edf0,29,52),(0x560931113616b26dddc5cd72cedff0,33,36),(0xf907bcbc2c238316c6ee564dbd77ae,33,52),(0x4e8b6a0f127cfedbb2ca0b222551fe,34,43),(0x7bab7caf2c557744bae897a39b928c8,34,50),(0x1fd5a8d1fc850bc9dbbdc9212d2dae6,34,53),(0x190585a89b52c5c585800843f2519a,36,43),(0x1ac76b605986cb58a94c1cb8317f1130,36,48),(0x76ddcbac53345fbb9259ef01b606128,36,50),(0xc0c795bbb671cd153785c44de27a9c2,36,53),(0x18114e5b9515e2328967c30ffe4c87,39,50),(0x40eba548b8f916c2e54c036c0a0144,43,45),(0x186af02274eecc500e81f641e363ef,43,50),(0x6074ea1323319ae3b3804a18bb986,43,52),(0xcc62320f6f3202eba5ce440a377f4f,48,50),(0x90ad6ba67f0f525ca8a4fe3862e1a4,48,52),(0x720d198b062cb9144efaa989cef61f2,48,53),(0x11f4c7bd9ffa5a26da80039fdf17bae,49,50),(0x1f181d357c79cae8a4fccfddf3232aa,50,50),(0x22b98f86f64c89e0f36dd5d9648bedd,50,52),(0x4944e3254b392b414fedfe954b0a92,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2de2d18ba55c901a278fb4541274e,![19,-12,-26,-10,30,-4,19,-40,14,14,-28,31,-2]),(0x5ce05d62a34c7b680d59f6a593eb66,![0,0,0,0,4,-4,-1,2,-1,-1,3,2,-1]),(0x9bb9c576a313bd683a8eba170bd1a6,![0,0,4,0,-1,0,0,-2,-2,-2,-1,3,1]),(0x16f91e4e88f4644c861f7f4a83f94,![15,-6,-12,39,1,-6,12,10,27,-36,-27,19,40]),(0x1f003e0613a8522563ceec7017932,![2,1,-32,18,-18,40,-5,-4,10,10,-21,-35,4]),(0x2f492e7e4365c7637e168c67d891a0,![2,2,0,-1,-3,-3,2,4,0,0,3,-4,3]),(0xae9a22d25cdb6219f11ca85cee0c,![22,16,-4,-9,-28,-25,20,38,-3,-3,34,-40,25])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3093

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3093 : AffineWireTree.Solves t3093 goal := N3093.conclusion
theorem solve3092 : AffineWireTree.Solves t3092 goal := N3092.conclusion
theorem solve3091 : AffineWireTree.Solves t3091 goal := AffineWireTree.combine t3091 l3091 goal solve3092 solve3093
theorem solve3090 : AffineWireTree.Solves t3090 goal := N3090.conclusion
theorem solve3089 : AffineWireTree.Solves t3089 goal := N3089.conclusion
theorem solve3088 : AffineWireTree.Solves t3088 goal := N3088.conclusion
theorem solve3087 : AffineWireTree.Solves t3087 goal := AffineWireTree.combine t3087 l3087 goal solve3088 solve3089
theorem solve3086 : AffineWireTree.Solves t3086 goal := AffineWireTree.combine t3086 l3086 goal solve3087 solve3090
theorem solve3085 : AffineWireTree.Solves t3085 goal := N3085.conclusion
theorem solve3084 : AffineWireTree.Solves t3084 goal := AffineWireTree.combine t3084 l3084 goal solve3085 solve3086
theorem solve3083 : AffineWireTree.Solves t3083 goal := N3083.conclusion
theorem solve3082 : AffineWireTree.Solves t3082 goal := N3082.conclusion
theorem solve3081 : AffineWireTree.Solves t3081 goal := AffineWireTree.combine t3081 l3081 goal solve3082 solve3083
theorem solve3080 : AffineWireTree.Solves t3080 goal := N3080.conclusion
theorem solve3079 : AffineWireTree.Solves t3079 goal := AffineWireTree.combine t3079 l3079 goal solve3080 solve3081
theorem solve3078 : AffineWireTree.Solves t3078 goal := AffineWireTree.combine t3078 l3078 goal solve3079 solve3084
theorem solve3077 : AffineWireTree.Solves t3077 goal := AffineWireTree.combine t3077 l3077 goal solve3078 solve3091
theorem solve3076 : AffineWireTree.Solves t3076 goal := N3076.conclusion
theorem solve3075 : AffineWireTree.Solves t3075 goal := N3075.conclusion
theorem solve3074 : AffineWireTree.Solves t3074 goal := AffineWireTree.combine t3074 l3074 goal solve3075 solve3076
theorem solve3073 : AffineWireTree.Solves t3073 goal := N3073.conclusion
theorem solve3072 : AffineWireTree.Solves t3072 goal := N3072.conclusion
theorem solve3071 : AffineWireTree.Solves t3071 goal := N3071.conclusion
theorem solve3070 : AffineWireTree.Solves t3070 goal := N3070.conclusion
theorem solve3069 : AffineWireTree.Solves t3069 goal := AffineWireTree.combine t3069 l3069 goal solve3070 solve3071
theorem solve3068 : AffineWireTree.Solves t3068 goal := AffineWireTree.combine t3068 l3068 goal solve3069 solve3072
theorem solve3067 : AffineWireTree.Solves t3067 goal := AffineWireTree.combine t3067 l3067 goal solve3068 solve3073
theorem solve3066 : AffineWireTree.Solves t3066 goal := AffineWireTree.combine t3066 l3066 goal solve3067 solve3074
theorem solve3065 : AffineWireTree.Solves t3065 goal := N3065.conclusion
theorem solve3064 : AffineWireTree.Solves t3064 goal := N3064.conclusion
theorem solve3063 : AffineWireTree.Solves t3063 goal := AffineWireTree.combine t3063 l3063 goal solve3064 solve3065
theorem solve3062 : AffineWireTree.Solves t3062 goal := N3062.conclusion
theorem solve3061 : AffineWireTree.Solves t3061 goal := N3061.conclusion
theorem solve3060 : AffineWireTree.Solves t3060 goal := N3060.conclusion
theorem solve3059 : AffineWireTree.Solves t3059 goal := AffineWireTree.combine t3059 l3059 goal solve3060 solve3061
theorem solve3058 : AffineWireTree.Solves t3058 goal := AffineWireTree.combine t3058 l3058 goal solve3059 solve3062
theorem solve3057 : AffineWireTree.Solves t3057 goal := AffineWireTree.combine t3057 l3057 goal solve3058 solve3063
theorem solve3056 : AffineWireTree.Solves t3056 goal := N3056.conclusion
theorem solve3055 : AffineWireTree.Solves t3055 goal := AffineWireTree.combine t3055 l3055 goal solve3056 solve3057
theorem solve3054 : AffineWireTree.Solves t3054 goal := AffineWireTree.combine t3054 l3054 goal solve3055 solve3066
theorem solve3053 : AffineWireTree.Solves t3053 goal := N3053.conclusion
theorem solve3052 : AffineWireTree.Solves t3052 goal := N3052.conclusion
theorem solve3051 : AffineWireTree.Solves t3051 goal := AffineWireTree.combine t3051 l3051 goal solve3052 solve3053
theorem solve3050 : AffineWireTree.Solves t3050 goal := N3050.conclusion
theorem solve3049 : AffineWireTree.Solves t3049 goal := AffineWireTree.combine t3049 l3049 goal solve3050 solve3051
theorem solve3048 : AffineWireTree.Solves t3048 goal := N3048.conclusion
theorem solve3047 : AffineWireTree.Solves t3047 goal := N3047.conclusion
theorem solve3046 : AffineWireTree.Solves t3046 goal := N3046.conclusion
theorem solve3045 : AffineWireTree.Solves t3045 goal := AffineWireTree.combine t3045 l3045 goal solve3046 solve3047
theorem solve3044 : AffineWireTree.Solves t3044 goal := AffineWireTree.combine t3044 l3044 goal solve3045 solve3048
theorem solve3043 : AffineWireTree.Solves t3043 goal := N3043.conclusion
theorem solve3042 : AffineWireTree.Solves t3042 goal := AffineWireTree.combine t3042 l3042 goal solve3043 solve3044
theorem solve3041 : AffineWireTree.Solves t3041 goal := AffineWireTree.combine t3041 l3041 goal solve3042 solve3049
theorem solve3040 : AffineWireTree.Solves t3040 goal := N3040.conclusion
theorem solve3039 : AffineWireTree.Solves t3039 goal := N3039.conclusion
theorem solve3038 : AffineWireTree.Solves t3038 goal := AffineWireTree.combine t3038 l3038 goal solve3039 solve3040
theorem solve3037 : AffineWireTree.Solves t3037 goal := N3037.conclusion
theorem solve3036 : AffineWireTree.Solves t3036 goal := N3036.conclusion
theorem solve3035 : AffineWireTree.Solves t3035 goal := AffineWireTree.combine t3035 l3035 goal solve3036 solve3037
theorem solve3034 : AffineWireTree.Solves t3034 goal := N3034.conclusion
theorem solve3033 : AffineWireTree.Solves t3033 goal := AffineWireTree.combine t3033 l3033 goal solve3034 solve3035
theorem solve3032 : AffineWireTree.Solves t3032 goal := AffineWireTree.combine t3032 l3032 goal solve3033 solve3038
theorem solve3031 : AffineWireTree.Solves t3031 goal := AffineWireTree.combine t3031 l3031 goal solve3032 solve3041
theorem solve3030 : AffineWireTree.Solves t3030 goal := N3030.conclusion
theorem solve3029 : AffineWireTree.Solves t3029 goal := N3029.conclusion
theorem solve3028 : AffineWireTree.Solves t3028 goal := AffineWireTree.combine t3028 l3028 goal solve3029 solve3030
theorem solve3027 : AffineWireTree.Solves t3027 goal := N3027.conclusion
theorem solve3026 : AffineWireTree.Solves t3026 goal := AffineWireTree.combine t3026 l3026 goal solve3027 solve3028
theorem solve3025 : AffineWireTree.Solves t3025 goal := N3025.conclusion
theorem solve3024 : AffineWireTree.Solves t3024 goal := AffineWireTree.combine t3024 l3024 goal solve3025 solve3026
theorem solve3023 : AffineWireTree.Solves t3023 goal := N3023.conclusion
theorem solve3022 : AffineWireTree.Solves t3022 goal := N3022.conclusion
theorem solve3021 : AffineWireTree.Solves t3021 goal := N3021.conclusion
theorem solve3020 : AffineWireTree.Solves t3020 goal := AffineWireTree.combine t3020 l3020 goal solve3021 solve3022
theorem solve3019 : AffineWireTree.Solves t3019 goal := AffineWireTree.combine t3019 l3019 goal solve3020 solve3023
theorem solve3018 : AffineWireTree.Solves t3018 goal := N3018.conclusion
theorem solve3017 : AffineWireTree.Solves t3017 goal := AffineWireTree.combine t3017 l3017 goal solve3018 solve3019
theorem solve3016 : AffineWireTree.Solves t3016 goal := AffineWireTree.combine t3016 l3016 goal solve3017 solve3024
theorem solve3015 : AffineWireTree.Solves t3015 goal := AffineWireTree.combine t3015 l3015 goal solve3016 solve3031
theorem solve3014 : AffineWireTree.Solves t3014 goal := AffineWireTree.combine t3014 l3014 goal solve3015 solve3054
theorem solve3013 : AffineWireTree.Solves t3013 goal := AffineWireTree.combine t3013 l3013 goal solve3014 solve3077
theorem solve3012 : AffineWireTree.Solves t3012 goal := N3012.conclusion
theorem solve3011 : AffineWireTree.Solves t3011 goal := N3011.conclusion
theorem solve3010 : AffineWireTree.Solves t3010 goal := AffineWireTree.combine t3010 l3010 goal solve3011 solve3012
theorem solve3009 : AffineWireTree.Solves t3009 goal := N3009.conclusion
theorem solve3008 : AffineWireTree.Solves t3008 goal := N3008.conclusion
theorem solve3007 : AffineWireTree.Solves t3007 goal := AffineWireTree.combine t3007 l3007 goal solve3008 solve3009
theorem solve3006 : AffineWireTree.Solves t3006 goal := AffineWireTree.combine t3006 l3006 goal solve3007 solve3010
theorem solve3005 : AffineWireTree.Solves t3005 goal := AffineWireTree.combine t3005 l3005 goal solve3006 solve3013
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v2888 : Valid t2888 x := by
      refine push_valid 38 t2887 ⟨l2887, false⟩ x v2887 ?_
      change 0 ≤ evalLinear l2887 x
      rw [e2887]
      exact hpos 2364 (by decide)
    have e2888 : evalLinear l2888 x = signedMass w 5775 := eval_mask w 5775 l2888 (by decide +kernel)
    have v3004 : Valid t3004 x := by
      refine push_valid 38 t2888 ⟨negLinear l2888, true⟩ x v2888 ?_
      change 0 < evalLinear (negLinear l2888) x
      rw [evalLinear_neg, e2888]
      exact neg_pos.mpr (hneg 5775 (by decide))
    have e3004 : evalLinear l3004 x = signedMass w 5436 := eval_mask w 5436 l3004 (by decide +kernel)
    have v3005 : Valid t3005 x := by
      refine push_valid 38 t3004 ⟨l3004, false⟩ x v3004 ?_
      change 0 ≤ evalLinear l3004 x
      rw [e3004]
      exact hpos 5436 (by decide)
    exact solve3005 x (fun j => hw.nonneg _) (weights_mass w hw) v3005
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
