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
def t3094 := AffineClosure.negative t3004 l3004
def l3094 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3095 := AffineClosure.positive t3094 l3094
def l3095 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3096 := AffineClosure.positive t3095 l3095
def l3096 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3097 := AffineClosure.positive t3096 l3096
def l3097 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t3098 := AffineClosure.positive t3097 l3097
def l3098 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3099 := AffineClosure.positive t3098 l3098
def l3099 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3100 := AffineClosure.positive t3099 l3099
def t3101 := AffineClosure.negative t3099 l3099
def l3101 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3102 := AffineClosure.positive t3101 l3101
def t3103 := AffineClosure.negative t3101 l3101
def l3103 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3104 := AffineClosure.positive t3103 l3103
def t3105 := AffineClosure.negative t3103 l3103
def t3106 := AffineClosure.negative t3098 l3098
def l3106 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3107 := AffineClosure.positive t3106 l3106
def t3108 := AffineClosure.negative t3106 l3106
def t3109 := AffineClosure.negative t3097 l3097
def t3110 := AffineClosure.negative t3096 l3096
def l3110 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t3111 := AffineClosure.positive t3110 l3110
def l3111 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t3112 := AffineClosure.positive t3111 l3111
def l3112 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3113 := AffineClosure.positive t3112 l3112
def l3113 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3114 := AffineClosure.positive t3113 l3113
def t3115 := AffineClosure.negative t3113 l3113
def l3115 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3116 := AffineClosure.positive t3115 l3115
def t3117 := AffineClosure.negative t3115 l3115
def l3117 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3118 := AffineClosure.positive t3117 l3117
def t3119 := AffineClosure.negative t3117 l3117
def t3120 := AffineClosure.negative t3112 l3112
def l3120 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1]
def t3121 := AffineClosure.positive t3120 l3120
def t3122 := AffineClosure.negative t3120 l3120
def t3123 := AffineClosure.negative t3111 l3111
def l3123 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3124 := AffineClosure.positive t3123 l3123
def l3124 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3125 := AffineClosure.positive t3124 l3124
def t3126 := AffineClosure.negative t3124 l3124
def t3127 := AffineClosure.negative t3123 l3123
def t3128 := AffineClosure.negative t3110 l3110
def l3128 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t3129 := AffineClosure.positive t3128 l3128
def t3130 := AffineClosure.negative t3128 l3128
def t3131 := AffineClosure.negative t3095 l3095
def l3131 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3132 := AffineClosure.positive t3131 l3131
def l3132 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1]
def t3133 := AffineClosure.positive t3132 l3132
def l3133 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t3134 := AffineClosure.positive t3133 l3133
def l3134 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3135 := AffineClosure.positive t3134 l3134
def l3135 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3136 := AffineClosure.positive t3135 l3135
def l3136 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3137 := AffineClosure.positive t3136 l3136
def l3137 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3138 := AffineClosure.positive t3137 l3137
def t3139 := AffineClosure.negative t3137 l3137
def l3139 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t3140 := AffineClosure.positive t3139 l3139
def t3141 := AffineClosure.negative t3139 l3139
def t3142 := AffineClosure.negative t3136 l3136
def t3143 := AffineClosure.negative t3135 l3135
def l3143 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3144 := AffineClosure.positive t3143 l3143
def t3145 := AffineClosure.negative t3143 l3143
def l3145 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3146 := AffineClosure.positive t3145 l3145
def t3147 := AffineClosure.negative t3145 l3145
def t3148 := AffineClosure.negative t3134 l3134
def t3149 := AffineClosure.negative t3133 l3133
def l3149 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t3150 := AffineClosure.positive t3149 l3149
def l3150 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3151 := AffineClosure.positive t3150 l3150
def l3151 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,-1,1,-1]
def t3152 := AffineClosure.positive t3151 l3151
def l3152 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3153 := AffineClosure.positive t3152 l3152
def l3153 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t3154 := AffineClosure.positive t3153 l3153
def l3154 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3155 := AffineClosure.positive t3154 l3154
def t3156 := AffineClosure.negative t3154 l3154
def t3157 := AffineClosure.negative t3153 l3153
def t3158 := AffineClosure.negative t3152 l3152
def t3159 := AffineClosure.negative t3151 l3151
def l3159 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3160 := AffineClosure.positive t3159 l3159
def t3161 := AffineClosure.negative t3159 l3159
def l3161 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t3162 := AffineClosure.positive t3161 l3161
def l3162 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3163 := AffineClosure.positive t3162 l3162
def t3164 := AffineClosure.negative t3162 l3162
def t3165 := AffineClosure.negative t3161 l3161
def t3166 := AffineClosure.negative t3150 l3150
def l3166 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3167 := AffineClosure.positive t3166 l3166
def t3168 := AffineClosure.negative t3166 l3166
def t3169 := AffineClosure.negative t3149 l3149
def t3170 := AffineClosure.negative t3132 l3132
def l3170 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3171 := AffineClosure.positive t3170 l3170
def l3171 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3172 := AffineClosure.positive t3171 l3171
def l3172 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3173 := AffineClosure.positive t3172 l3172
def l3173 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3174 := AffineClosure.positive t3173 l3173
def t3175 := AffineClosure.negative t3173 l3173
def t3176 := AffineClosure.negative t3172 l3172
def l3176 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t3177 := AffineClosure.positive t3176 l3176
def l3177 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3178 := AffineClosure.positive t3177 l3177
def t3179 := AffineClosure.negative t3177 l3177
def t3180 := AffineClosure.negative t3176 l3176
def t3181 := AffineClosure.negative t3171 l3171
def t3182 := AffineClosure.negative t3170 l3170
def l3182 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3183 := AffineClosure.positive t3182 l3182
def t3184 := AffineClosure.negative t3182 l3182
def t3185 := AffineClosure.negative t3131 l3131
end W113Vega13.C04

namespace W113Vega13.C04.N3100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1ef194c94f9f13de0fe48,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3d93f4c139e8d85706f98,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x38c736aed24cb312b454,0x1210010001111,[.raw 2 0x1df7f55 8 0x134020131020904]⟩,⟨2,0x348760b558b50beeb6d8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x2e4ebf2d0347eb283620,0x110010001121,[.raw 2 0x35f7f5d 11 0x13502192f012b01291907]⟩,⟨2,0x3235a610dd0f3dc1cb84,0x1001010201111,[.raw 2 0x1f77f55 40 0x1e1340293327d313230162b022a6423141a5a1801821702a2166e12141006eb1b01330131012d06]⟩,⟨2,0x1278a0632ec04415f1154,0x110100001120,[.raw 2 0x35dff5f 24 0x1380203290127022614210a1f1e1a66190a150a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3100.length) := [(0x36861217cd0e2a03b5c40,10,23),(0x56dc6e66b3f607c05da0,12,43),(0x5d5c62373bdf86ada080,13,25),(0x33b01803f1981f829350,13,29),(0x241c98db39ce6703bc184,13,45),(0x324fcebe0d37567fba490,13,55),(0x1e4cc33b04be158f921c8,14,14),(0x2cf8d42ffb20b187c53b8,14,56),(0x26a03ab600fb680f23fc,15,24),(0xabd317c489f88fd28030,16,24),(0x4e0e1b82083854558a6b8,16,51),(0x3855cc62357eb95d8c3f2,17,56),(0x12fe5698f3404db069154,18,49),(0x240a63eed7b8fcb1fdd8,18,54),(0x104a4629298c92832374,20,24),(0x14c355ca5c04f0817d60c,21,24),(0xfafeabb1328c78a9c04,21,38),(0x1c2b71acc579e8ecfd3c,21,46),(0x100246d3a3af739a6b4a8,22,24),(0xfead9ce58e5275a19318,22,29),(0x2fc3f99429eb71bb9e7f0,22,32),(0x28aaf727d3a11617ab164,22,40),(0x941015e4e1eba1214b58,22,43),(0x51ac12e1eb917471ac328,22,48),(0x117476333cf48e006c68,22,49),(0x4b91a4580576da460dd24,22,53),(0x4636eceba1f1efb2c3b3c,23,51),(0x6dd50ec02d0201639330,23,53),(0x2310c999eb136a5daaafc,24,36),(0x2196f1c849a14bfc5412,24,41),(0xc7e1f994970c7663a7c,24,42),(0xea6951ba6ef2a255af6,24,43),(0x42fe00e90e51cdc5b0928,24,45),(0x317176da3419bf7eee67c,24,49),(0x5b2fcccca88c071e30c18,24,53),(0x9015d1198c7a5306078,25,55),(0x1339da6baf9499b9877b0,26,49),(0x1d86bb21b48bf6f19d400,27,36),(0x196aa8aa1e5c7b15a9c68,27,53),(0x6faf7cb05c3795e74878,27,56),(0xbad468f7b3b532ef0c78,28,40),(0xffca279e98bfc8494c40,28,56),(0x393dc18562b7294acf030,29,34),(0x4126b492b4c83925d9848,29,36),(0x18dbe18055a75624740c,29,41),(0x7a4326a4fb100db01e8,29,45),(0xa76db50316be893b89f0,29,55),(0x5d0a58c046a3acc64f78,29,56),(0x80a2d7f242b2fee52aa4,30,49),(0xe3fc3cb05b53570df3d0,30,51),(0x49ce8e89f9bf59bb92bcc,31,45),(0xf552606e2dc214d21e30,31,53),(0x7294683ce8a3d79c211f4,32,49),(0x2185f5d75602d7f40886a,32,56),(0x84f40d0561b9251fdda0,33,45),(0x22bd8a45f4af9a10f9692,33,56),(0xb78c1719aae9e5dd2f7c,34,40),(0x7270542c1dee20ebd4118,34,55),(0xd2161022fa9a550acfd4,36,43),(0xa47625d241c6d47646ecc,36,46),(0x147fb65e9045ec959bb328,36,53),(0x1d2ea7bb284f5118ecce,37,43),(0x32399cabb35db2cab4ea,38,40),(0x55b087f350d5af24ed0,38,45),(0x6a6d527becf18a554cf4,38,56),(0x129040ff311583c707a2,39,51),(0x152c1f73e0fe8b7cebb2,40,42),(0x6323030560db68889f7e8,40,49),(0x1d1a1e2cab0a5947cbf2,41,51),(0x34fab39de291d60964,42,43),(0x917026e5173c6ad2070,42,50),(0x37608d42c7cefce29da2,43,45),(0x1018ca4b9616f10bcb4fc,43,49),(0x49ae31c05698016ec18c,43,50),(0x48b527046fc01f51fac7,43,56),(0x208450c76181f7a2c58ac,45,51),(0x41e9869a7d5da459ce20a,46,46),(0x3d28949d7ccd3299ee28e,47,54),(0x8cd8ba695d3bff249f326,48,49),(0x1e4d5deaeb9dab46b569c,50,51),(0xb333511537927c4240da,51,55),(0x16e5ab06d45f9f66787b6,53,53),(0x2b3f8d12aafddbb97f470,54,54),(0x797d9c4b8390213682c1d,54,56),(0xce02daea3fed44d6a2ba,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3100

namespace W113Vega13.C04.N3102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,5067,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13902012802]⟩,⟨2,0x4a953,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,50574,0x1210010000111,[.raw 2 0x1df7fd5 27 0x139021937193219311930192f192d012b0127141c14180a126417]⟩,⟨2,0x3c27e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,84553,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,29766,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x1fa54,0x1011010201110,[.raw 2 0x1d77f57 37 0x193702ac2f02ac2d0d2b032632230a1a0284161e140a106e0f0a0d05d51901330132013106]⟩,⟨2,57565,0x100101210001,[.raw 2 0x37dddfd 37 0x1330132013106193702ac2f02ac2d0d2b032632230a1a0284161e140a106e0f0a0d05d519]⟩,⟨2,90966,0x110001021011,[.raw 2 0x35fdf75 15 0x1370205390531021d061802150a0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3102.length) := [(13214,0,0),(26365,0,1),(26392,0,2),(26031,0,3),(26287,0,4),(26383,0,5),(26184,0,6),(26442,0,7),(26513,0,8),(26476,0,9),(26428,0,10),(26025,0,11),(25783,0,12),(13263,1,1),(26133,1,2),(26292,1,3),(26656,1,4),(26208,1,5),(26213,1,6),(26479,1,7),(26234,1,8),(26223,1,9),(26231,1,10),(25954,1,11),(26412,1,12),(13178,2,2),(26235,2,3),(26045,2,4),(26535,2,5),(26213,2,6),(26216,2,7),(26445,2,8),(26407,2,9),(26316,2,10),(26570,2,11),(26363,2,12),(13403,3,3),(26376,3,4),(26114,3,5),(26602,3,6),(26071,3,7),(25956,3,8),(26082,3,9),(26111,3,10),(26693,3,11),(26952,3,12),(13383,4,4),(26018,4,5),(26451,4,6),(26499,4,7),(26079,4,8),(26098,4,9),(26306,4,10),(25940,4,11),(26486,4,12),(13255,5,5),(26196,5,6),(26261,5,7),(26538,5,8),(26468,5,9),(26405,5,10),(26377,5,11),(25994,5,12),(13212,6,6),(26245,6,7),(26164,6,8),(26213,6,9),(26187,6,10),(26427,6,11),(26594,6,12),(13308,7,7),(26417,7,8),(26351,7,9),(26484,7,10),(25862,7,11),(26023,7,12),(13310,8,8),(26540,8,9),(26508,8,10),(26205,8,11),(25794,8,12),(13243,9,9),(26470,9,10),(26298,9,11),(25944,9,12),(13227,10,10),(26102,10,11),(25913,10,12),(0xb4109,10,22),(0x2ea5de,10,36),(44335,10,43),(0x32be5a,10,45),(0x23c363,10,53),(13510,11,11),(26631,11,12),(13642,12,12),(81352,12,24),(0x22eb2,12,43),(0x8a241,12,55),(1234,13,43),(1502,16,43),(12953,20,43),(37648,20,49),(33599,20,55),(0x47558,21,36),(0x9083e,22,24),(28622,22,25),(12625,22,29),(0x9dd9f,22,36),(0x9f52f,22,51),(0xab367,22,55),(2994,23,36),(74495,24,29),(0x159d10,24,36),(4437,24,42),(0x7ee68,24,45),(0x9bd57,24,47),(94730,24,49),(0x2e007,24,51),(85105,26,57),(0x3f146,27,36),(0x3a160,27,45),(0x47aa0,28,36),(90933,29,29),(0x7e89c,29,34),(0x37c93,29,50),(0x28a52,29,53),(34297,29,54),(0x648bf,29,55),(0x356fa,31,36),(0x2d47e,31,45),(2811,32,43),(0x3600c,32,51),(0xec3d6,33,36),(0x3389a,34,34),(25281,34,50),(0x4eaab,34,55),(0xff1a2,34,57),(38099,35,43),(0x3ee54,35,51),(33781,36,38),(0xd4d95,36,40),(0xa1280,36,51),(0x2312a0,36,56),(4892,37,43),(9158,38,45),(4387,39,43),(23709,39,51),(11071,39,53),(817,41,43),(9035,42,55),(6638,43,47),(23772,43,49),(0xe315e,45,46),(0xffa5f,45,51),(0xe28da,45,53),(0xe1967,47,49),(0x3f943,47,51),(0x14091f,47,56),(0x55d38,48,48),(0xc56d5,48,49),(0x3b7fb,48,57),(0x2025a3,49,51),(0xb0eda,49,52),(0x20cc09,51,52),(0x46232,52,57),(21513,54,55),(0x429e8,54,57),(0x5c6e0,55,57),(0x7b642,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1089,![3,23,-23,-1,39,-19,3,25,-11,-12,2,-40,8]),(1000,![20,-1,0,-27,-5,12,-12,14,21,14,16,-19,-40]),(632,![16,-11,8,-33,-9,27,-8,10,-18,24,-37,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t3102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3102

namespace W113Vega13.C04.N3104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x24f24,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013902]⟩,⟨2,0x31737,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4299a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2ced3,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,56851,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x20564,0x1110101021001,[.raw 2 0x15ddf7d 31 0x13a0205391e38053714350a330a311e2d022b28220220061d02191018281b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3104.length) := [(15534,0,0),(32274,0,1),(32472,0,2),(33708,0,3),(31790,0,4),(32777,0,5),(32847,0,6),(31461,0,7),(31473,0,8),(31429,0,9),(32310,0,10),(32387,0,11),(32843,0,12),(16458,1,1),(32858,1,2),(31692,1,3),(31386,1,4),(32481,1,5),(32487,1,6),(32209,1,7),(32259,1,8),(32295,1,9),(32402,1,10),(32427,1,11),(32481,1,12),(16418,2,2),(31554,2,3),(31467,2,4),(32410,2,5),(32393,2,6),(32329,2,7),(32351,2,8),(32388,2,9),(32400,2,10),(32428,2,11),(32427,2,12),(15592,3,3),(33525,3,4),(31718,3,5),(31661,3,6),(33253,3,7),(33335,3,8),(33314,3,9),(32210,3,10),(32110,3,11),(31613,3,12),(16153,4,4),(32840,4,5),(32855,4,6),(32012,4,7),(31968,4,8),(31934,4,9),(32566,4,10),(32577,4,11),(32918,4,12),(0x8cb9a,4,36),(15917,5,5),(31813,5,6),(32590,5,7),(32622,5,8),(32614,5,9),(32096,5,10),(32038,5,11),(31800,5,12),(15897,6,6),(32635,6,7),(32668,6,8),(32669,6,9),(32094,6,10),(32043,6,11),(31757,6,12),(15905,7,7),(31733,7,8),(31728,7,9),(32313,7,10),(32401,7,11),(32658,7,12),(15836,8,8),(31682,8,9),(32297,8,10),(32368,8,11),(32683,8,12),(15842,9,9),(32315,9,10),(32378,9,11),(32658,9,12),(16075,10,10),(32141,10,11),(32083,10,12),(0x467e19,10,36),(47248,10,42),(0x456be0,10,53),(16063,11,11),(32033,11,12),(15873,12,12),(0x142822,12,24),(0x27d76,12,43),(0x18fff,14,53),(27128,16,43),(0x522bd,16,53),(14514,18,34),(8628,18,43),(0xa1592,20,49),(0x77484,20,53),(0x296ab,20,57),(0xb8ed0,22,24),(0x22685,22,29),(65079,22,36),(5749,22,43),(0x219d5,22,51),(0x1d4d0,22,53),(0x56c3e,22,55),(0x7140c,22,56),(0xdbf3e,23,34),(38767,24,24),(44326,24,29),(0x283ff8,24,36),(23321,24,43),(0x14372f,24,45),(0x7bf4b,24,47),(0x8f599,24,50),(0x197e1,24,55),(0x3d38b,24,58),(59165,25,34),(0x7c0a5,25,36),(0x2b86b,25,58),(90015,29,29),(0xaf8a2,29,36),(0x96ed4,29,45),(0x9a334,29,53),(0x52792,29,55),(0x34263,29,57),(0x222725,34,34),(0x2193c,34,43),(0x96506,34,48),(0x209265,34,49),(0x478d8b,34,51),(0x163584,34,53),(0x2595a9,34,54),(0x5f7ec,34,55),(0xd46a6,34,56),(0x756ab,34,58),(75773,35,43),(0x25d33e,36,40),(19409,36,43),(0x37e6c2,36,46),(0xecacc,36,51),(0x806c2,36,53),(0x11b0fa,36,56),(1726,39,43),(0x1b6c9,39,51),(0x3b17c,40,45),(3026,42,43),(0x1da1f,42,45),(47738,42,53),(13311,42,57),(427,43,43),(45969,43,50),(38846,43,52),(0x373cd,45,48),(0x49dcf,45,51),(0x2715b2,45,53),(0x5bc959,45,57),(0xa5258,48,48),(0x97060,48,49),(0x2b1556,48,57),(63993,49,51),(35357,50,51),(0xf6b18,50,55),(0x28fb7a,51,57),(0x6fddf,51,58),(0xd4a20,52,53),(0x668e8,53,53),(0x7c734,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b11e,![0,3,-3,0,4,-1,-1,2,-3,-3,0,-2,2]),(637,![34,4,0,-40,22,-19,-21,22,24,24,-5,-8,-22])]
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
theorem conclusion : AffineWireTree.Solves t3104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3104

namespace W113Vega13.C04.N3105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24117,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3cc3f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,76282,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,40828,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,84239,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013902]⟩,⟨2,14650,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,1893,0x1001010101120,[.raw 2 0x1f7775f 29 0x13a0134012f06323719331931192e012b0129019624281d0a0d01af13]⟩,⟨2,80588,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a020c040a3705350a330f310525021f041c021702161913]⟩,⟨2,40106,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13a0133012d020c0801340131012806]⟩,⟨2,47415,0x1001010100120,[.raw 2 0x1f777df 27 0x13a020c0405392337053605351e2406210a1d0617021406103c15]⟩,⟨2,50921,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13902013402]⟩,⟨2,0x2137f,0x110101010021,[.raw 2 0x35dddfd 29 0x323719331931192e012b0129019624281d0a0d01af13013a0134012f06]⟩,⟨2,30386,0x1112101011001,[.raw 2 0x15ddd7d 10 0x1360133012d06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3105.length) := [(20038,0,0),(39509,0,1),(39014,0,2),(39675,0,3),(40269,0,4),(39663,0,5),(39475,0,6),(39986,0,7),(39570,0,8),(39594,0,9),(39702,0,10),(39530,0,11),(39895,0,12),(20124,1,1),(39422,1,2),(39689,1,3),(39871,1,4),(39637,1,5),(39328,1,6),(40060,1,7),(39560,1,8),(39512,1,9),(39613,1,10),(39501,1,11),(39659,1,12),(20314,2,2),(40088,2,3),(38167,2,4),(40054,2,5),(40290,2,6),(39229,2,7),(40119,2,8),(40157,2,9),(39987,2,10),(40179,2,11),(39511,2,12),(19878,3,3),(39361,3,4),(39738,3,5),(39733,3,6),(39377,3,7),(39586,3,8),(39678,3,9),(39590,3,10),(39796,3,11),(39663,3,12),(0xb9c9f,3,51),(20746,4,4),(39325,4,5),(39073,4,6),(40515,4,7),(39359,4,8),(39206,4,9),(39470,4,10),(39206,4,11),(40027,4,12),(0x15ebfb,4,36),(19933,5,5),(39737,5,6),(39321,5,7),(39584,5,8),(39732,5,9),(39498,5,10),(39858,5,11),(39675,5,12),(20051,6,6),(39328,6,7),(39950,6,8),(39946,6,9),(39869,6,10),(39875,6,11),(39545,6,12),(19994,7,7),(39539,7,8),(39353,7,9),(39555,7,10),(39285,7,11),(39564,7,12),(19919,8,8),(39822,8,9),(39877,8,10),(39657,8,11),(39721,8,12),(19922,9,9),(39763,9,10),(39805,9,11),(39503,9,12),(19928,10,10),(39594,10,11),(39540,10,12),(0x13342e,10,45),(0x1b5707,10,53),(0x2f80fe,10,57),(19948,11,11),(39752,11,12),(19600,12,12),(0x2ecc8,12,24),(47818,12,43),(0x16761c,12,54),(0x256b9,12,57),(49195,13,29),(0x67ed6,13,36),(0x2c2e8,13,50),(0x5ad91,14,36),(0x36755,14,53),(78478,16,53),(0x5b32d,18,24),(70984,18,51),(0x3c2f5,20,49),(0x61717,22,24),(8903,22,38),(23690,22,43),(68555,22,51),(0x2197c,22,53),(0x43266,22,55),(81251,23,45),(0x22bab,23,51),(0x1c548a,24,36),(0xe454b,24,45),(17747,24,49),(80321,24,50),(98080,24,55),(0x4e8f6,27,36),(77575,28,51),(38099,29,29),(0x4965c,29,36),(0x82dd8,29,45),(74532,29,53),(0x35a0d,29,54),(29658,30,53),(0x62e86,31,45),(0x195d0,31,53),(0xd09c4,33,36),(52403,34,43),(0x23ed58,34,51),(0x58838,34,54),(0x7b829,34,55),(48549,36,38),(31942,36,43),(0x11ab75,36,46),(0x22b06e,36,51),(0x75356,36,56),(1534,37,43),(0x7b00a,37,51),(0x22131,37,55),(1597,39,43),(10824,39,48),(8470,41,53),(12609,42,53),(8974,42,55),(6647,43,45),(32110,43,49),(30501,43,52),(0x5f532,45,51),(48857,45,53),(0x3f9e0,45,54),(0x11e05e,48,49),(36072,48,54),(0x2d63e,48,57),(0xa78b7,49,51),(0xc2cbe,49,57),(0xb3d18,51,52),(0x3020f,52,55),(0x45b95,53,53),(13464,53,55),(0x16f121,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1560,![11,18,-28,-10,40,-11,-20,19,-11,-15,-8,-15,3]),(417,![0,5,-5,17,-2,32,-18,-24,-29,-10,-40,26,6]),(2294,![9,-19,-18,8,14,3,2,-6,16,-2,2,17,-40])]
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
theorem conclusion : AffineWireTree.Solves t3105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3105

namespace W113Vega13.C04.N3107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x733a9430e81e41da059c2a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xa3b6145ef77f9c9f950f8,0x1010120101100,[.raw 2 0x1ddf75f 29 0x138021e3528321e31012b192802210220021d021a02190e18180d4619]⟩,⟨2,0x358ba24f081f1470f2c61a0,0x1010210101100,[.raw 2 0x1df775f 25 0x1380219361e321930022b01290221161d02180a1702135515]⟩,⟨2,0x111ced684309766a5ecca60,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138020f320f31012b2823041d081c061a04130212040d2d15]⟩,⟨2,0x485065fe5db858d7a80f78,0x210010001111,[.raw 2 0x3df7f55 27 0x135020a3705360f31052f052d0a230a22041d0411020d1e0c1e17]⟩,⟨2,0x142ba314ca9a6b78f287e78,0x110010001121,[.raw 2 0x35f7f5d 11 0x13502192f012b01291907]⟩,⟨2,0x2eebc95924dbfd815d80d08,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xd86cd4c847b279f177f0e0,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701330132013106]⟩,⟨2,0x17422adfe5e4353cbf87370,0x1110010200110,[.raw 2 0x15f7fd7 34 0x191385534019131552d072b782302a22202100c0f240e240d01aa0c028919012802]⟩,⟨2,0x203ea29bc87f524402792e8,0x1001010201111,[.raw 2 0x1f77f55 33 0x2933819350293320c2b012a012701821a0a177816781204f11501330131012d06]⟩,⟨2,0x26f8da36e3ebcb286a63bb0,0x101021010011,[.raw 2 0x377ddf5 29 0x1e3528321e31012b192802210220021d021a02190e18180d4619013802]⟩,⟨2,0xa0eff76cc0abd8778f3728,0x110101211000,[.raw 2 0x35ddd7f 39 0x13501330131012f012d0a323705360a3428333732022b1e231e220a190a160212040d0a0c5a1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3107.length) := [(0x18136c89a6e242753fbabe8,3,38),(0x20320ca89ae15a731aebe40,13,13),(0x55d624d558ac586cca57ca,13,43),(0x1b324197c48082f2e9247c8,13,47),(0x33434fa827860cc6b349168,13,52),(0x3c35783de95fa76bf49a5b0,13,54),(0x35396dce36e50a5843ce2e0,14,45),(0x276754b2b4dbd6291799bc8,14,54),(0x32a6eedc1a9a89667256b6,17,43),(0x1260dd27ff5f525635b3e98,17,47),(0x65ee62a082d8962834c7470,17,49),(0x3fcaa941d12e92f0445ffc0,18,18),(0x141c10f5477e25e82f6a7a,18,43),(0x73520777a1edd2ba955ae0,18,49),(0x1d6b4af7598ac53aab61238,18,54),(0x7dbed1e0caecb9f4d608bc,19,43),(0xfa9966ea2efbbe29b29600,21,23),(0x3b4a40ef1dc6d77ac08a50,21,24),(0x3588002fb2dd06894b8720,21,31),(0x93f45d90873bf7384d6ef80,21,36),(0x31346ce5c4cd8927a790748,21,50),(0x43e4340a22ee46a7912f9a8,21,53),(0xf2f8b35e13e4ef24216ba0,22,23),(0x928835988261b52afbdad10,22,24),(0x9f0a4ba6a1ef113dbb0550,22,29),(0x166353d6cd8e33613fb670,22,31),(0x58c46e9e7bf0129cb5e60,22,33),(0x39b5790b25b2b87ba47ccd0,22,36),(0x1a3e186b96cc950a89b898,22,43),(0x560a07cf5e1e2e1f6a008f0,22,53),(0x24c1a53efb2d13df5e7ee70,23,25),(0x1725a8ac7cc6a9a96ca8360,23,45),(0x43eac292436f8d571c8f98,24,25),(0x1f80ee56e7fa55139013f18,24,29),(0xdf94fa446bd2b82a475d6a8,24,35),(0x161f5296f1c43b2cf0e059c0,24,36),(0x604d9de0055ed6cab29874,24,40),(0x3e743cb11134fbfdb21fb20,24,51),(0x117394e347b54c216c5c20,25,26),(0x208537bca4e63130b584d0,25,29),(0x2e5bf78b6c029e8c365500,25,33),(0xcd175bcc13a9642747b6c,26,43),(0x7d9c2f77b5c94dfdb456fc8,26,49),(0x3a80b1285221d9eeb57c778,26,53),(0x16d2fef7eb4cd41fdf1838,27,40),(0x2545dfcc6a815e064d75698,27,45),(0x72d7a28f4808bfd4359fd58,27,56),(0x2ce4ff6e0770b71ceee2c48,28,40),(0x27bc6fd0b53a10fa5987dc,28,43),(0x47040295b3322382e14e2a0,28,49),(0x3c00efc8796489bc6fdab00,29,29),(0x26cf71c64b84b1a1dfe2780,29,40),(0x40196ed943326d00f7650c8,29,50),(0x1699dd73bce403439c2ee70,30,51),(0x2a55ab5c776a2a668f21f50,30,53),(0x7e8901643bd9aa11293db0,32,32),(0xe57be566efac58bd610598,33,45),(0xbb345d03d8e8cd918e75080,33,53),(0x1001bf64b2f344c70b4ef1e,35,43),(0x39d7f5547ad404b53f0c780,35,48),(0x13291cfa843e4642b978f98,36,38),(0x1721955d6cb5443fe43dbc,38,40),(0x1c8b977f05a4096a789f124,38,45),(0x1cb25532d4976377a330d4,38,47),(0x1530a6bd44795015ca759b,39,43),(0x112854ed330cca150002608,39,51),(0x418695e9410270fb1a3c44,39,53),(0x70350898eb19f1f4175a84,39,54),(0xa1008d8fc1d9d95345f7b8,40,41),(0xcbe25d406004564a6354,41,43),(0x8f8b88108a38f69fa6fad8,41,53),(0xb27db5603357e61ed6c63,42,43),(0x23830a950d9b4a89c4d2dc,42,49),(0xcda5689f5b35494b92608,43,48),(0xcb979e8ae14e84178c278a,43,50),(0x14c27c09f3f56151a2c7a740,48,49),(0x4263fbfb17b6871421181b4,49,51),(0x11b313e5904937f572fb6e4,50,51),(0x84d7650af4c4379decb5760,52,52),(0x1cd3fbdeb3996fdf89d83c4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3107

namespace W113Vega13.C04.N3108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2d31a0fa9ec83d99324,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x5e38c955a45f6f6491e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,0x9c1c335dd6ea650292,0x210010001111,[.raw 2 0x3df7f55 33 0x13502193850377831282f282d012628235022201d10121e110e0d02a20c02841b]⟩,⟨2,0xb56bd53d87a6dbd898,0x110010001121,[.raw 2 0x35f7f5d 11 0x13502192f012b01291907]⟩,⟨2,0x1b5a17ba9c88882958c,0x1210010001111,[.raw 2 0x1df7f55 33 0x134026438643701af31192f4b2d022b0129012632220a1d321c1418141102c51b]⟩,⟨2,0x1a6a57b0a554952c9c2,0x112010000111,[.raw 2 0x35f7fd5 14 0x138013701350133012d0a012f02]⟩,⟨2,0x3cabac957bb805b6180,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x9af28e6146e04dc2a50,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xab264d7fd21c490ad8,0x1011010200111,[.raw 2 0x1d77fd5 41 0x4a6370293350293330b2b012a08cc22781d0a1a01e61602d4150a0f01dc0d0da41901350131012f06]⟩,⟨2,0x170307fa8b02c97ab70,0x1001010200111,[.raw 2 0x1f77fd5 49 0x1c838058a37193501fa3402f73303a932122b032a01fa2301fa2201a0190182161e1208cc1b013501330131012f012d0a]⟩,⟨2,0x2a4ca640e9a1949d3be,0x1011010101120,[.raw 2 0x1d7775f 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d8170138022404]⟩,⟨2,0xfb45eff9bf66665282,0x1001210101100,[.raw 2 0x1f7775f 16 0x1370135012f0601380133012d022408]⟩,⟨2,0xb91a666c05c6a6a172,0x101001010021,[.raw 2 0x377ddfd 25 0x138020534192f192d012b6e2402200219141604140a0f3c15]⟩,⟨2,0x192befb7ca8da910e9e,0x100101010021,[.raw 2 0x37dddfd 33 0x13802240402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x253824fff1609b4794,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12f02013502]⟩,⟨2,0x13cff5f4e5bf24a7034,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701330132013106]⟩,⟨2,0x252006f6d97f9662462,0x100101211000,[.raw 2 0x37ddd7f 41 0x1350131012f0604a6370293350293330b2b012a08cc22781d0a1a01e61602d4150a0f01dc0d0da419]⟩,⟨2,0x180f2c19f669c62a6aa,0x102001010011,[.raw 2 0x37fddf5 14 0x13802013701350133012f012d0a]⟩,⟨2,0x3e7d3dd0c8e5a9f9598,0x112001010011,[.raw 2 0x35fddf5 14 0x1380133012d0601370135012f06]⟩,⟨2,0x1a3509f230ebf3e13ba,0x100101210001,[.raw 2 0x37dddfd 35 0x133013201310602932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3108.length) := [(0x10b51fbe306b82ef378,12,14),(0x87cd614674dde0a6ce,12,43),(0x4c8240eb3855d2850894,12,54),(0xad62cb107a3d82f7f0,13,23),(0x138a64ac4503e636730,13,25),(0x39fedccd6d1d2cb7860,13,36),(0x6b8a6b093188d27192,14,43),(0xc00360def165f28263e,18,49),(0x2042cb1774c5ddd29e04,21,36),(0x2993416a4ba5b33f22a,21,45),(0x7e967db218dfef80c14,21,53),(0xe7220dfc6550a725118,22,24),(0x10b51d58619285eb820,22,29),(0x8d9e78bdad4bf0c2bf4,22,34),(0x172bd50180844f573ec,22,43),(0x1c448526c9e89b9abe6,22,48),(0x269d9f32e4bf5b6aa302,22,51),(0x65cce8ca1ce7305f7b6,22,53),(0x2a1203680bf6836f8c4,23,23),(0x1eb708bb4405c3daaec,23,25),(0xb24058153d2949df1e6,23,45),(0x156c52066a5ce67db18,24,25),(0x59200414601d20d1c2c8,24,36),(0x2db5050fa1b4f13cac0,24,40),(0x370c82afc1f4b18c20c,25,36),(0x15f9ab54d255cdaed08,25,53),(0x78bfca5cc2a9eaaf300,28,53),(0x58a7952b772107f29bc,29,29),(0x51ade3816fccf00708,29,34),(0x2217a2985a412c1fa554,29,36),(0x7233f3be572270b6e44,29,50),(0x9313350ac5ae728648a,29,56),(0xa3e10665b39b64691dc,30,53),(0x8307e823599a87584f0,31,36),(0xac284daf1bcc770ffd8,31,45),(0x58a848e69a7558c273e,31,53),(0x4aab5c8c9a7e613ba98,32,32),(0x572969ca46e6ce60210,32,36),(0x19b61e5955a97f4819a6,32,47),(0x68202f28defab0f9816,32,52),(0x492d0c901866024b06c,33,36),(0xbd425fae60ad44de110,34,40),(0x2596c5c6f34f36e9b6de,34,49),(0x81360feffa7189038e8,34,51),(0x2b5f0a9feed86d1298a,35,47),(0x3c10025334838a8e88,36,43),(0x775aa1cb33fc3e05c4ce,36,46),(0x66a055be8fb680d5b6fa,36,51),(0xf7a25c6f5ef9b0feb4,38,45),(0x17af36214f0f4cbbdc,39,43),(0x1851ce4f4de3628982ba,40,55),(0x19a04da76cc337618d5,41,53),(0x2adb161ea04839637,42,43),(0x1182f4e90a8610b51e0,43,45),(0x54fe83367d62d11e627,43,49),(0x6b45a0a89ee7850d92,43,50),(0x3f915f25fb22cfcb61d,43,52),(0x2789558c8cf5bb19ca0,43,55),(0x160bd5386b246ac130ee,45,46),(0x25d075783bde0113e7e7,45,51),(0x143994f95963f48d43ab,45,55),(0x6065bec200a24860653,46,55),(0x172662f93cfa8ffd38f5,47,47),(0x4025ec361247215427e,47,49),(0x3bea0e824dc3f9a18828,47,55),(0x28c652c81b949225a7eb,48,49),(0x572db7fb623e5566ef2b,49,51),(0x260e0a1555c9f2bda320,49,54),(0xefc2bfcee1452f34db8,49,55),(0x15aa5e9ba743cc91c280,50,51),(0x2c18212d3800e89c99cf,51,52),(0x3e88f37915bcc04b06dd,52,54)]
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
theorem conclusion : AffineWireTree.Solves t3108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3108

namespace W113Vega13.C04.N3109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3fb44,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1d408,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502012f02]⟩,⟨2,53812,0x110010001121,[.raw 2 0x35f7f5d 11 0x13502192f012b01291907]⟩,⟨2,0x20ad1,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2efa5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1fdcf,0x1011010200110,[.raw 2 0x1d77fd7 14 0x136020c02090601340131012806]⟩,⟨2,22516,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,11921,0x1010010101120,[.raw 2 0x1df775f 32 0x1360134012f0641321930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,74232,0x101101010021,[.raw 2 0x375ddfd 32 0x41321930032b322406212e1d10180a17061314120a0d019b1701360134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3109.length) := [(7059,0,0),(14917,0,1),(15500,0,2),(14400,0,3),(14353,0,4),(14538,0,5),(15159,0,6),(14712,0,7),(14879,0,8),(14836,0,9),(15314,0,10),(14213,0,11),(14162,0,12),(0x29d8c4,0,54),(7181,1,1),(14375,1,2),(14981,1,3),(15091,1,4),(14731,1,5),(14549,1,6),(14353,1,7),(14602,1,8),(14597,1,9),(14504,1,10),(15033,1,11),(14733,1,12),(7130,2,2),(14844,2,3),(15580,2,4),(14226,2,5),(14893,2,6),(15553,2,7),(14601,2,8),(14530,2,9),(14545,2,10),(13965,2,11),(14899,2,12),(7284,3,3),(14564,3,4),(14866,3,5),(14509,3,6),(14613,3,7),(14744,3,8),(14685,3,9),(14949,3,10),(14561,3,11),(0x16e647,3,12),(0x2235e,3,29),(0x1b4cc0,3,51),(7169,4,4),(14514,4,5),(14947,4,6),(14523,4,7),(14714,4,8),(14679,4,9),(14682,4,10),(14499,4,11),(0x3ae5bd,4,12),(66063,4,52),(7613,5,5),(14127,5,6),(14165,5,7),(14646,5,8),(14685,5,9),(14479,5,10),(15495,5,11),(14861,5,12),(7708,6,6),(15824,6,7),(14841,6,8),(14827,6,9),(14890,6,10),(13730,6,11),(14864,6,12),(7644,7,7),(14942,7,8),(14926,7,9),(15113,7,10),(14032,7,11),(14676,7,12),(0x13c77e,7,53),(7365,8,8),(14731,8,9),(14560,8,10),(14735,8,11),(14918,8,12),(7396,9,9),(14707,9,10),(14721,9,11),(14864,9,12),(7025,10,10),(14998,10,11),(15457,10,12),(7666,11,11),(14386,11,12),(7102,12,12),(46508,12,43),(49169,13,20),(74785,13,22),(0x346e7,13,29),(92688,13,36),(0x26a94,13,52),(0x269c9,13,54),(0x17a633,14,36),(21113,14,43),(0x48ec9,14,45),(0x20736,14,54),(51153,20,32),(0x1a1e2,20,33),(70768,20,49),(28738,20,53),(0x546fd,22,24),(27639,22,29),(0x3ecd4,22,51),(0x1c7b4,23,29),(0x2665b,23,53),(0x31702,23,54),(0x2c997,24,29),(0x1b2cb7,24,36),(0x3cbe8,24,45),(0x452ac,24,50),(0x81c83,24,54),(32392,25,29),(0x425d2,27,53),(0x18b9c,29,29),(0x2faa8,29,36),(0x2accb,29,53),(0x4b80a,29,54),(0x2658d,31,45),(41156,31,53),(0x503c6,32,36),(1347,32,43),(0x3eb48,32,45),(83573,32,48),(95801,34,43),(0x183578,34,47),(0xe9ee8,34,51),(0x194ac3,36,40),(0xa94e6,36,46),(0x333e5,36,51),(0x221e26,36,54),(1979,39,43),(28984,39,51),(0x589b2,40,45),(460,42,43),(4198,42,45),(775,42,47),(15,43,43),(59261,43,45),(30549,43,48),(23153,43,49),(79184,43,52),(31769,43,54),(0x18c41d,44,53),(0x5e768,47,48),(81154,47,52),(45017,48,48),(0xc24d7,48,49),(0x68a44,48,51),(0x1f8c4c,49,51),(0x2e2d2,49,52),(0x71c53,50,51),(0x21b079,51,52),(0x3cf09,51,54),(0x99f8f,53,53),(0xb0722,53,54),(0xad644,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(352,![13,-4,14,-7,11,-23,27,37,4,2,9,-40,0]),(1205,![20,8,-21,-11,22,-10,-5,40,-1,-2,6,-36,1]),(1179,![29,-6,-15,15,5,-5,-6,5,-11,-5,-40,23,34]),(0x2cf12,![3,1,-2,-2,2,-2,1,-3,4,-2,-1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t3109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3109

namespace W113Vega13.C04.N3114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d6ce,0x1210010001111,[.raw 2 0x1df7f55 30 0x134024b35323232313230192d012b012632220a1d141c0a180a0e019619]⟩,⟨2,0x20ec5,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0x33308,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020c04]⟩,⟨2,27554,0x100100111200,[.raw 2 0x37df57f 21 0x130020f390a370a350a24021b041804160a0e2311]⟩,⟨2,0x39d18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,87447,0x1011010200111,[.raw 2 0x1d77fd5 33 0x37391e351933012b022a01d2220a1d14182a160815160e140d01cd190131020304]⟩,⟨2,87662,0x1011010201110,[.raw 2 0x1d77f57 27 0x1937192d012b012632230a1814160a140a10641301330132013106]⟩,⟨2,95461,0x101101211000,[.raw 2 0x375dd7f 29 0x193619313230192f322d012b0127141c0a1814127d1501390222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3114.length) := [(730,0,0),(1488,0,1),(2405,0,2),(3615,0,3),(1946,0,4),(1108,0,5),(899,0,6),(2259,0,7),(1094,0,8),(1074,0,9),(3009,0,10),(2763,0,11),(1536,0,12),(681,1,1),(1787,1,2),(2111,1,3),(1948,1,4),(1782,1,5),(1863,1,6),(1511,1,7),(1642,1,8),(1700,1,9),(1881,1,10),(2097,1,11),(1718,1,12),(873,2,2),(1820,2,3),(1570,2,4),(1540,2,5),(1464,2,6),(2302,2,7),(1635,2,8),(1720,2,9),(1802,2,10),(1663,2,11),(2017,2,12),(953,3,3),(686,3,4),(1496,3,5),(1312,3,6),(2686,3,7),(1175,3,8),(1182,3,9),(0x19d304,3,10),(2099,3,11),(2469,3,12),(0x98f6e,3,29),(0x367548,3,45),(0xf99fe,3,52),(0x29d15,3,53),(726,4,4),(2252,4,5),(2462,4,6),(846,4,7),(1883,4,8),(1885,4,9),(1163,4,10),(1571,4,11),(1663,4,12),(811,5,5),(1588,5,6),(1964,5,7),(2234,5,8),(2204,5,9),(1475,5,10),(1071,5,11),(1443,5,12),(716,6,6),(2156,6,7),(2461,6,8),(2418,6,9),(1286,6,10),(585,6,11),(1355,6,12),(533,7,7),(644,7,8),(635,7,9),(2484,7,10),(3521,7,11),(2287,7,12),(952,8,8),(1899,8,9),(1337,8,10),(1801,8,11),(1455,8,12),(939,9,9),(1343,9,10),(1787,9,11),(1438,9,12),(1130,10,10),(2114,10,11),(2101,10,12),(0x157f23,10,45),(0x26dda2,10,48),(0xae53f,10,55),(557,11,11),(2026,11,12),(1011,12,12),(0xd93c0,12,22),(0x31d9b1,12,50),(0x3cdb69,12,55),(0x4c399,13,36),(3772,13,43),(0xe7096,14,36),(21759,14,43),(0x7099c,14,55),(2670,15,43),(0x265e8,15,55),(27730,16,43),(1528,17,43),(2200,20,43),(0x80224,20,49),(0x1ed10,20,57),(0x9b758,22,24),(0x24947,22,29),(0x11d837,22,34),(0x225d2,22,36),(0x1f469,22,45),(0x19feb,22,53),(0x1464cc,22,57),(0xb31b8,24,34),(0x2aa96b,24,36),(5917,24,43),(0x40fba,24,45),(0x276e4,24,53),(0x99ffa,24,55),(0x3f53a,28,36),(0x185faf,29,34),(0xcb9fb,29,36),(11365,29,43),(0xd68fb,29,45),(0x592eb,29,49),(0x1029f0,29,50),(0x6e345,29,55),(0xb0853,29,57),(0x5ee87,31,45),(0x187605,34,34),(0xc1edb,34,36),(17843,34,43),(0x18ea1a,34,51),(0x597107,34,52),(0x3436b8,34,53),(0x1462f7,34,55),(0xb87e2,34,57),(0x2d0031,36,46),(0x521f8,36,48),(0x745daa,36,51),(0xc1f9c,36,52),(0x9e915,36,57),(4920,43,51),(21579,43,52),(81145,43,53),(0x14d795,45,51),(0x19ab71,45,52),(0xb19e0,45,56),(0x1b7493,45,57),(42399,48,48),(96597,48,51),(0x6b81f,49,51),(0x27a2c,50,51),(0xcb500,50,53),(0x19fcd8,51,55),(0x73cc4,52,52),(0x4ac07,52,55),(0x96681,52,57),(0xb9d34,53,54),(0x5f88f,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48076,![0,2,-3,-2,4,0,-3,3,-1,-1,0,-3,0]),(22510,![4,0,1,2,-1,-2,-1,1,-1,-1,3,2,0]),(1367,![9,9,-9,-7,9,-15,-24,40,16,16,-5,-35,-1]),(386,![40,9,-9,-30,-24,11,13,-4,-2,-2,-13,-3,14]),(1135,![29,2,-1,-1,14,-4,-7,-18,5,5,18,1,-40]),(853,![40,4,16,40,-23,-18,-26,34,-27,-27,32,28,18])]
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
theorem conclusion : AffineWireTree.Solves t3114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3114

namespace W113Vega13.C04.N3116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2e1b6296b812d576d714fb0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012c06]⟩,⟨2,0xfef20ab42c41846912ead8,0x110021000111,[.raw 2 0x35fdfd5 14 0x12e02013a01380135013401320a]⟩,⟨2,0x8cdaf70c74532189293eec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x81fa949117bfb96c47bc84,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xbea77d6116f0e1323ce104,0x1210010001111,[.raw 2 0x1df7f55 30 0x13402053937351e323c3123301e2d012b1e22061d161c10180e0e018219]⟩,⟨2,0x7e713ec858b51d4286e37c,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0xbfea7944457df3ff1284e0,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13a01380135013401320a012e02]⟩,⟨2,0x44e8b86bbc4c9cb12eca54,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x5c31e675b809de90e0f9c8,0x1121110000,[.raw 2 0x3f5d5ff 10 0x1380135012c06013402]⟩,⟨2,0x307d6ce324113fc4dcdd40,0x1001010201111,[.raw 2 0x1f77f55 40 0x643801e1340293324b31162b022a642314195a185a1702a216019612141006eb1b01330131012d06]⟩,⟨2,0x821a35f75728928b5fceb0,0x1011010201110,[.raw 2 0x1d77f57 40 0x1fa3a193801af37643602ac2d152b0627142602ac233219461802fc1601a0100adf1b0131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3116.length) := [(0x391967bb05864836c9672c,0,41),(0x2de99edef600c6c5a5b0c58,13,36),(0x4e8c275e7b269aaeac234e0,13,50),(0x166e613fd6647c4f908c674,13,52),(0x3498ec6528c3eab72418660,13,55),(0x20e8a4926cf8fa6cddb5320,13,58),(0x21dfee057ef94e460b3ea,14,43),(0x478c66928e34a6dda0d311c,14,50),(0xcc97a1508e3b3f9bfa1504,14,52),(0x11f5640f65aa37a8375c48,14,55),(0x1bdbf379386721ec3a3844,15,43),(0x15cfec3825ae4556e45801c,15,50),(0x4905e99e2942426693549b0,16,51),(0x2b049a8b49cefe040dcad0,16,56),(0x378bba2801adaae15a4458,17,52),(0x3f8c9db28ded32c937592d4,18,49),(0x12a3b0444540711604ba70,19,43),(0xc6deba4faceb0b4922ed08,21,58),(0x326e80d0332e16def46468,22,28),(0x1ed6bd983d07a0d933eea74,22,48),(0x278e45370005b08edf5d178,22,51),(0x55c4a136cbac98650f40200,22,56),(0x3ab9f42f0a4932ed7e1d8a8,24,35),(0x87cbd07f4dc1c66793b0da0,24,36),(0x3295d18832c00040d409f7c,24,49),(0x2a550d0356ad1e0ec5e3a0,25,25),(0xfc07bc529722d711f67790,25,36),(0xa32f74a1ff064c69360188,25,51),(0x76c4ccce7dc36cbb85bee4,25,54),(0xb92dcd5e01ab84044469f0,25,56),(0x51ee122637212197fb5354,25,58),(0x37975b643e045944f5f7d0,26,36),(0x55d6f7465d61b703d34f8,26,43),(0x60b68a8b96ef7b24019b38,26,49),(0x38572744dedbe9712e39bcc,26,50),(0x6fe5bcad8e7de49604cbc0,26,52),(0x8058e4e2cb8d6cdcc6fd354,26,58),(0x1f7b67461e28f432c547128,27,45),(0x34a4b239feac64a8a8d0ec8,28,49),(0x6b46280bcdca324fd474d50,29,34),(0x1d2a7cd723020d42c95e7c0,29,36),(0x236c9d2a89ecf9aaa42a5b4,29,44),(0x6955bd59745ca500eb4f78,29,49),(0x10a27a0be212e70c622048,29,55),(0x21c050b4b4b2352ec5d38d4,29,58),(0x9e835d442524baba28e290,31,32),(0xd8e77379b5063859763888,32,32),(0x4f6bca3b65ea2d5686597c,32,45),(0x541b089f0d047eaddc062d0,33,36),(0x14fe3f3aac07e0677fd5d74,33,49),(0x16951ec4fa81da4d0b7dea4,33,58),(0x220920a25bd215769fca70,34,56),(0x812ca9363e65e9f9174eb2,35,43),(0x7fbe4b700eed9d1a24930e0,35,48),(0x458e13bf17f713611ae148,36,41),(0xaa53a742f687d68e25b4258,36,54),(0x1195ec1d3f50d9f132f5e04,36,56),(0x50feb5cdd546bc42b7043,38,43),(0x1da09f064fd2da292f8a58,38,45),(0x14d39f85daf114d1004014,38,50),(0x6b1f5736ff08b4955c7398,38,52),(0xa8d293e0e160aa37b2c258,38,58),(0x30ba2dd97b4fe0d2c1463,39,43),(0x3c7d8323c0b021616ea4b,41,43),(0x1aef99a93e596bfa51c0de,41,51),(0x743b3d2bbc439786a47870,41,56),(0x208290f65406526ab35560,41,58),(0x2015b325552ec80fd4a82,42,43),(0x43ae5ff4ceec797d4006d,43,43),(0xa436a3f55d7d61762e3c0,43,48),(0x5ff875fb78de5a084a6522,43,50),(0x12baa5050896bd51c666b2,43,57),(0x6c0fbbe892a759b437c9370,45,46),(0x3a16f8685925526daf7c638,45,56),(0x3ca374669e649856dd10376,48,49),(0x77d58b76b3eef2a91e03e9c,50,51),(0x2ef36e5bf6d0738ebf32a8,51,55),(0x5f1c508047b8d3222f10d12,52,52),(0x289b2b82a3da38dfe7e14de,53,55),(0x16e4bd6aa41b2cafb322782,54,58),(0x41eb850bd2fe8baee91f104,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3116

namespace W113Vega13.C04.N3118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x1a0f4438cda6474e46db1a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x283b1e380a370a330a31012b041802170412060f0c0d4117012c02]⟩,⟨2,0xaf7854e57324be66e6b724,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x59b9949e47c582c288df18,0x100200111100,[.raw 2 0x37ff55f 17 0x13002143b0537052c061d0215020d0a0d]⟩,⟨2,0x8ef1b5ade9a777ba90e96,0x1000120101100,[.raw 2 0x1fdf75f 22 0x13b0264385f2c042b021e2a1c021b021a540d01cd11]⟩,⟨2,0xc57cec81c43cda92c19534,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x25f74f853142231c7d4912,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x62170ed35e254204509248,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3a72c19094d78ad5e6606,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0x3b246a2268c8b18d780bc,0x111021000011,[.raw 2 0x357dff5 27 0x12c02283b1e380a370a330a31012b041802170412060f0c0d4117]⟩,⟨2,0x9561c96c172ffea2e8854,0x1110010001121,[.raw 2 0x15f7f5d 32 0x1340214380f370a3619355f31192f232d042b32281e221c1d1619201401a51b]⟩,⟨2,0x2ce9cfd318a0b175d56d3c,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x586abeae26d58ce1e97060,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0x257419df99d3e0bcd8bd08,0x110101010120,[.raw 2 0x35ddddf 29 0xd2b0129072602ac240a213c203c1d3c0d02c511013b01370132022208]⟩,⟨2,0x1278c10f15b458a1178986,0x1011011200011,[.raw 2 0x1d75ff5 23 0x53b053705350a310a2c0a2406160215020d0f13013002]⟩,⟨2,0x64d69fecaac81c0baaf48,0x101201010011,[.raw 2 0x377ddf5 29 0x373a32390536022b021f2e1d04181217041302127815013b0133012d06]⟩,⟨2,0x42ac5ce5c899527ce1d1b2,0x1001010201110,[.raw 2 0x1f77f57 43 0x9b03b04d83902ac3703c23202ac2f05ee2d302b0b270c2604d82302de1a02ac1611b11901330131012c06]⟩,⟨2,0xa5d5d05a87b158539b3e4,0x1011011200010,[.raw 2 0x1d75ff7 31 0x4b3b3237193519334b31642d012b01291e160a150a0d641701330132013006]⟩,⟨2,0x550255b85fbaf6a5f44e0,0x1011012001111,[.raw 2 0x1d77f55 19 0xa3b0a3705360220021b0216040e0f0f013102]⟩,⟨2,0x48ec17bd5062a573b45fc,0x1211010001111,[.raw 2 0x1d77f55 8 0x134020904013102]⟩,⟨2,0x117db1d0ce72250690b6ea,0x1000010201111,[.raw 2 0x1ff7f55 31 0x13b013a01370222080535053305310a2d0a220220021d021c0218020e0f15]⟩,⟨2,0x97752bc4960d326369f24,0x1010010201111,[.raw 2 0x1df7f55 36 0x13b0137012e022208053937351e323c3123301e2d012b1e22061d161c10180e0e018219]⟩,⟨2,0x10e9cf737698d0be71d9ec,0x100101210001,[.raw 2 0x37dddfd 27 0x13301320131061937192d012b012732230a1814160a140a0f6413]⟩,⟨2,0x39e8bcf2197f2ccec87066,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x24649f42f5389c782a96f0,0x1110010200110,[.raw 2 0x15f7fd7 41 0x48d3b02c534048d33048d3106d22d1a2b012a03c223089a22320f780e01820d058a0c07cf1b012802]⟩,⟨2,0x667dd120a97cf207df8a4,0x1101211001,[.raw 2 0x3f5dd7d 41 0x12802048d3b02c534048d33048d3106d22d1a2b012a03c223089a22320f780e01820d058a0c07cf1b]⟩,⟨2,0x11eaf1fbe6376194d64bb2,0x1001010101021,[.raw 2 0x1f7777d 29 0x13b013701320222080d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x2d50fabd68390ae02d83d2,0x1001010201011,[.raw 2 0x1f77f75 36 0x13b0137013202220864337d31322e322d022b022632221e20141d14180a15140e01af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3118.length) := [(0x1f7f52253da80a2d7ca168,13,18),(0xa1c1e3393dbbb963c7174e,13,50),(0x4098dbf5fcab3b124aa632,13,52),(0x114fb150691d07904ac28ec,13,55),(0x4caa379d671596b608b778,14,14),(0x613d17bcede4f6541baae0,14,29),(0x42f317bdec897e9d84b98,14,43),(0x2df9df7147c547587c6756,14,45),(0x8d2defac2de7cd024b91f0,15,52),(0x13202363cb999e86e6408a,16,58),(0x1610d8644fa4e3bf1e5474,17,49),(0x52429dd82d08fab52e69f4,18,18),(0x3de1b02f5d1f12b36df506,18,55),(0x15f0ac6cbaab2af731f4a0,20,22),(0x840b446e3f1ec5a3bcd5f0,21,22),(0x5ee8ed80de1a52b86f310,22,22),(0x676c36270787d424ce50,22,23),(0x27d442b9195291bdb4be48,22,31),(0x1350a86a76ca5cf5a357172,22,56),(0x402c3f582a42c316f81c96,22,59),(0x466c78ef0f3afbe6b86590,24,25),(0x5a6e9d508fe2ca6da5850,25,26),(0x5101d39328b8b13a543590,25,54),(0x91c2a544b763f93aad35a8,27,45),(0xac1efef382ada32898d8c,28,28),(0x176f990a5aa21b5731495b4,28,29),(0x7b51e0b9464fd148c56a4,28,32),(0xc5275d54e5f814b895d98,28,38),(0x2626ece1fb4305837b7cf2,28,40),(0x7e7c7a0aefd2bde42bb684,28,53),(0x6f19d54c36a7eeaf4ae6c,29,29),(0x68be218005313216a0d0e,29,38),(0x628f2ee1c248e1246f7e8,29,42),(0x21d21883ea5c89212567b2,29,43),(0x9a940058caf605cf3acb4,29,53),(0x883f6d1526ac35ad54c78e,30,51),(0x2576b7cdf1489971884fda,30,56),(0xaff11f578704679e501f8c,31,46),(0x2ef8ea49cb7d952842608c,32,32),(0x2c28cd78e32d1d7bf8811e,33,50),(0x856baef9bfc6cef6cb5918,33,58),(0x247a2e375ef3e5e77a0c6e,38,45),(0x4206ea20f032af3732ddba,38,49),(0x63e8d44ea79d589490f78,38,50),(0x267ce2d64806f1500855e2,38,52),(0x161e76b237878d25c0df4,38,55),(0x7b4423c4b41a7a3b9b4a25,38,59),(0x1f8c052d43d4fad8f4a16,39,43),(0xae40e56ae9774dfc00b2d,39,46),(0xaf9e19f8856fdb1cbb0f1,39,51),(0x26da50e1261b6800d12ddd,39,55),(0x8c88fa94738c68e840dd,39,58),(0x6636a6c81e4fccc97e69d,40,41),(0x277d362591e46e1d2d355,41,50),(0x63814ceb32f6a12b07ba8,41,56),(0x4da34011291af229e0e1f,41,58),(0x1c00a2c382c5b7243570e,42,43),(0x9bafbd8acb45eb2b6a674,42,56),(0x61ba6705a1b61283be26e,42,59),(0x109d38f606bcfde8dcf5ec,43,45),(0x7f29df88723d4901bc10f,43,49),(0x11751f871f2e35f9a389ec,43,50),(0x30a2877a76384244bdebe7,43,57),(0x173eb93ba3647acdb3395a,43,59),(0x181a2c94462b54ab2bf0af2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3118

namespace W113Vega13.C04.N3119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1beb2,0x1210010001111,[.raw 2 0x1df7f55 30 0x13402053937351e323c3123301e2d012b1e22061d161c10180e0e018219]⟩,⟨2,0x1ba93,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2d4fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,98373,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,492,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04012c02]⟩,⟨2,73118,0x1110020001111,[.raw 2 0x15fff55 10 0x1340201380135012c06]⟩,⟨2,48210,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013402]⟩,⟨2,8183,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x322b3,0x111001020011,[.raw 2 0x357dff5 8 0x13b020138020c04]⟩,⟨2,33606,0x100101210001,[.raw 2 0x37dddfd 27 0x13301320131061937192d012b012732230a1814160a140a0f6413]⟩,⟨2,0x1d1f0,0x1011010201110,[.raw 2 0x1d77f57 27 0x1937192d012b012732230a1814160a140a0f641301330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3119.length) := [(9258,0,0),(19211,0,1),(19630,0,2),(19444,0,3),(18910,0,4),(19566,0,5),(18991,0,6),(19991,0,7),(19250,0,8),(19129,0,9),(18601,0,10),(19252,0,11),(18775,0,12),(9164,1,1),(18669,1,2),(19927,1,3),(19829,1,4),(19417,1,5),(19124,1,6),(19740,1,7),(19218,1,8),(19193,1,9),(19060,1,10),(19303,1,11),(19244,1,12),(9317,2,2),(19638,2,3),(19903,2,4),(19169,2,5),(19271,2,6),(19221,2,7),(19194,2,8),(19290,2,9),(19511,2,10),(19276,2,11),(19412,2,12),(9447,3,3),(19178,3,4),(18878,3,5),(19385,3,6),(18701,3,7),(19131,3,8),(19232,3,9),(19701,3,10),(19220,3,11),(19496,3,12),(68867,3,14),(12509,3,38),(0x90fb5,3,58),(9492,4,4),(19050,4,5),(19207,4,6),(19233,4,7),(19075,4,8),(19071,4,9),(19410,4,10),(19254,4,11),(19024,4,12),(9798,5,5),(19218,5,6),(19089,5,7),(19595,5,8),(19538,5,9),(18704,5,10),(19087,5,11),(19338,5,12),(9665,6,6),(19540,6,7),(19230,6,8),(19222,6,9),(19286,6,10),(19421,6,11),(19321,6,12),(9202,7,7),(19367,7,8),(19432,7,9),(19824,7,10),(19211,7,11),(19630,7,12),(9761,8,8),(19390,8,9),(18917,8,10),(19205,8,11),(19114,8,12),(9656,9,9),(19191,9,10),(19269,9,11),(18960,9,12),(9204,10,10),(19507,10,11),(20809,10,12),(0x230a22,10,36),(78928,10,43),(0x64306,10,50),(0x8c509,10,52),(0x302897,10,55),(9703,11,11),(19498,11,12),(8879,12,12),(76929,12,43),(0x1bf537,12,55),(80488,13,22),(0x9c855,13,50),(0x6c773,14,36),(10616,14,55),(0x3bc2a,14,56),(0x559c5,22,24),(0x216ff,22,29),(6637,22,43),(0x95094,22,51),(0x30247,22,52),(1065,22,55),(72126,22,56),(32748,22,58),(0x21c515,24,36),(39823,24,40),(14691,24,49),(40976,24,50),(0x36e17,24,55),(0x1b89b,28,36),(24411,29,29),(0x51fac,29,34),(0xc17ca,29,36),(13904,29,43),(0x4a42c,29,45),(0x69a60,29,50),(0x65251,29,55),(9835,31,32),(0x301da,31,45),(0x42522,31,49),(31018,31,58),(22542,32,32),(88814,32,52),(15960,34,43),(0x67626,34,51),(0x7d61f,34,55),(57953,35,43),(0x6d5f3,36,40),(0x11cedf,36,44),(0x38d631,36,46),(0x2b2c86,36,51),(0x2dd6b,36,53),(0x11e0d2,36,59),(843,39,43),(1900,39,56),(0x20deb,40,49),(0x9a44d,40,53),(2777,42,43),(935,43,43),(56595,43,45),(24982,43,49),(8136,43,53),(25051,43,57),(0x8fdc9,44,45),(0xb2c44,45,51),(0x2bfe66,49,51),(0x1c632f,49,57),(0x11f801,50,51),(95071,50,56),(0xdbf69,51,52),(0x5871f,51,55),(0x9a00d,51,57),(0xaa190,52,52),(0x4a2f6,53,54),(39481,53,55),(0x5537e,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62515,![1,1,-2,-2,4,-1,-3,2,-1,-1,0,-1,0]),(0x53e5b,![0,0,0,0,0,1,0,0,0,0,4,0,-4]),(134,![3,2,-2,-3,-4,7,2,-4,2,-3,36,1,-40]),(566,![18,-1,-9,-19,-12,37,-11,-4,25,14,-40,-17,-26]),(601,![37,16,-8,-23,6,-8,11,-40,5,9,15,-4,21])]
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
theorem conclusion : AffineWireTree.Solves t3119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3119

namespace W113Vega13.C04.N3121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x278be,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,60448,0x1210010001111,[.raw 2 0x1df7f55 29 0x13402323964384b3202c531642d072b022a141d501c6e181e1203a917]⟩,⟨2,31399,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x2dbd5,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,23862,0x1211001000011,[.raw 2 0x1d7dff5 23 0x138020536053205310a30052e0a22021f0418040f1413]⟩,⟨2,0x1fd3f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x29817,0x200100111100,[.raw 2 0x3fdf55f 23 0x13002053923381e3405321e2d012a0a240c170a0d5a13]⟩,⟨2,0x20b3c,0x1011010200110,[.raw 2 0x1d77fd7 42 0x2ac3901af386435193201963101fa2d0b2b012a03902432223c1801be161e1004d81b01340131012806]⟩,⟨2,5658,0x101001021011,[.raw 2 0x377df75 12 0x13701320130060139022404]⟩,⟨2,94978,0x100101011021,[.raw 2 0x37ddd7d 44 0x1370132013002240802ac3901af386435193201963101fa2d0b2b012a03902432223c1801be161e1004d81b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3121.length) := [(3477,0,0),(8517,0,1),(8950,0,2),(8640,0,3),(8022,0,4),(8285,0,5),(7972,0,6),(9111,0,7),(8422,0,8),(8377,0,9),(7745,0,10),(7699,0,11),(8337,0,12),(0x50b92,0,36),(0x41599,0,56),(4657,1,1),(8797,1,2),(6993,1,3),(7109,1,4),(8630,1,5),(8713,1,6),(8356,1,7),(8511,1,8),(8560,1,9),(8288,1,10),(8470,1,11),(8468,1,12),(3772,2,2),(6744,2,3),(8744,2,4),(8311,2,5),(8380,2,6),(9047,2,7),(8610,2,8),(8669,2,9),(8715,2,10),(8633,2,11),(8641,2,12),(4639,3,3),(9056,3,4),(8571,3,5),(8802,3,6),(8371,3,7),(8498,3,8),(8535,3,9),(8149,3,10),(8667,3,11),(9319,3,12),(0x18b92e,3,24),(0xc54b4,3,29),(0x219ef7,3,48),(0x1a1800,3,51),(3570,4,4),(9041,4,5),(8686,4,6),(8655,4,7),(8780,4,8),(8821,4,9),(9029,4,10),(8381,4,11),(7625,4,12),(0x2227b5,4,36),(3971,5,5),(8077,5,6),(8228,5,7),(8082,5,8),(8091,5,9),(8066,5,10),(8220,5,11),(8508,5,12),(4114,6,6),(8057,6,7),(8051,6,8),(8024,6,9),(7539,6,10),(8109,6,11),(8923,6,12),(3887,7,7),(8193,7,8),(8154,7,9),(9410,7,10),(8568,7,11),(7110,7,12),(4064,8,8),(8157,8,9),(8451,8,10),(8257,8,11),(8085,8,12),(4045,9,9),(8444,9,10),(8268,9,11),(8030,9,12),(4460,10,10),(7946,10,11),(7454,10,12),(0xd2d3e,10,45),(0x40a921,10,52),(4008,11,11),(8412,11,12),(4506,12,12),(0x231ce,13,50),(9603,14,43),(29974,16,43),(2144,21,43),(90060,22,24),(91468,22,49),(0xd75fe,22,51),(2141,22,55),(0x8c5ee,22,57),(0x8c4e6,24,34),(0x268d95,24,36),(6172,24,47),(0x468d4,24,49),(0x253e6,24,55),(0x7f06b,24,56),(0x37912,25,36),(0x931dc,29,34),(0xf1901,29,36),(15673,29,45),(0x67728,29,50),(0x5f36f,29,55),(0x585ec,29,56),(0xc64fd,31,45),(18565,31,48),(0x25d0c,31,52),(1510,32,43),(0x5b73c,32,45),(0x63a1a,32,48),(56810,32,51),(0xa9177,34,36),(0x2a89b,34,46),(0x109f4d,34,49),(0x1762d9,34,50),(0x4ebf0,34,53),(0x3f1ad,34,54),(0x2027a7,36,40),(0x3f80a1,36,46),(0x32f61,36,49),(0x3d6fab,36,51),(0xb00c6,36,54),(0xa9bbf,36,57),(60,39,43),(411,41,43),(2387,42,43),(336,43,43),(26582,43,45),(17911,43,49),(13099,43,53),(1746,43,56),(38004,43,57),(0x124a59,45,51),(18269,46,52),(0xc5e46,48,48),(0x42488,48,51),(0x1180d1,48,56),(0x3312fb,49,51),(0x1b303,49,53),(0xb3c49,49,56),(76013,50,50),(0xf9ff2,51,52),(0x8f7c6,51,56),(0xf9e37,52,52),(0xb8a95,52,56),(0x6b0a5,53,55),(0x26a34,54,54),(22591,54,55),(0x31f8c,54,56),(0x9d47e,54,57),(0x2574e,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(948,![5,15,-16,-10,40,-17,-13,4,-8,-8,-8,-2,12]),(2062,![2,-7,10,-19,14,-3,-19,29,7,7,38,-2,-40]),(65,![40,3,3,0,5,-1,7,-37,-8,-8,18,16,-12])]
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
theorem conclusion : AffineWireTree.Solves t3121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3121

namespace W113Vega13.C04.N3122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1999f,0x200100111100,[.raw 2 0x3fdf55f 25 0x130020a3805340532052d05250a2402170216020e040d1e15]⟩,⟨2,0x2b291,0x100100211100,[.raw 2 0x37dfd5f 23 0x130020538053305310a2d0a2402190217041602150f13]⟩,⟨2,0x1fffe,0x1211001000011,[.raw 2 0x1d7dff5 23 0x138020536053205310a30052e0a22021f0418040f1413]⟩,⟨2,80637,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x2ae33,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,84359,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,21552,0x1210010001111,[.raw 2 0x1df7f55 25 0x134021938193532324b31022b022632220a1d141c14187d15]⟩,⟨2,54754,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,58945,0x110101001021,[.raw 2 0x35ddf7d 27 0x1390133012d060d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,0x1b309,0x1001010201110,[.raw 2 0x1f77f57 42 0x390394b386434322f02f72d122b032706d2231e1902f21801a0160a1003f40c079d1b01330131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3122.length) := [(10849,0,0),(20919,0,1),(20248,0,2),(22020,0,3),(21930,0,4),(21980,0,5),(21818,0,6),(21562,0,7),(21614,0,8),(21714,0,9),(21956,0,10),(22278,0,11),(22538,0,12),(0x552aa,0,22),(0x1a2cf3,0,57),(10598,1,1),(22887,1,2),(22101,1,3),(21485,1,4),(21653,1,5),(21877,1,6),(21361,1,7),(21731,1,8),(21815,1,9),(21493,1,10),(21331,1,11),(21131,1,12),(11350,2,2),(21887,2,3),(22635,2,4),(20930,2,5),(20823,2,6),(21324,2,7),(20907,2,8),(20929,2,9),(21172,2,10),(21505,2,11),(21744,2,12),(0xb33c4,2,57),(10691,3,3),(21442,3,4),(21457,3,5),(21383,3,6),(21933,3,7),(21796,3,8),(21550,3,9),(21682,3,10),(21605,3,11),(21301,3,12),(10083,4,4),(22013,4,5),(22333,4,6),(21147,4,7),(21896,4,8),(22076,4,9),(21574,4,10),(21313,4,11),(21107,4,12),(0x2567e7,4,57),(10838,5,5),(21628,5,6),(21845,5,7),(21635,5,8),(21658,5,9),(21713,5,10),(21722,5,11),(21931,5,12),(10756,6,6),(21814,6,7),(21466,6,8),(21517,6,9),(21659,6,10),(21683,6,11),(22092,6,12),(10682,7,7),(21626,7,8),(21730,7,9),(21818,7,10),(22103,7,11),(22078,7,12),(10764,8,8),(21439,8,9),(21749,8,10),(22076,8,11),(22168,8,12),(10755,9,9),(21703,9,10),(21838,9,11),(22104,9,12),(10915,10,10),(21914,10,11),(21800,10,12),(0xab60b,10,44),(0x2b972b,10,45),(0x2e7acc,10,46),(0xf872f,10,51),(10886,11,11),(21317,11,12),(10493,12,12),(8481,14,43),(0x31b0f,14,57),(0xa8643,15,51),(75935,17,57),(88459,21,24),(23986,21,36),(0x59272,22,24),(35496,22,29),(0x9b0b8,22,36),(55599,22,43),(0xe5ca8,22,51),(0x392f8,22,54),(0x4f5f1,22,55),(0x89bf5,23,51),(0x75f7f,24,35),(0x132d56,24,36),(15559,24,43),(0x89918,24,45),(12976,24,46),(0xa8142,24,49),(0x43d2d,24,55),(88781,24,56),(0x22b8a,24,57),(12032,28,51),(0x3381c,29,34),(0x2007b,29,53),(0x3fa81,29,55),(0x5234c,31,36),(62018,31,45),(0x2acc9,32,34),(0x56dbd,32,36),(0x38b25,32,51),(0x38325,32,57),(0x1e835,33,57),(0x4c87f,34,40),(0xe0ab8,34,46),(0x40755,34,49),(0x1d20a0,34,53),(0x88327,34,54),(0x35f87,36,36),(0x1d8fb3,36,40),(0x25d4e,36,43),(0x34856d,36,45),(0xb24a2,36,54),(1907,38,43),(3597,38,51),(64555,40,40),(0x14c7dc,40,45),(1732,42,43),(711,43,43),(2285,43,45),(98734,43,49),(37765,43,52),(46811,43,56),(0x60ca9,44,45),(0x12b76e,45,46),(0x1b377d,45,48),(0xf13c5,45,54),(0xd83a1,48,48),(0x3302d,48,49),(0x1e4b5,48,57),(0x322a0e,49,51),(0x956d6,49,57),(0xe1968,51,52),(0x96b37,51,57),(0x4d89b,53,53),(0x6c3bd,53,54),(0x7ef3e,53,55),(23901,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1231,![17,-25,28,-2,-40,12,23,0,20,20,3,-12,-29]),(1428,![32,9,-3,-23,28,-11,-13,40,13,1,2,-19,-28]),(57324,![2,1,-1,-1,-1,-4,-1,-2,3,4,-1,0,4]),(1142,![0,2,-11,-32,21,16,36,-24,-18,13,-15,-40,9])]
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
theorem conclusion : AffineWireTree.Solves t3122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3122

namespace W113Vega13.C04.N3125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3b7f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,25492,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,90895,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0x1cafa,0x1210010001111,[.raw 2 0x1df7f55 30 0x1340255393c375f3519312330232d012b012901270126221c0a1801cd19]⟩,⟨2,82617,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,70186,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,57234,0x1011010101120,[.raw 2 0x1d7775f 27 0x538192f192d012b0220161602140210080f020d3c150139022404]⟩,⟨2,10339,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013402]⟩,⟨2,94054,0x1011010201110,[.raw 2 0x1d77f57 29 0x538192f192d012b0220161602140210080f020d3c1501330132013106]⟩,⟨2,81057,0x101001020011,[.raw 2 0x377dff5 12 0x1390201380133012d022408]⟩,⟨2,38067,0x111001020011,[.raw 2 0x357dff5 12 0x1390133012d060138022404]⟩,⟨2,27284,0x100101211000,[.raw 2 0x37ddd7f 35 0x131020304193802c53701963501af33072b012a0129461d028e16461501820d05bc17]⟩,⟨2,36957,0x100101010021,[.raw 2 0x37dddfd 27 0x1390224040538192f192d012b0220161602140210080f020d3c15]⟩,⟨2,24621,0x100101210001,[.raw 2 0x37dddfd 29 0x13301320131060538192f192d012b0220161602140210080f020d3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3125.length) := [(7174,0,0),(15082,0,1),(14772,0,2),(14402,0,3),(14371,0,4),(14539,0,5),(14345,0,6),(14608,0,7),(14446,0,8),(14563,0,9),(14564,0,10),(14452,0,11),(14447,0,12),(8345,1,1),(15176,1,2),(13590,1,3),(15131,1,4),(13811,1,5),(13147,1,6),(14282,1,7),(13224,1,8),(14469,1,9),(13914,1,10),(13610,1,11),(13623,1,12),(8211,2,2),(14416,2,3),(14050,2,4),(13673,2,5),(15006,2,6),(13856,2,7),(13682,2,8),(14354,2,9),(13916,2,10),(14289,2,11),(14305,2,12),(7613,3,3),(14264,3,4),(14859,3,5),(15128,3,6),(14538,3,7),(14919,3,8),(14693,3,9),(15008,3,10),(14985,3,11),(0x450991,3,12),(0x1784da,3,32),(0x1dc42f,3,49),(0x26408a,3,51),(0x318d14,3,53),(0x2eeff9,3,55),(7517,4,4),(14989,4,5),(13463,4,6),(14850,4,7),(14878,4,8),(14318,4,9),(15153,4,10),(14064,4,11),(13713,4,12),(7348,5,5),(14817,5,6),(14675,5,7),(15020,5,8),(14436,5,9),(14351,5,10),(15044,5,11),(15386,5,12),(8004,6,6),(14484,6,7),(15046,6,8),(14899,6,9),(14943,6,10),(15093,6,11),(14875,6,12),(7553,7,7),(14680,7,8),(14714,7,9),(14764,7,10),(14467,7,11),(14751,7,12),(7783,8,8),(14275,8,9),(14738,8,10),(14987,8,11),(14973,8,12),(7477,9,9),(14385,9,10),(14826,9,11),(15197,9,12),(7125,10,10),(14986,10,11),(15639,10,12),(0x15ab38,10,45),(7519,11,11),(14642,11,12),(6916,12,12),(90498,12,43),(20878,13,36),(0xf9d1d,14,36),(14067,18,43),(0x5b16b,22,24),(6642,22,33),(17613,22,43),(0x2bbd8,22,46),(0x797e5,22,51),(0x28d4f,22,52),(0x42b56,22,54),(94057,22,57),(0x23740,24,35),(0x1b9614,24,36),(34597,24,40),(0x33f0b,24,53),(46649,25,54),(0x2f656,29,34),(0x14b24b,29,36),(608,29,43),(37032,29,54),(0x46ff7,29,57),(0x5ec36,31,45),(0x53531,31,52),(0x1fb67,32,45),(0x27254,32,55),(0x4c57b,34,51),(0xbb293,34,57),(0x143d26,35,51),(0x92f7f,35,55),(18129,36,38),(0x384e7,36,44),(0x1f4ddb,36,46),(0x4b39c0,36,51),(0x392fb,36,53),(0x132884,36,54),(0x151fa5,36,56),(0xbef90,36,57),(1632,39,43),(0x71995,40,49),(0x5ac63,40,53),(179,42,43),(1380,43,43),(0x1f05b,43,45),(62723,43,49),(89012,43,51),(16890,43,53),(39113,43,55),(0xe7cdf,45,51),(0xe1ae6,45,54),(0x33f10,45,55),(0x45f75,47,49),(0x1d545,47,53),(0x1a5ffb,49,51),(0x117ea4,49,55),(84638,50,51),(0x9db8e,50,52),(0xbea02,50,53),(42032,51,54),(0x45431,52,52),(30832,53,54),(0xa3702,53,57),(99136,54,54),(0x4e1c2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(334,![7,24,-35,-15,34,3,-40,13,-3,-4,1,-14,-10]),(12489,![0,1,-1,1,-1,2,-2,-4,0,1,-1,3,0]),(43,![2,-10,12,-10,12,-20,20,40,2,-6,11,-33,-1]),(1799,![2,4,-4,3,21,-21,8,-2,-6,-13,-31,10,40]),(2012,![8,-4,-3,40,13,-11,-5,4,-32,15,32,7,7]),(1039,![2,40,22,-17,-23,-14,-5,3,-35,22,-12,-9,0])]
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
theorem conclusion : AffineWireTree.Solves t3125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3125

namespace W113Vega13.C04.N3126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3541985a9574415772818c,0x1210010001111,[.raw 2 0x1df7f55 32 0x1340250385037503505325531502d032b201d241c021804131a12041101ff1b]⟩,⟨2,0xd5213c2f48cc5091106f40,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4df0bb0fab55af2318d044,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6be2cb37d0074d43b216a0,0x1010210101100,[.raw 2 0x1df775f 28 0x1390241321930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x20aa4d0ced32a4a631f3f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x29b287d1da12d292373494,0x1011010201110,[.raw 2 0x1d77f57 29 0x538192f192d012b0220161602140210080f020d3c1501330132013106]⟩,⟨2,0x3a1c85733bb8cdb1bcc970,0x1001010201111,[.raw 2 0x1f77f55 29 0x538053705340a32012b021a06170c1606120210281501330131012d06]⟩,⟨2,0x1f464489cecc7613933c50,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13502013402]⟩,⟨2,0x22e1d84de7fe868c2f0de0,0x101201010011,[.raw 2 0x377ddf5 28 0x41321930032b322406212e1d10180a17061314120a0d019b17013902]⟩,⟨2,0x4164929807af77ff9f573c,0x101021010011,[.raw 2 0x377ddf5 23 0x5360a3205310530052e021d021a0218040d1413013902]⟩,⟨2,0x37686cf7cd98a0572cc380,0x1110010200110,[.raw 2 0x15f7fd7 34 0x191395534019131552d072b782302a22202100c0f240e240d01aa0c028919012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3126.length) := [(0x42321764fbf033fe6fdc90,3,38),(0x57617a63d0134e20cdb8b8,10,55),(0x19991334e20fe9da6bc8e8,13,50),(0xfc0c57630995dc8e10ab76,13,52),(0x1136b90ed7487f87c688fc0,14,36),(0x78e210197dbcd5246729c,14,43),(0x9aa7e44a43150a3ea190c,14,49),(0xe1579c4e953f1591a94b2,16,43),(0x13f672f66248f998fb9340c,16,51),(0x6f9df8bf8eebf365b49800,18,18),(0x925c52ad1b2f1009af918,18,43),(0x9ef5078037756aef006c20,18,49),(0x69d9ba93ce1a578a17ae4c,18,50),(0x21d2583508b1cac8053484,18,52),(0xbcbef934759040795c8fa,19,43),(0x451801f0792f62f0b61228,19,50),(0x121c806abe287de79da53e,19,52),(0x51c5cfcede06aa2c45d7a8,21,50),(0x2b9ef48a921c54a25eba84,21,54),(0x3264f71c4a87788ba5ea30,21,57),(0x96ee39d1120ff97bc5f5b8,22,24),(0x1f8f15c0aabb87638a6b20,22,29),(0x65999680d2321e1efd0,22,34),(0x38ee4fb7716401509065c8,22,36),(0xb2c2b14b096f1db0b0fdac,22,54),(0x1760aa5e5ce76f99693e508,22,55),(0x2b3ad3a23570f16b59cb9c,23,47),(0x217236f674a2bb20ac82220,24,35),(0x3e4eb196ab4fc076e63f618,24,36),(0x7a2952a67aa06301d01cec,24,45),(0x5cf013f258131328c8f88,24,47),(0x1b6cd60bced62598a567a8,25,50),(0x4d611fc6a657cbb1c6c1f8,25,52),(0xe54cffce1f261b3c491f4,25,54),(0x4bc2cc689e1f13df5c2300,28,29),(0xce928bab693d87f60d076,28,43),(0x4cd04466115e243d351bf8,29,29),(0xda09dc3a67b04a0efb4fe4,29,45),(0x32c65cb5d229413a0e7504,29,48),(0x2f3e5b5401add6ed05a330,29,54),(0xc4f9fc9e1492f121c22400,29,55),(0xfa9b9e3a6df5b61cff244,30,51),(0x9a303d3220d5b804f8600,30,52),(0x7dfce611972d7091fb3cac,31,46),(0x4debf3b08bfb70e1ef911c,31,49),(0xf724a20e6f5e07e67a48f0,31,57),(0xc24d6026ab4b112679a08,32,32),(0xfe3c0b2f0dbefc6cf7f8,32,43),(0xd3d26bfaeec58f7f87e530,32,45),(0x1969b687b7aaca8813fcd8,32,54),(0x49a463d03806034c640028,33,50),(0xb520130363a5145e21388,33,54),(0x2a706dfcd5d47eb947873b4,34,51),(0x789b65a882eefd9b06658,35,43),(0x2ce0771dbbaaeda417cc5a4,35,48),(0x1a76adfc86b977d2c217ba0,36,56),(0x840aae749a700254ff164,38,45),(0x6ef5183244e1fde45ef94,38,57),(0x12f87f530e765d24adee7,39,43),(0xd7f04f3f84fb0f32e235b,39,52),(0xd745192563460446655974,40,40),(0x13c546b9d536f05e8c9d47a,40,49),(0x1811961fbf38ad576a5431c,40,51),(0x1819bf459cb19955e76580,41,54),(0xbb921b56f8b6c71496a6,42,43),(0xd1400a7dbffe02cff581,43,43),(0x48ad8df0c888efd7a2a84,43,48),(0x14f6c1eb8ca77bae6f5e6b,43,50),(0x749df5f69e1733ea184ac0,45,46),(0x7d0f30360f89f5699267de,45,55),(0xdea7ca138905067976a83c,45,56),(0x274251287986bfb2d3a153,46,52),(0x23d43af04ce585d0bc8ada,47,53),(0x3e1374782e047b94ce54e6c,48,49),(0x12008568009968586a32bda,49,51),(0x9a0eb33f067026f617b0b3,49,52),(0x215c211535cb0073eaf5344,49,55),(0xcbb3a3cd1f35daad60c49e,51,54),(0x198882ea84c4fc339591e7e,52,52),(0x16c647b1e9e90a4be9d2396,53,53),(0x1776efb344a94128fbb5d04,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3126

namespace W113Vega13.C04.N3127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x288e97520a22f72ea76c9e,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012c06]⟩,⟨2,0x13c41774819804bd4a436,0x100100211100,[.raw 2 0x37dfd5f 27 0x130020f380a35053405330f2d0a230419041706160415020f1e17]⟩,⟨2,0x4cb679461f239e37e1a3e,0x1210010001111,[.raw 2 0x1df7f55 27 0x1340205370a35053205310530052d0a23041d021c021802111917]⟩,⟨2,0xfe8a16947c55d1174f8dc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,0x9e97c3776db96f010e0de,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6f9d84aedcf46562fcad8,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0x10f86041fd48ccba9209be,0x110101000120,[.raw 2 0x35ddfdf 17 0x1938012b01261907013601350134022208]⟩,⟨2,0x166bb8b25f04a49059ed38,0x1201011000011,[.raw 2 0x1f75ff5 14 0x135013401320601330130012d06]⟩,⟨2,0x805977aed756c7ab773c0,0x1011010200111,[.raw 2 0x1d77fd5 33 0x293377d35019633062b012a32223c1d0a1801e6164615780d04f1170131020304]⟩,⟨2,0x27f5b02c5c9d43bb0677e4,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x113b33e141298630f51aa4,0x1001010201111,[.raw 2 0x1f77f55 40 0x7d3701c8340293321b2b0227019623461a3c1801a01702c01601a0121e1008e51901330131012d06]⟩,⟨2,0x7f1afdb4c78341937c8,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701330132013106]⟩,⟨2,0x7783675fdfac75eb72b0,0x110101001021,[.raw 2 0x35ddf7d 23 0x1380203040d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x5993655eadaaad161c468,0x100101210001,[.raw 2 0x37dddfd 35 0x133013201310602932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3127.length) := [(0xa17bc7ccadbdaa9cb835a8,3,32),(0x7a90ae50d3913b207ad76,3,38),(0x2f81b70ad8951dcab65ecc,12,14),(0xdda425abc2da38a5ae6a4,12,18),(0xcc75cf07b39a1062fa418,13,13),(0x1612730bd534bcfe66607c,13,34),(0xaec3485163d40a14e0d5a,13,45),(0x34d13ff88c0c309292f740,13,52),(0x21cda02bcc9ccbebfa1a46,13,54),(0x1aa4cbbcb755c90d3e9484,14,24),(0xb6c9bfa1133c7c2bd92a,14,43),(0x1346447932abbadd323682,14,45),(0x125c93e9c66294910a8f80,14,47),(0x362562d343b9817daa5e0,14,50),(0x18b2a97c3120979ccabcca,14,52),(0x62313e8c09e8a5a6091842,14,56),(0x6dff78c953a50d23fd0ec,15,35),(0x3008e826ebc82bedf067d8,15,51),(0x1b6d9c5252f25456d65d0,16,43),(0x424973f006df93bffc1880,16,51),(0x7a62a3eee7219c82b3a,17,43),(0x318699f0a0a68a47d2953c,17,52),(0x63cdc34b9b7865b9efb3c,18,18),(0x654fcba60028897b80d0,18,43),(0x4200b73a294ab188c27a4,18,50),(0x4176627dcc620474df29b2,18,53),(0x7abd72d236ed04ac70ac4,21,24),(0x851c7a2ee16cddd1c880,22,43),(0x45e3794809e51822b1d5e6,22,46),(0x1583dcd8478ef3c8bde378,22,49),(0x35d2a1f34f6050cf99634a,22,51),(0x1bcae7ea362150bc16c71e,22,54),(0x79ca0ad492c3e2ba719c8,24,38),(0x4a8913cc148451f5c7a770,24,45),(0x1f055d4ccbcf7889060aca,24,46),(0x133270443045b6b6c523c6,24,55),(0x4722fd9b80b8ba3161b5c0,24,56),(0x63abf77bf792bd945bfa4,25,29),(0x9efd7d0d5d30fdd7a1330,25,51),(0x2771071fcdddc34405bbe,25,54),(0x153be0c2bea038981e6904,26,45),(0x1c83f35fa63cffb22f9b20,26,56),(0x299701c1a0647456aa5c1e,27,45),(0x22a12f9e5ab85b5f8538d8,27,56),(0x10b9aa94770dcbc9c2e796,28,56),(0x48bbe139a0c9637770dbb8,29,35),(0x6b0f40a81c7f2172b33eb2,29,56),(0x36913912f50c519db0f78,31,55),(0xfd73aa3a025e0f01f16a0,32,32),(0x3524d5dac54087871a7ab0,32,35),(0x96c3125e21291b3ad70e0,32,48),(0x2dc2ceaece3d987b2ead46,32,49),(0x138bfa6d8b3bf8b268f65e,32,55),(0x22b0c44d7dff132a3146ca,33,45),(0x6716b1a0849284e83ca24,33,52),(0x3e51b54d004831e909cc8e,33,56),(0x2de3e95b770cc997d056c,34,43),(0x7795ec34a11b9e9e99c1e,35,43),(0x58b5834adc72d187c7f77a,35,48),(0x76008b9f04f261c9d8450,38,45),(0xa995202763e43fa025586,38,56),(0x3832857886ee93c30755,39,43),(0x3aeb70ab48a9e2a76e4e7,41,54),(0xe37a8f4b4d7dcc35f70,42,43),(0x6229fc3b8f3aa55c7cb,43,43),(0x1f543e6547b611c0d4c74,43,52),(0x58621a6e10a101b437028,43,53),(0x1bd07d00f1f164141a935,43,55),(0x952f5cede5c568b0e2fc1,45,46),(0x257c597aef92ee154a2a3f,45,51),(0xfff7c9c275013b3e084dae,46,56),(0x35c60b88a261572e205a76,48,49),(0x3bfea39738f9ef79767d00,48,56),(0x155f00eee3d873f7d79d40,49,51),(0xa134a5bc63efc2f3524d82,50,52),(0x43b404fcad5b0df301bf5f,52,52),(0x5297c0e2337383ea9cdae,53,53),(0x179d17d3d920c634eaf9c7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3127

namespace W113Vega13.C04.N3129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x33889f4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x15fd6663,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0xfc58a09,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012c06]⟩,⟨2,0x50ab2c5,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,0xa79b0cb,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1963601962d072b012901263c193c18461602ac0a02c51301340131012806]⟩,⟨2,0x29b9cce,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701330132013106]⟩,⟨2,0x323d07,0x100101210001,[.raw 2 0x37dddfd 35 0x133013201310602932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x4d123b,0x100101211001,[.raw 2 0x37ddd7d 31 0x134013101280601963601962d072b012901263c193c18461602ac0a02c513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3129.length) := [(0xe201b,0,0),(0x1c42cd,0,1),(0x1c420f,0,2),(0x1c3fd8,0,3),(0x1c3fc8,0,4),(0x1c3cc2,0,5),(0x1c42a8,0,6),(0x1c3f9f,0,7),(0x1c4071,0,8),(0x1c40ab,0,9),(0x1c3ca3,0,10),(0x1c3d70,0,11),(0x1c43cb,0,12),(0x1d79c5b,0,34),(0x5319e8a1,0,54),(0xe20c2,1,1),(0x1c3f7e,1,2),(0x1c4045,1,3),(0x1c41c9,1,4),(0x1c3a6e,1,5),(0x1c443a,1,6),(0x1c41ae,1,7),(0x1c40ce,1,8),(0x1c4136,1,9),(0x1c3e76,1,10),(0x1c3ad9,1,11),(0x1c43d2,1,12),(0xe1f32,2,2),(0x1c3ed0,2,3),(0x1c420a,2,4),(0x1c428e,2,5),(0x1c3be1,2,6),(0x1c3fd6,2,7),(0x1c3f7a,2,8),(0x1c3f49,2,9),(0x1c4100,2,10),(0x1c425e,2,11),(0x1c3c96,2,12),(0xe1fb1,3,3),(0x1c3fe8,3,4),(0x1c41ca,3,5),(0x1c3e60,3,6),(0x1c40f6,3,7),(0x1c408c,3,8),(0x1c4093,3,9),(0x1c410d,3,10),(0x1c4203,3,11),(0x1c3e84,3,12),(0xce26463,3,24),(0xaa0a6e0,3,38),(0x1a8de777,3,45),(0x825b43b3,3,46),(0x2c30bd14,3,48),(0x9d49c04a,3,49),(0x9b227ec,3,50),(0xaba35065,3,54),(0x32c823c9,3,55),(0xe20b3,4,4),(0x1c3f08,4,5),(0x1c40aa,4,6),(0x1c3e26,4,7),(0x1c3fb6,4,8),(0x1c4025,4,9),(0x1c3d35,4,10),(0x1c3f4f,4,11),(0x1c4230,4,12),(0x239fdac0,4,22),(0xe23b2,5,5),(0x1c403b,5,6),(0x1c3af4,5,7),(0x1c3d8d,5,8),(0x1c3e1a,5,9),(0x1c4168,5,10),(0x1c43c2,5,11),(0x1c3d10,5,12),(0xe1e72,6,6),(0x1c4585,6,7),(0x1c4210,6,8),(0x1c4180,6,9),(0x1c42e2,6,10),(0x1c3f49,6,11),(0x1c3ec3,6,12),(0xe22b5,7,7),(0x1c4342,7,8),(0x1c4251,7,9),(0x1c42ee,7,10),(0x1c3a14,7,11),(0x1c4298,7,12),(0x64df63df,7,45),(0xe2135,8,8),(0x1c4187,8,9),(0x1c4120,8,10),(0x1c3d72,8,11),(0x1c4214,8,12),(0xe20a0,9,9),(0x1c40a4,9,10),(0x1c3e74,9,11),(0x1c41c7,9,12),(0xe230e,10,10),(0x1c3d93,10,11),(0x1c3d16,10,12),(0x5551004,10,22),(0x2ff773f2,10,45),(0x1c121fdce,10,52),(0xe23b4,11,11),(0x1c400c,11,12),(0xe21bd,12,12),(0x121009b,13,43),(0xc88d35,15,43),(0xf38492,16,43),(0xc1bdd9,20,43),(0x1e9efa14,21,36),(0x5e28d3,21,43),(0x112ebd37,22,24),(0x5381840,22,36),(0x142ccbe5,22,45),(0x1b006c7,22,48),(0x977f7d7,22,52),(0x3d93a330,24,35),(0x855e80f9,24,36),(0x69e6afc,24,40),(0x289b007f,24,45),(0x5efc43,24,46),(0x2fb9796d,24,47),(0x751812e,24,51),(0x15c4df0f,24,52),(0x57f2b10,24,54),(0xebb4e9,25,43),(0x1784ea06,26,36),(0x3fb56f,27,43),(0x121958cf,29,52),(0x43a5a13,31,45),(0xad8c43,32,43),(0x15d1fe95,34,36),(0xe08120,34,40),(0x158e992,34,43),(0x1f12ec09,34,46),(0x14771fba,34,48),(0x6f2c82c2,34,51),(0x66f67fce,34,55),(0x486d5828,35,36),(0x14a05610,35,54),(0x4b77867,36,38),(0xb0d36c4c,36,46),(0x652d079d,36,51),(0x4dc3feb6,36,54),(0xa58f16b3,36,55),(0x1fe39c,39,43),(0x464b188,40,54),(0x7b312,43,43),(0x50e6e98,43,45),(0x44deb9a,43,54),(0xb8badf9,45,46),(0x219f621f,45,51),(0x425316ea,45,52),(0x930a9599,45,55),(0xa17a5fc,46,54),(0x1e288ec4,48,54),(0x198e4b35,49,51),(0x1338e26f,50,51),(0x17ca18a3,50,54),(0x23288dc8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25fb020,![4,4,-3,0,3,-2,0,0,1,0,-3,-2,4]),(71020,![9,6,-13,0,19,26,-20,-34,-33,-8,-14,40,-9]),(0xc3237,![14,-7,0,0,-15,3,17,-19,-9,-9,-40,3,31]),(0x7fad7a,![4,3,-2,0,1,-4,-2,1,4,4,-3,0,-1]),(0x1b4d83,![11,-7,3,3,-4,-14,-4,-21,6,6,-40,27,15]),(0x2e8db,![28,31,-25,-13,13,-40,-2,-2,8,8,26,36,-39]),(0xdf98c,![17,21,-15,-14,19,-16,14,12,14,14,-19,-40,21]),(0x8743b,![14,23,-21,-14,11,12,-40,16,1,1,11,16,-21]),(0xa88bd,![15,4,-3,0,22,-27,-16,-14,1,1,-40,29,32]),(0xa3b46,![11,25,-12,3,-9,-40,13,34,10,10,13,-15,13]),(0x89c6525,![0,1,-2,-4,2,1,1,0,2,2,-3,-4,0]),(0x687af,![1,-6,19,40,-15,-14,-13,4,-19,-19,35,39,4])]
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
theorem conclusion : AffineWireTree.Solves t3129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3129

namespace W113Vega13.C04.N3130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,81991,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012c06]⟩,⟨2,0x3fbdc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,0x20635,0x1210010001111,[.raw 2 0x1df7f55 30 0x13402193614352d324631192d012b2823121d141c02191c180a11018c19]⟩,⟨2,0x2468f,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013502]⟩,⟨2,0x279d3,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1963601962d072b012901263c193c18461602ac0a02c51301340131012806]⟩,⟨2,0x22b16,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,63562,0x1001010201110,[.raw 2 0x1f77f57 28 0x1963701962d062b01270a1a3c183c163c1202c51101330131012c06]⟩,⟨2,7206,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3130.length) := [(7136,0,0),(14433,0,1),(14373,0,2),(14133,0,3),(14224,0,4),(14263,0,5),(14458,0,6),(14245,0,7),(14331,0,8),(14324,0,9),(14274,0,10),(14397,0,11),(14459,0,12),(6336,1,1),(13863,1,2),(15457,1,3),(14352,1,4),(14463,1,5),(14811,1,6),(14195,1,7),(14439,1,8),(14418,1,9),(14173,1,10),(14522,1,11),(14857,1,12),(7261,2,2),(15037,2,3),(14405,2,4),(14373,2,5),(13952,2,6),(14458,2,7),(14339,2,8),(14282,2,9),(14379,2,10),(13969,2,11),(13834,2,12),(6909,3,3),(14182,3,4),(14152,3,5),(13967,3,6),(14206,3,7),(14035,3,8),(14087,3,9),(14128,3,10),(14056,3,11),(14034,3,12),(0xcfa61,3,32),(0x65fea,3,40),(0x84ce0,3,46),(0x2382ce,3,49),(0x81338,3,54),(7079,4,4),(14192,4,5),(14681,4,6),(13990,4,7),(14252,4,8),(14269,4,9),(14079,4,10),(14570,4,11),(14774,4,12),(0x28335,4,22),(7104,5,5),(14488,5,6),(14130,5,7),(14285,5,8),(14321,5,9),(14203,5,10),(14471,5,11),(14600,5,12),(6979,6,6),(14599,6,7),(14270,6,8),(14352,6,9),(14494,6,10),(14221,6,11),(14085,6,12),(7123,7,7),(14516,7,8),(14429,7,9),(14381,7,10),(14473,7,11),(14406,7,12),(7241,8,8),(14392,8,9),(14600,8,10),(14302,8,11),(14000,8,12),(7174,9,9),(14453,9,10),(14353,9,11),(14209,9,12),(0x34a944,10,10),(14371,10,11),(14197,10,12),(0xa5cb0,10,24),(0x2d40fe,10,45),(0x10bea5,10,46),(0x219aa2,10,52),(7157,11,11),(14327,11,12),(7261,12,12),(0x735b3,13,34),(0x1d182,13,36),(6218,13,43),(0x229db,13,51),(0x355f8,13,55),(0x45aab,14,36),(5382,14,54),(0x6900b,14,55),(7740,15,43),(0x531c1,15,51),(38409,16,43),(0x2846b,16,51),(24419,18,54),(8025,20,24),(22455,21,43),(59924,22,29),(0x1a002,23,51),(9802,24,25),(0x4eb69,24,29),(21986,24,31),(42313,24,33),(0x1022ae,24,36),(0xa0adb,24,40),(10617,24,41),(0xda84f,24,45),(0x3c015,24,47),(0xd6963,24,52),(0x15e7c6,24,55),(96347,25,29),(977,25,43),(0x29225,25,51),(0x34d9b,29,29),(25359,29,36),(0x23b1c,29,50),(0x4e072,31,45),(22911,31,48),(18532,32,54),(18846,32,55),(0x39dbb,33,45),(0x1c4d7f,35,36),(0x4e836,35,55),(0x35bae,36,40),(24277,36,43),(0x147c85,36,44),(0x2cae36,36,46),(0xcef49,36,50),(0x2e620b,36,51),(0x51458,37,51),(0x823e0,40,48),(0x2db0a,40,49),(0xf4dee,40,54),(0x24707,40,55),(340,41,43),(1014,43,43),(54452,43,45),(24338,43,49),(32287,43,54),(0x3782a,44,52),(0xbefc6,45,46),(0xe487c,45,52),(0x6deca,46,52),(72200,47,49),(0x1a76b0,48,54),(0x28e74,51,53),(0x14ce63,51,55),(0x10ff37,52,52),(0x1091b9,53,55),(0x1f5b7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(615,![9,13,-12,-11,16,15,-27,32,2,1,24,-16,-40]),(27,![9,40,-39,1,38,-4,-28,-20,-12,7,-22,3,30]),(2151,![1,-11,12,-5,-12,1,-6,25,16,5,28,-10,-40]),(62449,![2,2,-2,-3,1,-1,1,2,2,0,-1,-4,1])]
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
theorem conclusion : AffineWireTree.Solves t3130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3130

namespace W113Vega13.C04.N3138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xb043eba2307970e78603f1a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x5cf7e42329a2ff07c66c2e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x21d3bc04fb970a5fedaf3eda,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x1ee89f8119d1fc1ebfca7784,0x1001010100120,[.raw 2 0x1f777df 15 0x193b012b012a190701350224020306]⟩,⟨2,0x65be9590893864775c604476,0x1001010200110,[.raw 2 0x1f77fd7 17 0x193b012b012a190701330131012c020308]⟩,⟨2,0x7edb72e27a3e490247f4916,0x1001010121100,[.raw 2 0x1f7775f 29 0x1873b19331930192e022b19280e20041a1818220e0191150135022404]⟩,⟨2,0x13f17eb27e7d12b1e2cdaa72,0x100100121100,[.raw 2 0x37df75f 29 0x130020a3b05381e37193605341933012b2824061d0218040e100d3719]⟩,⟨2,0x23fb7f7f08b1300fb3e1cefc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x114b9d59e38376acfcff3fae,0x1001010101120,[.raw 2 0x1f7775f 33 0x1fa3b1932192e0c2b022a0527141f0a180a17321628120a1002c5190135022404]⟩,⟨2,0x2174e08b56e4e1d6346a05de,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,0x203cc2b8f8f6ad0781d4abea,0x111001020011,[.raw 2 0x357dff5 32 0x1350202ac3b6433643001c82e092b042604d824501832170a0f01c80c048d17]⟩,⟨2,0x96b19fb6e39b8bc26c83c2e,0x1201110001,[.raw 2 0x3f7d5fd 14 0x134013301320601390224020306]⟩,⟨2,0x3afe482b599b98c2cbcd0294,0x111021000011,[.raw 2 0x357dff5 32 0x12c0202ac3b6433643001c82e092b042604d824501832170a0f01c80c048d17]⟩,⟨2,0x1bff479257d3f2c30e235052,0x1101210001,[.raw 2 0x3f5ddfd 16 0x1340133013206013902240223020308]⟩,⟨2,0x952d994cd23ccc88d498c2e,0x1110010201110,[.raw 2 0x15f7f57 16 0x1390224022302030801340133013206]⟩,⟨2,0xc177f73a2eb9334b1674f1c,0x1001120111000,[.raw 2 0x1f5f57f 29 0x503b05380a3205255a24021f0c1d021c101802170a1406126419012e02]⟩,⟨2,0x372ebdf6b1b083e09b379084,0x200101111000,[.raw 2 0x3fdd57f 8 0x131020304013802]⟩,⟨2,0x3a3e7f6d4ebc22a1a4264af2,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13b02502e012b012a01296e240a210a1f201b0a170a0f01b915]⟩,⟨2,0x2092d8dbf2903990754f8d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x276b3a12cca1d662b73a6de2,0x1000110121100,[.raw 2 0x1fd775f 32 0x2ac3b6433643001c82e092b042604d824501832170a0f01c80c048d17013502]⟩,⟨2,0x25674637d40bd895c650d218,0x100101211001,[.raw 2 0x37ddd7d 21 0x13301320131020308193b1933192d012b012a190b]⟩,⟨2,0xd36d870d3f74e938a791872,0x1110210001110,[.raw 2 0x15f7f57 14 0x139022402030601340133013206]⟩,⟨2,0x22ad89d03088f09c25b7fa8,0x111001010021,[.raw 2 0x357ddfd 28 0x1350202ac3b0d2b042a042704d824281f0a17281628120a1002c515]⟩,⟨2,0x20c66e50873d4e43de1443a,0x110010201111,[.raw 2 0x35f7f55 12 0x12e02220203060134020c04]⟩,⟨2,0x1511cd3b0f0faa2a3b263bd2,0x110121000111,[.raw 2 0x35ddfd5 26 0x502e012b012a01296e240a210a1f201b0a170a0f01b915013b02]⟩,⟨2,0x2eac48260a2f58258d094f2e,0x110101020111,[.raw 2 0x35ddfd5 33 0x3c23303a9311930122b012a0129012601c82101b41b0a1901b40d079d17013b02]⟩,⟨2,0xbcd3d69fabe19b97906628,0x1110110000120,[.raw 2 0x15d7fdf 35 0x1390224042d3b693a4b371e361e3301aa31042b46280a2410210a1d0819441601c31b]⟩,⟨2,0x4a6cdad76a29f4a8ef6fff6,0x1000110101120,[.raw 2 0x1fd775f 28 0x2ac3b0d2b042a042704d824281f0a17281628120a1002c515013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3138.length) := [(0x4ed3145b33202b3c738daecc,12,17),(0xc68d9b6c8cf9cb5186b23294,12,26),(0x6d6d97b23fda2683fd39673c,13,18),(0x3e9f80d640468fc51d7b70a4,13,29),(0x2c20700fe9c26ebb2be1d10,13,43),(0x8cc6a1ea1646fe10bb75b258,13,55),(0x2ab774b2467f38cd45171eb0,13,56),(0xf4e24bcb414bfe50d6160b9c,13,57),(0x132d68fc096eb14b3119edd0,14,14),(0x2ba55d907462e4fa3c8beeba,15,51),(0x7a0d570f9db657a188d1898,16,43),(0x60d8c25116b2b7df1fc5f630,16,48),(0x7f58c8eed12c0ea1c5879904,16,51),(0x1cb2cbbab0a42b9662c9a8f0,18,18),(0x3d664180b797e003c48205c,18,25),(0xf71665b1afe7196983b4920,18,49),(0x399da497ed4db1046de4dc4,18,51),(0x468e7740ec5b74dc54aee3c,19,43),(0x1211110cf8175f8210c3893e,19,59),(0x25e3cfc8a6af72420375ebd0,20,22),(0x1e41afe1c7b70d89cb32ff64,20,34),(0x37b527edf19d71d6c3cde18,22,22),(0x71fd59242812aa10f768ad88,22,24),(0x62de365b2f677d825e9b6226,22,54),(0x51d3cc2e12a30103daca700,24,43),(0x11569467917c3839ba3792106,24,49),(0x5950db720fcc8b388afeeb7a,24,55),(0x19ebc384610d61088c9a509be,24,59),(0x95dcae3500772233973eab10,26,36),(0x2b50c2bd99f0e2a6b15fc834,26,59),(0xfad10cc4cb1b899bc265d1ac,27,36),(0x1e0493fad9112bade5ae0baa,27,49),(0x24e258b55e51e17e93e0c0e6,27,55),(0x131572d584570644add18078,28,32),(0x104ad18937b057783da9492a6,28,49),(0x348c0ee686f02b45d79a5194,28,51),(0x34b826c36f6dcc267d4ae74,29,43),(0x312dbc46227fe2687c417ad8,29,45),(0x91e8b5aaa5e166ab898327fc,29,49),(0x91a828bd188d2ffc6f7e0cbe,29,55),(0xc64884f887311a19ff3ff7be,30,57),(0x3b79f2cd665d847a0a245530,31,31),(0x2c1cebf397969f1c7e9bc5e,32,48),(0x27d7c6768ad10921158e11ce,32,51),(0x21237d294db9095d7a3d83d0,33,51),(0x80143a35009e9a0e1a8a8e40,36,38),(0x265f9cfb4419e2d301b962d8,36,42),(0x38046408e1eec43d6e148248,36,43),(0x50a29665f2fb61c4dafd8c,38,55),(0x406611cfdd530b31938b1a4,39,45),(0xa15864f793d245369bf6bd9,39,57),(0xfb13a82793d55e39274b36,41,43),(0xdb3c73a1effb7329cb315ca,41,51),(0xedf131dd1b882a501bdd64e,41,55),(0x18ea7915368a8daa98782a08,41,59),(0x11a265ad92c60c2d9970c9a,42,45),(0x57b7cbd88d68c08d96274a0,42,50),(0x165ec6c9219820243944be0c,42,52),(0xdbe2d05c14471116327ef9,43,43),(0x146b111883e27a52207d53b5,43,47),(0xcd10061d2b84c5d20214a5,43,49),(0x1903c40cbd944b7d77b1121c,43,57),(0x47cd031ccf94f821ebee6c1,43,59),(0xf9ffbecd7f01f3c84ce1b19d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3138

namespace W113Vega13.C04.N3140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,50282,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x290fe,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020c06]⟩,⟨2,0x431d8,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201380137013106]⟩,⟨2,11348,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020c06]⟩,⟨2,4800,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,72872,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,15083,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020304013402]⟩,⟨2,41385,0x101001011021,[.raw 2 0x377dd7d 40 0x13a02048d3902933601e13419330293310b2b012910b42402ac160a15141403f40c03f40a06b91b]⟩,⟨2,11273,0x101001021011,[.raw 2 0x377df75 12 0x13a02013901360133022408]⟩,⟨2,22323,0x1001010201111,[.raw 2 0x1f77f55 23 0x14320f30012b081710160212020f1e0c28110131020a04]⟩,⟨2,42625,0x1011010200111,[.raw 2 0x1d77fd5 28 0x4b38193619341933012b0129322432221e1614150196150131020304]⟩,⟨2,39603,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,0x1a696,0x1011010200110,[.raw 2 0x1d77fd7 46 0x48d3902933601e13419330293310b2b012903c22402ac160a15141403f40c03f40a06b91b013301320131020308]⟩,⟨2,40231,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,59432,0x110101000211,[.raw 2 0x35ddff5 8 0x13b02013c020c04]⟩,⟨2,37467,0x100101211000,[.raw 2 0x37ddd7f 28 0x1310203044b38193619341933012b0129322432221e161415019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3140.length) := [(6620,0,0),(13661,0,1),(13510,0,2),(0x39197,0,3),(13657,0,4),(13978,0,5),(13226,0,6),(14442,0,7),(13763,0,8),(13672,0,9),(13937,0,10),(13417,0,11),(13093,0,12),(0x49913,0,55),(7034,1,1),(13261,1,2),(13438,1,3),(14174,1,4),(13491,1,5),(13217,1,6),(14137,1,7),(13753,1,8),(13742,1,9),(13474,1,10),(13596,1,11),(13776,1,12),(7047,2,2),(14011,2,3),(12678,2,4),(14094,2,5),(14201,2,6),(13940,2,7),(13665,2,8),(13811,2,9),(13985,2,10),(13560,2,11),(13075,2,12),(6937,3,3),(13345,3,4),(13793,3,5),(14038,3,6),(13447,3,7),(13652,3,8),(13666,3,9),(13928,3,10),(13845,3,11),(13624,3,12),(0xabbd8,3,48),(22372,3,50),(19630,3,60),(7594,4,4),(13185,4,5),(12389,4,6),(14652,4,7),(13629,4,8),(13615,4,9),(14092,4,10),(13871,4,11),(13709,4,12),(6918,5,5),(14481,5,6),(12786,5,7),(13780,5,8),(13802,5,9),(13243,5,10),(13690,5,11),(14213,5,12),(7130,6,6),(13819,6,7),(13829,6,8),(13816,6,9),(13673,6,10),(13193,6,11),(12962,6,12),(6281,7,7),(13437,7,8),(13401,7,9),(13683,7,10),(14484,7,11),(14729,7,12),(6897,8,8),(13799,8,9),(13288,8,10),(13525,8,11),(13974,8,12),(6868,9,9),(13281,9,10),(13518,9,11),(13944,9,12),(7498,10,10),(14608,10,11),(13272,10,12),(53284,10,43),(0x2de84,10,50),(6947,11,11),(12859,11,12),(6656,12,12),(0x39880f,12,48),(0x270ce,13,57),(0x2d6e0,14,34),(0x24a1e5,14,36),(157,14,43),(0x22d0a,15,50),(0x58cf1,15,55),(0x47303,18,55),(0x39b0e,18,60),(90309,22,24),(37840,22,43),(0x1b1b3,24,34),(0x2c56e,24,55),(0x8328f,28,36),(16677,28,43),(40513,28,55),(0x95137,29,34),(0x2006a,29,36),(0x6942a,29,49),(0x3eb68,29,50),(0x46e1a,29,53),(0xa6d70,29,55),(0x34f8c,31,36),(584,31,43),(64024,31,50),(28442,32,36),(9748,32,43),(0x6e71c,33,34),(0x7c486,33,36),(0x27694,33,50),(0x38d03b,34,51),(0x5c412,34,52),(0x5d9e1,34,54),(0x8f710,34,60),(0x80909,35,48),(32083,36,38),(0xfffe5,36,48),(0x1ae1a4,36,51),(0x1ae9e1,36,59),(0x1975ed,36,60),(7063,38,55),(64552,43,45),(48079,43,57),(29706,43,59),(0xc3f3e,45,51),(0xa5c93,46,55),(0x20e01,46,57),(0xf03f4,48,48),(0x1645ea,48,49),(0x863c4,48,50),(0x55dd3,49,52),(0x3ab49,49,60),(0x27b93,50,51),(0xdd261,50,56),(0x3b2a8,50,57),(0x9f427,50,60),(49788,52,52),(0xebd97,53,55),(0x62c4d,54,59),(0x55923,55,56),(0x68eb4,55,58),(64440,57,57),(6297,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(706,![4,15,-21,-10,40,-19,-29,15,-4,-4,9,10,6]),(0x45624,![0,1,-1,-1,0,1,0,0,1,1,-4,-2,2]),(2179,![3,-12,12,9,-1,-7,5,2,-11,-11,40,23,-20]),(36376,![2,1,1,0,1,-2,2,-4,-1,-1,-1,2,3]),(1452,![22,6,13,-4,11,-19,18,-40,-5,-5,-6,20,30])]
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
theorem conclusion : AffineWireTree.Solves t3140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3140

namespace W113Vega13.C04.N3141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d84e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2a3bf,0x200100111100,[.raw 2 0x3fdf55f 30 0x130023c3c3c3837370a363232052d0126142532230212020f120d01b919]⟩,⟨2,0x22ca8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,98399,0x1011010200110,[.raw 2 0x1d77fd7 35 0x1963c019639019636019634072b012901260182163c0f02c513013301320131020308]⟩,⟨2,22681,0x1011010200111,[.raw 2 0x1d77fd5 34 0x323c02f73802f736193402c5330d2b0c2a0b2932243222028e1607e8170131020304]⟩,⟨2,39065,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,42552,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,0x20689,0x110102000111,[.raw 2 0x35dffd5 10 0x13b020136020c020306]⟩,⟨2,0x21d8c,0x101001021011,[.raw 2 0x377df75 12 0x13a02013901360133022408]⟩,⟨2,9223,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020306013402]⟩,⟨2,14757,0x100101011021,[.raw 2 0x37ddd7d 31 0x13a02240401963c019639019636019634072b012901260182163c0f02c513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3141.length) := [(1253,0,0),(1596,0,1),(1337,0,2),(2628,0,3),(2892,0,4),(2646,0,5),(2713,0,6),(2724,0,7),(2566,0,8),(2538,0,9),(1838,0,10),(2265,0,11),(2447,0,12),(0x63540,0,50),(0x73f3e,0,57),(0x20d018,0,60),(1812,1,1),(2835,1,2),(2354,1,3),(2278,1,4),(2130,1,5),(1849,1,6),(2736,1,7),(2452,1,8),(2212,1,9),(2474,1,10),(2287,1,11),(1919,1,12),(1768,2,2),(2405,2,3),(1096,2,4),(2627,2,5),(3038,2,6),(1835,2,7),(2317,2,8),(2425,2,9),(1717,2,10),(2331,2,11),(2448,2,12),(1141,3,3),(2571,3,4),(2248,3,5),(2069,3,6),(2572,3,7),(2476,3,8),(2360,3,9),(2718,3,10),(2314,3,11),(2047,3,12),(0x8c3de,3,57),(1852,4,4),(2161,4,5),(1691,4,6),(3111,4,7),(2546,4,8),(2292,4,9),(2834,4,10),(2482,4,11),(2247,4,12),(1191,5,5),(2457,5,6),(2168,5,7),(2324,5,8),(2428,5,9),(2638,5,10),(2444,5,11),(2414,5,12),(1271,6,6),(2333,6,7),(2590,6,8),(2628,6,9),(3013,6,10),(2354,6,11),(2104,6,12),(687,7,7),(1632,7,8),(2006,7,9),(2154,7,10),(2880,7,11),(3653,7,12),(968,8,8),(2171,8,9),(2036,8,10),(2599,8,11),(3126,8,12),(1174,9,9),(2120,9,10),(2405,9,11),(2721,9,12),(67,10,10),(1891,10,11),(2693,10,12),(0x9d184,10,45),(958,11,11),(1744,11,12),(444,12,12),(0x3d3e3,12,22),(0x16365f,12,34),(0x3fe15,13,55),(0x23516,14,34),(0x127970,14,36),(18010,14,43),(41541,14,60),(3966,18,24),(0x2b73a,18,34),(46433,18,60),(0x307f1,22,24),(0x519e3,22,36),(34913,22,43),(0x4451b,22,46),(0x5d0cd,22,48),(0x85043,22,51),(93565,22,54),(0x21167,24,34),(0x6df71,24,35),(95344,24,52),(0x1df65,24,55),(0x70b7c,24,60),(0x219ce,28,36),(13250,28,43),(62739,29,29),(0x69323,29,50),(0x5edfd,29,54),(0x63f6d,29,55),(0x5a520,31,45),(0x2a2b2,32,36),(0x29ae2,32,48),(0x2f311,32,60),(57545,33,60),(0x8aece,34,51),(0x47b80,34,52),(0x22dceb,34,54),(0xcedd5,34,55),(0x1d45b3,34,58),(42725,35,43),(0x15184b,35,51),(0x253a94,36,48),(0x404b3c,36,51),(0x1c9e51,36,57),(0xab80b,36,58),(794,39,43),(464,43,43),(21178,43,45),(55453,43,48),(18237,43,50),(44740,43,52),(52566,43,57),(3850,43,59),(93338,43,60),(0x3509d,45,46),(0xaad6e,45,51),(0x9be61,48,48),(0xb938c,48,49),(0x9f76b,48,51),(0x902f4,48,52),(89803,48,57),(0x95ffa,48,60),(0xaa3a2,49,51),(0x4e011,49,60),(0x252c9,50,51),(0x8aef5,50,56),(0x90baf,51,60),(0xa89c4,52,52),(0x40aca,52,60),(31865,54,55),(0x97caa,54,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(890,![3,27,-26,4,40,-13,-28,15,-5,-11,2,0,-2]),(0x3530f,![0,1,-1,1,1,0,2,-3,-2,-1,-3,1,4]),(31,![5,-8,12,-11,-9,-2,-16,34,22,10,33,-10,-40]),(20791,![3,0,0,-4,1,-2,0,1,1,2,-1,-3,3]),(2743,![17,3,9,-4,-2,-8,-10,-18,-8,-1,40,19,19])]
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
theorem conclusion : AffineWireTree.Solves t3141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3141

namespace W113Vega13.C04.N3142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x566f29bc5ff2e8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x320a32783b24256c,0x1011011000211,[.raw 2 0x1d75ff5 27 0xf3a1e370a360f340a33012b04210418120e020d1e003717013002]⟩,⟨2,0x29152d0a22c38c978,0x1011011200011,[.raw 2 0x1d75ff5 27 0x193a0196377d31012a042932230a1d0a1932162815029315013002]⟩,⟨2,0x8ce6c134a60bddc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x59a34b0534050572c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x170bd4760fec19f8c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1e250ae0f11a31684,0x100100111200,[.raw 2 0x37df57f 27 0x130020f3a1e370a360f340a33012b04210418120e020d1e003717]⟩,⟨2,0x3d5cc27526769991c,0x121001010011,[.raw 2 0x377ddf5 8 0x13502013a020304]⟩,⟨2,0x23349fd90e69398d0,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020304013502]⟩,⟨2,0x4a1778ee7585ed7b0,0x1001010200111,[.raw 2 0x1f77fd5 37 0x2d3a14381e3605343732042b3c2206190a18141610125a0c78007d1b01330131012d020308]⟩,⟨2,0x4f0b75fcdc32ed40,0x121001011011,[.raw 2 0x377dd75 8 0x135020304013a02]⟩,⟨2,0x2ac2f26df6037ec10,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2f1eba93fd9c4bd8,0x1110210001110,[.raw 2 0x15f7f57 12 0x13902240203060134020004]⟩,⟨2,0x199746514f215f1a0,0x101201011011,[.raw 2 0x377dd75 30 0x32321930032b23240321281d0a180d17141203100a0d01eb037d19013a02]⟩,⟨2,0x1230f797c31da4300,0x1110010201110,[.raw 2 0x15f7f57 14 0x139022402230203080134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3142.length) := [(0xa9efc8fc02844d1f8,0,24),(0x131900644e92024c90,12,12),(0xe5b8e187de2839dc8,12,24),(0x10944055f46108f30,13,24),(0x1ec5ae3543caf4508,14,36),(0x2f8e730ac94787f90,15,50),(0x6ffae764a4d6297c,16,43),(0x467191a9bc53f1a60,18,18),(0x10f257d6f27c411478,18,36),(0x11db9062985c1aa66,18,43),(0xe6a43bb8e95ebc30,18,49),(0x15941dd1b783e000,20,43),(0x5f5aa797859cbbdf8,20,51),(0x5d44b78fb6bbb30f0,22,36),(0x63d023098b722e82,22,43),(0x79174560dd2f45298,22,50),(0x14953bc2cdf22a54,22,51),(0x50e1897398c09cf8,23,43),(0x40289e173762b44d0,23,48),(0xb7bd738694e6702ca,23,55),(0x2e877062a82a88b7f0,24,34),(0x100ab3139bebefa390,24,36),(0xf62d71aa1e57a284,24,49),(0x1363a0d32eec2fc,24,51),(0x80577ef2c1dc7efe4,24,53),(0xb1fad06004150db50,24,55),(0x1600b9537c4919bac,25,48),(0x6d79fd82401c408a8,25,51),(0xf3cde961be3d4a5ac,26,50),(0x1bd197fff1370da68,27,50),(0x161124aa195b362ee,28,55),(0x1d1409da064346920,29,29),(0x11f1ca66c3708d9f60,29,50),(0x394f41866dc2b644c,29,54),(0x153bae8016d2dbe30,29,55),(0x3e7f095a72f0bebe8,31,36),(0x3f3552b9d88fc056,31,43),(0x110efc3c92a6e96fb0,31,48),(0xb7b51ee9c694f5638,31,50),(0xe11c6dfd21d5a5950,31,55),(0x115e5ee3ab0fda8100,31,58),(0xfcd804a7743ae13a4,32,48),(0x15f7c4240bd4218d1c,32,55),(0x12d4f6ed593cea82b8,32,58),(0x162dceaed763c7945c,33,53),(0x38c4cd9eb6d44b10,33,57),(0x4f1ca97e2a7ed0749c,34,51),(0x9009e478af8eb9b9c,35,58),(0x30697b9231e5adffc,36,40),(0x33917fdc5a71f78c34,36,51),(0x417e3ad0dfdaece278,36,56),(0x10f09553df822958a,38,48),(0x864557c7995620f,39,43),(0x39ddbfbb950a2701,40,43),(0x38f99fb22789f2cbc,40,49),(0xf2a0f3b6eec1051e2,40,52),(0x368bcfc0cf9c6405,40,55),(0x19dc89c6767aac42c,41,50),(0x2d92be47a62fe902,41,51),(0xe4efb5998d8dbd30,41,55),(0x81cd5f504b45d01,42,43),(0x1df68b4fed5d5e5da,42,55),(0x12d290a4ef8385b7,43,43),(0x1780c4c440dd604fc,43,50),(0x21490708bf8854a03,43,58),(0x1ba9a566c9779d730,46,58),(0x323514340f3f38d03a,48,49),(0x3accb71c91265644aa,49,58),(0x16889bc0cfd24e4678,50,51),(0x89eb5fc983b01825e,50,54),(0x152ae63ac884c824ec,50,58),(0x102ab3bdc2aaecb030,51,55),(0x16469b3d40235ec55c,51,58),(0x12208ca5cf8e5be3f8,52,52),(0xc0070d18dc555db28,55,58),(0x7fefc5de7a72933ea,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3142

namespace W113Vega13.C04.N3144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x301eacc0df86675926e520,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1395ec1e320fc7b3605480,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x21a4b6fd8cfd955ef62900,0x100200111100,[.raw 2 0x37ff55f 12 0x13002013801370134022408]⟩,⟨2,0x1c8a82da607d277d1aab40,0x1000110101120,[.raw 2 0x1fd775f 29 0xf3a053928370a321e31022b1e241e220e180c10140c0a033c19013502]⟩,⟨2,0x39e9dc883fd4f6ebc1aa0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x2ec1afadbbef27a8a7dc30,0x111001010021,[.raw 2 0x357ddfd 29 0x135020f3a053928370a321e31022b1e241e220e180c10140c0a033c19]⟩,⟨2,0xecdac39fde1d5aa601040,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020134020304]⟩,⟨2,0xae60b3db22589ccb7e0a0,0x1200110101100,[.raw 2 0x1fd775f 12 0x13a0130012d020c08013502]⟩,⟨2,0xcc09a936db424de34dda0,0x1001010200111,[.raw 2 0x1f77fd5 48 0x5d53a06eb3801af3604a634029332242b012a01fa2304d82201b41901b416461204a60c0cd91b01330131012d020308]⟩,⟨2,0xfaf5fca0503620edc6fc0,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,0x716c6818e15faa1cff3a0,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x529eea99aaad2bf996fd0,0x111001011021,[.raw 2 0x357dd7d 35 0x13502030401af3a32364b3401af2d0b2b012902de2401fa2214180a0d03c20c029317]⟩,⟨2,0x456563a40df674a7bbf30,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x9201c3b2f441858deb070,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0x17a76cdc5e28d90d75ba0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x1af0cf96624c314d6acf40,0x211001010011,[.raw 2 0x3d7ddf5 12 0x13502013a0130012d020c08]⟩,⟨2,0x10391541a48d75d253b640,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013802240223020308]⟩,⟨2,0xa347ad02908e50e8f3a0,0x1011012001011,[.raw 2 0x1d77f75 29 0x1370205390a3614333c310f300f2e012b0220041b061806110a0e4619]⟩,⟨2,0x6fe775dd110cbb787dcc0,0x1011021001011,[.raw 2 0x1d7df75 12 0x13702013801360130022408]⟩,⟨2,0x49a2501982c4bc1bb440,0x1011011001021,[.raw 2 0x1d75f7d 11 0x137021930012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3144.length) := [(0x75a386b0711c489dc9f40,3,38),(0xe56b9dacc627aa7dc18340,12,17),(0x23cde62ceb8ee4d7bb720,12,38),(0x8a42560abdc206737e9380,13,50),(0x5e2593ac5f50c71378480,13,56),(0x19efe8270acaff1d3090c0,16,48),(0x5bcbd2bdbb18ea05e0c240,16,51),(0x2690c6d2a4a7c666ea3020,16,58),(0x89c61bd5a9e9ebccedc0,18,18),(0x2062bf25761bf580388a00,18,24),(0x3868913d662f28eeefe22,18,43),(0x53db71981f8b73f082b8e0,18,57),(0x8a7480a2edb00daf2fa80,20,22),(0x13e23820d3db6b727417c0,20,34),(0x3bac4348a2b5af5750320,20,43),(0x59fa53faacf7eba6e9b540,20,45),(0x3301282ced08394dcf8640,20,57),(0x3ff33e90e0b83889ebf200,20,58),(0x712f49f879d75b4cace00,22,24),(0x328e8e44cf545b49f26500,22,36),(0x686238584ea1e20205c0,22,43),(0x219673eed5bd98e447f420,22,52),(0x3f9c7b31da452078781540,22,57),(0x24679dd9b2f1a22c33eca0,22,58),(0xd78e41f27ac42cedf6c40,24,25),(0xce7ac3d18d104a3d1184c0,24,34),(0xf662cd6fbf228d1618300,24,35),(0x39372f3ab09f713dd420,24,43),(0xa2a80c7f33966243332980,24,50),(0x35cb182fae355a73c81a00,24,57),(0x44da662dbf8f7468eeb680,26,55),(0x4eb3d727c9e5dd3ac85a0,26,58),(0x4ef32ca2e5619006828220,27,55),(0xae02af4020a9d4951af340,28,36),(0x22d9e738a377bd8b27d28,28,43),(0x353c9c7abfad63cf4cb8e0,28,57),(0x279f40d9feb747067cc560,28,58),(0xa1c82da8fddabdb96e100,29,29),(0xa2e1943e234a4066ad2580,29,50),(0xa12cbb9baa32e917535220,30,58),(0x17d6e8cc853ed0c1010000,31,45),(0xfd6cc05924e8c9bec6880,32,32),(0x95a2c2817eb885c8048740,32,36),(0xdc509e0d5689b770f7c5c0,32,45),(0x3a8b73ab74c175d2885780,32,48),(0x5326cb2d07a2680688a60,32,49),(0x922bc234c14bbda152780,33,50),(0x8bca547324ff0e6c58cc0,36,42),(0x816a0d26f231e314d2f10,38,55),(0x8b1af298a5e22b2a0db10,38,58),(0xdc32597fc6a34823d830,39,43),(0x7d5e8124b086f77d771e0,39,45),(0x14535057592cb0a31dcc0,39,48),(0x189615a2695aa5845b6e0,39,55),(0x54c08f1a41cc6b8a67710,39,58),(0xc337db46f2a6847e767,40,43),(0x1cb1db2c7c6682fecc440,41,51),(0x3fc2fb136930907770000,41,55),(0x39699c35d05cca8ae2f30,41,58),(0xa622cd4daecdb6cb2e39,42,43),(0x2895392a25b9db8572630,42,51),(0x7ac72fd57209aecb8b50,42,55),(0x4b027dbf2c7f727cb7320,42,58),(0x109ee5d6d6a5ee1ead37,43,43),(0x3db8ce5fdce19927a50b6,43,48),(0x63d21f730daf0a4dea335,43,50),(0x2b44ebb4c46868bae848f,43,52),(0x6d644bd3d7f6e690efb0f,43,58),(0x6c9c713aa12ac7a2d8ae60,47,47),(0x740fc670bd284739cbc7f0,48,49),(0x54e5ad8ae95445ad53ce30,49,51),(0x12dcd1101e79adca1176060,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3144

namespace W113Vega13.C04.N3146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2021fbe8448eebad4300c,0x101001020011,[.raw 2 0x377dff5 37 0x13b0204a63704a636079d3302de2d152b012607b624141d0a1b01aa18141403b80f0bf519]⟩,⟨2,0xfeeb7222bdce304dca9c,0x101001010021,[.raw 2 0x377ddfd 33 0x13b02323901fa3701c83601c8330b2b012903c2240a156e1401b4101e0f05ee17]⟩,⟨2,0xce792e60750b2a89d164,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1cecd7b3b47f0c5b38150,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x7f0b5968108912e83580,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x119ebdf3a72a8d90f6008,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020134020304]⟩,⟨2,0x11dab10340805fe829528,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,0x8bb9ce5d932d45c2db8,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x22c978763ff9ed9a16e8,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,0x5bcd33614ecec05315b0,0x1011010200111,[.raw 2 0x1d77fd5 28 0x4b38193619341933012b0129322432221e1614150196150131020304]⟩,⟨2,0x7c68e88a13f390b616c,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,0x44c635f2fad9dcfd4,0x1111010000211,[.raw 2 0x1577ff5 11 0x138021939012b01261907]⟩,⟨2,0x29df19929e19931457a8,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0x16a64027afb6ea529070,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x434d85d71946ae768bac,0x1010110101120,[.raw 2 0x1dd775f 33 0x323901fa3701c83601c8330b2b012903c2240a156e1401b4101e0f05ee17013b02]⟩,⟨2,0xe8cac9ae0cc07e107fa8,0x1111010200110,[.raw 2 0x1577fd7 29 0x193a7d381936032b02290427022664230196220a0f320c01c817013902]⟩,⟨2,0x69ca7bc679ee0fb857c,0x110101010020,[.raw 2 0x35dddff 29 0x13a0224040f391932012b021a0618101606120210040f020e140c2d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3146.length) := [(0xc615ff34c8841f8233488,12,18),(0x402b1aea9da50e1f664f0,12,24),(0x11e0636f2c6fce3cb7064,12,43),(0x15017a7f19779019f1988,13,29),(0x1853a9e2423ba365640a4,13,55),(0x285b5b37c0d7d627f7c7c,13,56),(0x71ccddc61ba45cc9f8e30,14,36),(0x342130b730a3ff906c7f4,14,55),(0xd0e4512ea2b8810928bc,15,51),(0x77e27f4455d4681b8214c,15,56),(0x23beb52dcfd9af4aad6e8,16,48),(0x20c2451d61a3dcf002cd4,16,57),(0x16e980e65929900069648,18,34),(0x336bd55e05b7dc9a20830,18,36),(0x493475ba11bf1f2cca66,18,43),(0x11d6849ab565bf1fbda00,18,55),(0x3c0f9bd3ac9e520f15e5c,18,57),(0x2d06ec45cb5e6fd931f0,20,22),(0x575a9b4ce33f86e90d70,20,50),(0x206e26c64a33afd6226d0,22,22),(0x774aa5185fd1603faeb0,22,27),(0xc4d4480e1d610bd13e80,22,29),(0x856d1df7b5a7cbeb4bd8,22,36),(0x17def8acc4679bbaf39bc,22,50),(0x4521caa3dd7ce9b349ee0,22,52),(0x6d7bfd8205c05f28c5cf4,24,34),(0x4946cce333139265e0000,24,36),(0xe8ef009d8ab4fbbcbea,24,42),(0x121be37a68f6c6c2616b0,24,49),(0x18eb02bc4a87e2b74343e,24,50),(0x2b9566368ea8c87c3ddf4,24,52),(0x1fd31e683262882389aee,24,54),(0x9c76e7fa6f77a3d774db2,24,55),(0x6651b1c51d263491e514a,24,57),(0xa9c3e89d402768aec20c,26,50),(0x290a62cb5ad04045b6258,27,36),(0x94e11a30c5767292ce98,27,45),(0x75bb07301ce605fc56ac8,28,36),(0xbc7aa7bad04f46abf0a4,28,57),(0x82585e01ec16c44157c90,29,34),(0x1779da9aa7a4ea561ae8,29,43),(0x172052adb04005959de3c,29,45),(0x45a3576cc119c72d07248,29,50),(0x845c01de83933bbaf730,29,54),(0xd14ebc0eb576fe568aa4,29,55),(0x2ac83f4ab3e4590329178,29,57),(0x11c48098aa14a26976f84,29,58),(0xafdd2e0d6ca67e11af08,31,31),(0x45e0f3f74225ac5b363cc,31,45),(0x5ebb07c1f16966bae22c,31,46),(0x4868709a716070aa6f880,31,51),(0x6a3678a12101dfc37104,31,56),(0x1415ff0df67914fc035f4,33,55),(0x4d4dc338cae0319f17da,34,43),(0x1db79289df79e0fe3eab0,34,57),(0xdb40d9fc05407831b6800,35,48),(0x1277ce70ad020df7d09a8,36,40),(0x27aeb7bd8536f86009b4,36,42),(0xaa8274a01539213b39ca,36,43),(0x3fa8151504b64af089a,38,55),(0x6c376ec623226bd7a5a,39,43),(0x4c3fb931238307dac95a,41,57),(0x1c6802726ba683c1baf,42,43),(0x2b6282a9a33b2419523,43,43),(0x56ef9af2f99c3d60941d,43,50),(0x87796c7c819364c2e2bf,43,56),(0x24bf46cf2f821ea6935c4,44,51),(0x20634cf6180ba05d6509e,48,49),(0x7b70538c2ea6936b7f310,50,55),(0x120675d6cc3456402fa2a,51,54),(0x2a6d279ea9342a744db32,52,52),(0x2ca6686886df709658cda,52,54),(0x31e6fcfbdb1550fe51b48,55,55),(0x5a398c214e19788ba7dda,55,59),(0x64bca0b3b00002684fc5a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3146

namespace W113Vega13.C04.N3147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x33f2b3e80e115438c2b044c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x12ae89a330c881b73e8cf2e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x449a951b624c2e9ebefc35e,0x100200111100,[.raw 2 0x37ff55f 12 0x13002013801370134022408]⟩,⟨2,0x8aef83e68feed9b7ecc634,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013b02]⟩,⟨2,0x86d7053e767477681976c2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13b02013502]⟩,⟨2,0x3022860cd7b43873a4afb88,0x1010210101100,[.raw 2 0x1df775f 28 0x13b0241321930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x4fcc9bd03667b302a75f004,0x101201010011,[.raw 2 0x377ddf5 28 0x41321930032b322406212e1d10180a17061314120a0d019b17013b02]⟩,⟨2,0x16cc00bc86c61364611cd3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa56e4483a6e35aae675088,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0xdb67ab33a2635651a4163e,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020304013402]⟩,⟨2,0x191a03155286df317ff5ab4,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x1a6a3dfa42c2e82258b857c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,0x3f10f79743614fa214f788,0x101012000011,[.raw 2 0x3777ff5 15 0x13202193719331931012b0126190b]⟩,⟨2,0x30e7c8edefde9c233b0d190,0x1000110101120,[.raw 2 0x1fd775f 29 0xf3b1439193719320f31022b1e241e220e180c10320c0a033c19013502]⟩,⟨2,0x13919135cfb940250b0f928,0x1011011200011,[.raw 2 0x1d75ff5 23 0x53b0f370a31052c1422021d021906150a0c1913013002]⟩,⟨2,0x102860f42ce4beea5562c8,0x1001010101121,[.raw 2 0x1f7775d 31 0x3a93b03a932112b012a01270a1f01c81a01b41601b412079d13013a022404]⟩,⟨2,0x4e6c20aea512b8300ede34,0x1111010000211,[.raw 2 0x1577ff5 11 0x138021939012b01261907]⟩,⟨2,0x9aceac29e0b81ac5188a7c,0x1011012001111,[.raw 2 0x1d77f55 21 0x19393237012b01260a210a180a16140e4b11013102]⟩,⟨2,0x91b65b64a27eade59c5ae2,0x1111010000112,[.raw 2 0x1577fd7 6 0x13802013902]⟩,⟨2,0x76893d9fe0223aea380d6,0x1111010200110,[.raw 2 0x1577fd7 29 0x193a7d381936032b02290427022664230196220a0f320c01c817013902]⟩,⟨2,0x16c3d05194f34c421d8ea0,0x1111210000110,[.raw 2 0x1577fd7 35 0x2c53b01fa3801963201af3001c82d072b0227642401961d5a1805bc0c03a917013902]⟩,⟨2,0x5efcd447884260bb350526,0x1111010020110,[.raw 2 0x1577fd7 31 0x48d3a04a638172b01270226141d141a01d21801e60f01e60d08e515013902]⟩,⟨2,0x1069acd10a6e2d9430e6be2,0x1121010000111,[.raw 2 0x1777fd5 10 0x13802013b013a013906]⟩,⟨2,0x2e37e5a47f2657589e5c5d8,0x110101010020,[.raw 2 0x35dddff 31 0x13a02240403a93b03a932112b012a01270a1f01c81a01b41601b412079d13]⟩,⟨2,0x3aaf3449e5b56da9a6da,0x101211001,[.raw 2 0x3fddd7d 29 0x13902193a7d381936032b02290427022664230196220a0f320c01c817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3147.length) := [(0x48b788ea3e2acdde426778,13,13),(0x2f57e45dd7361dc90d0b084,13,14),(0x377381bf2a2c89e7a1ce720,13,50),(0x5236be68a1bde194c05724c,13,56),(0xd7a3745265639fccdf8190,14,14),(0x1209a43e6fc2b10986c7684,14,29),(0x2853456e3c1572561c965e0,14,45),(0x93f10bd9e596094def1b44,14,55),(0x5371226176cbccde012e022,15,48),(0x123eb69735c5d7e52f76c56,15,59),(0x30293bc5362e6d704fd7e24,16,48),(0x51a03c5cb0b4f8b9715b356,16,51),(0x1c7277f8d19eabffccec8fa,16,59),(0x645be472d87a607c606b858,18,18),(0xb19fccec655295e82b8388,18,25),(0x153866ec11ce2a7ede11cc6,18,43),(0x17de698e74deba2b69e8d6,18,54),(0x216cc17e1934fce53846dda,19,50),(0x34612b8fb80f616005aa756,20,57),(0x138ff09e1b5bfbbd909ff54,22,22),(0x2265d506455d0d04bb28cd0,22,23),(0x23323d3bc170a9f56e18098,22,24),(0x9d5addb28c4a86a36983b6,22,43),(0xeb62801b6c2ea2bcdb95b40,22,50),(0x2d85bf52135ae96116bba92,23,55),(0x12208599cc427dc113f85298,24,35),(0x10617c35f1f777e006279a,24,41),(0x91d0cd416fdad5e823a7ba0,24,49),(0x3109b9af89505130d392c16,24,58),(0x81115b62c16ed4a17e1bec,25,55),(0x27209afdf3949905318eca0,26,50),(0x9adc6c34c86839fcafd0b36,26,55),(0x413afa61647c765ed484aa,27,45),(0x10c2ae464eecc70a9cc870,28,43),(0x570f03adc324cbb1cdd9c02,28,50),(0x8a356a4d58112650164b7d6,28,57),(0x31eb251eb050e62dc8b014c,29,29),(0x2206241a741cc574e4ba34,29,43),(0x915d0ffe6e92cbadf33bcf2,29,50),(0xaf4b5c85af08a9127537ed6,29,53),(0x260cb9955b513016e149402,29,54),(0xbfa12be9165b97ba4567e6,30,51),(0x40b1ceb2267ccd9cbb0abcc,30,59),(0x1c4982afbef88343fd9f498,31,31),(0x1dd3a43bfbc13155196015c,31,32),(0xbe88936b7645b01f0f973c,31,33),(0xe0b4ac8f6ef49d9a08349c,32,48),(0x49633f2a0af442d7f0e1756,33,45),(0xf11b6f4d461fabf27ae892,36,38),(0x65cbcf1d513183113c9cb,38,45),(0xb66b33f7035b238dc58724,38,50),(0x158a9940611e91ef78adf64,38,55),(0x132d60ae2b2429d4781afa8,38,59),(0xd53c98418c9063ff78146,39,43),(0x248dc6fb4bb2be4e3cd113,39,55),(0x6168df01ce787468bfce7a,39,57),(0x45c76f981ccb128edecab3,41,50),(0x1ea7c0d4ab037808611d9e3,41,57),(0x142326e0ae7f2e3bd17ba1,42,43),(0x3f22f742a642efee4cda25,42,55),(0xb45b44f148206473d48f97,42,59),(0xa769451400c2514147fdf,43,43),(0x6d342f1918318ee23e518a,43,45),(0x72fb9f77d5df023965b348,43,49),(0x12050f380efcbd4038d9054,43,50),(0x2a253522ae9d03847ffebb,43,57),(0x121312807170c8a1a84a3137,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3147

namespace W113Vega13.C04.N3148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c9bf7ad6d6542422c1bf5bb8e6a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x12067af851800e0f727ab2fa96f40,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x9544ad576e0adc119c9062e88c42,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x16218ec093ff96e978210940551c2,0x111001010021,[.raw 2 0x357ddfd 23 0x1350214381432012b28240818021708160a10280c2d13]⟩,⟨2,0xf99c359399779ea25090cedcc95c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x509e054c8221efce5c4741d2708a,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370134013006012e020c04]⟩,⟨2,0x16b139cb537e50396b85d5582f57a,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013802]⟩,⟨2,0x2802dc5cf2678d8894d2dd04bbe0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xe540a803ef5311b8b1f2fcd061a2,0x1001010101120,[.raw 2 0x1f7775f 33 0x37380a373c3237303c2d032b14231e182e160412041001dc0c0187190135022404]⟩,⟨2,0x7e14d9bfc1d4fba6ee00bf130d94,0x1111010200110,[.raw 2 0x1577fd7 27 0x192d062b0527062604d8223c0e320d320c02ac1101380133013206]⟩,⟨2,0x1633022af6d8629f5b46f256233ac,0x110101010021,[.raw 2 0x35dddfd 33 0x13502240437380a373c3237303c2d032b14231e182e160412041001dc0c018719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3148.length) := [(0xb51d7ff11d25e2be0aa470f8ae70,0,13),(0x250ba06b6774e573e2790ed3a7738,0,18),(0x145116599de3b5064c3432e5080d54,0,55),(0xfabddfe684313f9d2f26b5236de8,3,15),(0xa03039713acd37f02ba6b28fbe8ec,3,50),(0x6511a68d007e0ef67036e94da9680,12,18),(0xb62ece6a8e65c213be50caf2c3744,12,26),(0x6f6771a0db3da4fc43c7c92272c,12,43),(0x125e531a880aa144ce7bc09890d5f4,12,48),(0xf4c17b31eec107a7a8d1c14142604,12,51),(0x1d96c9ece47c543059f0e883ab3b8,13,29),(0x36d0f392750f2eb9ab7797ee25212,13,48),(0x34b3669fcdb0615a1e1302739ebc8,13,50),(0x27d5bd4dca73f5db53cf42c5c5218,13,55),(0x134e066016da63d3f79e5ccefe7fc,14,22),(0x1fc29f8299202052c93dc73cf81c,14,34),(0x6b9e662bea832995f71a4eefedbfc,14,36),(0x66397c2db3c0e03a7929fdea8c,14,43),(0x56ae1a7d6a9098461487ec94a0710,14,50),(0xf36913467137883bcb19dbe5ef0,15,31),(0x13b6d4c8b0f39685a1e3dbc5a270c,15,36),(0x2fd067cabb4ee08df75a4b41f1ee4,15,50),(0x44ca4e27d8a288ce205b597b4183c,15,51),(0x315bd2f7dc4c1a018124cbc3d879a,15,55),(0x1406501e094e699de52aa3d63257a,16,48),(0x261fbf8d2d465cf496482db60c2a0,16,51),(0x58f4efeaac289a43ebc3168569430,18,34),(0x321e2faf5643352d7a14f562cc76,18,43),(0x28819c3ea2be13c4afc3ce8fa3d38,18,51),(0x132ef2dd8862cdbfe7075ac570294,18,54),(0x98c8d3a7ee813ccbe209ef8e0982a,18,56),(0x3daa2962e96a16f78c2dca2b35e,20,43),(0xa24c4487c11e76c55cfa07778b40,22,22),(0x1b71a43ed753c6b00a4b4e7d62808,22,24),(0x4692fcd76ba15456e0a73f3a8a93c,22,36),(0x1b4c2678d91f2cde85785a098aca,22,42),(0x3242d057a8f4eb54f0b929a1004e,22,43),(0x10be5533a78e9344aebed43d0548a,22,50),(0x5e5c306538997279653da4af6fb26,22,56),(0x7de1e6603421fc801fe4dffbea0c0,24,34),(0x103ce2c8e4090f3e1b205142e5fe,24,42),(0x55b7b5b6069b2d588abb87f4352ec,24,49),(0x98c316c1154dcd3c667e52462e554,24,50),(0x14e53dd6c106a8cc0ec5187735cc4,24,51),(0x41947c10f34ec616b87bc9f4f17b0,24,55),(0x48168116c21055b1074d6424926ce,24,56),(0xa5fb24537b962911581f824053da0,29,36),(0x99595c135b41a7ea39999bbf06f8,29,46),(0x6a156762fffc8701a70e9cd083f1c,29,50),(0x120200e461755022a9d72b09dd066,29,54),(0x6ed48e49aa135e2074f98aeb3ca96,29,56),(0x34443fe51d5afe2fbc650a13986e8,31,34),(0x25d07ec27d8fee33a04992a5ffbe4,31,36),(0x1d9b4a8ab8fb47df67a4c95464134,32,36),(0x1b55b136f37a9401a281fa8d17634,33,36),(0xa14754c9b8db4aa02cbcc77e0cd4,33,50),(0x651fa075a97923291e0bd4210eea6,34,48),(0x2c6e67411d981d58f7f6acaeac040,34,56),(0xe61db653fc5e4335e371402e30070,35,48),(0xf66f7ba507d6200b21c3e828edae,36,38),(0xab835b225d96bba43fc589ae3a46,36,43),(0xc51d325ab488b74455204c6fded30,36,45),(0xadcf91dd4fe3016feaad498c46b96,36,48),(0x3de5b7b4bc44acc6446f0d45abdb,37,43),(0x2a71556d6424ff815389b5b6377b,41,51),(0x1111ed04647c78aba2564ef24111,43,45),(0xb5341c7fcbc091b8c512e6f79a2,45,48),(0xce816a12d179363882a69ec2a760,45,51),(0x17513666cf6b15fefe51279e82dba,46,48),(0x1cf668f2bf25b533b6b147109aaa,48,49),(0x48f715c68aafef2b21aee59d22da2,50,51),(0x58bcdea31e8ca0c53fa63bddd6b03,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd9d299e216cc6bc019c4977b7b60,![0,1,0,2,0,1,0,-4,-3,1,-3,3,3]),(0x683295e528768d746f5f8370b670,![1,-1,0,-3,3,0,0,-4,3,-2,-1,4,-3]),(0xdd24d7d1b01e346ecfb7d0887988,![1,1,4,-3,0,-4,1,0,0,-1,1,3,2]),(0xcb6f97cbd23088d19ff6a4419b0,![7,3,1,-3,5,-1,-3,-9,16,-17,-2,12,-40]),(0x276c4c093d8237ff19525a14a7760,![3,-1,-2,-2,4,-1,-1,0,0,2,0,0,1]),(0x2d34aefcb707004f911f07a98e4,![8,-12,-23,40,6,24,-1,-11,10,-5,2,-21,-8]),(0xfce96d28dafb536cb7fecfd519b8,![1,-1,1,0,1,-2,2,-1,3,-4,2,2,-2]),(0x1facbb4169d207e75b282bfd26c,![32,15,-8,5,-16,-9,6,16,-20,12,4,1,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3148

namespace W113Vega13.C04.N3155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6ad0c338169543d1f64d2e40,0x1111001000021,[.raw 2 0x157dffd 29 0x13d0264394b36062b012964240196221e1f0a1d3c1814171410019617]⟩,⟨2,0x1677dee74bde7793480001974,0x1112001000011,[.raw 2 0x15fdff5 17 0x13d0205360530021f021d041802160a0d]⟩,⟨2,0xc2e042837c8fb4a52fa4a7b4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x1344e026198866a9d32974fd8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xcaf27b59560e9f58ab57efc8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,0x49101e2a9e8042b64492d3f0,0x1101210000,[.raw 2 0x3f5ddff 29 0x134020f390a370f3205300f2e14240a23101604120410060f280c2819]⟩,⟨2,0xfc4e69f2025fc2ee86cd708,0x100101211000,[.raw 2 0x37ddd7f 40 0x13102030401c83d01af3c02de3702de360196330d2b122905ee244618049c1601be0e0a0d08fe19]⟩,⟨2,0x27d1486dece03372e4dac558,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x184a6695bd3ad7a1b26fa964,0x110001021011,[.raw 2 0x35fdf75 38 0x1390201c83d01af3c02de3702de360196330d2b122905ee24049218501601be0e0a0d08fe19]⟩,⟨2,0x8595075ccbea4189379ab578,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,0xbb953bae7e5ea28c83f4f4a0,0x101001011021,[.raw 2 0x377dd7d 62 0x1e3d053b3c39053428320f30012b0a281618021604123c1706873d01e13704a63602933303f42d182b022a022914da2401c81802b616141401820f06eb1b]⟩,⟨2,0x2cef84622f6f2f15e836ba40,0x1001100111200,[.raw 2 0x1f5f57f 25 0x283d053b0f34143319300a2f012b1a18021614034615012e02]⟩,⟨2,0x12bef6259cdef7e240fec1660,0x110101011020,[.raw 2 0x35ddd7f 57 0x3c3d053b693919340a331930462d012b01b42404202618061414035f1b193d1e37143614332d32012b322402190a1802171616020e280c371b]⟩,⟨2,0x140b98e2b69fa9d373531eac0,0x110102000111,[.raw 2 0x35dffd5 16 0x13a0133012d0224080136020c020306]⟩,⟨2,0x116074062e20d62878ef888,0x1001010100121,[.raw 2 0x1f777dd 57 0x193d1e37143614332d32012b322402190a1802171616020e280c371b3c3d053b693919340a331930462d012b01b42404202618061414035f1b]⟩,⟨2,0x7e1d2c91848a88f90bd5e4a4,0x1011010200110,[.raw 2 0x1d77fd7 47 0x6873d01e13704a63602933303f42d182b022a022907842401c81802b616141401820f06eb1b013301320131020308]⟩,⟨2,0x300fabc5469dce93174eada0,0x1001010200111,[.raw 2 0x1f77fd5 37 0x193d1e37143614332d32012b322402190a1802171616020e280c371b01330131012d020308]⟩,⟨2,0x22af18d2d9816e1bd58d594c,0x100101011021,[.raw 2 0x37ddd7d 62 0x1e3d3c3928320f30012b0f287824021d161804120a03411706873d01e13704a63602933303f42d182b022a022907842401c81802b616141401820f06eb1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3155.length) := [(0x341f37274701bd8e1856910,13,43),(0x2e6fa327bb6273df9709d92b8,13,50),(0xf59d224e7b5abd2da42c85e4,13,61),(0x349dbbc7a24d9bf17f5057b0,14,22),(0x246150cb0d191a6100c12a6c,14,43),(0x747cb077c9ea1926c8560128,14,61),(0x39780e8d2c1bf7f2c23515c80,15,36),(0x1491aaf643aa81fdeb454c78,15,43),(0x34f9e29bf8e110c64e6e77978,15,57),(0x13754c0b88f140cfdea0efe54,16,51),(0xa3454cb20dd85c44fa0ea538,16,57),(0xad68b3677209d5e92d2b499c,17,61),(0x3f1aa1c1b3bc9724229a2376c,18,55),(0x3fc29c0f9ba350fc163460458,18,57),(0xceab97d4733bbbe96ff70954,19,61),(0xa47b3d4003c0ca21f3a667b0,21,22),(0x18dee171aba3ecde99272e808,21,50),(0x17a65ab49c5dbe341a78ec314,21,55),(0xbb9af607685255aaec529e68,21,61),(0xc2c8c8124464bd34e9058f8,22,25),(0x1109e95c6f0a235deaaaa614,22,42),(0x20d3f5e4169da300aa5f7a0,22,43),(0x2b79edb6e2e6c593d72614810,22,45),(0xb58ff2209f8a3100cc2dd6d0,22,46),(0x19b641d7aa07e57952290619c,22,54),(0x179c86b5a260b95c26da7fcb0,23,24),(0x1ca55c2a62d8ca4b4e430dc70,24,24),(0x61e03414f07e047f9146d8e,24,43),(0x1f7c2b8e37f42ddb7945e565c,24,47),(0x33ddcf79912a97b0407c65e94,24,50),(0x8d149dcdb918a89c6818e8720,24,57),(0x10eb138e84dd65909e5a97790,25,50),(0x4bdaa53812123301c534f4b40,26,36),(0x64ea9c00458f5fd376cadae,26,43),(0x1f229223d882c19975a13fd08,26,57),(0x11b90a1128e398c55a2733a50,26,61),(0x1b70d19fa87c6e5ff66760fb0,27,36),(0xbcafe48fb6c03d910cc3d92,27,43),(0x131dcae362f853cda356c029c,28,57),(0x614123222d35cd736f740278c,29,54),(0x234d81b413566e085fa7d630c,29,57),(0x332550766f32d3b8ac72636fc,29,61),(0x5c5f73249fbfaee356529ec8,31,31),(0x6b212359be4ef6f9d413b446c,31,45),(0xe1df814f301e7b7f61547f44,31,55),(0x5e6a1c924b2c59b4927f54c68,31,60),(0x23344bc7e1c444397ed6c694c,32,45),(0x2764f856215511ee5c9f7240,32,48),(0x1bf9528cb60ee66a821ff1a1c,32,52),(0x120f1c1ada457e5ebfd751acc,32,55),(0x8069eb85319e9faeb8df36378,33,36),(0x3cb060ae3aeaea528b1c12bc8,33,57),(0xbb24c1c8dfe11b1e34d8865c,36,38),(0xa2b39c52b0e5de2a44de6a38,36,42),(0x10f201123bc9477932345e0,38,43),(0x3b106d45af7e8e91610190c,38,45),(0x269fb3d6d656b6852bc016a,39,43),(0x216f18056b5951fbac19616e,39,55),(0x68f2dda77196f8429de2902,39,60),(0x478bc1dd181a6089020c0a04,41,54),(0x36ca700b515ca8007566b0a,41,61),(0x1b598cdd21d1a894e951ec4,42,43),(0x60728abc63ff58f2b750d856,42,51),(0x34a3266e88737a79165c7c0a,42,54),(0x30ae0895137a5cb680c62a1c,42,55),(0x25d1c3a593fdd89e840ffa9,43,43),(0xf6181d6bd82cbd7f8507c3d,43,45),(0x2f3e390e7fc5c28ff017e4c6,43,55),(0x353d9f0267b5b4aed4fc29a52,45,59),(0x1dd0d8b6f27a1fe19447f3b8e,50,54),(0x6f70851c9a00221aa9bee697c,52,52),(0x4c3f53838be6d85fe021d76e,52,54),(0xa22fd0c71df4ae65e360c312,55,58),(0x49ca96b2d83208ae8a01fad98,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3155

namespace W113Vega13.C04.N3156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7cc638f7a968e125b952,0x100101210001,[.raw 2 0x37dddfd 37 0x1330132013106193902ac2f02ac2d0d2b032632230a1a0284161e140a106e0f0a0d05d519]⟩,⟨2,0x10d31308db17af4ab32e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x200dc3f313e0faf7e1f22,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x9ba13600afe9445a8746,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,0x1d45ce4ad8c468dd5b21e,0x1101210000,[.raw 2 0x3f5ddff 29 0x134020f390a370f3205300f2e14240a23101604120410060f280c2819]⟩,⟨2,0xd7488f0fa9c0db13dcd8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x709b5f4fdf4515444822,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0xe78160ceccaa090f29c4,0x100101211000,[.raw 2 0x37ddd7f 19 0x131020304053705340a240616020e020d0a0d]⟩,⟨2,0x4a26f27d0694b25794024,0x111001020011,[.raw 2 0x357dff5 8 0x13502013d020c04]⟩,⟨2,0xd3186d826493a33fb210,0x110102000111,[.raw 2 0x35dffd5 16 0x13a0133012d0224080136020c020306]⟩,⟨2,0x5c0560188577a82083b6,0x1011010201110,[.raw 2 0x1d77f57 37 0x193902ac2f02ac2d0d2b032632230a1a0284161e140a106e0f0a0d05d51901330132013106]⟩,⟨2,0x6dbb8211650d2842299a,0x1110010201111,[.raw 2 0x15f7f55 29 0xf390a370f3205300f2e14240a23101604120410060f280c2819013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3156.length) := [(0x886ef13fd0bed95ea4840,3,32),(0x3fbd58456ec763a7e7de8,12,13),(0xe205942425c7de961fbc8,12,18),(0x421d410bd8653c61a3ae8,12,24),(0x10a607baf960a70e7d824,12,26),(0x1fa6b35e68c60efda5524,12,43),(0x11b8a807958d1f577d8bc,13,36),(0x2e2f80938121b8d4bb854,13,50),(0x744b0e3afffcd1db52154,14,36),(0x360185bd4ad7886771796,14,57),(0x2830a5bd32572e55926ee,14,60),(0x41df5bb9385b8528f086c,15,36),(0x28b6aa005c617ae443f34,16,51),(0x10a99078b372ce7a83720,16,55),(0x60a85f32f0ccec6f5830e,16,57),(0x12d47902c2d48e880adaa,16,58),(0x9669e8d8da48de655cd8,18,18),(0xb02ec92665c22ea98b90,18,24),(0x16047c8583a3a8c4877ac,18,55),(0x4a0b2231d6025a553090e,18,57),(0x8814fe8738d43d1a2ba8,20,22),(0x25fac114f630ec5f65cc,21,59),(0x34bbb709c3e3f00a63eb8,21,60),(0x4f278925143f800b3dfdc,22,29),(0xb78eb331f90d5efc5c214,22,34),(0x5e3327dc4f67260dc272,22,43),(0x21dd6d7e35be1c661585e,22,45),(0x10034d1f0febcbd487760,22,57),(0x1b17d2c878d83cc757d3c,22,61),(0x155d64a6c0f6363c3ccd4,23,24),(0x2b944c90dd960159405c2,23,50),(0x48f5d7181274ac0fab656,24,50),(0x1c894f01959de298ffc54,24,51),(0x39cf451c0d246e66454f0,24,58),(0x26c9cf029521310e62f18,25,34),(0x92077baf1834c5eeadd84,27,36),(0x482fd33486f48ce4a7974,28,36),(0xcc22327113b1eaa170eac,29,36),(0x1df9d36d2b01bcfef178a,29,49),(0x2fab880446c7d8a649fa8,29,50),(0x419b22cb1cce331f4bdfe,29,52),(0xf88ae301e8282fc9b4aa6,29,57),(0x2b3e4690170b050355efa,29,58),(0x206c0ec7242ac404d24,31,45),(0x8e855e57b448bf2dfe2a,31,50),(0x8f3b34d2240da7667f1a,31,58),(0x22cca55e2e40b4d696388,33,50),(0x500c65be8904b5a1fd9c,33,57),(0x38701e90213cba4da1be6,34,51),(0x16c19e31efc4a62cb2c88,36,38),(0x6af785d1165646d1a81a,36,42),(0x354a01df8e24c7deeb86,36,43),(0x14c4429da9ab0c385c5c54,36,55),(0x6e2ab103e2d03651d06a,37,43),(0x2e06fd2cb93f21027773,39,58),(0x3b0da5cb12643d476146,41,57),(0x1f183e3fdea2a6c792,42,43),(0x105ddca1f09248fd7d16,42,57),(0x138cdb6fa438efe49df1b,43,45),(0x2278a0fad87b45620276,43,49),(0x3aeeec14792afaaff4c9,43,51),(0x1c892983624003482c34,43,52),(0xdcab31e2d14252b498bf,43,58),(0x25abd2038d23e012fd12,43,60),(0x78a90b528de9f8e81c49d,45,45),(0xf6125693374f88d0fdb3d,45,60),(0x51094bf80934218c10b42,46,59),(0x5f9d15077bd116c1963a,47,47),(0xbda47e592a1eea14c3817,47,52),(0x1296b2d50b06bf92c02f8,48,48),(0x764e770815c4e59c56685,48,49),(0x20f14bfbe07d794007f2d,48,51),(0x2a30ae8437aa728c8fde0,48,61),(0x15b70056cab71689bf1ea,50,51),(0xb739d350698316058abcf,50,61),(0x2c0d03570ae85f8a09a59,51,57),(0x8f37eb5f8b147c0a74dff,52,52),(0x53272b7e79dc33727024a,54,56),(0x650a7bfc6e5ca84444c42,55,55),(0x1743ad9fa51fe991a838a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3156

namespace W113Vega13.C04.N3157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,6403,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x43355,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0138013706012c02]⟩,⟨2,11555,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402013c0138012e06]⟩,⟨2,63103,0x1101210000,[.raw 2 0x3f5ddff 27 0x13402053c053905330532052e0a22021602120210020f020e0f17]⟩,⟨2,16385,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x235f9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,2722,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c04013c013b013406]⟩,⟨2,44819,0x101101010021,[.raw 2 0x375ddfd 30 0x41321930032b322406212e1d10180a17061314120a0d019b17013c020a04]⟩,⟨2,83559,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0138013706]⟩,⟨2,96098,0x111101012001,[.raw 2 0x355ddfd 6 0x13b02013c02]⟩,⟨2,41946,0x111101210001,[.raw 2 0x355ddfd 32 0x1af374b366433072a02290126321d01aa1c0a1b0a171e15320d04a619013c02]⟩,⟨2,21795,0x1110012001111,[.raw 2 0x15f7f55 10 0x13c0138012e06013402]⟩,⟨2,0x26ee4,0x1001010101120,[.raw 2 0x1f7775f 43 0x1963c01962d062b01270a1a3c183c163c1202c511323919331931192e012b0129019624281d0a0d01af13]⟩,⟨2,31068,0x110101010021,[.raw 2 0x35dddfd 43 0x323919331931192e012b0129019624281d0a0d01af1301963c01962d062b01270a1a3c183c163c1202c511]⟩,⟨2,913,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53705340a240616020e020d0a0d013c013b013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3157.length) := [(17595,0,0),(35349,0,1),(35741,0,2),(35874,0,3),(34995,0,4),(35820,0,5),(35977,0,6),(34816,0,7),(35546,0,8),(35463,0,9),(35511,0,10),(35897,0,11),(35385,0,12),(96496,0,50),(0x146f65,0,57),(17615,1,1),(35998,1,2),(35631,1,3),(34820,1,4),(35683,1,5),(35782,1,6),(35425,1,7),(35607,1,8),(35578,1,9),(35924,1,10),(35820,1,11),(35038,1,12),(17614,2,2),(34975,2,3),(36320,2,4),(35241,2,5),(35430,2,6),(34893,2,7),(35596,2,8),(35317,2,9),(34966,2,10),(35616,2,11),(35518,2,12),(17762,3,3),(36151,3,4),(35248,3,5),(34861,3,6),(37022,3,7),(35283,3,8),(35772,3,9),(35519,3,10),(34705,3,11),(36239,3,12),(0x134981,3,55),(17006,4,4),(36165,4,5),(36204,4,6),(34957,4,7),(35708,4,8),(35537,4,9),(36214,4,10),(36156,4,11),(34902,4,12),(17633,5,5),(35081,5,6),(36110,5,7),(35527,5,8),(35570,5,9),(35445,5,10),(35137,5,11),(35751,5,12),(17529,6,6),(35881,6,7),(35659,6,8),(35482,6,9),(35542,6,10),(35320,6,11),(35288,6,12),(17972,7,7),(34798,7,8),(35771,7,9),(34993,7,10),(35021,7,11),(37061,7,12),(17857,8,8),(35336,8,9),(35400,8,10),(35837,8,11),(35235,8,12),(17788,9,9),(35373,9,10),(35314,9,11),(35924,9,12),(17409,10,10),(35456,10,11),(36046,10,12),(0x76547f,10,36),(17872,11,11),(34926,11,12),(18017,12,12),(0x11b56c,12,24),(6859,12,38),(0x407e0f,12,51),(0x13e359,12,53),(0x2e2e76,12,55),(0xbb108,12,56),(0x19262,12,59),(0x476fd,13,36),(0x200a6,13,50),(90812,14,56),(0x61f4b,14,57),(0x2c17f,14,58),(0x28ce4,15,36),(0x54dd6,18,51),(0x39b81,18,52),(55053,18,55),(0x88c46,22,24),(0x3d261,22,51),(0x2c606,22,57),(0x10d965,24,36),(0xc9ccb,24,49),(0x87dc8,24,50),(0x2afd6,24,52),(0x947f0,24,57),(0xa4a7f,29,36),(73467,29,50),(50252,29,52),(0x82175,29,54),(42950,29,57),(0xe0bae,33,36),(0x4da97,34,49),(0x185d00,34,51),(0x783d6,34,54),(0x49d07,34,55),(0x1f753d,34,57),(0x11be9d,36,36),(30844,36,38),(57939,36,43),(0xd3092,36,46),(0x184a05,36,55),(0x14c546,36,57),(0x123eea,36,59),(16334,38,60),(45333,43,45),(4647,43,49),(64973,43,50),(5567,43,56),(5615,43,59),(0x8a46a,44,57),(0xecd46,45,51),(0x1a7add,45,58),(0xe3665,45,60),(0x4fc5b,48,55),(0x9e1db,49,51),(77972,49,55),(0x11b67f,50,50),(48278,50,57),(0x2af18,50,59),(0x283e11,51,58),(0x1ee067,51,60),(0x5975d,52,52),(0x85849,54,56),(0x556e7,54,59),(0x962cb,55,58),(0x10df15,55,60),(0x1021b9,56,57),(94238,56,58),(0xb469c,57,59),(0x1727d1,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1101,![17,17,-17,-23,40,-18,-19,12,0,-2,-13,-13,7]),(3002,![14,-13,20,-17,-10,-9,-16,40,10,7,33,-5,-28]),(1245,![6,5,14,-27,9,-7,5,-40,16,-11,1,22,-33])]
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
theorem conclusion : AffineWireTree.Solves t3157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3157

namespace W113Vega13.C04.N3158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16a44e6000570,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x6d60f42ecff84,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x2f9f40170f04c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,0x627811eefacc0,0x1101210000,[.raw 2 0x3f5ddff 27 0x134020a3b0f3905370a330f320a2e0a1606120610060f020e2317]⟩,⟨2,0x10ee9d5212c344,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x14dfbe2b7a53c,0x101001000211,[.raw 2 0x377dff5 25 0x13a02053b0539053614330f2d0a24021f0618020f0a0c1415]⟩,⟨2,0x1da4eefd5cbe,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x33e21b5018522,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x64e27263928,0x1001010200110,[.raw 2 0x1f77fd7 35 0x323b0a3a05370534142d081d0c180c1604120211020e0a0c3c1901330131012c020308]⟩,⟨2,0xc760d489a885c,0x1001010100120,[.raw 2 0x1f777df 48 0x323b0a3a05370534142d081d0c180c1604120211020e0a0c3c19193914240221021f061d021802170214021202102315]⟩,⟨2,0xf791f4565fbc,0x1001110120100,[.raw 2 0x1f577df 29 0x143b14370a360a341433012a0a24061d041b2418040e0c0d5519013902]⟩,⟨2,0x54fbf4a5f2988,0x110101011021,[.raw 2 0x35ddd7d 48 0x193914240221021f061d021802170214021202102315323b0a3a05370534142d081d0c180c1604120211020e0a0c3c19]⟩,⟨2,0x4a96e4ed189e8,0x111001010021,[.raw 2 0x357ddfd 25 0x135021e3b0a32012b3c24041806170814041206103c034115]⟩,⟨2,0x4dc4ff6d35a74,0x101101010021,[.raw 2 0x375ddfd 34 0x41321930032b322406212e1d10180a17061314120a0d019b17013b0133012d020308]⟩,⟨2,0x2a0d9ef226614,0x111101011021,[.raw 2 0x355dd7d 39 0x7cf3902c5383232022b162701f01f04e21d01821c01dc1a0284180196140182120eec19013b02]⟩,⟨2,0x497dc91b45798,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3158.length) := [(0x1281fc4dbdc7d8,0,50),(0xb3076e555c17e0,3,48),(0x2fc0d212e9aa78,3,55),(0x1d48196ff7ea584,12,12),(0x59a44a82d06e,12,43),(0x386e4681e351e,13,24),(0x4a51fd15148260,13,50),(0x981819c52a94c,13,51),(0x2381fdc047670,14,14),(0x1e18542b199f28,14,36),(0x2190bc07a54284,14,51),(0xf0e54fc9d2808,15,36),(0xcbcf5a50afaf0,15,51),(0xba4fda25c2dbc,16,51),(0x348ab07ae5666,17,59),(0x1a716cc0111404,18,51),(0xdb542332d0838,18,52),(0x72f56c596ce0c,18,55),(0xdbb1d92817734,18,58),(0x163a0c14a30712,18,59),(0x37ed27b0e2a70,19,51),(0x10b4f88d6e59b0,22,54),(0x302f7bf54ae4,22,58),(0x27528450955a4,23,24),(0x913f3621468d4,23,56),(0x2783267c850456,24,34),(0x43b2db37cc4fda,24,36),(0x234dfe140aab03,24,44),(0x360447e91ecc4,24,45),(0x3817616692363e,24,50),(0x8e1740f9cf81b,24,52),(0x9746df23aa0ec,24,54),(0x737882d237656d,24,56),(0x23c7d6f08b3b86,24,57),(0x5a2ef2cba5d29f,24,59),(0xff8524def1418,26,51),(0x500289e4f4b030,29,36),(0x206c8ad2255fa0,29,50),(0x1c4782e99c42d8,29,54),(0x27f3a25825400c,29,57),(0x3ebb9feb9c3b0,31,31),(0xfef35b4ce5700,31,36),(0x16f225ce0ebb48,31,45),(0x21ac1b081df628,33,36),(0xb4c461bb485b2,34,55),(0x949a2e8845ee04,35,59),(0x21a850fa795f0,36,38),(0x1ef8bfdd48780,36,43),(0x30a46d4029075c,36,46),(0x2f861fc3b7267a,36,55),(0x1989eb7d5c2c98,37,58),(0xab5463a89ae,39,58),(0x1321e496e71ee,41,51),(0x7f6d61d4052d,43,56),(0x2dbd4f0e73a166,45,58),(0xb0a61a5ee397,47,55),(0xd0298491ea6b8,47,59),(0x3d5049fb28ca1c,49,55),(0x2b0e136691ccb2,50,51),(0x37d49fa5fc6cea,50,57),(0x2848378b7c96aa,51,55),(0xf1f1184913ac,51,59),(0x4ec56da1721d5c,52,52),(0x6cd1c92398d3e,52,55),(0x3eed10d132c86f,52,56),(0xf7e3ab9f21d78,53,59),(0x2a94fa1da00547,55,57),(0xc51f22ebfc321,55,59),(0x1182da261c6ae7c,56,57),(0x1b234e7c770caf,56,58),(0x2d0a59efaeb2aa,56,59),(0xdd9953f304808,57,57),(0x583ed6ca14497e,57,59),(0x2d0cf2e45c437c,58,58),(0x479fa861c61f92,58,59),(0x369cf2732a5e16,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3158

namespace W113Vega13.C04.N3160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19a941ed664b6bbb8ed4f0aae,0x1001100111200,[.raw 2 0x1f5f57f 11 0x193b012b01261907012e02]⟩,⟨2,0x13b4b8cf291ddd026f34a7109c,0x1001120111000,[.raw 2 0x1f5f57f 27 0x283b463a05392832052f232d012b221802130a1202107817012e02]⟩,⟨2,0x76bfac11ff0b06449ab916704,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x7a004be319328d79a3f524afa,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x12de1748b75980ccb7558204ae,0x1002100111001,[.raw 2 0x1fdf57d 11 0x13b02192c012b01261907]⟩,⟨2,0x9ffb8556635d668cbac991532,0x1001100121001,[.raw 2 0x1f5f77d 28 0x13b024b3a4b394b3764364b2e0b2b06260a20281f0a0f500d029317]⟩,⟨2,0x243b9b8326e0012a6056f8d038,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xea10e8ffb7abe0651e767cd4a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0xfd86abde0bcbadf0b97d472a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x27b7939eb108d13344417f92c,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0x18a0e6daa86cefcc75f5d540,0x1101210000,[.raw 2 0x3f5ddff 25 0x1340205390a330f320530052e0a2304160410020f140c1415]⟩,⟨2,0x13454f2474ebc974bdfe0d10e8,0x1001010200111,[.raw 2 0x1f77fd5 46 0x193b1e3714361e32012b322402190218161602150a0e320c3c19053b053a053905310a2d0a240620021602121413]⟩,⟨2,0x36be1aac9f37217c3a9d46228,0x101021000011,[.raw 2 0x377dff5 23 0x132024b3a1933192e012b01260a2114180a150a0f7d13]⟩,⟨2,0x3aef709cf7f01be4f9a667e06,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e02193b012b01261907]⟩,⟨2,0xeda3fbbc2eae33141e016d0dc,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e02283b463a05392832052f232d012b221802130a1202107817]⟩,⟨2,0x4167d788f2cf45c63a479179a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4393f35ce7f362b2457a206d4,0x101001011021,[.raw 2 0x377dd7d 20 0x193b19391932012b0126190b193a012b012a1907]⟩,⟨2,0x9f0c467df89a6e5f120a061a2,0x100101210001,[.raw 2 0x37dddfd 40 0x1330132013106048d3b04d83a01af394b35048d2d342b2227262602de23641a04ec16460d10e619]⟩,⟨2,0x1b16798c0d64b4c40c6d16558,0x110001021011,[.raw 2 0x35fdf75 39 0x1390201c83b03f43a058a3702de360196330e2b132a02de2401be1d781905bc1803900e0def19]⟩,⟨2,0x1ee896e1ad08ae0f357780878,0x100101011021,[.raw 2 0x37ddd7d 63 0x323b01c3392d3801aa322d30322f052b02e824041f061d22180e12021001fa1b02c53a02c53702c53402ac2d102b01263225029816780e140d04d80c05bc17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3160.length) := [(0x7fbcbc1b5743591f023eaa4a8,12,38),(0xcd25f06ea910e863bd6627a20,13,13),(0x379a8fe26844b541184ecb20c,13,22),(0x28e7b5a3fe2ff348906c2fffa0,13,50),(0x4de6fc592aae435415f8d299a8,14,14),(0x40b2fa1581cb75132af84e0c4,15,58),(0x4248dac7115b1065db384e50c,16,33),(0x2ad7b6c66d0368321b2dc295c,16,56),(0x37f50fe829320898ada1cb3c1e,17,57),(0x6228589c449b3479a80cc68ec,18,18),(0x165be95f0ca34aaf3a59c5786,18,43),(0x19313cdb4efa12c0b140cff92,19,43),(0x2ec88a9522b4c8bfba840ab30a,20,58),(0x46d4a3cbccd11fc5d411437f26,21,45),(0xb1f62537816fbd27dff0eeaec,22,24),(0x1481e74f7d978bd09edf81ee0,22,43),(0x764eb95408359aa4d0574fe44,22,54),(0x4b065efc2047401cb2e3e199a,22,58),(0x2217cda761074c3953b5974258,23,45),(0x359bbf3e866a2591a55f01d80,23,55),(0x56b7ed6d4ac95790b3cea1e464,25,59),(0x45777132ea189bece3e995dda,26,43),(0x106205ef31c91408f74a459528,26,45),(0x70ba456beea1b5da23ae74c74,26,55),(0x4c1f9bfbd94cf08aa09347ca24,26,58),(0x1f89d225c24d9b8ef99732db44,26,59),(0x194702bf1d381c3b41faeea27c,27,45),(0x5c90dabbde677eec7fc2d9ba8,27,49),(0x7e913a760f4cd9af257771a9c,27,50),(0x2772c413c64423a07a7149058,27,55),(0x45482d122caf07782fdc3fc076,27,58),(0x1e9c9ee4a13229ac983afc318,28,43),(0x182de80cf4b80be80c6d0de512,28,49),(0x1bd9a643f1825cc37e8008558,28,52),(0xf6e92b0e9b084b8a538475bb4,28,55),(0xf1997edbb0965996f3af1e6f2,29,50),(0x1054759d84ce1248bcb317d262,29,54),(0x135639331a61fb1ceb1fc52cda,29,57),(0x77016df84255f9ae0279798fc,31,31),(0x8ceed20fe0bb4bd476f836cb6,31,45),(0x20a77bb703e5391fc0c8edd3a0,31,49),(0x7c525a51e108feda52440efb8,32,32),(0x133ff54d434a9e537f39032820,33,49),(0x121fc371e7b8d7067d5b92fe6,33,57),(0x23aeed7069f1674ee18ef5ebe4,33,58),(0x1378730fceebfccfd5511bc5a8,35,38),(0x436585f64601a58cdccc6251e,36,39),(0x4fc56340a4a92a1b71a4810b,38,43),(0x122f696e3715c0c2e7805fe550,38,45),(0x108408534161c12bd917a7c504,38,49),(0x46761bfcceaa3689bfa96fbe,38,50),(0x35eeb6b24b958229b372173a,38,57),(0xcf576a0cd0514362aa00e8575,38,58),(0x17fce597b209206c78a1b7f680,38,59),(0xb748dc9b9b25ad40e2419bf7,39,43),(0x421a40fbf87026233d0170b0a,39,51),(0x274abab1ea04f7b99628df0a1,39,55),(0x9ec4e84a6c391f70329ca6,39,57),(0x919795aa6bbf204d8fcefb3a,41,43),(0x55ae98aef47731db8bd503bcb,41,50),(0x1204b000166c52148501c3f42,41,54),(0x5d056075b30e56616efbb4de,41,55),(0x7707da1b9d3d233327963f4d6,41,57),(0x773962468378f1bf005fb5e67,41,58),(0xfb59b66323c54181bff773f05,41,59),(0x4666494a2f199cab4254586bc,42,52),(0x50e8b497e53a165fc49ddf746,42,54),(0x77583685c7f1b05734e910697,42,55),(0x19f70bc333808bf877fe2809e,43,45),(0x54c3f21a53061199878f5c6bc,43,54),(0x6a2723b9ca64c704ed1bc3bf0,43,55),(0x99431277239e7943d99593360,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3160

namespace W113Vega13.C04.N3163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x22631dd299a8c37b754a031e,0x111001020011,[.raw 2 0x357dff5 29 0x13502283d2d3a19370f360f332332052e012b1e2418180417500c4119]⟩,⟨2,0xc2bd0812dde923b04eb04da,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x5eeb5b6717ddb9dbaef24d6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x6d6cbf7b35c2e250c26908e,0x1101210000,[.raw 2 0x3f5ddff 27 0x134020a3d053905370f3319320a23021906160610060f140c1e17]⟩,⟨2,0x3e90893cdbdd0c1447a8b8c,0x1102110000,[.raw 2 0x3f5f5ff 25 0x134025f3d2d3a05392d32022b16170210140f160e5a0c6415]⟩,⟨2,0x31672b2986c177a0c8a8a,0x1001102110000,[.raw 2 0x1f5f5ff 27 0x134020c040a3d053b05390532052e021f021802170216020f1415]⟩,⟨2,0x3060ccdb2b25596ccf319f6,0x110012001111,[.raw 2 0x35f7f55 27 0xa3d053b05390532052e021f021802170216020f14150134020c04]⟩,⟨2,0x301ab6f2067d11bae5b0134,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x99bcec0210151e546f67b46,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x375e6f7e8f202dbc14d5d6e,0x111021000011,[.raw 2 0x357dff5 29 0x12c02283d2d3a19370f360f332332052e012b1e2418180417500c4119]⟩,⟨2,0x1bccdb3fdce17be0793fe34,0x1110010201111,[.raw 2 0x15f7f55 27 0xa3d053905370f3319320a23021906160610060f140c1e17013402]⟩,⟨2,0x8374e7e932baa71ecc5f156,0x1000120111100,[.raw 2 0x1fdf55f 29 0x283d2d3a19370f360f332332052e012b1e2418180417500c4119012c02]⟩,⟨2,0x4ee715f6be74a617d16969a,0x1110010201110,[.raw 2 0x15f7f57 35 0x193d143a053919321430192d012b3c2302180a160e100c0f640c551b01340133013206]⟩,⟨2,0x133897b3ead6d9fbeedcdb2,0x1001101210001,[.raw 2 0x1f5ddfd 33 0x13401330132020c08053d053b053a05390537053605320a30052d061604101417]⟩,⟨2,0xa62fe7fa604915f3bd9bfea,0x110001001211,[.raw 2 0x35fdf75 27 0x13d02323a3237193419331932012b012a0a1d0a1932181e0e7d17]⟩,⟨2,0x54b600c601abd9231207d54,0x100101211000,[.raw 2 0x37ddd7f 29 0x131020304323a3237193419331932012b012a0a1d0a1932161e0e7d17]⟩,⟨2,0x71346dfa8b441b62e0c605c,0x1000110121100,[.raw 2 0x1fd775f 29 0x283d2d3a19370f360f332332052e012b1e2418180417500c4119013502]⟩,⟨2,0x670e725fe191398ebbb19a2,0x100101211001,[.raw 2 0x37ddd7d 57 0x143d0a3a05390f33193214310f3005280a240a22061704122d1902c53a02c53702c53402ac2d102b01263225029816780e140d04d80c05bc17]⟩,⟨2,0x96eee46939afa828eede626,0x101101210000,[.raw 2 0x375ddff 44 0x1e3719360534052d01270a1d0c123c0f283d2d3a14370f3614332832052e012b28240a2302171a16500c461b]⟩,⟨2,0x5c1bcef29bc44f6abf57fae,0x110010201110,[.raw 2 0x35f7f57 33 0x53d053b053a05390537053605320a30052d061604101417013401330132020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3163.length) := [(0x600cdec93ace43b433ffc280,12,13),(0x7117d1d37df2864e90d3cee,12,38),(0x1526fa03183f4a55b2e68d8a,12,43),(0x1859a9a74ee9f42583b88290,13,50),(0x4b18ad3728d605d2ea476abc,14,36),(0x10ffce51ca7c4a1e55386adc,14,45),(0x1eb4e5e6783477e54f5c7f8,14,50),(0x38b4f7b83fad230c526c1dec,15,58),(0x1d5e7c872b3c7a7c178112a4,15,61),(0x80b54664f158dd0b0dc22e2,16,51),(0x3c02b62459f696f5488367cc,16,55),(0x3277d7336a454fe7e48bc376,16,57),(0x65f5b5788aa0c9f18133f4e,16,58),(0x12d3f1c13a2f929f88b14654,16,61),(0x9ddacbb2664eed506d62f3c,18,18),(0xa1b84c395dc39917e86b0e,18,43),(0x15ac0a3ec04fdefdf7901048,18,49),(0xf9f4607889b5936842fa6aa,18,51),(0x77ed5907356de9bc13de22,18,55),(0x2229fb7801b9da3ae03b48c,18,57),(0x5e33e1a66518c466e5a836,19,51),(0x1accfe19714e13ebbc9afe28,20,45),(0x14993620f0967bfc942a209a,20,52),(0x6582caa902de533d4cd9f34,21,29),(0x12ea479a198075b4f2899ad2,21,50),(0x15f4c2562d859643e6e4cf00,22,22),(0x17b1dabe0755226719b21f40,22,29),(0x22c9edb3c877251157ecc10,22,31),(0x45c1ce10d80e3f50b491bc0,22,43),(0x28df2807fa03f0dfed717d86,22,44),(0x183660da760bf00d50e5b6b4,22,58),(0x136d4dfca3e021900d163be6,23,55),(0x17b06efc9c34da32090a96f4,24,24),(0xa0b3acec4c3c09f97eed948,25,56),(0x29496836f005320939eb63d0,26,36),(0x48ad03ccc4f3d90be167404,26,50),(0x70a95178ba252590fb49bff4,27,36),(0x1656d580afe7f6d8d1b8baea,28,58),(0xd96c1ddc9ce619312dd8e9c,28,61),(0xb95c06c9755958668cb9d2,29,41),(0x1a7fbc9668bafd619ca6980,29,43),(0x17a79d81c84af94562a72816,29,45),(0x2cfc74ab71d1ed96ec6f23f6,29,49),(0xe4c00c58cf98d36cb74eff6,29,52),(0x74d0339f5b2a6901736a8cce,29,57),(0xe54d35149ccd4f5524e9264,29,58),(0x21af3db61ef65107a5d04954,29,61),(0x11624e8aab07b0cfc78ac28e,30,55),(0x5c97496d2d9c026a223d614,31,50),(0x27668062dc6d264f05e9b152,33,50),(0x1cc401c4c14feadd7cdb8b1e,33,61),(0x3b0d8e30bf57c15cb738e2a,34,43),(0x1fa3d4c552ac6b62f4b95f72,34,57),(0x3b8b90b00740c96e3593082,36,38),(0x2eda8839674588dbd64fe22,36,42),(0x4162b0545ff6a05aa49911c,38,50),(0x8928a5cfc22ba549f6d54a3,38,61),(0x19d411374d9ce736fe5f14,39,43),(0x200e97c8a648b2ba25a0158,39,60),(0x212472b0e4e5b6dd905d32e,41,51),(0x4a357eac0c44f2c89cd1bb,42,43),(0x33ae9e0d48b4cd586c5187f,42,58),(0x1fdc4f3d77ab7c10963795f,42,60),(0xbd098cab848c39624ab950,42,61),(0x6359a8d6b9e9d8849f8bde4,43,45),(0x6277261d1a3009d3faba5e2,43,55),(0x33b2674dbacef62860d833a,43,56),(0x21942b28dd451208cfd0e024,45,45),(0x21de0bae2a24b4cb9155c665,48,55),(0x33c6137f351a826a2e54bf4,49,55),(0x787fea2b9327e968a468e60a,52,52),(0x58fc017457046e4a390cd1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3163

namespace W113Vega13.C04.N3164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x28e36,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,17942,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,23914,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,3981,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,90487,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,0x1c9ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2dcd1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,59772,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,48130,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e02013d020304]⟩,⟨2,0x29bdb,0x1011010200110,[.raw 2 0x1d77fd7 40 0x2c53a02c53702c53402ac2d102b01263225029816780e140d04d80c05bc17013301320131020308]⟩,⟨2,0x1b770,0x111101021001,[.raw 2 0x355df7d 32 0x13c02643a0f394137413619334632192e062b14230c1a0416020d028e0c7d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3164.length) := [(882,0,0),(1694,0,1),(2093,0,2),(1711,0,3),(1936,0,4),(1824,0,5),(1757,0,6),(1524,0,7),(1758,0,8),(1747,0,9),(2138,0,10),(2201,0,11),(1659,0,12),(0x261189,0,50),(1009,1,1),(1777,1,2),(2997,1,3),(2380,1,4),(1684,1,5),(1533,1,6),(1856,1,7),(1136,1,8),(1365,1,9),(2900,1,10),(1881,1,11),(1989,1,12),(862,2,2),(1358,2,3),(1508,2,4),(1864,2,5),(2036,2,6),(2233,2,7),(2245,2,8),(2065,2,9),(1083,2,10),(1591,2,11),(1750,2,12),(1695,3,3),(1714,3,4),(1054,3,5),(1746,3,6),(2887,3,7),(1069,3,8),(1285,3,9),(3183,3,10),(1011,3,11),(2300,3,12),(0x35b2bb,3,55),(0x68eaa,3,57),(844,4,4),(1846,4,5),(1759,4,6),(2293,4,7),(1920,4,8),(2042,4,9),(1260,4,10),(1044,4,11),(2214,4,12),(1221,5,5),(1753,5,6),(1309,5,7),(2341,5,8),(2339,5,9),(552,5,10),(1494,5,11),(1836,5,12),(1012,6,6),(1749,6,7),(1892,6,8),(1841,6,9),(1917,6,10),(2132,6,11),(1864,6,12),(724,7,7),(894,7,8),(1034,7,9),(3616,7,10),(2824,7,11),(1649,7,12),(6683,7,43),(1208,8,8),(2175,8,9),(1372,8,10),(2063,8,11),(1197,8,12),(1108,9,9),(1463,9,10),(1698,9,11),(1353,9,12),(2426,10,10),(931,10,11),(1037,10,12),(1380,11,11),(2479,11,12),(0x410361,12,12),(0x261fda,12,24),(0x542ed6,12,51),(0x95509,12,57),(0x77a2b,12,58),(27869,13,43),(92855,13,58),(24900,14,43),(0xce083,14,50),(520,15,43),(41621,16,43),(0x24ea9,20,58),(0x2de39,22,24),(0x2ec43,22,36),(15204,22,43),(0x7b26b,22,55),(4031,22,57),(0xe280e,22,58),(0x399c4,22,60),(21613,23,43),(0x82271,23,58),(0x9e4c3,24,34),(0x8d6e1,24,36),(0x5b233,24,50),(0x7b23e,24,58),(12730,26,43),(44602,27,58),(0x2ee39,29,58),(5367,31,43),(0x60d5b,31,58),(0x1abf0d,34,51),(0x1b5998,34,54),(0x1280df,34,55),(0x8632a,34,57),(24865,35,43),(0x12df7f,35,60),(0x2fce0,35,61),(3819,36,38),(0x289fb,36,46),(0x10f961,36,48),(0x3328c4,36,51),(18503,36,54),(0x373a8d,36,55),(0x16ad22,36,57),(0x41c36c,36,59),(0x10b98c,36,60),(85361,43,45),(24542,43,50),(17614,43,58),(0x8b340,45,51),(0xf7d57,45,58),(0x47bd0,47,55),(12120,48,55),(9579,49,55),(0x2062b7,49,61),(0x2172f,50,51),(0x17c5d1,50,56),(0x163369,50,58),(0xac0d6,50,60),(0x736b9,50,61),(0xf1170,52,55),(0xf8d5c,56,57),(0x186347,56,58),(0x1827ce,57,61),(0xedcb0,59,60),(0x1a353,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(393,![6,15,-22,17,12,23,13,-31,0,1,-40,-29,3]),(198,![2,-23,14,-40,-8,10,5,-13,19,10,-35,24,-6]),(2910,![1,0,8,5,-11,-27,7,25,-7,-7,40,9,-7]),(59,![10,17,-12,-12,-3,-10,-8,28,-11,-11,-21,16,40]),(42430,![3,1,0,-2,1,-2,-3,3,-1,-1,4,2,-1]),(49009,![0,2,-3,-3,2,0,1,-4,2,2,3,-4,-2]),(1659,![13,20,-21,-17,-19,-7,2,40,10,10,-24,-26,15]),(543,![2,1,3,1,-9,-10,-8,11,0,-7,40,18,-25]),(1239,![9,-2,-8,-28,4,12,-7,-6,22,25,6,-40,-33]),(546,![5,-23,27,21,-7,9,16,-40,30,-16,4,1,-8])]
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
theorem conclusion : AffineWireTree.Solves t3164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3164

namespace W113Vega13.C04.N3165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22a7e56edd0f4d9f4,0x1001010100120,[.raw 2 0x1f777df 46 0x4b3c1e38143714340f321e2d012b041d0e1814160612040e5519193a1e39012b02210a1f0c1d02170a1202103c13]⟩,⟨2,0x59d38e3b2cd396a4,0x1001010101120,[.raw 2 0x1f7775f 48 0x1af3c3239193201962d072b02275a185016461201fa0302f715323919331931192e012b0129019624281d0a0d01af13]⟩,⟨2,0xed088a0eb112d56,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xff9637233ec44452,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c0138012c06013002]⟩,⟨2,0xb8e7a313c87015ca,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0138013006]⟩,⟨2,0x116c99e029e8112d0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x35b35f864780ecbd0,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013c0138012c06]⟩,⟨2,0x40b3f72980f2e748,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0138013006012c02]⟩,⟨2,0x181df12f17eb499ae,0x1110012001111,[.raw 2 0x15f7f55 12 0x13c0138012e020308013402]⟩,⟨2,0x3ed11e11920c2b94,0x1001110120100,[.raw 2 0x1f577df 31 0x1e3c053a1e37053614341933012a061d081b2c180217060e100d6e1b013902]⟩,⟨2,0x16aac7e566e563200,0x110101011021,[.raw 2 0x35ddd7d 46 0x193a1e39012b02210a1f0c1d02170a1202103c134b3c1e38143714340f321e2d012b041d0e1814160612040e5519]⟩,⟨2,0x6a419dd1f47106f0,0x1110010201111,[.raw 2 0x15f7f55 27 0xa3c0f3905370a330f320a2e0a1606120610060f020e2317013402]⟩,⟨2,0x329561f4cf99b8c2,0x111101010021,[.raw 2 0x355ddfd 29 0x1938012a042902270226282101941d0a1c0a1b281a03a415013c020304]⟩,⟨2,0x1477d7172351e85d2,0x111101011021,[.raw 2 0x355dd7d 39 0x7cf3902c5383232022b162701f01f04e21d01821c01dc1a0284180196140182120eec19013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3165.length) := [(0x243a80b21d1b5b9d9c,0,51),(0xb8af22e790c0c1f20,0,60),(0x3bc2dba19bd12c3f24,3,48),(0xac1752affaf589f60,12,56),(0xec8c85678be183350,13,50),(0x1230597e2bd153ea0,13,51),(0xdab052e3cb6fcc30,14,14),(0x25a25bccefceb814,14,43),(0x11ce57cea073895d4,15,51),(0x54858629e9d598e9c,16,51),(0x9401ce9c0e4ce3e80,18,60),(0x27e40977204c93d88,22,24),(0x17465d81924d0240,22,38),(0x4d2175a78bd22aed8,22,52),(0x2accdd6c878617ad0,22,54),(0x613d971642652316,22,58),(0x4cac7e32b257f1974,22,59),(0x1b0af5bcaa57de344,22,60),(0x7fe99298c60dc3d8,23,56),(0xc68084ffe8b27b70,24,29),(0x1985936f062f842c50,24,36),(0x5f935f4355898126c,24,44),(0xe5535f72a81bf2ac,24,45),(0xb244532e8dcf64138,24,50),(0x1ec3b8e9240fe9a68,24,52),(0x1378703f1e31a32d90,24,56),(0x66937c708bc38fb34,24,57),(0xa5eaa183ea86d4a0e,24,58),(0xc36cd28772b6a64d8,24,60),(0x199cc76e1d6412710,26,51),(0x121f26f61198888478,29,36),(0xa2d4fac9480d594d4,29,50),(0xa34269d625562b74,29,52),(0xd56edced63ee9a18,29,54),(0x622c9a114e6674dd0,29,57),(0x1fe5b2519417d0976,29,58),(0xfc5b4ee5de67c180,31,31),(0xd4e60fbf83180db8,31,36),(0x67770e002f6dd3b24,31,45),(0x1b4e38210a819b7a0,31,51),(0x8ffadcb70e0240f4,31,55),(0x3b779d147b360b9e4,32,55),(0x2763b532675f9978,35,43),(0x36962772b6f75428,36,46),(0xea49f7a88b68ce158,36,51),(0x1722edc634e276f0c,36,54),(0x1f1b5f9f3475436ccc,36,56),(0xcf485a534d5a5a600,36,57),(0x3d15f73541f32545b8,36,59),(0x900d18af8a2dc2354,40,55),(0x78884c23846c0a44,41,51),(0x3a4c6e9cef3b7dd4,43,45),(0x109b7487eaac1812,43,49),(0xe4c7d0d25d81918,43,50),(0x65b25662151b5216,43,55),(0xf38b849943a1e808,43,56),(0x5cc4802914561470,43,57),(0x28275bf43406f67f,43,58),(0x11189915b5700d52c,43,60),(0x1b47d1affa8711c7c,47,56),(0x4cc6b628a3daefaa4,48,48),(0x672b255dbb062ceda,49,55),(0xd96ab19cb40d3b4e4,50,51),(0xd9a739f40d399e16,50,54),(0x123863a2eaacf4b7c,50,55),(0x3b169f7e7d60decc2,50,57),(0x7b50ae789c188c49,50,58),(0x83fe07cb53ce89e,50,60),(0x40ed2d7f01f5c833,51,58),(0x13795339ae65895aa8,52,52),(0x965dd22e794e57064,52,55),(0xaa827c3bbc74c9a5c,52,56),(0xaedbb997fbf1eadc,54,55),(0x17314fd00cfbe59d2,55,60),(0xe1e5002578d84e5b4,56,56),(0x21f258b3ba173c1e40,56,57),(0xfdfecd931e4d6c362,57,58),(0x7b50ae789c188c49,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3165

namespace W113Vega13.C04.N3167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x21872,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x23690,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,57477,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,49428,0x1011010200110,[.raw 2 0x1d77fd7 43 0x2933901af36643403c23305d52d162b0229642302de22019616280f140d07840c06b91b01310203020006]⟩,⟨2,20755,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,3807,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,37637,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,20200,0x1002110101100,[.raw 2 0x1fd775f 8 0x139020304013502]⟩,⟨2,6437,0x1010110101120,[.raw 2 0x1dd775f 31 0x4b2f462d032b02ac240220021f02193c16041402101e0f020d01a019013a02]⟩,⟨2,82449,0x1001010200111,[.raw 2 0x1f77fd5 37 0x19639019637019632062b012a0a1a3c19781602ac0c02ac0003db1501330131012d020308]⟩,⟨2,37616,0x1002110100100,[.raw 2 0x1fd77df 8 0x139020135020304]⟩,⟨2,5219,0x100101010021,[.raw 2 0x37dddfd 33 0x13a02240402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,1841,0x100101011021,[.raw 2 0x37ddd7d 43 0x13a022402030602933901af36643403c23305d52d162b0229642302de22019616280f140d07840c06b91b]⟩,⟨2,4210,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060134020304]⟩,⟨2,0x2a907,0x101001010021,[.raw 2 0x377ddfd 31 0x13a024b2f462d032b02ac240220021f02193c16041402101e0f020d01a019]⟩,⟨2,24442,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,80611,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,51637,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,14548,0x100101211001,[.raw 2 0x37ddd7d 43 0x131020302000602933901af36643403c23305d52d162b0229642302de22019616280f140d07840c06b91b]⟩,⟨2,44973,0x102001010011,[.raw 2 0x37fddf5 12 0x13a0201390133012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3167.length) := [(1364,0,0),(2848,0,1),(4226,0,2),(3072,0,3),(2154,0,4),(4316,0,5),(2880,0,6),(2079,0,7),(3172,0,8),(3099,0,9),(2880,0,10),(2716,0,11),(1351,0,12),(0x82cba,0,36),(1437,1,1),(3408,1,2),(2945,1,3),(2732,1,4),(3254,1,5),(3276,1,6),(2913,1,7),(3053,1,8),(3122,1,9),(3164,1,10),(3112,1,11),(2419,1,12),(504,2,2),(2971,2,3),(4209,2,4),(2583,2,5),(3365,2,6),(3659,2,7),(3314,2,8),(3429,2,9),(2802,2,10),(2953,2,11),(2714,2,12),(0x6a833d,2,36),(1598,3,3),(3103,3,4),(3145,3,5),(3081,3,6),(3114,3,7),(3185,3,8),(3086,3,9),(3109,3,10),(3113,3,11),(3144,3,12),(0x4752e,3,16),(0x8d0e7,3,18),(19682,3,28),(92808,3,39),(0x167d33,3,51),(0x6e364,3,55),(0x3b857,3,57),(1064,4,4),(3684,4,5),(3017,4,6),(2778,4,7),(3120,4,8),(3053,4,9),(3488,4,10),(2907,4,11),(2395,4,12),(347,5,5),(3787,5,6),(4426,5,7),(2995,5,8),(3088,5,9),(4424,5,10),(3557,5,11),(4881,5,12),(1250,6,6),(2772,6,7),(2894,6,8),(2881,6,9),(2534,6,10),(2996,6,11),(3242,6,12),(858,7,7),(3068,7,8),(3031,7,9),(1959,7,10),(3176,7,11),(2557,7,12),(1435,8,8),(2859,8,9),(3014,8,10),(3434,8,11),(3629,8,12),(1418,9,9),(2867,9,10),(3347,9,11),(3614,9,12),(579,10,10),(3314,10,11),(2463,10,12),(25184,10,50),(1117,11,11),(2432,11,12),(852,12,12),(14751,12,24),(52957,12,43),(0x3413eb,12,51),(0x57e71,13,50),(7444,14,43),(0x1c401,15,50),(335,16,43),(0x322da,18,36),(1055,18,43),(0x31694,18,54),(0x229f9,22,24),(58366,22,31),(53543,22,36),(23182,22,43),(0x53ff0,22,50),(0x53723,22,51),(19388,22,54),(0x16fc49,24,35),(0x22f0f,24,50),(88675,27,36),(61193,28,36),(0x1e2e6,29,54),(0x4b6ff,31,36),(4788,31,45),(0x8cc81,34,40),(0x1abad5,34,51),(0xe95d6,35,55),(0x41658,36,40),(19680,36,42),(37517,36,43),(0x29a0ab,36,48),(0x4f62a,36,51),(0x209d13,36,57),(24900,37,43),(6622,43,44),(30519,43,45),(41548,43,50),(17338,43,57),(0xc14f6,45,51),(0x2e002,45,54),(0x8bbc2,47,51),(0x4292b,49,51),(0x43eff,50,51),(66140,50,54),(0x27515,51,58),(0x498ab,52,52),(29966,52,55),(0xbf283,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68,![5,1,-6,0,5,33,-19,-18,-10,-10,-40,15,-7]),(694,![40,7,-3,0,3,-8,-2,-2,-3,-3,9,6,-24]),(550,![11,12,-38,0,30,6,-5,0,7,7,-40,-18,22]),(794,![38,9,-12,0,15,-40,-2,37,-9,-9,33,11,22]),(1000,![21,1,-1,0,24,-6,5,-35,-11,-11,-9,40,-19]),(1251,![1,-1,7,0,-4,-14,-3,20,-3,-7,40,6,-22]),(626,![31,15,-40,0,19,3,-4,-13,10,13,8,-11,-22]),(46348,![1,1,0,0,-3,0,-1,3,2,2,0,-4,1]),(28850,![3,1,0,0,0,-3,0,0,-1,0,1,2,4]),(596,![30,14,-1,0,0,-26,-1,0,-13,3,10,18,40]),(84506,![1,0,2,0,-3,-3,1,4,0,0,2,0,1]),(1467,![28,0,-40,0,20,-29,25,9,7,7,-10,18,-8]),(1111,![5,6,17,0,9,-17,0,-16,-8,-8,-17,15,40])]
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
theorem conclusion : AffineWireTree.Solves t3167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3167

namespace W113Vega13.C04.N3168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcc722d56640bb6a184,0x200100110100,[.raw 2 0x3fdf5df 10 0x13702012c020c020306]⟩,⟨2,0x1b8399f9bb0f7cb314a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x44e51c5f3da92ba908,0x1020110101100,[.raw 2 0x1fd775f 6 0x13a02013502]⟩,⟨2,0x228d16c84755e58104,0x1010210101100,[.raw 2 0x1df775f 28 0x13a0241321930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x7532714ac490fddce4,0x1002110100100,[.raw 2 0x1fd77df 8 0x139020135020304]⟩,⟨2,0x49ce2a6017eeada072,0x1002110101100,[.raw 2 0x1fd775f 8 0x139020304013502]⟩,⟨2,0x527d1438b6be652976,0x1001210100100,[.raw 2 0x1f777df 10 0x1390201350224020306]⟩,⟨2,0x899f5467c9427f75b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4cf1fb71ed82418c34,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0xee1b9060c94e9f3932,0x1001010200111,[.raw 2 0x1f77fd5 37 0x19639019637019632062b012a0a1a3c19781602ac0c02ac0003db1501330131012d020308]⟩,⟨2,0xd1ce2b6068e839e86,0x1001010201111,[.raw 2 0x1f77f55 33 0x3a93a03a932112b012a01270a1f01c81a01b41601b412079d1301330131012d06]⟩,⟨2,0x41d16e52e0746fac9c,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013402]⟩,⟨2,0x17d0040fbc3b0937ea,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x52ba4c1f29f35df490,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x4c7364bf8f919a8f1c,0x101021010011,[.raw 2 0x377ddf5 23 0xa3619320a300a240421021d041a0218080d2313013a02]⟩,⟨2,0x11fc6cb0a4b9a3999a8,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013a02]⟩,⟨2,0x1fe5c3641a99a963a8,0x110201011011,[.raw 2 0x35fdd75 10 0x1350224020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3168.length) := [(0xb833903097149f03c8,3,23),(0x47d82c06ea0e1cdde34,3,33),(0x3981802dfdbc126fc4,3,38),(0x1396291261ecb16a56,3,41),(0x1323a2cba456475212,3,42),(0x14e70de99aecd3ebdc34,12,12),(0x10c14e69fc637f66fa8,12,18),(0x239a283ad182a0bda,12,43),(0xa48b6bf807748ed028e,12,51),(0x79bab0678c9f9994b30,12,54),(0x3e0da4695eb8cc00a4,13,54),(0x20cce7c8dea021b983c,14,36),(0x574d765b0e0df0686,14,43),(0x34f9844ba6c6c53dfa,14,58),(0x28087951ff720ac40,15,50),(0xf159ff622fda0215e,16,43),(0xe996afd747e2b8de90,16,51),(0xc95aeef33c0cb27b64,18,18),(0x5379009b84b6e17456,18,43),(0x47e970606fef07211c,18,47),(0x2c0b2b0afafcce07f2,18,49),(0x47b97086b1156a852b8,18,58),(0x2e19765bdc02cc15da,20,50),(0x12772997ae31d1a228c,22,24),(0x3a8b5d44551ad481168,22,36),(0x10a2f47052dd1b1f974,22,40),(0xa13442c33790eea7c,22,43),(0x20dceb5a2161314bd74,22,51),(0x274d9f7aa9304a40ee,22,54),(0x17f5301fb6a90765cac,22,55),(0x80011dbbb2a28e716e,23,50),(0x788d5904293a15a6c80,24,35),(0x4ecc6e7dc6ad6d484e8,24,36),(0x158361ecdbff9969f76,24,50),(0x1dc451982fff00044c,25,50),(0x1a8949a2e15f3a87478,25,51),(0x3d645a3662a2fc41a8,25,54),(0x19c027d6b276cb18606,26,50),(0xdebebdcfb9338eda60,29,51),(0x12b77fa3e60d9a3eeec,31,36),(0x155e4171e8fb24a8a96,31,50),(0x2143bf4ccebe52ae13c,32,49),(0x47d923ff18280ea9708,32,58),(0x1691b24493e32bf7378,33,50),(0x105dcdc95929214920c,34,34),(0x8d62151e09f07e43a80,34,40),(0x57fc35fce0928442b2,34,43),(0x105ca1c6fab09d7f8ac8,34,51),(0x3beb2525155a7af8042,34,54),(0x844f7c2b3e1c9979a3a,35,48),(0x6c2222085298d2785fc,36,40),(0x1856baa62b38e56ad25e,36,51),(0xe9b1033ebe8150f2cde,36,55),(0x719b7f1f2935082e3da,36,57),(0x9a9e0c32115584be2a,41,50),(0x361d1ee963cf98fdf,42,43),(0x7a5e7ac8eb46dafbf,43,43),(0x37686c9f4734d0abcf,43,44),(0x1ac21ad1edaf9e5b63,43,45),(0x3a16294ad5f9e35b3c,43,49),(0x7db3c52b09f25a39d5,43,50),(0x14aacf05e47d49d1e81,43,58),(0x7393bc03e44845b9337,45,51),(0x1525bc86277f512beba,45,55),(0x42de40db4aab1f519e9,46,46),(0xbb2b30d092caa8f33c,47,51),(0x8a8054a1c35fbe52403,48,49),(0x1ba16b69c9193e899f6,49,51),(0x2f76e2725e3974c77c,49,55),(0x18b60bf2af87b0839cd,49,56),(0x6cef9674549c4ab2b9,49,58),(0x12a6ad9782a0e1964f8f,50,58),(0x8a6319c7794cb420258,52,52),(0x474622b7e277c46feb,55,58),(0x14e49000dc51c1f899f3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3168

namespace W113Vega13.C04.N3169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x45a4486aa29a0fb723931a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x459092e2763fcb88966118,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x413e9a29512453ec5161dc,0x1001010101120,[.raw 2 0x1f7775f 32 0x1963801962d062b01270a1a3c183c163c1202ac0c02ac0302c5150135022404]⟩,⟨2,0x426d9ffdc8d1136ffee9e2,0x1001010100120,[.raw 2 0x1f777df 33 0x19380a3714340f32142d012b14220a180c160212040e6e0c411901350224020306]⟩,⟨2,0x8c2b98d3a224dbab6f170,0x1001010200110,[.raw 2 0x1f77fd7 35 0x19380a3714340f32142d012b14220a180c160212040e6e0c411901330131012c020308]⟩,⟨2,0x1de6b85f0ad24277ae3dcc,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701330132013106]⟩,⟨2,0x263718afe11b380afa2b6,0x1001010201110,[.raw 2 0x1f77f57 34 0x1963801962d062b01270a1a3c183c163c1202ac0c02ac0302c51501330131012c06]⟩,⟨2,0x4cdc3d39206861d81a3ac,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,0x323143c1124a5fb86b0abc,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0xf544a688ecc817db384c8,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,0x428b95db774f1670803f4,0x1000110100120,[.raw 2 0x1fd77df 33 0x19b381932012b022a01fa240c1d1e1814140813021202b60c01e1170135020304]⟩,⟨2,0x45d53d3d6ed1bf38d41544,0x111001010021,[.raw 2 0x357ddfd 27 0x1350214381432142f012b50240818021708160a10280c28034117]⟩,⟨2,0x726cc302fb545c0629a4e,0x111101010021,[.raw 2 0x355ddfd 28 0x329012702261e21661d0a1b141a0a160a120298130138020c020306]⟩,⟨2,0x15b5d9cccfcc52a772f66e,0x111101211001,[.raw 2 0x355dd7d 29 0x12a0329012703261e210a1f01881c1e1a0a160a1202d4150138020c04]⟩,⟨2,0x7f47cf07e9eaca06bde80,0x1101210001,[.raw 2 0x3f5ddfd 20 0x134013301320601380133012d020c020b02030c]⟩,⟨2,0x68313f0e85b62510b4d90,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x477d0090a49215a556c55e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3c8e978b857830c01c165a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3169.length) := [(0xea8aabe783f78e0e2827d0,0,13),(0xdaeacb2e187682f7211704,3,16),(0x188c130b9e067320a504b0,3,18),(0x267e10abe1169df02e5658,3,22),(0x20e14f7fe14b22d268220,3,24),(0x15a77935993fa4f280a1d4,3,26),(0x2681b6a8592d610569968e0,3,48),(0x4092dfd0d738c1603075e0,3,55),(0x1d6105cd81b792946d3d378,9,56),(0x17042cd7a167ab77f6aa464,12,13),(0x18688172003225ac06b08dc,12,14),(0xcd360834dabbc72b29c4c0,12,15),(0xd65bd2e1a1a4eccc8f8c98,12,18),(0x3ce03e077ae3e6586fb51ac,12,24),(0x977ce1820797da033a4798,12,43),(0x822fe5c2f61a41d30d514,13,18),(0x36bf1b0d5af8a4edfd5ad4,13,29),(0xe74dcd10bcae38ad4fef98,13,50),(0x2c7bff9b4028b37356d38dc,14,36),(0x269184a504c7ba9737d25a,14,45),(0x906b9ab61c1e4f349e4890,14,50),(0x6be45eace2e48bfb5e501a,14,56),(0xb3dbd09dc03aec6c5a38,15,29),(0xc1ff13d4fd069468603e,15,43),(0x29612efae65319cc734c4,16,43),(0xdea3270e97888ed1658b2c,16,51),(0x296e46d2941313bdca5624,18,48),(0xfd087c7ce8239a82db4aac,18,51),(0x52ca31c68b4c833ad607ea,20,56),(0x18df36e6797dc86799842c,22,24),(0x352b56fb3eff9d10e274a4,22,31),(0x5102ab0475e6d3a73f74e4,22,46),(0x2a01bde356ee6e91acbfcc,22,51),(0xf7aebaf5e361803e06a328,22,56),(0xdd96834fa356c69db35fc,23,24),(0x7b43f163e5e4b4aa40838,23,34),(0x103559e16e2e3355cc4d054,24,34),(0x389e7fbebcb902aa81d6d1c,24,35),(0x3ce03fd2fda0f057986f960,24,36),(0x1fada067707dfcca695f232,24,44),(0xa271c9cd9f3b1deb80cfc,24,45),(0xc8fc1b01861c5222689a40,24,56),(0xc54a5f88c995befabe968,25,51),(0x73dfaea5d8e8ecc9ed4b06,27,56),(0x807b8a5f55c1b0d16fe4cc,29,45),(0x2d84b6ba6556b7b77b572a,29,46),(0xab1ab09afcd8f453ad21c,29,50),(0x4407ed0a03585432d87a3c,29,54),(0x5b1e72e2967354177dbb4,31,31),(0x212df872885bdb342c870d0,31,36),(0xad7702c78bb2f4e212a4d0,31,45),(0x4e7c4022395bc7d5475d74,31,55),(0x238a1f8d9c2d68410de6fc,33,50),(0x774c549e19f3cb5c5cd1e,34,43),(0xd942a917af9c6f30080048,34,54),(0x8687ce1a345afc206bc2e,36,38),(0x16048f91aab1630708cb0e,36,43),(0x108d271ae86948c8682e414,36,48),(0xd13edc253ea05776b5e96,41,51),(0x120a92c8c13eaaf29bb193,43,45),(0x5ecc1a57b3857f27d8a0f,43,50),(0x112c1de1278a2a007a95dc,43,55),(0x7d3503fdc1e07b41018ebc,45,51),(0x2188681902691ccd703d4,47,55),(0xc3c99104d8b9d0915b97a9,48,56),(0x11edbf91a2e0d384118e728,49,55),(0x5bd9ce307e4462dc51b28e,50,51),(0x93d7d822f2ce45ce671ad8,50,53),(0x3eab99c9411226d05a0185,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8936c93259a64735f6ee28,![2,1,0,0,2,-4,0,2,1,0,2,-1,0]),(0x159cb530e0f72152a68680,![3,0,2,-1,3,-3,-2,2,-2,-1,0,4,1]),(0xb0fa9d45d001907bd10314,![1,1,4,-1,-2,-2,0,2,-2,-3,4,2,0]),(0x9fcd463a813bc10efe04,![12,-2,-5,-27,13,-7,7,-17,32,-26,-1,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t3169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3169

namespace W113Vega13.C04.N3174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28b93119e4dee0022ed60,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x9876bb1833ccbcfde3bb40,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x736bbbe2724ac53fb06140,0x110201000110,[.raw 2 0x35fdfd7 16 0x1380136013406013a01370132020c08]⟩,⟨2,0x3b521345c726d36362b00,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x6d4a7a338c26e41b833c0,0x1101210000,[.raw 2 0x3f5ddff 19 0x134020a3605321423021f02190216040f0f0f]⟩,⟨2,0xacf9ed018cb3b6bfd89e0,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x128e2af3100f2ed23e3e40,0x1201110000,[.raw 2 0x3f7d5ff 21 0x134020a3605320a24021f02180216020f020d0f11]⟩,⟨2,0x98c5fee8b3ef2c581b580,0x1001210111001,[.raw 2 0x1f7757d 16 0x13a01370132020c0801380136013406]⟩,⟨2,0xda4befd08448082dd14a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020c04012c02]⟩,⟨2,0x321dad1d1e14269ba1e60,0x1001102110001,[.raw 2 0x1f5f5fd 12 0x134020c0200060138020304]⟩,⟨2,0xdba99f1b6ad90d4fd2ec0,0x1110010201111,[.raw 2 0x15f7f55 19 0xa3605321423021f02190216040f0f0f013402]⟩,⟨2,0xd0b30de513b24bd20ae0,0x1110210001111,[.raw 2 0x15f7f55 21 0xa3605320a24021f02180216020f020d0f11013402]⟩,⟨2,0x464d39ad8b92410061060,0x111001020011,[.raw 2 0x357dff5 8 0x13502013a020c04]⟩,⟨2,0x355aa6644ecc16c591aa0,0x110210001110,[.raw 2 0x35f7f57 14 0x13a0136012d060134020c020006]⟩,⟨2,0x1344851c9bd09872e16840,0x100101210001,[.raw 2 0x37dddfd 25 0x13102000419391938192f192d012b01260a1a1e160a106413]⟩,⟨2,0x2b956d2a89bf972f068de0,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020c04]⟩,⟨2,0x970addbf8de03c2644880,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x35a07522e9b4f351dd53a0,0x1001010201111,[.raw 2 0x1f77f55 27 0xf361432012b1e23061808170a160212020f281301330131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3174.length) := [(0x16b4ef3541ea26a835d44c0,3,13),(0xcd3e16f464b182401a21c0,3,32),(0xb4a224e94b39235df84840,3,33),(0x38e1eda9ae0dd74049c0c0,13,13),(0x39d3079788f1ed7c096380,13,36),(0x46f704adb485b43fb775a0,13,45),(0xc8e0623a255e72310d260,13,50),(0x3159568954e077de824420,13,54),(0x2c287bac5a2eb6c48451e0,13,57),(0xd3df5d310ba99c77aa46e0,14,50),(0xcd6493845b777dabe874c0,14,54),(0x3a3ce06b4d5f49bd343c00,14,57),(0x3f6288ed1bee4e3455880,15,36),(0x33dcb291d80bb382736400,15,54),(0x35c47cabcfa1585585d860,15,58),(0x8b86a5b224088f2bbc24,16,43),(0x228761ed1ed3004b935e0,16,48),(0x412c2c04f2ea4e4c2985e0,16,51),(0x57ae48ab00f06512af5f20,16,56),(0x1fff24f5318d4105b47600,17,57),(0xdf83a1a304a8b8da0ce20,18,49),(0x2890b9986903d1a60060,19,57),(0x1a1caaa09450247502e40,21,43),(0x270e4974a5dfa9f53edc40,21,50),(0x47c7e0fbc2a07bc48a0b80,21,57),(0x335b6771a70faa9359f040,22,24),(0x59153bc44c267f6fbafc0,22,27),(0x7d99a6ba2f30ce369e0c0,22,43),(0xe677714ead862432d44c40,22,48),(0x9fe69ffa7a029972a5cf40,22,58),(0x4c419c33c8e35382b12da0,24,49),(0x19945ab310127bee6d6d00,25,29),(0x2d15b77f14571657ddb06,25,43),(0x18d91b4b88e0dd2b66f420,25,53),(0x50c12d4c07e55dd5ab1480,25,57),(0x70fdcea14608e87f30e900,26,36),(0x204c2bcdffa5946fffeba0,26,54),(0x19854277199b25497eb00,27,34),(0x2cb58fe06cedd0b6c3a580,28,49),(0x18c3488baa35338fad6680,28,54),(0x1a37760dcd5ae9a84f8640,29,35),(0xa70be75c6b2fd9fa6ade00,29,36),(0x5061251d93758a56f1ba20,29,50),(0xb9941e2454598eac04d200,32,45),(0x27285b1a4aef42f5bcae80,32,49),(0x96919e0ee162479b5ffea0,32,57),(0x102322e4298ea4a99213d80,33,35),(0x1be695fd5e15d09cde5d340,33,36),(0x9444918f7735a9357ca940,33,45),(0x24a50d29b352d52a88c4c0,33,49),(0x87842a9096e29e4c86ee0,33,50),(0x912471ffef89ddf4b388a0,33,54),(0x2591a6c3b8ebaf24cccb5a0,34,51),(0x135f72febf0c616a4864a0,35,38),(0xf84943588fdfeb31b0256,35,43),(0x48784f9f2da0af7d3fa200,36,38),(0x1f22f1067d6376e95fcbf0,38,50),(0x235d24d94566a5b8bc1230,38,57),(0x82c85042670488f57d4c,39,43),(0x69e09742ad86307bae2460,40,49),(0x26828b8c229854bd0c62,41,43),(0x16864df2b73d29f34dd7,42,43),(0x1b206994c1d495f5a58b0,42,51),(0x8d3ec0e4ec12ddb4a7a00,42,58),(0xe6a0b4457cab39cd2ff3,43,43),(0x202d04f4d36a32f5ee9f6f,43,45),(0x22c9bfbb9b5aa776b52a4a,43,49),(0x194ed8419bfe7e37fccac5,43,54),(0xdf23f88e46b6d14cd061a,43,57),(0x4390268cd15dfb413ae9c0,45,56),(0x79f1ce0c0809bbc9ebce90,48,48),(0x292b8073ffdc053033cb5b0,48,49),(0x2e2ce003704771dfbbf660,51,54),(0x35a9a3fd533c9c802d1310,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3174

namespace W113Vega13.C04.N3175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3c87e,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a3a0532052d0a2402170216020f020e020d1413]⟩,⟨2,0x32b2f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,27086,0x100100211100,[.raw 2 0x37dfd5f 23 0x13002053a053305310a2d0a2402190217041602150f13]⟩,⟨2,0x2151b,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3a0532052d0a2402170216020f020e020d1413013002]⟩,⟨2,21607,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,45263,0x1002100111100,[.raw 2 0x1fdf55f 27 0x283a053905340f331430052f012b0a2802201a180a034117012c02]⟩,⟨2,0x239ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,15055,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,0x255ba,0x1001010201111,[.raw 2 0x1f77f55 27 0xf361432012b1e23061808170a160212020f281301330131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3175.length) := [(1601,0,0),(2833,0,1),(2751,0,2),(2758,0,3),(2930,0,4),(2721,0,5),(2743,0,6),(2832,0,7),(2784,0,8),(2793,0,9),(2184,0,10),(2674,0,11),(3729,0,12),(0xb67479,0,36),(0x2e5970,0,45),(0x91ee5e,0,50),(0x4505b6,0,57),(913,1,1),(3232,1,2),(3549,1,3),(3421,1,4),(2876,1,5),(2478,1,6),(2841,1,7),(2466,1,8),(2355,1,9),(2683,1,10),(3065,1,11),(3426,1,12),(813,2,2),(2834,2,3),(2800,2,4),(2585,2,5),(3139,2,6),(2663,2,7),(3257,2,8),(3182,2,9),(2617,2,10),(2172,2,11),(2376,2,12),(1152,3,3),(2514,3,4),(2443,3,5),(2876,3,6),(2587,3,7),(2856,3,8),(2900,3,9),(2665,3,10),(2558,3,11),(2756,3,12),(0x72b75,3,15),(0x36b7a,3,32),(0x3cd16e,3,35),(52610,3,38),(34731,3,42),(0x11a3bf,3,48),(0x60364,3,49),(0x11c1d0,3,51),(0x105bf5,3,53),(0x196e04,3,54),(1372,4,4),(2158,4,5),(2998,4,6),(2592,4,7),(2849,4,8),(2865,4,9),(2202,4,10),(2419,4,11),(3541,4,12),(36696,4,22),(0x352917,4,36),(0x204114,4,50),(1517,5,5),(2850,5,6),(2918,5,7),(3100,5,8),(3154,5,9),(3219,5,10),(2745,5,11),(2041,5,12),(1349,6,6),(2663,6,7),(2553,6,8),(2585,6,9),(3033,6,10),(3309,6,11),(2894,6,12),(1666,7,7),(2921,7,8),(3001,7,9),(2972,7,10),(2470,7,11),(2559,7,12),(0xfd260,7,50),(1267,8,8),(2553,8,9),(3025,8,10),(3110,8,11),(2598,8,12),(1317,9,9),(3046,9,10),(3122,9,11),(2674,9,12),(1960,10,10),(2882,10,11),(991,10,12),(0x18e77e,10,50),(1359,11,11),(2433,11,12),(2634,12,12),(0xbaf93,12,51),(0x80f16,12,57),(97932,13,22),(0x9c0a4,13,50),(0xb86d1,13,57),(46637,14,36),(22805,16,43),(12207,18,43),(1026,19,43),(957,20,43),(0x80a31,22,24),(0x2dbb9,22,33),(5264,22,43),(0x6aa31,22,51),(5826,23,43),(5147,23,50),(0xaf5cf,23,57),(0x2ee34,24,34),(0xd60c5,24,35),(0x23d933,24,36),(0xd8b91,24,50),(0x9b17d,24,57),(0x68e76,24,58),(0x76b86,26,36),(2174,26,43),(3117,28,43),(1263,30,43),(0x2c152,33,57),(52524,34,43),(0x19dea2,34,51),(0x29938,34,52),(0x1c2e1b,35,51),(0x1f61c,36,38),(0x173149,36,40),(0x473336,36,46),(0x1f7d68,36,48),(0x2ce2ea,36,51),(0x7252c,36,53),(17286,37,43),(1870,42,43),(5832,43,50),(44258,46,57),(62846,48,48),(0x11a80f,48,49),(0x9ce63,48,52),(40913,48,56),(0x5e55f,48,57),(0x29e031,49,57),(0xab51b,50,51),(0xf2074,51,57),(0x7402c,51,58),(0x67993,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(259,![9,20,-14,-1,40,-9,-19,21,-13,-13,2,-2,9]),(591,![6,2,-1,4,8,-16,15,-32,-4,-4,-26,13,40]),(370,![8,0,-4,20,5,38,7,1,-10,-10,-40,-22,-13]),(83,![4,33,-40,-19,-14,-12,17,-1,20,20,-9,-29,-3]),(838,![11,18,-11,0,36,-28,-8,15,-9,-9,-15,-10,40]),(0x28f0b,![2,-1,0,0,1,3,2,-4,-1,-1,-4,0,0]),(1849,![6,-33,40,0,7,18,-20,13,-20,-20,13,10,20]),(34540,![3,3,-2,0,4,-1,-1,3,-1,-1,4,-4,-1]),(1329,![25,5,-1,0,4,7,-9,6,-1,-1,-40,-17,40]),(33655,![2,1,1,0,-2,-3,-1,-2,0,0,3,3,4]),(44530,![2,3,-2,0,3,-1,-1,-1,-2,-2,0,1,4])]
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
theorem conclusion : AffineWireTree.Solves t3175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3175

namespace W113Vega13.C04.N3178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x457bd,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1da35,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2d160,0x101001010021,[.raw 2 0x377ddfd 29 0x13b0205380533192f192d012b6e2402191416041402100a0f0a034119]⟩,⟨2,0x18f05,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x195d1,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,33453,0x1110012001111,[.raw 2 0x15f7f55 27 0xa3a0f390f380a33021f02170216020f020d1e0c1e031e17013402]⟩,⟨2,15477,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,14620,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,15022,0x100101010021,[.raw 2 0x37dddfd 31 0x13b02240402932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815]⟩,⟨2,67946,0x1001010201111,[.raw 2 0x1f77f55 33 0x19391932022b1e22041a0a180a1722160e1204101e0c1e036e1901330131012d06]⟩,⟨2,56769,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d81501330132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3178.length) := [(5848,0,0),(11980,0,1),(12490,0,2),(0xb0e7e,0,3),(10739,0,4),(11293,0,5),(11391,0,6),(11627,0,7),(11575,0,8),(11531,0,9),(11527,0,10),(10641,0,11),(10528,0,12),(0xc8001e,0,36),(5660,1,1),(12098,1,2),(10718,1,3),(10411,1,4),(11629,1,5),(11591,1,6),(11571,1,7),(11786,1,8),(11728,1,9),(11881,1,10),(11363,1,11),(10842,1,12),(5702,2,2),(10596,2,3),(11646,2,4),(10950,2,5),(11286,2,6),(11629,2,7),(11081,2,8),(11085,2,9),(11231,2,10),(11826,2,11),(12294,2,12),(0x198154,2,36),(5858,3,3),(11625,3,4),(11502,3,5),(11525,3,6),(11743,3,7),(11619,3,8),(11646,3,9),(0x37fc6d,3,10),(11719,3,11),(12096,3,12),(0x305fc,3,14),(0xe3251,3,22),(0x197320,3,46),(0x65361a,3,49),(0xfd398,3,51),(0x24eed5,3,54),(0x140ec8,3,58),(5376,4,4),(12126,4,5),(11869,4,6),(11319,4,7),(12260,4,8),(12270,4,9),(12064,4,10),(10861,4,11),(10036,4,12),(5950,5,5),(11227,5,6),(11357,5,7),(10810,5,8),(10854,5,9),(10556,5,10),(11667,5,11),(11912,5,12),(5780,6,6),(11367,6,7),(11415,6,8),(11429,6,9),(11198,6,10),(11216,6,11),(11572,6,12),(5826,7,7),(11390,7,8),(11376,7,9),(11400,7,10),(11289,7,11),(11357,7,12),(5680,8,8),(11370,8,9),(11296,8,10),(11423,8,11),(11789,8,12),(5676,9,9),(11330,9,10),(11451,9,11),(11769,9,12),(5873,10,10),(11830,10,11),(11875,10,12),(0x13c87b,10,45),(5836,11,11),(11400,11,12),(5476,12,12),(86717,12,43),(0x192a01,12,51),(0x55563,12,54),(0xa7b23,13,50),(95403,13,57),(11147,13,58),(0x1e662,16,36),(0x7f3d9,22,24),(0x33822,22,31),(37188,22,36),(47093,22,43),(99504,22,51),(0x2ebb4,22,57),(63806,22,58),(52097,23,58),(0x93cd1,24,35),(0x19ea13,24,36),(0x290f7,24,54),(24070,24,57),(0x5da46,24,58),(0x2b01c,27,36),(0x1c9b5,28,36),(0x2d514,31,36),(0x9111a,31,45),(0x2c70c9,34,51),(0xacd54,34,52),(0x1e34c3,35,51),(97133,36,38),(35172,36,42),(0x6e4f4,36,48),(0x2aefac,36,51),(0x383e3,36,54),(28087,37,43),(395,39,43),(150,42,43),(48427,43,45),(0x18eda,43,49),(26247,43,50),(9109,43,52),(65144,43,54),(39071,43,57),(0x12e508,45,51),(0x3ac1b,45,55),(89132,48,48),(0xd7f65,48,49),(0xaad27,48,52),(0x2f131,48,56),(0x6bb9f,49,52),(0x36e25,50,55),(0x1e9be,50,59),(0x14674f,51,58),(61305,52,56),(86645,53,55),(0x72dbd,54,56),(0xaa391,54,57),(0x477e2,55,55),(0x2103a,55,58),(0x1311f2,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11652,![1,1,-1,0,4,-3,-1,2,0,0,1,-1,-1]),(1075,![12,11,-5,0,40,-25,-10,24,3,3,8,-11,-14]),(1821,![6,-6,2,-1,-7,20,-8,2,2,2,11,1,-40]),(839,![18,-5,0,40,8,4,-2,4,-15,-15,-28,21,-4]),(4819,![2,2,0,-1,-3,1,-3,4,1,1,-3,-3,1]),(0x2d250,![1,-1,4,-1,-1,-1,-1,2,-2,-2,2,2,1]),(593,![13,21,-22,-5,39,-23,-5,0,-16,-16,-17,10,40]),(402,![30,8,-4,-9,14,-40,13,7,24,24,25,-25,-17]),(304,![2,17,29,24,-34,-34,-22,12,-6,-6,40,32,26]),(4,![40,3,11,6,-17,10,1,25,-10,-10,-21,-12,0])]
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
theorem conclusion : AffineWireTree.Solves t3178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3178

namespace W113Vega13.C04.N3179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4935f5cdbc1f759766cee,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x10b4a66d60c573779c26b4,0x200100111100,[.raw 2 0x3fdf55f 24 0x130024b3b323a19374b321931012b012a0a0e280d019613]⟩,⟨2,0x3f6c4d786c3a01dfb9b3c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13b02013502]⟩,⟨2,0x16c9d8f0aaa7cec1810f2,0x1010210101100,[.raw 2 0x1df775f 28 0x13b0241321930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x59d8f497a4cb69a770482,0x101201010011,[.raw 2 0x377ddf5 28 0x41321930032b322406212e1d10180a17061314120a0d019b17013b02]⟩,⟨2,0xb003339d174ce1f80c06c,0x121001010011,[.raw 2 0x377ddf5 6 0x13502013b02]⟩,⟨2,0x4e3961a7d7865bc9dd430,0x100100211100,[.raw 2 0x37dfd5f 21 0x130020a3b053a0531052c021d0419021602150f11]⟩,⟨2,0x16a83dfe63946ab54d9cc,0x1110012000110,[.raw 2 0x15f7fd7 8 0x138020c04012802]⟩,⟨2,0x57afb629746c4d66ff8e,0x1110012000111,[.raw 2 0x15f7fd5 29 0xa3b053a0f390a3805360a3305310219040e040d0a0c1e170134020304]⟩,⟨2,0x454a4a3bd8a3db319d918,0x110012000110,[.raw 2 0x35f7fd7 26 0x138022d3a283432330a2f022b0528021d28170215161201a015]⟩,⟨2,0x525c1c98cf26f15c5822c,0x1001010101120,[.raw 2 0x1f7775f 31 0x1e3b1e3a193205310a2d022b1e231e22061914180a0c28033c190135022404]⟩,⟨2,0x46c1d74b97be2af14fbf4,0x1001010201110,[.raw 2 0x1f77f57 33 0x1e3b1e3a193205310a2d022b1e231e22061914180a0c28033c1901330131012c06]⟩,⟨2,0x772ff5e1a7c4ca171defc,0x110101010021,[.raw 2 0x35dddfd 31 0x1350224041e3b1e3a193205310a2d022b1e231e22061914180a0c28033c19]⟩,⟨2,0x42b73523ae23251e902ee,0x1110010200111,[.raw 2 0x15f7fd5 31 0x4b3b4b39323619331931012b012a642301c8220a0e280d0196170134020304]⟩,⟨2,0x10ebaf7aba2919dd07188,0x1011010200111,[.raw 2 0x1d77fd5 38 0x1af3b323901c83401af337d32072b022a0390220a1d0a186e16460e5a0d03c21b0131020304]⟩,⟨2,0x1403a2f0d2b9f2f50ee74,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x14eaf70d96c2dbd0028b6,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380222020c06012802]⟩,⟨2,0xa10f3fe1b7c26e68620c,0x1110010201110,[.raw 2 0x15f7f57 31 0x283b193a19320f31022b28231e2202100e0f0a0d3203371701340133013206]⟩,⟨2,0xa086f8ff75d94d1ac5ba,0x110012001110,[.raw 2 0x35f7f57 14 0x138020304013401330132020c08]⟩,⟨2,0xb933f7319fcb49b8543a,0x112110100,[.raw 2 0x3fd75df 12 0x13b01390134020408013a02]⟩,⟨2,0x9b4e7fdbd3db252677fc,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa3b053a0531052c021d0419021602150f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3179.length) := [(0x179f1a332c0e32c6ee648,3,38),(0x2e26e8b7f310045d4affc,3,39),(0x43e885660480da6281a16,3,42),(0x1ebadbd57fe6524a19ee6,12,43),(0x58c4d92ca089c12c07784,13,29),(0x290aa99a011c0b28ee270,13,33),(0x9dd8bbf48fda27d790e26,13,50),(0x2515c1202e3e6325c01fa,13,54),(0x1712b1bc715582c329b11c,13,58),(0x20a4b2c8f9377dc66ab72,14,43),(0x3715922926b0fa7d46706,15,51),(0x2f0f18832ee7d3f001298,15,54),(0x131ef0f6e77c360a659a38,16,51),(0x475f9837d3400da9a948e,17,58),(0x1b9311ab9e1c8e79adcb0,18,43),(0x2af5732dfa46a75dc2776e,18,49),(0xe210ca9403642515b60dc,18,51),(0x17c5efada49e8d59dd9f1a,18,58),(0x1ac536760ad118cdb53c4c,22,40),(0x39927f6481513c5cd884,22,48),(0x682cc51d1c4bfb307f822,22,50),(0x73509f8418728645bcec4,22,57),(0x403a7df7014e28da9e204,23,51),(0x3c3814412f861464a7b46,23,55),(0x13ead1cf0e65cecf14cba0,23,58),(0x13a8c58b2d0f1d49d0f1a0,24,25),(0x456ca54c7f7c6dcde5d5c,24,29),(0x1d3cbad845d3f59a48e8ec,24,36),(0x713a6552603dbdb2ff566,24,45),(0x1f556a0e0afcf86aedde5e,24,49),(0xc969bc7a5d842780d0d4c,24,53),(0x14ce6ccdd9431928e5c0d8,24,58),(0x1038bc29b7b6c7e42d584,25,40),(0x9730fa85b65dd7e9459c,25,55),(0x8458c36d3e39c9d9e2c06,26,50),(0x1959b03a17f618a7bb1ae,26,58),(0x4d5698079d593bae1a774,28,48),(0x48d28b9edbfc30643c64c,28,57),(0x18a31f0d066654b949e360,29,29),(0x8b801853fc522c9a0c14c,29,45),(0x8e6dda597fe9d44311772,29,50),(0x70924064f754ecc2db080,31,56),(0x2e583b7501b34b2d9e058,32,32),(0x1a40f5d8156fdc242f370e,32,59),(0x26e1e421d7b4c9111fc03c,33,57),(0x26bae8c2f4aac715cfc20,33,58),(0x9989ed58f1b96370aa41c,34,43),(0x161757950d4075671c441a,35,48),(0x4bc848591f6790d71ffa4,36,38),(0x317d1183b972c574d2869,38,50),(0x896b39e54d1f1544466a,38,57),(0xbfbe684f6f8520bbfdc7,39,57),(0x2bc0ae68b7150c02e38e7,39,59),(0x11fec4505ee28e54339971,40,40),(0x1ca43c7f0fc7855004e65,41,51),(0x530ea78c4100d96dd6f42,41,57),(0x19c197b50a84715119e4,42,57),(0x27c53f5a05c97261df909,42,59),(0x41f222b75e99b73dc048,43,43),(0x3a12712f15132794da365,43,49),(0x7ca45656aece1ec3a2f90,43,50),(0x2e286e1d03ebd97d291cc,43,52),(0x6299be1b3adc3c26f122,43,54),(0x6d072967ea6d7f01b6e1b,43,58),(0x9f60ab79854d82efa6fc8,43,59),(0x13ca5b1e12339413091cf,45,45),(0x3542088f59c1fe985ab15a,48,48),(0x23f17975288f079dc0bb5,49,51),(0x3c6828355defebf2b522d1,52,52),(0x379ec5e44e898ec26715c,54,54),(0x952b6a13569919e18186b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3179

namespace W113Vega13.C04.N3180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4be122926eebbad8e6910,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x29a419781d2efe4de082c,0x110201000110,[.raw 2 0x35fdfd7 18 0x1380136013406013a01370132020c02030a]⟩,⟨2,0x2622c8d9f6fe0353cb70,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x54e592a72b511982b032,0x1101210000,[.raw 2 0x3f5ddff 19 0x134020a3605321423021f02190216040f0f0f]⟩,⟨2,0x641f2eb760540b06cbd2,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060134020304]⟩,⟨2,0x23d27c9ce94f72fb9c84,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0xe11c25344e134f181f4a,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,0x84e9e19b576ad3d0556c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x8c939989f275aa5c7b8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xf2f109d7bbb429a6f88,0x1201111000,[.raw 2 0x3f7d57f 14 0x134020304013a0136012c020c08]⟩,⟨2,0x50725fead2a9fb738362,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380222020c06012802]⟩,⟨2,0x19bd46f385e34e512a9fa,0x111001020011,[.raw 2 0x357dff5 10 0x13502013a020c020306]⟩,⟨2,0x9c3d98f8185033b8243a,0x1001010201111,[.raw 2 0x1f77f55 31 0x5390f361432012b1e23021a081808170e1604120210371701330131012d06]⟩,⟨2,0xc330a2df698c45c7f884,0x110201001110,[.raw 2 0x35fdf57 18 0x13801360134020308013a01370132020c08]⟩,⟨2,0x4c4cb20aeb4b7740daa6,0x100101210001,[.raw 2 0x37dddfd 33 0x13102000402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x3294cc009a1435e293aa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x53a402a530281786a880,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a020c020306]⟩,⟨2,0x20be75b1ed46a309258,0x110210001110,[.raw 2 0x35f7f57 16 0x13a0136012d0203080134020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3180.length) := [(0x2a7a38c29f292532060a8,3,13),(0xb67a10e8ee9ea0abe3f2c,3,14),(0x11660b2d68ca2431a41ff4,3,32),(0x2bcbc929a990cc14fffa,12,43),(0xfb7be1b7ac0ff80e4044,13,13),(0x7f6ab2d7f4f613ed46a44,13,36),(0x2f4015b39dd36a556414,13,54),(0x848290fec23b8b3e480cc,14,36),(0x26f0e311e6de16b50896a,14,45),(0x2d7b89b2a174e6eec201c,14,50),(0x54bcaaf6fc3b8143a62de,14,54),(0x13e95626027cd37d57352,15,54),(0x325842e9d22d3e14d144,21,43),(0x262a7a2d7d345a96bea92,21,45),(0x246a05857f9d02c9ab2f0,21,55),(0x1e8524487b2416c3ace8,22,22),(0x158240ea538d20bf133a4,22,24),(0x671cbddf6f209b200f0,22,43),(0xeead4c04da0ceba97166,22,45),(0x430bf6c8fc3c2d552ae6c,22,48),(0x5480dc4167fc392478a0,22,55),(0x6c61d52e0b1baf91fa3d2,22,58),(0xb2b5711d8500a583c936,24,57),(0x14a617577cce6bd3fe8,25,43),(0x116134b7476767fdd19a8,25,53),(0x3ec9335f1ee0ab2eef0c4,26,54),(0x1c39bd3896ea3d81ee80,27,50),(0x1c72a9dd0ed9a6591c7de,27,54),(0x218e24f420600c05cbe80,28,55),(0x32243cf11f46408af2774,29,35),(0x8078f27665fbfdb193ef4,29,36),(0x862459878b5a63679538,31,50),(0x1215ea1654424883427aa4,32,34),(0xd8d3331a0f06bec7dbbd8,32,36),(0x1847911c99e8ef1946d00,32,45),(0x133e3028babb591e7b650,32,55),(0x7ea2bd898124c17a289fc,33,35),(0xb7d30bed2947c51e08a74,33,36),(0x8a702d72ac66df47ce520,33,45),(0xe17227c91bf358a89efc,33,50),(0x3232b71f959281e48c55e,33,54),(0x9b8b2b3dfdf9b335078b2,34,51),(0x1eefd37b194d0e491ad68,35,43),(0x647716bef9dabbd96ec6,36,38),(0x6fd3561900657a2348aca,36,51),(0x2c8f2eb2c2344ec2b07d,39,58),(0x29a5ef4fc649b6806cf,43,43),(0x134f22114c44371a6a168,43,45),(0x8d8bbd7203e6d64db5cf,43,49),(0x9fc86bc82eafdb5601d4,43,52),(0x1b19f3623107ac3c22078,43,54),(0x1da2853e5e8fc58bc22f,43,55),(0x439e668621a4f6877b8,45,46),(0xa7640c5b784ef8033e2e8,45,53),(0xaf11f34010cbe45c87d18,45,56),(0x1212cdfcd47ae7af45788,46,50),(0x13a3e850f827edac8262c,46,54),(0xa304022e8c509b470fba3,46,55),(0x241eae4536206a90d032c,48,48),(0xc1dba7706891ae082e02a,48,49),(0x309045016b932f38745a0,49,51),(0x806ebe5994b2287baeaaa,49,52),(0x219300422fadcf18c08a8,49,58),(0x4f19f68bb9ebbb944f0c0,50,51),(0x8c087823dd42fe90cea1,50,57),(0x2ff37f18cba3e6019bfb1,50,58),(0x10b98e38b59d2a5eb8b7a,51,54),(0x797f0c5d155555b37d502,52,52),(0x6ed052c139356cbc61379,53,53),(0xddacc58046d9aa4046e2,53,55),(0x2169b95f2c0793a7dc0b1,54,57),(0x187b5481eb7ccf00218ad,54,58),(0x9d6247975d56c9c587f6a,57,58),(0x357be1f83691ba1b2424c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3180

namespace W113Vega13.C04.N3181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4c7d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x380ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,23518,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x22ba4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,708,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩,⟨2,19469,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x1eb19,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x21cb7,0x1001010201111,[.raw 2 0x1f77f55 27 0xf361432012b1e23061808170a160212020f281301330131012d06]⟩,⟨2,7003,0x1011010201110,[.raw 2 0x1d77f57 35 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d81701380131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3181.length) := [(4408,0,0),(9338,0,1),(8311,0,2),(8544,0,3),(8296,0,4),(8252,0,5),(8082,0,6),(8752,0,7),(8604,0,8),(8643,0,9),(8273,0,10),(9001,0,11),(8333,0,12),(4051,1,1),(7147,1,2),(8829,1,3),(8948,1,4),(8540,1,5),(8932,1,6),(10120,1,7),(8182,1,8),(8103,1,9),(8015,1,10),(8823,1,11),(10513,1,12),(0x7dce6,1,36),(3799,2,2),(8799,2,3),(8933,2,4),(9123,2,5),(8805,2,6),(7627,2,7),(9679,2,8),(9618,2,9),(9322,2,10),(9324,2,11),(7034,2,12),(4264,3,3),(8537,3,4),(8561,3,5),(8551,3,6),(8533,3,7),(8543,3,8),(8577,3,9),(8539,3,10),(8520,3,11),(8567,3,12),(0x32bcf,3,18),(0x3b3d2,3,19),(0xd49c5,3,32),(0x21141c,3,35),(7027,3,42),(0x1e4930,3,46),(0x2b2d1,3,48),(0x242aba,3,49),(0x20db4d,3,51),(0x209791,3,54),(3860,4,4),(9162,4,5),(8160,4,6),(9578,4,7),(8360,4,8),(8385,4,9),(8469,4,10),(7859,4,11),(9113,4,12),(0x2bb373,4,45),(0x33d128,4,56),(4412,5,5),(9014,5,6),(7974,5,7),(8547,5,8),(8556,5,9),(8881,5,10),(8171,5,11),(7945,5,12),(0x170a0b,5,36),(4068,6,6),(8620,6,7),(8921,6,8),(8918,6,9),(9011,6,10),(8057,6,11),(7645,6,12),(4586,7,7),(7813,7,8),(7842,7,9),(7537,7,10),(8655,7,11),(9221,7,12),(4185,8,8),(8358,8,9),(8282,8,10),(9062,8,11),(8794,8,12),(4213,9,9),(8295,9,10),(9059,9,11),(8855,9,12),(3892,10,10),(9392,10,11),(8488,10,12),(4104,11,11),(8522,11,12),(3963,12,12),(69088,13,22),(18582,13,50),(0x28fb4,13,56),(22799,14,43),(0x67d4e,17,36),(39095,18,43),(95319,18,56),(0x75c6e,22,24),(0x35f0c,22,33),(61622,22,43),(57824,22,46),(0x21fb4,22,51),(35063,22,54),(0x2d06c,23,45),(61997,23,54),(0x4e824,23,56),(0x184d8c,24,35),(0x3104cd,24,36),(17870,24,43),(0xfe2f7,24,45),(30693,24,50),(0x3bf75,24,54),(69494,25,36),(0x39441,25,56),(2764,31,43),(0xacecf,32,36),(0x29aa7,32,56),(0xe3731,33,45),(0x103f13,34,51),(0x30134,35,48),(0x1b554b,35,51),(0xa0d66,35,54),(0x6d757,36,40),(0x23318,36,43),(0x3bcbb0,36,46),(0x1b70b4,36,48),(0x41b436,36,51),(0xd61ef,36,52),(0x29b9d7,36,53),(27188,38,56),(1406,43,43),(482,43,47),(0x1c130,43,49),(14668,43,50),(818,43,52),(24149,43,54),(0x1837b4,45,46),(0x14e90e,45,52),(0x16881d,47,56),(0xa787b,48,49),(39702,48,51),(0xb4fc3,48,52),(0x1030b9,49,51),(0x410e3,49,52),(0x95e2c,49,56),(0x1c104,50,51),(0x53984,50,55),(0x1d2fd,51,54),(0x28053,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2e444,![4,1,0,0,-2,-3,0,3,2,1,0,-1,0]),(296,![24,40,-25,0,38,-40,-1,19,1,1,22,-21,11]),(43,![7,-10,13,0,23,-11,29,-12,-26,-26,-27,15,40]),(61924,![3,3,-3,0,1,1,-1,3,0,0,0,-3,-4]),(2174,![24,21,-11,0,0,-40,-13,12,3,3,1,13,34]),(642,![11,40,-33,0,28,-17,0,38,-18,-18,-11,-18,28]),(1587,![40,13,-7,0,-19,-11,-21,11,12,12,8,9,-21]),(315,![16,-17,29,0,-27,3,-1,24,-2,-2,15,-22,40]),(11998,![4,-2,2,0,3,1,-2,-1,-3,-3,-1,4,1])]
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
theorem conclusion : AffineWireTree.Solves t3181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3181

namespace W113Vega13.C04.N3183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,69321,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3c500,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,24621,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,77681,0x1112010000111,[.raw 2 0x15f7fd5 12 0x1380136012c060134020304]⟩,⟨2,25553,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,98209,0x1112010001111,[.raw 2 0x15f7f55 12 0x1380136012c020308013402]⟩,⟨2,70491,0x1011010200110,[.raw 2 0x1d77fd7 44 0x1e1384b367d340196334b3102f72d062b012a01c82432220182160a1002ac0c03901b013301320131020308]⟩,⟨2,0x23dcd,0x111001020011,[.raw 2 0x357dff5 10 0x1350201380224020306]⟩,⟨2,0x32895,0x110101000210,[.raw 2 0x35ddff7 20 0x137013601340133012d0a013801330132020308]⟩,⟨2,8702,0x1001010200111,[.raw 2 0x1f77fd5 45 0x2ac3801af367d347d33039032019631062b012a01fa240a190a1701aa1601c80c03c21b01330131012d020308]⟩,⟨2,24492,0x100101211001,[.raw 2 0x37ddd7d 44 0x1330132013102030801e1384b367d340196334b3102f72d062b012a01c82432220182160a1002ac0c03901b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3183.length) := [(9915,0,0),(20362,0,1),(20587,0,2),(20269,0,3),(20259,0,4),(20457,0,5),(20152,0,6),(19907,0,7),(20052,0,8),(20284,0,9),(19940,0,10),(20507,0,11),(20442,0,12),(0x22a7b,0,13),(0x344e72,0,34),(0x24845,0,53),(0xbf3b4,0,54),(9892,1,1),(20414,1,2),(20350,1,3),(20229,1,4),(20356,1,5),(20324,1,6),(20419,1,7),(20459,1,8),(20290,1,9),(20220,1,10),(20571,1,11),(20338,1,12),(9951,2,2),(20353,2,3),(20562,2,4),(20214,2,5),(20409,2,6),(20313,2,7),(20480,2,8),(20308,2,9),(20438,2,10),(20224,2,11),(20296,2,12),(10150,3,3),(20275,3,4),(20284,3,5),(20269,3,6),(20334,3,7),(20259,3,8),(20301,3,9),(20359,3,10),(20313,3,11),(0x2d1649,3,12),(0x123d73,3,15),(0x87826,3,18),(0x74df4,3,22),(0x1f92f1,3,35),(0x904fd,3,37),(0x2a9d23,3,44),(0x26d4ce,3,45),(0x133ed2,3,51),(0x169739,3,54),(9997,4,4),(20315,4,5),(20495,4,6),(20272,4,7),(20324,4,8),(20318,4,9),(20396,4,10),(20208,4,11),(20213,4,12),(10078,5,5),(20343,5,6),(20539,5,7),(20360,5,8),(20348,5,9),(20380,5,10),(20140,5,11),(20386,5,12),(9954,6,6),(20397,6,7),(20135,6,8),(20214,6,9),(20127,6,10),(20591,6,11),(20274,6,12),(9884,7,7),(20152,7,8),(20343,7,9),(20163,7,10),(20334,7,11),(20359,7,12),(10058,8,8),(20255,8,9),(20180,8,10),(20434,8,11),(20269,8,12),(10149,9,9),(20326,9,10),(20351,9,11),(20290,9,12),(9967,10,10),(20450,10,11),(20606,10,12),(0x1fa22f,10,45),(0x22cf5b,10,51),(9931,11,11),(20329,11,12),(9987,12,12),(0x1d1b1,12,43),(0x112f35,12,50),(78966,13,13),(0x1d7d0,13,51),(0x18944,13,53),(0x1449a9,14,36),(0x3e96b,14,54),(0x3692b,15,55),(7987,18,43),(0x1bb9e,22,24),(16265,22,32),(15385,22,43),(0x5aa8a,22,48),(0x4e476,22,51),(0x378a8,22,52),(0xdae7a,22,55),(0x77e40,22,56),(92744,24,34),(0x45b4b,24,35),(0x5e263,29,35),(0x709c5,31,54),(0xaa966,32,36),(0x2681a,32,54),(0x1af77,32,55),(0x51310,33,35),(0x4bea4,33,54),(74054,34,48),(0x279d4f,34,51),(44437,35,43),(0x25d659,35,51),(0x770c2,35,53),(0x1a8046,36,40),(0x2dc1e7,36,51),(0x17bde1,36,52),(0xe6acc,36,53),(0x992b7,36,55),(0x238937,36,56),(23793,38,55),(30400,40,54),(2976,43,44),(0x20ff9,43,45),(34134,43,50),(3802,43,54),(0x16fb8c,44,45),(68370,44,53),(0x1c2c6f,45,46),(0x15345b,45,51),(0x5c2f9,46,54),(0x1c9fb,47,50),(0x9d35b,48,49),(0x7382b,49,52),(0x170421,49,55),(0x41595,50,53),(0x140877,51,54),(0x1c950c,51,55),(0x4e947,52,52),(0xb79fd,54,55),(0xdb20e,54,56),(0xac2fb,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(312,![5,33,-27,0,40,-9,-26,5,-7,-3,-11,-2,13]),(870,![11,-30,9,0,7,-1,-32,40,-2,-5,1,31,-9]),(1301,![3,11,-11,0,4,21,-8,-18,-11,-5,26,14,-40]),(1172,![40,3,-20,0,-3,-14,17,29,18,3,30,-26,-10]),(65737,![3,2,3,0,-2,0,-4,-2,-2,1,4,0,4])]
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
theorem conclusion : AffineWireTree.Solves t3183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3183

namespace W113Vega13.C04.N3184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4ea00,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2cf83,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x19da3,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,21300,0x201011000011,[.raw 2 0x3f75ff5 12 0x1320201330130012d020c08]⟩,⟨2,0x24441,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,61166,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,19866,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,3944,0x1110210001111,[.raw 2 0x15f7f55 21 0xa3605320a24021f02180216020f020d0f11013402]⟩,⟨2,0x207b4,0x110101001021,[.raw 2 0x35ddf7d 21 0x138020d2b0729012602ac230a1a78183c0d02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3184.length) := [(7904,0,0),(16100,0,1),(14996,0,2),(16399,0,3),(16219,0,4),(15602,0,5),(15871,0,6),(15005,0,7),(15159,0,8),(15857,0,9),(15213,0,10),(15735,0,11),(16474,0,12),(0x52ccd,0,45),(8060,1,1),(15442,1,2),(15163,1,3),(16189,1,4),(15546,1,5),(15497,1,6),(16211,1,7),(15789,1,8),(15661,1,9),(15663,1,10),(15261,1,11),(15742,1,12),(7967,2,2),(16229,2,3),(15420,2,4),(16105,2,5),(16163,2,6),(15018,2,7),(15167,2,8),(15509,2,9),(15509,2,10),(16024,2,11),(16031,2,12),(7503,3,3),(15149,3,4),(15269,3,5),(15415,3,6),(16605,3,7),(16828,3,8),(16068,3,9),(16222,3,10),(15667,3,11),(15162,3,12),(0x79804d,3,34),(0x62754,3,45),(0x37f0a1,3,52),(0x3820a4,3,54),(0x65f16,3,56),(8212,4,4),(15354,4,5),(15377,4,6),(16403,4,7),(15957,4,8),(15460,4,9),(15700,4,10),(15169,4,11),(15620,4,12),(0x81206,4,34),(0x39c65,4,36),(8119,5,5),(15458,5,6),(15812,5,7),(15712,5,8),(15823,5,9),(16148,5,10),(15643,5,11),(14849,5,12),(7982,6,6),(15591,6,7),(15846,6,8),(15789,6,9),(15431,6,10),(15691,6,11),(16046,6,12),(7892,7,7),(15307,7,8),(15077,7,9),(15754,7,10),(15859,7,11),(15661,7,12),(0x39435,7,36),(5902,7,45),(7675,8,8),(15521,8,9),(15614,8,10),(16143,8,11),(15999,8,12),(8142,9,9),(15576,9,10),(15915,9,11),(15919,9,12),(8086,10,10),(15944,10,11),(15011,10,12),(0x15b6af,10,56),(7980,11,11),(15416,11,12),(8374,12,12),(0x124e96,12,48),(36949,13,13),(17963,13,29),(90106,13,36),(80866,14,24),(12151,14,43),(0x49721,14,56),(0x2cf83,15,51),(0x19cdf,15,55),(0x71614,16,51),(0x5593c,18,51),(0x2d726,20,51),(0x986eb,22,24),(0x30b40,22,29),(30857,22,43),(94465,22,48),(0xd1294,22,51),(0x1af8c,22,53),(0x18aa9a,22,55),(0x2b1e9,23,51),(2616,24,42),(0xa2fc6,24,45),(0x594aa,24,49),(56849,24,55),(0xe1d71,24,56),(41203,25,34),(0xa6916,28,56),(0x827ef,29,45),(0x26af0,29,50),(0x883b3,31,45),(0x206fc,31,56),(14650,32,56),(0x2bc31,33,56),(0xd459f,34,40),(0x1f9c28,34,51),(0x77788,34,52),(0x8550a,34,53),(17725,36,40),(0x139305,36,49),(0x12ea1c,36,50),(0x2aec3,36,52),(0x5e6d2,36,53),(53023,37,43),(0x7d165,37,51),(23377,38,55),(0x5e834,40,45),(0x47635,40,56),(17270,41,51),(70,43,45),(0x1f08b,43,49),(20783,43,52),(49816,43,54),(30420,43,56),(0x10567e,45,50),(0x359b7,46,56),(0x1969eb,48,49),(0xfad4c,48,52),(0x5e5ea,48,54),(0x483a9,48,55),(0xe5f0f,49,52),(0x5d331,51,54),(0xc7d91,51,56),(0x89ce1,52,52),(0x1fdad9,54,55),(35361,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1102,![2,28,-27,-4,40,-1,-20,29,-1,-19,9,-17,-16]),(1147,![26,-10,22,-40,-14,-12,-8,27,29,10,8,-12,-13]),(2020,![24,13,-5,-11,14,-25,10,-7,-2,3,-27,-13,40]),(704,![21,-7,-34,40,-4,-26,-12,7,31,32,14,22,0]),(879,![27,9,-18,-18,2,31,-12,-32,-20,40,4,-12,-16]),(82439,![0,0,2,1,-1,1,-4,3,-2,2,-2,0,2])]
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
theorem conclusion : AffineWireTree.Solves t3184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3184

namespace W113Vega13.C04.N3185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3698abf9e9ffcfec6a34,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2198d70a8107a9ecd178,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x129bdbe1c78a57220910,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0x8ae6466873eca296956,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0x27ff05d854573720447c,0x1001010201110,[.raw 2 0x1f77f57 35 0x143514320f2f1e2d022b1e231e22021a0c180a1602123c0c3c034b1b01330131012c06]⟩,⟨2,0x3f5343cb2a26d2e57d0,0x1001010201111,[.raw 2 0x1f77f55 33 0x3a93503a932112b062a06273c1f02de1a03901601e6120dbd1301330131012d06]⟩,⟨2,0x551ec5bd2a0afe19896,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,0xceb5c9b07589e68aa7c,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013502]⟩,⟨2,0xc8c6ef79dd722c795c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x134020c04012e020304]⟩,⟨2,0x10679a01238cdf44380e,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,0x4dc6ad8d4ff9643e506,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013402]⟩,⟨2,0x6fc80bd1c93a1878a60,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x222ac3fd1e239e1746a,0x1101211000,[.raw 2 0x3f5dd7f 12 0x134020304012e0222020c06]⟩,⟨2,0xc8ec8ae55b4b5be840e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4b35e6d5064630a0ab4,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3185.length) := [(0x6a9f889d81b97dde060,0,41),(0x21edbbecd60f289dfd8,3,13),(0x69ff21fd281b85859c,3,23),(0x93508ef6e10108b5cef4,3,26),(0x48a2b8feba3d04f7891c,3,33),(0x124bbfc88e3c3a893448,3,38),(0xe0b12db8315c6a3d00c,3,41),(0x36ed0506a2683cc76e1c,7,22),(0x9ea667ee64275f54688,12,38),(0x16d12f2b8dde02c0b3f8,13,13),(0x12a36dcab66df7d2e24,13,14),(0xbaff33b2ffd30372c78,13,18),(0x1be9672dcc82b3cb2e,13,43),(0x14d2805923f22020440e,14,49),(0x38c3c4dd84ae6e4a1fb0,15,35),(0x109eabc918c99e013fd4,15,50),(0x199198fd84a454d8284,16,43),(0xbe3ce1fdc692fc0e48,16,46),(0xb0fd02d31c92cf76388,16,48),(0x38922ad5380a6292feb8,16,51),(0x30b0aaa1c481c9ffc84,18,33),(0x58edb9be7007109dc4c,18,47),(0x42e332508ab7566bbac,19,43),(0x1489a0793f2987d3f98,20,43),(0x19e16f285092c733e86a,20,53),(0xe28983bf978662f3950,22,24),(0x18edce1fc16092b982c,22,26),(0xd55b741b4a40e5de07c,22,29),(0x3ac50140f82fe8a08d20,22,34),(0x13fff3d2fdd24a2a7728,22,36),(0x39f555164943b1c69a98,22,46),(0x1116031641542ba2b18c,22,52),(0x13b5a544e727f42f5ac4,24,25),(0x4839fe697568a720b31c,24,34),(0x10302689cba48a54e6480,24,35),(0x197a6e79390238487d064,24,36),(0x1ff5c710a84f9820ed56,24,45),(0x98d6749a7241e957816,24,53),(0x26ce344cde354aa28054,26,35),(0xebc98079d533d84a510,27,45),(0xebeb98fb80739f68038,28,28),(0xced8a555a09aafd1bb8,28,29),(0x4f6fa8f48c4a0f16fa02,28,49),(0x22be74f47c937112064e,28,51),(0x35b0bfabcbf4c3fada4,29,32),(0x1cbf99148e010cdfd688,29,35),(0x101f456ae7fba75ec76,29,43),(0xfd919c2a4683ae090dc,29,50),(0xa3d03a970d10216cb4a,29,52),(0x1aa5ef60af283f07748a,30,51),(0x464985d362171511d09c,31,46),(0x11521241908e0a2dac50,31,48),(0x37509b346816584e973c,31,53),(0x1cc9cd9a4c5a260ea7d4,32,36),(0x25d5c74ea98841f4bb0c,32,46),(0x2c69a35ca877a7b06e74,32,49),(0xcb10bdd3eea9f628ef4,32,51),(0x5bc931e1c5c8d45f546,33,48),(0xb647b8e0671e4ca77fb0,34,48),(0x3d3fd3d6f405424726c,38,45),(0x1fdfca78615f8bd7ecc,38,50),(0x44133aedd6b72708757,38,53),(0x29ec030d4074c781b2,39,43),(0x10c9875846967a6787,41,43),(0x2418704d7b31206cec3,41,48),(0x5c990362478fbc5371b,41,50),(0x22e5ab37f9a16b5fea,42,43),(0x3f9b05024d9a3e9ea90,42,51),(0xd171446164103966c,43,43),(0x6c72c16eeeec86c5b04,43,45),(0x578c85c370c58811e9f,43,50),(0x2d1fabc9b1c372b89e9a,45,45),(0x29f129ff3966ca6b4a,46,46),(0x1469695fd466a3f5b200,47,47),(0x19b9b79c728664f8bfd6,48,49),(0x19b9b79c728664f8bfd6,49,51),(0x994ed7815dfad5f3affb,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3185

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3185 : AffineWireTree.Solves t3185 goal := N3185.conclusion
theorem solve3184 : AffineWireTree.Solves t3184 goal := N3184.conclusion
theorem solve3183 : AffineWireTree.Solves t3183 goal := N3183.conclusion
theorem solve3182 : AffineWireTree.Solves t3182 goal := AffineWireTree.combine t3182 l3182 goal solve3183 solve3184
theorem solve3181 : AffineWireTree.Solves t3181 goal := N3181.conclusion
theorem solve3180 : AffineWireTree.Solves t3180 goal := N3180.conclusion
theorem solve3179 : AffineWireTree.Solves t3179 goal := N3179.conclusion
theorem solve3178 : AffineWireTree.Solves t3178 goal := N3178.conclusion
theorem solve3177 : AffineWireTree.Solves t3177 goal := AffineWireTree.combine t3177 l3177 goal solve3178 solve3179
theorem solve3176 : AffineWireTree.Solves t3176 goal := AffineWireTree.combine t3176 l3176 goal solve3177 solve3180
theorem solve3175 : AffineWireTree.Solves t3175 goal := N3175.conclusion
theorem solve3174 : AffineWireTree.Solves t3174 goal := N3174.conclusion
theorem solve3173 : AffineWireTree.Solves t3173 goal := AffineWireTree.combine t3173 l3173 goal solve3174 solve3175
theorem solve3172 : AffineWireTree.Solves t3172 goal := AffineWireTree.combine t3172 l3172 goal solve3173 solve3176
theorem solve3171 : AffineWireTree.Solves t3171 goal := AffineWireTree.combine t3171 l3171 goal solve3172 solve3181
theorem solve3170 : AffineWireTree.Solves t3170 goal := AffineWireTree.combine t3170 l3170 goal solve3171 solve3182
theorem solve3169 : AffineWireTree.Solves t3169 goal := N3169.conclusion
theorem solve3168 : AffineWireTree.Solves t3168 goal := N3168.conclusion
theorem solve3167 : AffineWireTree.Solves t3167 goal := N3167.conclusion
theorem solve3166 : AffineWireTree.Solves t3166 goal := AffineWireTree.combine t3166 l3166 goal solve3167 solve3168
theorem solve3165 : AffineWireTree.Solves t3165 goal := N3165.conclusion
theorem solve3164 : AffineWireTree.Solves t3164 goal := N3164.conclusion
theorem solve3163 : AffineWireTree.Solves t3163 goal := N3163.conclusion
theorem solve3162 : AffineWireTree.Solves t3162 goal := AffineWireTree.combine t3162 l3162 goal solve3163 solve3164
theorem solve3161 : AffineWireTree.Solves t3161 goal := AffineWireTree.combine t3161 l3161 goal solve3162 solve3165
theorem solve3160 : AffineWireTree.Solves t3160 goal := N3160.conclusion
theorem solve3159 : AffineWireTree.Solves t3159 goal := AffineWireTree.combine t3159 l3159 goal solve3160 solve3161
theorem solve3158 : AffineWireTree.Solves t3158 goal := N3158.conclusion
theorem solve3157 : AffineWireTree.Solves t3157 goal := N3157.conclusion
theorem solve3156 : AffineWireTree.Solves t3156 goal := N3156.conclusion
theorem solve3155 : AffineWireTree.Solves t3155 goal := N3155.conclusion
theorem solve3154 : AffineWireTree.Solves t3154 goal := AffineWireTree.combine t3154 l3154 goal solve3155 solve3156
theorem solve3153 : AffineWireTree.Solves t3153 goal := AffineWireTree.combine t3153 l3153 goal solve3154 solve3157
theorem solve3152 : AffineWireTree.Solves t3152 goal := AffineWireTree.combine t3152 l3152 goal solve3153 solve3158
theorem solve3151 : AffineWireTree.Solves t3151 goal := AffineWireTree.combine t3151 l3151 goal solve3152 solve3159
theorem solve3150 : AffineWireTree.Solves t3150 goal := AffineWireTree.combine t3150 l3150 goal solve3151 solve3166
theorem solve3149 : AffineWireTree.Solves t3149 goal := AffineWireTree.combine t3149 l3149 goal solve3150 solve3169
theorem solve3148 : AffineWireTree.Solves t3148 goal := N3148.conclusion
theorem solve3147 : AffineWireTree.Solves t3147 goal := N3147.conclusion
theorem solve3146 : AffineWireTree.Solves t3146 goal := N3146.conclusion
theorem solve3145 : AffineWireTree.Solves t3145 goal := AffineWireTree.combine t3145 l3145 goal solve3146 solve3147
theorem solve3144 : AffineWireTree.Solves t3144 goal := N3144.conclusion
theorem solve3143 : AffineWireTree.Solves t3143 goal := AffineWireTree.combine t3143 l3143 goal solve3144 solve3145
theorem solve3142 : AffineWireTree.Solves t3142 goal := N3142.conclusion
theorem solve3141 : AffineWireTree.Solves t3141 goal := N3141.conclusion
theorem solve3140 : AffineWireTree.Solves t3140 goal := N3140.conclusion
theorem solve3139 : AffineWireTree.Solves t3139 goal := AffineWireTree.combine t3139 l3139 goal solve3140 solve3141
theorem solve3138 : AffineWireTree.Solves t3138 goal := N3138.conclusion
theorem solve3137 : AffineWireTree.Solves t3137 goal := AffineWireTree.combine t3137 l3137 goal solve3138 solve3139
theorem solve3136 : AffineWireTree.Solves t3136 goal := AffineWireTree.combine t3136 l3136 goal solve3137 solve3142
theorem solve3135 : AffineWireTree.Solves t3135 goal := AffineWireTree.combine t3135 l3135 goal solve3136 solve3143
theorem solve3134 : AffineWireTree.Solves t3134 goal := AffineWireTree.combine t3134 l3134 goal solve3135 solve3148
theorem solve3133 : AffineWireTree.Solves t3133 goal := AffineWireTree.combine t3133 l3133 goal solve3134 solve3149
theorem solve3132 : AffineWireTree.Solves t3132 goal := AffineWireTree.combine t3132 l3132 goal solve3133 solve3170
theorem solve3131 : AffineWireTree.Solves t3131 goal := AffineWireTree.combine t3131 l3131 goal solve3132 solve3185
theorem solve3130 : AffineWireTree.Solves t3130 goal := N3130.conclusion
theorem solve3129 : AffineWireTree.Solves t3129 goal := N3129.conclusion
theorem solve3128 : AffineWireTree.Solves t3128 goal := AffineWireTree.combine t3128 l3128 goal solve3129 solve3130
theorem solve3127 : AffineWireTree.Solves t3127 goal := N3127.conclusion
theorem solve3126 : AffineWireTree.Solves t3126 goal := N3126.conclusion
theorem solve3125 : AffineWireTree.Solves t3125 goal := N3125.conclusion
theorem solve3124 : AffineWireTree.Solves t3124 goal := AffineWireTree.combine t3124 l3124 goal solve3125 solve3126
theorem solve3123 : AffineWireTree.Solves t3123 goal := AffineWireTree.combine t3123 l3123 goal solve3124 solve3127
theorem solve3122 : AffineWireTree.Solves t3122 goal := N3122.conclusion
theorem solve3121 : AffineWireTree.Solves t3121 goal := N3121.conclusion
theorem solve3120 : AffineWireTree.Solves t3120 goal := AffineWireTree.combine t3120 l3120 goal solve3121 solve3122
theorem solve3119 : AffineWireTree.Solves t3119 goal := N3119.conclusion
theorem solve3118 : AffineWireTree.Solves t3118 goal := N3118.conclusion
theorem solve3117 : AffineWireTree.Solves t3117 goal := AffineWireTree.combine t3117 l3117 goal solve3118 solve3119
theorem solve3116 : AffineWireTree.Solves t3116 goal := N3116.conclusion
theorem solve3115 : AffineWireTree.Solves t3115 goal := AffineWireTree.combine t3115 l3115 goal solve3116 solve3117
theorem solve3114 : AffineWireTree.Solves t3114 goal := N3114.conclusion
theorem solve3113 : AffineWireTree.Solves t3113 goal := AffineWireTree.combine t3113 l3113 goal solve3114 solve3115
theorem solve3112 : AffineWireTree.Solves t3112 goal := AffineWireTree.combine t3112 l3112 goal solve3113 solve3120
theorem solve3111 : AffineWireTree.Solves t3111 goal := AffineWireTree.combine t3111 l3111 goal solve3112 solve3123
theorem solve3110 : AffineWireTree.Solves t3110 goal := AffineWireTree.combine t3110 l3110 goal solve3111 solve3128
theorem solve3109 : AffineWireTree.Solves t3109 goal := N3109.conclusion
theorem solve3108 : AffineWireTree.Solves t3108 goal := N3108.conclusion
theorem solve3107 : AffineWireTree.Solves t3107 goal := N3107.conclusion
theorem solve3106 : AffineWireTree.Solves t3106 goal := AffineWireTree.combine t3106 l3106 goal solve3107 solve3108
theorem solve3105 : AffineWireTree.Solves t3105 goal := N3105.conclusion
theorem solve3104 : AffineWireTree.Solves t3104 goal := N3104.conclusion
theorem solve3103 : AffineWireTree.Solves t3103 goal := AffineWireTree.combine t3103 l3103 goal solve3104 solve3105
theorem solve3102 : AffineWireTree.Solves t3102 goal := N3102.conclusion
theorem solve3101 : AffineWireTree.Solves t3101 goal := AffineWireTree.combine t3101 l3101 goal solve3102 solve3103
theorem solve3100 : AffineWireTree.Solves t3100 goal := N3100.conclusion
theorem solve3099 : AffineWireTree.Solves t3099 goal := AffineWireTree.combine t3099 l3099 goal solve3100 solve3101
theorem solve3098 : AffineWireTree.Solves t3098 goal := AffineWireTree.combine t3098 l3098 goal solve3099 solve3106
theorem solve3097 : AffineWireTree.Solves t3097 goal := AffineWireTree.combine t3097 l3097 goal solve3098 solve3109
theorem solve3096 : AffineWireTree.Solves t3096 goal := AffineWireTree.combine t3096 l3096 goal solve3097 solve3110
theorem solve3095 : AffineWireTree.Solves t3095 goal := AffineWireTree.combine t3095 l3095 goal solve3096 solve3131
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
    have v3094 : Valid t3094 x := by
      refine push_valid 38 t3004 ⟨negLinear l3004, true⟩ x v3004 ?_
      change 0 < evalLinear (negLinear l3004) x
      rw [evalLinear_neg, e3004]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e3094 : evalLinear l3094 x = signedMass w 5437 := eval_mask w 5437 l3094 (by decide +kernel)
    have v3095 : Valid t3095 x := by
      refine push_valid 38 t3094 ⟨l3094, false⟩ x v3094 ?_
      change 0 ≤ evalLinear l3094 x
      rw [e3094]
      exact hpos 5437 (by decide)
    exact solve3095 x (fun j => hw.nonneg _) (weights_mass w hw) v3095
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
