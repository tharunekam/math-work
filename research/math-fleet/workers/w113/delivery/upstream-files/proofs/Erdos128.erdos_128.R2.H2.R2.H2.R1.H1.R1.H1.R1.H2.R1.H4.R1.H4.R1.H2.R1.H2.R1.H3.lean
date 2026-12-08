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
def t3186 := AffineClosure.negative t3094 l3094
def l3186 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3187 := AffineClosure.positive t3186 l3186
def l3187 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3188 := AffineClosure.positive t3187 l3187
def l3188 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t3189 := AffineClosure.positive t3188 l3188
def l3189 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3190 := AffineClosure.positive t3189 l3189
def l3190 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3191 := AffineClosure.positive t3190 l3190
def l3191 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t3192 := AffineClosure.positive t3191 l3191
def l3192 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t3193 := AffineClosure.positive t3192 l3192
def t3194 := AffineClosure.negative t3192 l3192
def l3194 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3195 := AffineClosure.positive t3194 l3194
def t3196 := AffineClosure.negative t3194 l3194
def l3196 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3197 := AffineClosure.positive t3196 l3196
def t3198 := AffineClosure.negative t3196 l3196
def t3199 := AffineClosure.negative t3191 l3191
def t3200 := AffineClosure.negative t3190 l3190
def t3201 := AffineClosure.negative t3189 l3189
def l3201 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3202 := AffineClosure.positive t3201 l3201
def l3202 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3203 := AffineClosure.positive t3202 l3202
def t3204 := AffineClosure.negative t3202 l3202
def l3204 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3205 := AffineClosure.positive t3204 l3204
def t3206 := AffineClosure.negative t3204 l3204
def l3206 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t3207 := AffineClosure.positive t3206 l3206
def t3208 := AffineClosure.negative t3206 l3206
def l3208 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3209 := AffineClosure.positive t3208 l3208
def t3210 := AffineClosure.negative t3208 l3208
def l3210 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t3211 := AffineClosure.positive t3210 l3210
def t3212 := AffineClosure.negative t3210 l3210
def t3213 := AffineClosure.negative t3201 l3201
def t3214 := AffineClosure.negative t3188 l3188
def l3214 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3215 := AffineClosure.positive t3214 l3214
def l3215 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3216 := AffineClosure.positive t3215 l3215
def l3216 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t3217 := AffineClosure.positive t3216 l3216
def l3217 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3218 := AffineClosure.positive t3217 l3217
def t3219 := AffineClosure.negative t3217 l3217
def t3220 := AffineClosure.negative t3216 l3216
def l3220 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,-1]
def t3221 := AffineClosure.positive t3220 l3220
def l3221 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3222 := AffineClosure.positive t3221 l3221
def t3223 := AffineClosure.negative t3221 l3221
def t3224 := AffineClosure.negative t3220 l3220
def t3225 := AffineClosure.negative t3215 l3215
def l3225 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3226 := AffineClosure.positive t3225 l3225
def l3226 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3227 := AffineClosure.positive t3226 l3226
def t3228 := AffineClosure.negative t3226 l3226
def l3228 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3229 := AffineClosure.positive t3228 l3228
def l3229 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,1]
def t3230 := AffineClosure.positive t3229 l3229
def l3230 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t3231 := AffineClosure.positive t3230 l3230
def t3232 := AffineClosure.negative t3230 l3230
def t3233 := AffineClosure.negative t3229 l3229
def l3233 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3234 := AffineClosure.positive t3233 l3233
def t3235 := AffineClosure.negative t3233 l3233
def t3236 := AffineClosure.negative t3228 l3228
def t3237 := AffineClosure.negative t3225 l3225
def l3237 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3238 := AffineClosure.positive t3237 l3237
def t3239 := AffineClosure.negative t3237 l3237
def t3240 := AffineClosure.negative t3214 l3214
def l3240 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3241 := AffineClosure.positive t3240 l3240
def l3241 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t3242 := AffineClosure.positive t3241 l3241
def l3242 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t3243 := AffineClosure.positive t3242 l3242
def l3243 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3244 := AffineClosure.positive t3243 l3243
def t3245 := AffineClosure.negative t3243 l3243
def t3246 := AffineClosure.negative t3242 l3242
def t3247 := AffineClosure.negative t3241 l3241
def t3248 := AffineClosure.negative t3240 l3240
def t3249 := AffineClosure.negative t3187 l3187
def l3249 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3250 := AffineClosure.positive t3249 l3249
def t3251 := AffineClosure.negative t3249 l3249
def l3251 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3252 := AffineClosure.positive t3251 l3251
def l3252 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3253 := AffineClosure.positive t3252 l3252
def l3253 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t3254 := AffineClosure.positive t3253 l3253
def t3255 := AffineClosure.negative t3253 l3253
def t3256 := AffineClosure.negative t3252 l3252
def t3257 := AffineClosure.negative t3251 l3251
def t3258 := AffineClosure.negative t3186 l3186
def l3258 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t3259 := AffineClosure.positive t3258 l3258
def t3260 := AffineClosure.negative t3258 l3258
end W113Vega13.C04

namespace W113Vega13.C04.N3193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,46308,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x414a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,80410,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3e72b,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x2d411,0x110101010201,[.raw 2 0x35dddfd 25 0x139021435053428330f30142f012b181602120210460c4115]⟩,⟨2,44813,0x1110101010201,[.raw 2 0x15dddfd 31 0x139020c040f3a23350f343c330a2f052d022b14281e22021c18161e035a19]⟩,⟨2,49355,0x2010101110,[.raw 2 0x3ff7757 29 0xf3a23350f343c330a2f052d022b14281e22021c18161e035a19013602]⟩,⟨2,70543,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3193.length) := [(2962,0,0),(5847,0,1),(5908,0,2),(5480,0,3),(6181,0,4),(6253,0,5),(5971,0,6),(4808,0,7),(4991,0,8),(5021,0,9),(0x1b7e5d,0,10),(5488,0,11),(5557,0,12),(0x200d8,0,55),(0x17e8b0,0,57),(2440,1,1),(4843,1,2),(5898,1,3),(5738,1,4),(5782,1,5),(5778,1,6),(6019,1,7),(5788,1,8),(5784,1,9),(5829,1,10),(5981,1,11),(5892,1,12),(2472,2,2),(5897,2,3),(5885,2,4),(6015,2,5),(5907,2,6),(5708,2,7),(5893,2,8),(5841,2,9),(5990,2,10),(5528,2,11),(5856,2,12),(2799,3,3),(5494,3,4),(5452,3,5),(5461,3,6),(5712,3,7),(5551,3,8),(5535,3,9),(5485,3,10),(5716,3,11),(5534,3,12),(22585,3,15),(0xd3ecc,3,22),(0x23b3f,3,23),(0x19eb5,3,24),(0x5be7f,3,31),(0x97a97,3,44),(0x27c76d,3,45),(0x245956,3,54),(74314,3,56),(3302,4,4),(6696,4,5),(6222,4,6),(4369,4,7),(4677,4,8),(4625,4,9),(5428,4,10),(5503,4,11),(5574,4,12),(0x77f2c8,4,36),(0x112ba9,4,47),(3465,5,5),(6346,5,6),(4069,5,7),(4577,5,8),(4605,5,9),(5552,5,10),(5211,5,11),(5546,5,12),(3027,6,6),(4659,6,7),(5133,6,8),(5131,6,9),(5640,6,10),(5233,6,11),(5556,6,12),(0x409122,6,36),(3641,7,7),(6389,7,8),(6411,7,9),(5413,7,10),(6340,7,11),(5570,7,12),(3443,8,8),(6852,8,9),(6005,8,10),(4928,8,11),(5568,8,12),(3435,9,9),(6033,9,10),(4950,9,11),(5585,9,12),(2945,10,10),(4876,10,11),(5560,10,12),(0x44ffb,10,23),(0x6b4c3,10,50),(3578,11,11),(5583,11,12),(2769,12,12),(15371,12,14),(26187,12,24),(31984,12,39),(0x22748,12,43),(0x61540,12,51),(0xa6433,12,52),(0x8dd53,12,56),(69571,13,55),(70401,14,58),(0x9200a,20,36),(0x8a2e5,21,58),(37709,22,43),(42397,22,51),(0x96b50,22,52),(0x21564,22,58),(0x59498,24,34),(0x9c61e,24,35),(17612,24,43),(0x5f10f,24,47),(82659,24,49),(0x8362e,24,51),(0x5506f,24,58),(27153,26,58),(0x2a540,27,58),(66053,29,36),(6995,29,43),(0x550ca,29,47),(0x29f8d,29,49),(4161,29,53),(0x58e2c,30,58),(0x1a59a,31,58),(71017,32,36),(0xc4045,33,36),(40077,34,43),(0x573f7,34,47),(0x222812,34,53),(0x6fc98,34,58),(0x4066f,35,54),(0x1c40e6,35,55),(0x1aaed9,36,40),(0x1f338,36,43),(0x43247b,36,52),(0x1b4864,36,53),(0x36368,36,56),(0x123585,36,57),(113,43,43),(281,43,47),(0x18949,43,51),(9915,43,54),(82565,43,58),(0x2aa28,47,47),(0x13a80a,47,48),(0x5540b,47,53),(0xbe127,48,55),(0xa54b9,50,57),(0x12542d,51,56),(0x3968b,51,58),(0x32b68,52,55),(0x2241b,53,55),(0x4a0fa,53,58),(72355,55,57),(0x880d3,56,56),(0xa4c48,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94187,![2,-2,2,0,-3,-1,4,1,-1,-1,0,0,0]),(935,![20,-2,2,-2,33,39,21,-40,-32,-32,-4,-3,0]),(1275,![1,-4,7,-4,0,7,8,-17,19,19,18,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t3193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3193

namespace W113Vega13.C04.N3195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,11015,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2e566,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,21413,0x1110101021001,[.raw 2 0x15ddf7d 36 0x13b0201af3801fa3503c23432337d317d2d192c122b032904d822641d3219140d04f11b]⟩,⟨2,50665,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x21c61,0x110101010201,[.raw 2 0x35dddfd 25 0x139020f35053428331430142f012b021718160210460c4115]⟩,⟨2,0x1b5b1,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,0x21d13,0x100100111200,[.raw 2 0x37df57f 8 0x130020138020c04]⟩,⟨2,50104,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x2b1e0,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380222020c060131020304]⟩,⟨2,81258,0x1001010201110,[.raw 2 0x1f77f57 31 0xf35053428331430142f012b021718160210460c4115013b01380131022208]⟩,⟨2,30238,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3195.length) := [(2921,0,0),(6832,0,1),(6098,0,2),(5645,0,3),(6244,0,4),(5486,0,5),(5087,0,6),(6043,0,7),(5864,0,8),(5809,0,9),(5542,0,10),(5722,0,11),(5888,0,12),(3053,1,1),(4906,1,2),(5581,1,3),(7218,1,4),(5428,1,5),(4917,1,6),(6315,1,7),(5780,1,8),(6005,1,9),(5594,1,10),(5788,1,11),(6056,1,12),(2972,2,2),(6083,2,3),(5508,2,4),(6285,2,5),(6848,2,6),(5529,2,7),(5702,2,8),(5807,2,9),(6176,2,10),(5954,2,11),(5712,2,12),(3037,3,3),(5457,3,4),(6090,3,5),(6363,3,6),(5746,3,7),(5973,3,8),(5844,3,9),(6085,3,10),(5985,3,11),(5871,3,12),(3534,4,4),(5095,4,5),(4290,4,6),(6379,4,7),(5949,4,8),(5896,4,9),(5388,4,10),(5718,4,11),(6056,4,12),(3137,5,5),(6706,5,6),(5640,5,7),(5912,5,8),(5893,5,9),(6166,5,10),(5996,5,11),(5798,5,12),(3741,6,6),(5297,6,7),(5835,6,8),(5812,6,9),(6337,6,10),(5995,6,11),(5685,6,12),(3106,7,7),(5982,7,8),(5981,7,9),(5773,7,10),(5891,7,11),(6037,7,12),(3017,8,8),(5951,8,9),(5926,8,10),(5963,8,11),(5997,8,12),(2972,9,9),(5895,9,10),(5918,9,11),(5950,9,12),(3025,10,10),(5940,10,11),(5860,10,12),(0x91232,10,40),(0x7362d,10,49),(2966,11,11),(5938,11,12),(2984,12,12),(0x2d4a3,12,34),(0x3383c,12,43),(0x159ed1,12,59),(0x24c6a,13,22),(0x26e02,13,51),(0x813b4,14,51),(0x158ef0,15,36),(0x454a5,15,59),(89609,16,59),(572,17,51),(0x5b951,19,59),(0x9b684,20,36),(18715,20,43),(0x6202b,20,51),(0x7c064,22,22),(0x6d2ca,22,24),(0x13d9b7,22,36),(10014,22,43),(0xa4bc6,22,45),(0x5f667,22,54),(28640,22,56),(0x7d613,22,57),(52210,24,25),(0x21b84f,24,34),(43205,24,40),(18390,24,43),(0xdbef7,24,47),(0x635a4,24,49),(0x1156af,24,51),(0x32ec6,24,53),(0x9e869,24,59),(44892,25,29),(53322,26,51),(0x3fb10,26,59),(0x375ea,27,36),(0xcd176,28,36),(46235,29,29),(0xd4326,29,36),(51996,29,40),(67358,29,49),(0x2f9ba,29,50),(0x4ad59,29,51),(0x4a6df,29,56),(33150,29,58),(53403,29,59),(91375,33,36),(0x2716d,33,51),(0x28031a,34,34),(0x23503,34,43),(0x1bd747,34,47),(21359,34,49),(0x164d9e,34,58),(0x260c8,34,59),(40911,36,38),(97602,36,43),(0x2c3b67,36,52),(0xabf6e,36,53),(0x406a37,36,56),(981,39,43),(0x3e960,40,54),(0x1c9cc,40,58),(4659,41,59),(107,43,43),(5117,43,48),(21179,43,51),(0x97ec8,45,55),(0x1d23a,48,51),(0x2bef8,49,49),(46114,50,59),(0x2f031,51,52),(0x21a43,51,55),(0x97bbd,53,54),(85566,53,55),(0x706af,54,59),(0x37eb2,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44895,![2,2,-2,-1,4,-2,-4,2,0,0,-1,0,1]),(622,![17,24,-24,-10,38,-19,-40,16,3,3,-11,-2,7]),(0x1c725,![1,1,-1,-2,0,1,2,-2,0,0,-4,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t3195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3195

namespace W113Vega13.C04.N3197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,47286,0x100100111200,[.raw 2 0x37df57f 8 0x130020138020c04]⟩,⟨2,0x3a0dd,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x22d30,0x1001010100120,[.raw 2 0x1f777df 14 0x13b020c04013c0224020a020308]⟩,⟨2,30115,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020c04013002]⟩,⟨2,0x1ab86,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13b020c04013702240223020a08]⟩,⟨2,9034,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,20824,0x1000110121100,[.raw 2 0x1fd775f 10 0x134022404013c020a04]⟩,⟨2,51728,0x110101010021,[.raw 2 0x35dddfd 29 0x13c0224020a060f35053428331430142f012b021718160210460c4115]⟩,⟨2,75376,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,76466,0x101001020011,[.raw 2 0x377dff5 10 0x13c0201340224020a06]⟩,⟨2,63757,0x111001020011,[.raw 2 0x357dff5 10 0x13c020a040134022404]⟩,⟨2,73138,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,39409,0x100101211001,[.raw 2 0x37ddd7d 14 0x1370224022306013b020c020a06]⟩,⟨2,22991,0x110101211001,[.raw 2 0x35ddd7d 14 0x13702240223020a08013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3197.length) := [(9745,0,0),(17683,0,1),(18188,0,2),(0x3348ff,0,3),(18801,0,4),(18104,0,5),(19226,0,6),(17952,0,7),(18440,0,8),(18451,0,9),(19282,0,10),(18854,0,11),(18490,0,12),(0xbfefe,0,53),(9119,1,1),(20501,1,2),(18260,1,3),(17116,1,4),(18537,1,5),(19087,1,6),(18237,1,7),(17839,1,8),(17910,1,9),(18367,1,10),(18301,1,11),(17987,1,12),(9020,2,2),(18179,2,3),(19011,2,4),(17933,2,5),(16928,2,6),(18538,2,7),(18455,2,8),(18567,2,9),(17834,2,10),(17450,2,11),(18172,2,12),(9397,3,3),(0x1b7a22,3,4),(18769,3,5),(18229,3,6),(18823,3,7),(18547,3,8),(18534,3,9),(0x106709,3,10),(18061,3,11),(0x54dbe5,3,12),(32406,3,15),(0x3f999,3,35),(0x10c9d6,3,48),(0x61d7c,3,52),(0x1ea53a,3,54),(0x1bca3e,3,55),(0x6e6d6,3,57),(8979,4,4),(18530,4,5),(19675,4,6),(17961,4,7),(18301,4,8),(18207,4,9),(19085,4,10),(18989,4,11),(18398,4,12),(9261,5,5),(17948,5,6),(18767,5,7),(18522,5,8),(18482,5,9),(18046,5,10),(18304,5,11),(18482,5,12),(8781,6,6),(18452,6,7),(18704,6,8),(18691,6,9),(18428,6,10),(18432,6,11),(18688,6,12),(9114,7,7),(18369,7,8),(18361,7,9),(18080,7,10),(18562,7,11),(18518,7,12),(9193,8,8),(18323,8,9),(18460,8,10),(18786,8,11),(18553,8,12),(9145,9,9),(18447,9,10),(18807,9,11),(18504,9,12),(9371,10,10),(18872,10,11),(18646,10,12),(77067,10,44),(0x23040,10,45),(0x21cc73,10,51),(0x2a6b0,10,55),(0x2e8b1,10,56),(8974,11,11),(18323,11,12),(9170,12,12),(0x6a6a1,12,22),(0xf3059,12,34),(47144,12,43),(0x18fd4,12,47),(0x14db44,12,58),(0x735ab,14,36),(9006,18,53),(36219,22,22),(11269,22,43),(0x20b66,22,45),(27897,22,46),(0x20d74,22,51),(0x4004b,22,52),(0x77538,22,53),(0x52202,22,56),(0x24af6,22,58),(1918,23,23),(0xca7a5,24,35),(0x79e9d,24,36),(0x20261,24,49),(0x1ef4a,24,51),(0x460b0,26,36),(0xb1c17,27,36),(3043,28,58),(69617,29,36),(578,29,51),(66917,29,58),(0xaf77e,33,36),(0x1db079,34,47),(0x1e1aa,34,58),(46988,35,43),(27338,35,53),(0xbac36,35,55),(0x4e3e4,35,57),(53732,36,38),(56584,36,43),(0x254486,36,52),(0xe2ddd,36,55),(0x1d97c,36,56),(0x1af924,36,57),(14,43,43),(26381,43,50),(55867,43,51),(0x116236,45,55),(11384,45,56),(0x1b2af,46,46),(0x77c6b,47,47),(0x2b95b,47,58),(0xe500e,49,53),(66799,50,53),(0x896c1,51,57),(0x138fd9,51,58),(0x79a45,54,58),(0xe8898,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1579,![5,-20,0,4,11,-12,-6,40,-7,-7,-1,15,2]),(690,![8,35,-40,-1,32,-10,-36,8,10,10,-9,-14,3]),(590,![6,16,13,13,2,-7,-16,-21,-15,-15,-21,40,18]),(0x293d2,![1,-3,0,-1,2,4,-1,-1,0,0,-2,-1,0]),(2468,![40,-7,-7,-24,20,-17,18,-18,0,0,27,14,2]),(26688,![0,1,1,-2,-1,1,-1,1,-1,-1,2,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t3197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3197

namespace W113Vega13.C04.N3198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x475d7056e9ebb8e9864d20,0x1010210101100,[.raw 2 0x1df775f 11 0x13c021937012b01291907]⟩,⟨2,0x187973ebc6ef71b47d5816,0x1010120101100,[.raw 2 0x1ddf75f 34 0x13c0201963702c53505a33201af31062b01260a213c20461d018c1a02840d07e817]⟩,⟨2,0x15e8d96b3987b5bbfbec74,0x100100111200,[.raw 2 0x37df57f 8 0x130020138020c04]⟩,⟨2,0x3e142f8022faab5b7fdd68,0x100100121100,[.raw 2 0x37df75f 8 0x13002013a020a04]⟩,⟨2,0x8ed76adcc5beda86bf802c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x5e92a7b9f244fb95e5e76c,0x110101010201,[.raw 2 0x35dddfd 29 0x139020f3c0a3419330a2f012b0a22041a0816041202100a0c0a032d19]⟩,⟨2,0xedc6eedeab14e8b5e232a,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b020c040137020a04]⟩,⟨2,0x235b8e9f10fdfd9489f9ca,0x1001010201111,[.raw 2 0x1f77f55 31 0x3a93c03a932112b012a01270a1f01c81a01b41601b412079d130131020a04]⟩,⟨2,0x16eafcf711ff77385395e2,0x2010101110,[.raw 2 0x3ff7757 8 0x13b020304013602]⟩,⟨2,0x1fbfa2dc723013632f19b8,0x110120100100,[.raw 2 0x35df7df 14 0x13c01390133022208013a020304]⟩,⟨2,0x64c476d7df36eefe1de1ee,0x101201010011,[.raw 2 0x377ddf5 11 0x1937012b01291907013c02]⟩,⟨2,0x1a9de11a965f860a8476d4,0x11012000111,[.raw 2 0x3d77fd5 10 0x138020131020c020306]⟩,⟨2,0x2317765ff2ab3e0bba45b2,0x1011012000111,[.raw 2 0x1d77fd5 10 0x138020c040131020304]⟩,⟨2,0x538f632983af55a51e242,0x101021010010,[.raw 2 0x377ddf7 31 0x1e3514343c3314310530052f012b02200a1d021a180d28035519013c020004]⟩,⟨2,0x69c78a5ff1f6bd681d1ee,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xe5c684636c7bdca1358e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x113beb4c0e0bf142c70da4,0x1010120101101,[.raw 2 0x1ddf75d 31 0x13c0200041e3514343c3314310530052f012b02200a1d021a180d28035519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3198.length) := [(0xf93edd096c0f30e94042f0,12,13),(0xd3db18835df3f04f79090,13,13),(0xdd54ab9e5dbd93266c4f70,13,50),(0x13379a3214d0133d1472a78,13,55),(0xabc1797143070c3e17e8e,13,58),(0xb7f3806a6a82c17a4760ac,15,36),(0x269a34210edb9ae320a192,15,60),(0x1d59826dbc3b906348d4e,16,43),(0x84d3b7f6b9de945e6a8d7a,16,55),(0x2bcf1c0d76981af3972c,16,57),(0x4125f122793bd5692b67cc,18,18),(0x1f1c2a23e353f31075eef0,18,43),(0x13d7f8301fa383ca26b7ac,18,52),(0xe18ad72f93dca1db85d2a,18,58),(0x12eb631a7c2a1d95230a1c,19,55),(0x1153e18536669ec6d02b90,20,51),(0x681099fe767d344ccdee90,21,36),(0x1b47d4994d24bd1ab0deec,22,23),(0x68cc1a7ef768e06f48bd58,22,24),(0x26ea14bff6034c875adec8,22,31),(0x60cb1a1e2fd2acbad569c,22,43),(0xfb892728088b5d03eff434,22,51),(0x325af771ea6c10ac1592d0,22,53),(0x23f08b0f473b8358df2750,22,55),(0x464d26f815490771e2960c,23,34),(0xed50bd2c7256c5ec59137c,23,35),(0x1ba3e4d3f8a3ed371cde08,24,34),(0x551255231b74ac9bad386c,24,35),(0xe27d50fd80824f34dadb3c,24,49),(0x1857928f03a33addf2b584,24,51),(0xc90c0b05c9a47220871e0,26,36),(0x34797cfbb92d7ebd844d62,26,55),(0x669d3b42edce992fdfcb2,28,43),(0x2d8e90fb13a4ed435cf806,28,49),(0x49dc6d93a454c0c727918a,28,53),(0x5ee6439402a22bac983e4e,28,55),(0x3ffc16254e9e0e5ef268d8,29,29),(0xf29bf33a6f2839bdf288de,29,40),(0x449dea0b5b2c17d0a9730,29,43),(0xa13f7e669662fcf40c33c4,29,51),(0x24cf1bc210fe3723cbb5f2,29,56),(0x4e7f112f540b2933a60738,30,60),(0x69675ae7bf81cb1647f4d8,32,49),(0x6267e3e5157b0c41f8f2c0,32,55),(0x23a62020cff8270546d904,33,33),(0x963431256ba2cb479c08fa,33,46),(0x4390c2165777c2d16a5fda,34,43),(0x53795215eb68bffc335744,34,53),(0xcac0c1074b24fe1e94ef4,35,57),(0x353a73a165d851b9afeda8,36,38),(0xa563651d6d8a1e355268a,36,41),(0x5d1dcf34aaa5a4bd6b9b4,36,42),(0x1fa968c91063665ee1bfa3,38,51),(0x2f553459809e5a3e97f954,38,60),(0x842d778e383b0e38657d,39,43),(0x19ab4faebe43a79f4ce43b,39,55),(0x13466e46114272b85830f9,39,60),(0x15686fe383530990809f0f3,40,40),(0x197f317edf605f35b20f693,40,49),(0x4bee9fced91bbe0b7826ae,40,59),(0xa38503772a2743233925f,41,55),(0x10ca36738c5768401dd2c,42,43),(0x58cb8903f7253fd6db734,42,60),(0x25cee0c3b63ec1760cc2e,43,43),(0x3274b13517818203a44c9,43,49),(0x45272e59b5e98ec5425a3a,43,51),(0x3bd4f280eb631521ff79af,43,60),(0x743b1ecc72f387b7900430,46,46),(0xec345ace031413fa5ea906,46,57),(0x10bbadb8bb31b3cee6ddd,47,51),(0x8e34e64178c3a29e1e0c18,48,48),(0x969d715544f82762e2b79e,48,49),(0x4ffe045f5477aefae61834,49,49),(0x1785450fffb36c596b2e56,49,57),(0x5fcaf3aa35778689433426,51,54)]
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
theorem conclusion : AffineWireTree.Solves t3198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3198

namespace W113Vega13.C04.N3199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,80237,0x100100211100,[.raw 2 0x37dfd5f 14 0x13002013901380136022402230a]⟩,⟨2,50043,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x282cf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,51111,0x1011012000111,[.raw 2 0x1d77fd5 10 0x138020c040131020304]⟩,⟨2,0x22175,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,13391,0x110101010120,[.raw 2 0x35ddddf 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110139020004]⟩,⟨2,22940,0x110101010121,[.raw 2 0x35ddddd 31 0x2ac36019635193001962e112b0c2901822132200a1501fa0004d815013902]⟩,⟨2,0x1da8b,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380222020c060131020304]⟩,⟨2,94064,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013502]⟩,⟨2,83093,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201390136013506]⟩,⟨2,29801,0x1011012001111,[.raw 2 0x1d77f55 10 0x138020c020306013102]⟩,⟨2,0x1e221,0x1001010201110,[.raw 2 0x1f77f57 30 0x3c23903c234122b062a07273c1f0a1a3c163c12079d130131020a020006]⟩,⟨2,26217,0x1112101010001,[.raw 2 0x15dddfd 10 0x1360201390138013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3199.length) := [(6185,0,0),(12816,0,1),(12789,0,2),(12809,0,3),(14021,0,4),(12721,0,5),(12875,0,6),(11761,0,7),(12586,0,8),(12574,0,9),(12082,0,10),(12631,0,11),(12783,0,12),(0x941f8,0,22),(0x68137,0,24),(0x57405d,0,54),(0x49c0c,0,56),(0x3124eb,0,57),(6543,1,1),(13160,1,2),(12336,1,3),(13108,1,4),(13064,1,5),(12575,1,6),(12386,1,7),(12637,1,8),(12803,1,9),(12528,1,10),(12353,1,11),(13090,1,12),(6443,2,2),(12196,2,3),(11667,2,4),(12392,2,5),(13134,2,6),(13002,2,7),(12824,2,8),(12891,2,9),(12905,2,10),(13410,2,11),(12189,2,12),(6346,3,3),(12919,3,4),(12401,3,5),(12935,3,6),(13034,3,7),(13036,3,8),(13013,3,9),(12755,3,10),(13088,3,11),(12141,3,12),(0x100944,3,22),(0x11cd1d,3,34),(0x10249b,3,49),(86226,3,56),(6714,4,4),(12921,4,5),(12907,4,6),(13560,4,7),(12499,4,8),(12422,4,9),(13730,4,10),(11361,4,11),(13424,4,12),(5731,5,5),(13328,5,6),(12632,5,7),(13085,5,8),(13076,5,9),(12290,5,10),(13394,5,11),(11818,5,12),(5890,6,6),(13243,6,7),(12778,6,8),(12721,6,9),(13005,6,10),(11972,6,11),(13110,6,12),(5593,7,7),(12657,7,8),(12629,7,9),(11639,7,10),(13697,7,11),(12801,7,12),(1540,7,43),(6302,8,8),(12537,8,9),(12936,8,10),(12723,8,11),(13069,8,12),(6266,9,9),(12895,9,10),(12666,9,11),(13033,9,12),(5853,10,10),(13377,10,11),(12472,10,12),(0x5c32c,10,14),(0x4c15f,10,24),(0x5f4a1,10,31),(0x8d135,10,51),(91749,10,52),(0x1a910,10,53),(0x5b36d,10,56),(6406,11,11),(12795,11,12),(5582,12,12),(32299,12,29),(0xa1981,12,34),(0x6f0d6,12,40),(0xdb637,12,49),(95719,13,22),(5740,13,43),(0x58b5a,13,54),(0x1c69f,13,57),(31533,14,43),(0x36809,15,36),(9215,16,43),(4676,20,43),(0xba1d6,21,36),(0xc4f94,22,36),(5736,22,43),(0x4b06f,22,46),(0x7320c,22,53),(0x31277,22,57),(0x2d69d,23,57),(0x6e0c9,24,36),(32896,24,40),(8389,24,43),(0x19bfe,24,54),(0x3f324,24,57),(58164,25,54),(0x3b996,25,57),(0x1089fb,29,36),(0x1f274,29,55),(17502,32,32),(0x3dbfd,32,36),(0x81191,33,36),(0x1a30e,36,43),(0x31a9db,36,48),(0x2f3094,36,52),(0x2ef481,36,53),(0x1cd0c8,36,54),(0x742ef,36,56),(1166,42,43),(2306,43,45),(23896,43,50),(15116,43,54),(0x1e9aa,43,57),(75983,45,51),(0x58973,45,55),(0x634cc,49,55),(0x9ff80,51,55),(0x12fcaa,52,57),(0x11b873,53,54),(0x461ae,53,55),(0x163b2f,53,57),(0x255b86,54,57),(14117,55,56),(0x5c2f6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(907,![7,15,-11,4,40,-22,-27,20,-7,-7,3,0,4]),(1557,![6,-4,12,18,-19,-17,6,16,-17,-17,2,40,9]),(51155,![1,1,-2,-2,-2,-1,1,3,0,0,2,0,-4]),(2117,![11,13,-18,-16,-19,-13,11,26,3,3,20,-3,-40]),(334,![19,3,12,13,-31,40,-31,37,-13,-13,39,-40,33]),(702,![18,17,-12,-2,40,-4,2,-5,-8,-8,0,-29,13]),(78,![20,-2,3,-17,2,-22,-32,40,26,26,1,-16,-22]),(1612,![34,31,-15,7,-36,-40,30,23,-9,-9,19,15,24])]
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
theorem conclusion : AffineWireTree.Solves t3199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3199

namespace W113Vega13.C04.N3200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2e7fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x22d7a,0x1200100111100,[.raw 2 0x1fdf55f 21 0x2838012b082008180212020f080e28002d11012c02]⟩,⟨2,0x308fb,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x216da,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,7718,0x1010120111100,[.raw 2 0x1ddf55f 10 0x135020c020a06013202]⟩,⟨2,17266,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,2514,0x100101210001,[.raw 2 0x37dddfd 27 0x1310200040534192f192d012b0220161602140210080f020d3c15]⟩,⟨2,39113,0x101021000011,[.raw 2 0x377dff5 10 0x132020135020c020a06]⟩,⟨2,13359,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013502]⟩,⟨2,0x25dc8,0x1001010201110,[.raw 2 0x1f77f57 29 0x196380196340196330c2b07270a1a3c17781603db110131020a020006]⟩,⟨2,95951,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3200.length) := [(2779,0,0),(3041,0,1),(3270,0,2),(0x909dd,0,3),(2738,0,4),(2784,0,5),(4625,0,6),(3604,0,7),(3939,0,8),(3852,0,9),(3536,0,10),(3908,0,11),(2399,0,12),(0x17bc4c,0,47),(0x455662,0,56),(2137,1,1),(3687,1,2),(3220,1,3),(3550,1,4),(2943,1,5),(4465,1,6),(3773,1,7),(3535,1,8),(3489,1,9),(3443,1,10),(2706,1,11),(4614,1,12),(2082,2,2),(3601,2,3),(2720,2,4),(3804,2,5),(2777,2,6),(3399,2,7),(3486,2,8),(3475,2,9),(3477,2,10),(4177,2,11),(2832,2,12),(0x34df77,2,36),(1909,3,3),(3085,3,4),(3677,3,5),(3205,3,6),(3138,3,7),(3438,3,8),(3425,3,9),(0x1d3df6,3,10),(4280,3,11),(0xf7a75,3,12),(0x34449,3,21),(66374,3,54),(2617,4,4),(3742,4,5),(3245,4,6),(3761,4,7),(4077,4,8),(4053,4,9),(3575,4,10),(1651,4,11),(3952,4,12),(2647,5,5),(1619,5,6),(1477,5,7),(3664,5,8),(3673,5,9),(3521,5,10),(4167,5,11),(3366,5,12),(1670,6,6),(3877,6,7),(3037,6,8),(3049,6,9),(3543,6,10),(4947,6,11),(5060,6,12),(3531,7,7),(3260,7,8),(3295,7,9),(3481,7,10),(2903,7,11),(2317,7,12),(2241,8,8),(4460,8,9),(3480,8,10),(2255,8,11),(1996,8,12),(2251,9,9),(3511,9,10),(2269,9,11),(2031,9,12),(1774,10,10),(3430,10,11),(3476,10,12),(0x88799,10,22),(0x78710,10,31),(95258,10,32),(65138,10,38),(300,10,39),(0xa0ad5,10,51),(0x3ea280,10,56),(2699,11,11),(3792,11,12),(4166,12,12),(0xd73a4,12,56),(0x318ff,13,22),(97167,14,22),(13943,14,43),(4130,15,43),(19820,16,43),(29375,21,22),(44980,21,36),(15677,21,43),(56696,21,55),(90525,22,22),(0x22663,22,23),(0x4cca4,22,24),(0x21f26,22,31),(0x2363a,22,36),(7534,22,38),(39451,22,43),(0xfeaab,22,53),(0x858af,22,54),(15623,24,25),(95831,24,29),(0x3321b,24,35),(6676,24,43),(0xd6a01,24,49),(0x29c2e,24,51),(40959,25,55),(0x79164,27,36),(79065,29,54),(73937,31,36),(0x5b374,33,36),(5883,35,43),(0xdb604,35,56),(4543,36,38),(0xab87e,36,40),(0x90f4c,36,46),(0x319117,36,48),(0x20172c,36,52),(0x2c8bb3,36,53),(0x18968c,36,54),(840,39,43),(21359,40,47),(563,42,43),(242,43,43),(75791,43,51),(88371,43,56),(0x83b29,45,53),(0x203f98,47,56),(0x71d7d,49,55),(0xd6963,51,54),(0x9b91c,51,55),(0x15868d,52,56),(54259,53,54),(0x8a26c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47136,![0,3,-4,-1,4,-2,-3,1,2,2,0,-3,0]),(133,![1,33,-36,-12,40,-16,-30,5,20,20,0,-34,-3]),(622,![16,5,-4,-2,-6,-32,-28,15,-4,-4,2,40,7]),(229,![5,-18,15,16,-28,11,-8,-4,8,8,0,23,-40]),(6681,![0,1,-2,-2,1,3,-1,-3,3,3,0,-4,-2]),(1353,![7,-21,16,-1,-12,40,-6,-35,7,7,0,1,-27]),(1250,![16,-18,15,5,-26,-14,-4,30,-15,-15,0,40,-26]),(13,![39,12,-8,-4,7,-25,-3,8,27,27,0,-24,-40]),(34994,![2,0,1,1,-3,-1,3,-2,-2,-2,0,4,4]),(95,![24,4,5,7,-32,-11,28,-23,-18,-18,0,40,37]),(46,![14,-17,9,-16,-31,-3,-36,9,13,13,0,40,-31]),(549,![7,7,-4,-9,-4,-29,14,40,-3,-3,0,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3200

namespace W113Vega13.C04.N3203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2bcdffc77a3635289d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1d2c48c969c154a3ae,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x1ab819b04ed13a75958,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x1af9ee328e72e50c78,0x1001120111000,[.raw 2 0x1f5f57f 12 0x1390134012d022408012e02]⟩,⟨2,0xeb980fcaf58bf1420a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1641348cb8e4d6f3840,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1939193719341933012b012a320d01390131012e020a02030a]⟩,⟨2,0x10f0c66b67b28917bb6,0x1001010200111,[.raw 2 0x1f77fd5 23 0x3239193719341932192e012b012a320f0131020a020306]⟩,⟨2,0x28cc6b8c6d72eaf78c,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5390537052e0a22021d021802160215020e0f130131020304]⟩,⟨2,0x2d753c5dba8ab8ab7e,0x1001120110000,[.raw 2 0x1f5f5ff 16 0x13901370136013501330a012e020304]⟩,⟨2,0x87f606d316b17a6f6e,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012c022404]⟩,⟨2,0x10c82c7a6b51d526c2,0x1001010200011,[.raw 2 0x1f77ff5 28 0x1390137013206012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x1cc5db838de5a628e0,0x1001010101020,[.raw 2 0x1f7777f 36 0x139013701330203087d3902ac36019635193002932e112b0c2901822132200a1504d815]⟩,⟨2,0x1bfb9d4d74b14ef0ac,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1390219371931322d032b0326019624141f141b0a0d019613]⟩,⟨2,0x9c528dee34dbb08620,0x1001100211001,[.raw 2 0x1f5fd7d 34 0x1390202f7374b3502f73306872e132b062a162910260af82301b42001dc1e0def17]⟩,⟨2,0x14ac25e575a9ec7689a,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201390134012d022408]⟩,⟨2,0xbff998d4b320c0cce,0x101021000011,[.raw 2 0x377dff5 10 0x1320201340224020a06]⟩,⟨2,0x193720135930b2f338,0x1201011000011,[.raw 2 0x1f75ff5 10 0x132020c040130020a04]⟩,⟨2,0x2305eb968fd1b6fcad6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0xf206680c515b3eca,0x100101210001,[.raw 2 0x37dddfd 29 0x1390131012e060534192f192d012b0220161602140210080f020d3c15]⟩,⟨2,0x41798f1b6c9afc01ea,0x110101211001,[.raw 2 0x35ddd7d 25 0x1390131012e020a02030a1939193719341933012b012a320d]⟩,⟨2,0x10ad314b246df676242,0x100101010121,[.raw 2 0x37ddddd 33 0x5390a36053205310a300a2e012b0a2402210417020d141701390137012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3203.length) := [(0x1467470932070d9b020,3,13),(0x12227e7120c4c4314a48,3,26),(0x29477c680d4aec9a67a,3,38),(0x4be432c80ea8ac27fcc,12,13),(0x8a77fc177dd25ae2d2c,12,33),(0x48983308c4080940a,12,43),(0x2ac7a6c44e6be427820,13,13),(0x2637ed263f93778972c,13,51),(0x107ba112954217ce36e,13,57),(0xa5c5d444cc8c4cf3a0,14,14),(0x3012064e827938b4dc8,14,51),(0x10cb63988d8cf9b4fb4,15,55),(0x82f31e36d935f803d4,16,33),(0x259f8de3f8f17657b6,16,43),(0x3e10b904743c4e8c310,17,57),(0x43a1a46eb3c9dabd38,18,43),(0x43c6ce9dd9ae2dba0,19,43),(0x6b7c170389eca48648,20,33),(0x47524466cb66be54936,21,45),(0x10cb63988d8cf9b4fb4,21,55),(0x5a2559cd60009eec644,23,45),(0x1174a846f0ffd395a1a8,24,36),(0x30105edf27f3859c51c,24,49),(0x60a53e8578f45def454,24,55),(0x1c3970db749ad378b2,25,43),(0x4d11906451fa29dd40,25,45),(0xa648b73a7086ffdecba,25,57),(0x98f992643a7e647ce74,26,36),(0x4066b1716305c444ce0,26,51),(0x6e58ccb3ecb8362c84e,26,55),(0x99817aeef0af7acd5ba,26,57),(0x180d14d2a091dc3d020,27,36),(0xb64c73c4e826f69e20,27,55),(0x58e1673479255aafcd4,28,36),(0x25aa925d9c01d0a1f8,29,29),(0x166951eb1c74e33ecc,29,43),(0x1475fcb891f06ec0992,29,47),(0x3f249a9515e71c27f4,29,49),(0x2d2dfac8ad70c891ffa,29,51),(0x73688f6a132dbf2db7e,29,53),(0x10cb63988d8cf9b4fb4,31,55),(0x2755fe38df3a1e6a9f0,32,32),(0x8ff037af4e4621c54,32,36),(0x709446c157a6b69b6c4,32,49),(0x67febb06c1bb91fef74,33,36),(0x2d9479fbd9b3906c7a,33,57),(0x1d224d587f40481774,36,38),(0x339f4edfd2baad560e,36,41),(0x13ca0af883040cc2e6,36,43),(0x17255d26489152e8fd,38,50),(0x11794ffb5cdc2fdcef4,38,51),(0x12826c57d39388bf0fc,38,55),(0x193d92260b40e7fe3e3,38,57),(0x278ddefda9a8d43f7,39,43),(0x40b26766b09698b865,39,46),(0x126053e9635c0ec30,41,53),(0x3df0414ae65feda387,41,57),(0x111c83a4ee5c189656,42,46),(0x30b9dc7644ba59a14,43,43),(0x177f48954ad8972d8a,43,47),(0xefbf511c392a921555,43,51),(0xb4124e0ecf115662a2,43,55),(0x231a340dce0250b72b,43,57),(0x32c190aff06915c923b,53,53),(0x41b9d03f76010fe8c88,53,55)]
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
theorem conclusion : AffineWireTree.Solves t3203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3203

namespace W113Vega13.C04.N3205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,68293,0x1210010001111,[.raw 2 0x1df7f55 31 0x13a024b38323632347d3301c831022b022a3222141d321c14180a1502ac19]⟩,⟨2,0x47a9d,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1380137013206013a01310128020a08]⟩,⟨2,0x237a4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1a52e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,18931,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13a0138013106012c02]⟩,⟨2,10532,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5370a22021d021802160215020e0a000f110131020304]⟩,⟨2,90520,0x1110020001111,[.raw 2 0x15fff55 14 0x13a02013701360135013301280a]⟩,⟨2,6018,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,4633,0x110101211001,[.raw 2 0x35ddd7d 16 0x13a01310128020a0801380137013206]⟩,⟨2,0x29bd3,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,14122,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,19447,0x100101211001,[.raw 2 0x37ddd7d 34 0x13a013101280632386437193619344b2d012b012a32220a1d0a1814160a1501af19]⟩,⟨2,10365,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012c022404]⟩,⟨2,4129,0x101101011021,[.raw 2 0x375dd7d 33 0x233a23352d33032b0421021f321d041a021810172212021001a00301821b013702]⟩,⟨2,35374,0x101101211001,[.raw 2 0x375dd7d 28 0x28352832012b0321031e231c031b061a031320120311018717013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3205.length) := [(22022,0,0),(42915,0,1),(43224,0,2),(43397,0,3),(42349,0,4),(42851,0,5),(42312,0,6),(43027,0,7),(42363,0,8),(42330,0,9),(42524,0,10),(43108,0,11),(42891,0,12),(0x2ace75,0,36),(21272,1,1),(42715,1,2),(42670,1,3),(42350,1,4),(42740,1,5),(43127,1,6),(43402,1,7),(43085,1,8),(43084,1,9),(43453,1,10),(42685,1,11),(41842,1,12),(21270,2,2),(42594,2,3),(43048,2,4),(43070,2,5),(42675,2,6),(42310,2,7),(42730,2,8),(42745,2,9),(42407,2,10),(43140,2,11),(43886,2,12),(21479,3,3),(42888,3,4),(42748,3,5),(42542,3,6),(43072,3,7),(42760,3,8),(42827,3,9),(42754,3,10),(42787,3,11),(42962,3,12),(0x13dd57,3,24),(0x6239d,3,51),(0x27b4f4,3,52),(0x3f745e,3,54),(0x49038e,3,56),(21509,4,4),(43337,4,5),(42726,4,6),(41762,4,7),(42502,4,8),(42502,4,9),(42706,4,10),(43344,4,11),(43330,4,12),(21543,5,5),(42223,5,6),(41972,5,7),(42585,5,8),(42593,5,9),(42542,5,10),(43046,5,11),(43454,5,12),(21473,6,6),(43678,6,7),(43191,6,8),(43267,6,9),(43278,6,10),(42005,6,11),(41622,6,12),(22200,7,7),(42898,7,8),(42859,7,9),(42634,7,10),(42255,7,11),(42144,7,12),(21343,8,8),(42754,8,9),(42631,8,10),(42679,8,11),(42788,8,12),(21332,9,9),(42540,9,10),(42732,9,11),(42805,9,12),(20904,10,10),(42764,10,11),(43972,10,12),(0x427338,10,36),(0x8cc48,10,45),(0xe497c,10,49),(0x137fc6,10,51),(0x1b1e5f,10,55),(21451,11,11),(43079,11,12),(0x18c3e0,12,12),(79646,12,43),(94828,15,58),(15678,16,43),(38233,16,58),(7873,20,43),(0x2650a,21,58),(0x29f54,22,24),(5000,22,25),(0x387b7,22,29),(14469,22,34),(0x2f982,22,36),(0x24c89,22,51),(62931,22,53),(0x6f430,22,55),(0x30089,22,58),(0x3ed64,23,55),(3605,24,24),(68221,24,25),(0x4127f,24,29),(0x1718f8,24,36),(1255,24,43),(0x19282,24,53),(0x9dbb3,24,55),(48187,25,54),(1177,29,43),(0x304c2,29,54),(95825,31,55),(0xbac00,32,36),(17992,32,48),(5577,34,43),(0x28d76,35,58),(81894,36,43),(0x27ea94,36,46),(0x140742,36,48),(0x851d8,36,52),(0x372e1,36,53),(10211,38,58),(0x3cd42,40,51),(0x2a56a,40,54),(0x102d98,40,55),(9,42,43),(1575,43,43),(12887,43,49),(0x1a95f,43,51),(37266,43,54),(0x1963e,43,55),(0x7ff42,48,56),(0x59da7,49,54),(0x11e4dd,49,56),(0x28fbc,51,52),(0x5e572,51,58),(0x129845,52,55),(96049,52,58),(0x32c77,53,55),(0x102d38,54,55),(46939,55,58),(0xcb80c,57,58),(0x90f72,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![7,26,-26,-6,40,-19,-24,21,1,3,-10,-20,8]),(279,![2,17,-16,7,-19,-6,27,1,-11,-14,-34,9,40]),(0x18d5c,![1,2,-2,-2,2,-1,-1,0,1,1,-3,-2,4]),(1300,![8,22,-20,-18,23,-14,-10,2,10,10,-25,-18,40]),(1029,![2,-16,17,-1,24,22,-27,-40,-6,-6,2,16,17]),(574,![40,3,5,15,-13,0,-10,11,-11,-11,-9,9,8])]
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
theorem conclusion : AffineWireTree.Solves t3205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3205

namespace W113Vega13.C04.N3207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4af17,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,78237,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,44071,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,66298,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012e020c04]⟩,⟨2,3170,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,27184,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013902]⟩,⟨2,24082,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x2c3e0,0x1001010200110,[.raw 2 0x1f77fd7 18 0x1380137013206013b0131012e020302000a]⟩,⟨2,57490,0x1001010201110,[.raw 2 0x1f77f57 33 0x23370a342d33052f022b0e18021714161012041046035f17013b0131012e020008]⟩,⟨2,23954,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012e020304]⟩,⟨2,14872,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013a020304]⟩,⟨2,20031,0x110021000110,[.raw 2 0x35fdfd7 14 0x13902013b01350132020c02000a]⟩,⟨2,99357,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e02013b01350132020c08]⟩,⟨2,16299,0x1211011000010,[.raw 2 0x1d75ff7 10 0x12d020c040130020004]⟩,⟨2,1261,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,35512,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3207.length) := [(15568,0,0),(32169,0,1),(32115,0,2),(31223,0,3),(31039,0,4),(31302,0,5),(31350,0,6),(31289,0,7),(31265,0,8),(31300,0,9),(31316,0,10),(31338,0,11),(31321,0,12),(0x9fa40,0,23),(0x110bb3,0,24),(15371,1,1),(29621,1,2),(31853,1,3),(32189,1,4),(31188,1,5),(31621,1,6),(31775,1,7),(31829,1,8),(31892,1,9),(31711,1,10),(30917,1,11),(31129,1,12),(15597,2,2),(31823,2,3),(32738,2,4),(31877,2,5),(31180,2,6),(31144,2,7),(31152,2,8),(31107,2,9),(31398,2,10),(32120,2,11),(31922,2,12),(0x7ee000,2,36),(15663,3,3),(31140,3,4),(31411,3,5),(31393,3,6),(31398,3,7),(31442,3,8),(31371,3,9),(31396,3,10),(31398,3,11),(31406,3,12),(16198,3,14),(0xc6764,3,15),(0x20cfa,3,17),(0xff916,3,24),(0x44af9,3,25),(0x9fb09,3,26),(68241,3,38),(0x31f09,3,49),(0x994a2,3,54),(15556,4,4),(31431,4,5),(31162,4,6),(31106,4,7),(31078,4,8),(31059,4,9),(31050,4,10),(31456,4,11),(31440,4,12),(15920,5,5),(31439,5,6),(31375,5,7),(31307,5,8),(31300,5,9),(30959,5,10),(31659,5,11),(31787,5,12),(15817,6,6),(31602,6,7),(31584,6,8),(31613,6,9),(31446,6,10),(31346,6,11),(31428,6,12),(15810,7,7),(31638,7,8),(31657,7,9),(31470,7,10),(31204,7,11),(31320,7,12),(15853,8,8),(31659,8,9),(31550,8,10),(31158,8,11),(31256,8,12),(15840,9,9),(31549,9,10),(31153,9,11),(31275,9,12),(16394,10,10),(31846,10,11),(31186,10,12),(16150,11,11),(31816,11,12),(15891,12,12),(0x533da,12,13),(47282,12,33),(0x18ddc,12,43),(0x87dee,13,50),(144,13,51),(0x340fe,15,36),(0x33137,15,59),(12026,16,43),(21612,18,43),(0x43053,18,59),(28023,22,43),(0x94083,22,48),(0x4fafb,22,53),(28844,23,35),(39891,23,55),(0x2fc04,24,36),(3233,24,43),(78681,24,49),(0x4b7f9,24,50),(0xc4aa0,24,55),(42940,25,25),(2437,25,43),(0xa0f4f,25,59),(0x64dc2,26,36),(11875,26,43),(0x3475f,26,59),(91922,31,48),(0x91ad2,33,36),(12412,36,41),(0x1c6f0e,36,48),(0x152c24,36,52),(0xac8c2,36,53),(0xf2177,36,54),(0x1ba8a,36,59),(25,39,43),(0x787ba,40,48),(57014,40,49),(5130,40,53),(459,42,43),(76,43,43),(0x1c9e8,43,51),(61376,43,55),(0x9b6c4,48,48),(0x1a8322,48,58),(69522,48,59),(0x10db9a,49,53),(0x12d163,50,52),(0x1d32a4,50,53),(0xe12ae,50,54),(0x3474d,51,53),(0xef299,51,54),(0xfe3e7,52,59),(0x14ef33,53,55),(0x1a3e6c,53,59),(0x12e477,54,55),(0x11ae14,54,59),(0x6211a,55,59),(0x928a9,56,59),(49713,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54097,![0,2,-1,0,4,-3,-3,2,0,0,-1,1,2]),(423,![0,16,-10,0,40,-29,-27,24,-3,-3,-9,10,19]),(2059,![0,0,6,0,-2,-13,-5,-4,-2,-2,40,17,-6]),(1548,![0,35,-40,0,-17,-22,10,16,20,20,13,-33,-25])]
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
theorem conclusion : AffineWireTree.Solves t3207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3207

namespace W113Vega13.C04.N3209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x18b02,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,12461,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,17284,0x1001010100120,[.raw 2 0x1f777df 18 0x1380137013206013c0224020a020302000a]⟩,⟨2,0x25340,0x1001010101120,[.raw 2 0x1f7775f 33 0x23370a342d33052f022b0e18021714161012041046035f17013c0224020a020008]⟩,⟨2,70561,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13801370132060131020a0203020008]⟩,⟨2,90919,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012e020c04]⟩,⟨2,11613,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩,⟨2,0x1d19e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,8673,0x110101010021,[.raw 2 0x35dddfd 33 0x13c0224020a02000823370a342d33052f022b0e18021714161012041046035f17]⟩,⟨2,34431,0x110101011021,[.raw 2 0x35ddd7d 18 0x13c0224020a020302000a01380137013206]⟩,⟨2,3326,0x110012001111,[.raw 2 0x35f7f55 10 0x12e020304013a020c04]⟩,⟨2,25759,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012e020304]⟩,⟨2,44368,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013a020304]⟩,⟨2,55496,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x1bdd8,0x101001020011,[.raw 2 0x377dff5 12 0x13c02000401340224020a06]⟩,⟨2,52444,0x111001020011,[.raw 2 0x357dff5 12 0x13c020a0200060135020c04]⟩,⟨2,43098,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13a0200040137020b020306]⟩,⟨2,42727,0x1000110121100,[.raw 2 0x1fd775f 12 0x135020c04013c020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3209.length) := [(5197,0,0),(10384,0,1),(10336,0,2),(0xa15a5,0,3),(10409,0,4),(10547,0,5),(10483,0,6),(10583,0,7),(10485,0,8),(10482,0,9),(10509,0,10),(10346,0,11),(0x13d15a,0,12),(0x69ec9,0,13),(0x3ef63,0,22),(0x134d7d,0,24),(0x4fd6a,0,31),(0xe136d,0,36),(9859,0,43),(0xe957f,0,50),(0xa5bcc,0,51),(0x3bafcd,0,54),(4459,1,1),(10250,1,2),(10381,1,3),(10837,1,4),(11317,1,5),(10464,1,6),(11682,1,7),(10401,1,8),(10376,1,9),(10203,1,10),(10277,1,11),(10142,1,12),(4724,2,2),(10374,2,3),(10161,2,4),(11180,2,5),(10720,2,6),(10814,2,7),(10836,2,8),(10800,2,9),(10595,2,10),(9651,2,11),(10015,2,12),(5173,3,3),(10394,3,4),(10382,3,5),(10596,3,6),(10656,3,7),(10479,3,8),(10518,3,9),(10668,3,10),(10339,3,11),(0x43a922,3,12),(0x4842a,3,18),(0x8b90f,3,22),(0xe367b,3,24),(0x7a0bc,3,34),(0xa267e,3,36),(0x1ab077,3,48),(0xd17e6,3,54),(5110,4,4),(10236,4,5),(10643,4,6),(10299,4,7),(10620,4,8),(10633,4,9),(10854,4,10),(10186,4,11),(10337,4,12),(4353,5,5),(10830,5,6),(10208,5,7),(10495,5,8),(10442,5,9),(11640,5,10),(10765,5,11),(10478,5,12),(5011,6,6),(10030,6,7),(10195,6,8),(10217,6,9),(9705,6,10),(10865,6,11),(10813,6,12),(4616,7,7),(10303,7,8),(10307,7,9),(9927,7,10),(10815,7,11),(11004,7,12),(5121,8,8),(10276,8,9),(10104,8,10),(10783,8,11),(10623,8,12),(5132,9,9),(10109,9,10),(10827,9,11),(10667,9,12),(4436,10,10),(10936,10,11),(10991,10,12),(0x6a926,10,59),(4864,11,11),(9967,11,12),(5036,12,12),(25266,12,22),(3709,12,23),(38025,12,24),(53631,12,43),(0xe98a8,12,52),(0xb7c23,12,54),(0x22296,13,50),(0x222ba,13,54),(0x79cb0,14,55),(0x2b8b5,15,36),(69188,15,59),(0x2b2b0,18,58),(0x107c7d,22,35),(32173,22,52),(0x5f9f3,22,53),(0x36322,22,55),(0x34fff,22,60),(17771,23,23),(0x2d93e,23,60),(0x5d083,24,35),(0x78bfd,24,55),(0x1ff33,31,55),(0x1f474,31,59),(0x20e7f,32,36),(0x423bc,32,48),(70118,33,51),(27739,34,43),(0xc0214,34,58),(95474,36,43),(0x199eec,36,46),(0x77f9a,36,48),(0x1fc112,36,52),(0x150fe4,36,53),(0x26a651,36,54),(0x53c77,36,59),(81189,43,50),(44835,43,55),(5257,43,60),(0xd261f,48,55),(0xddd08,49,56),(0x51169,51,52),(91177,51,53),(0x89503,51,55),(0x18d5c2,54,55),(0xfaec4,54,60),(0x5ae68,55,56),(0x3ddf9,57,59),(0x2612f,58,58),(0x8aa63,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20612,![0,2,-3,0,4,-2,-3,3,0,0,-1,-1,0]),(777,![1,-37,40,-2,18,-24,-1,35,-14,-14,10,24,0]),(1989,![1,27,9,-1,-11,-40,12,-8,5,5,33,-1,-3]),(581,![6,27,31,9,7,-8,-23,-40,-14,-14,-32,32,28])]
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
theorem conclusion : AffineWireTree.Solves t3209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3209

namespace W113Vega13.C04.N3211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a3f8dd841c8996b676e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1ddc02e644c875cadb8,0x100100211100,[.raw 2 0x37dfd5f 12 0x130020137012c0128020c08]⟩,⟨2,0x8ab220a55b909f7a182,0x1001010200110,[.raw 2 0x1f77fd7 37 0x1e3d053805370a360f342833022b1e22061902180a1608120a0c411b0131020a0203020008]⟩,⟨2,0x217ea6f984365447fef6,0x1001010201110,[.raw 2 0x1f77f57 31 0x23370a342d33052f022b0e18021714161012041046035f170131020a020006]⟩,⟨2,0x144fd5971e86cd82526a,0x1010210100100,[.raw 2 0x1df77df 28 0x13d021e331432012b32240a21021f201d0c1a0a1816120196036917]⟩,⟨2,0xcb63d906c3fc13edd36,0x1010210101100,[.raw 2 0x1df775f 28 0x13d02030419354132032b322406212e1d101806131e120a0d019b15]⟩,⟨2,0xd9c37f1c1964aa3fa0,0x1010210101101,[.raw 2 0x1df775d 27 0x13c021e330f30142f012b1424101d04180212020f040d0a0c3217]⟩,⟨2,0x9d450a5a89a4ee1860,0x1110010201110,[.raw 2 0x15f7f57 12 0x137020b020306013a020004]⟩,⟨2,0x112141b1bfcc8efc06ee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x2262a6ffa85d326d476,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1340224020006012d02]⟩,⟨2,0x4088649e301ed1d30ae,0x1002100111101,[.raw 2 0x1fdf55d 8 0x138020004012d02]⟩,⟨2,0xbff4c3fe3ed227d9d14,0x1101210001,[.raw 2 0x3f5ddfd 12 0x13a0200040137020b020306]⟩,⟨2,0x87131c761cae4cdb8,0x1010010201110,[.raw 2 0x1df7f57 32 0x1370203043c3b5a3a3c361e323730012a01294622161c0a1a0c123c0001af19]⟩,⟨2,0x9be849c1726e1c254fe,0x110012000110,[.raw 2 0x35f7fd7 8 0x139020128020c04]⟩,⟨2,0xd17ccd181711181d118,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x26dc89d5d0b238fa7a8,0x101001210011,[.raw 2 0x377ddf5 27 0xf320f31012b2823041d081c061a04130212040d2d15013d020304]⟩,⟨2,0x5672847a83685c00a40,0x101201010011,[.raw 2 0x377ddf5 28 0x19354132032b322406212e1d101806131e120a0d019b15013d020304]⟩,⟨2,0xc7ad2afb8debff07584,0x101021010011,[.raw 2 0x377ddf5 21 0x53a05350f3205300221021a060d140f013d020304]⟩,⟨2,0x353b676fde88409e70c,0x1011011200011,[.raw 2 0x1d75ff5 12 0x137012c0128020c08013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3211.length) := [(0x635e8377807edbb23d3c,3,15),(0xb6da26740598890229f4,3,24),(0xb9e08a85492d86dd958,3,27),(0x9ed6800875c6d940092,3,38),(0x2eb02b8056477028760,3,41),(0x1b51f63445ba0fe78dc0,12,18),(0x6fa963a2424cb672a844,12,25),(0x2cfea1118fd3d5e99852,12,52),(0x6e64b32b7cd4fdbc89e,13,51),(0x35f13f5c99ba54c2342,16,43),(0x1923db70ed557b30cc5c,18,18),(0x8c1315f9dbb39bca31c,18,43),(0x188a9a9c0f20ae1cd1fa,18,48),(0x50799c66448d5be746a,18,49),(0x11d9126f4ee6f5a74fda,21,51),(0x197ed80acc5e5ccb07f8,22,36),(0x4547e8f4154d87d2452,22,43),(0x440f58e3722979e45d0,22,50),(0x54014cef4920954659c,22,51),(0x19cb234f7ebe2911eb7c,22,53),(0x12a144a14658c3d0b78,24,25),(0x80bac9eceebb71376ff0,24,34),(0x5d80eb403dc23fa68364,24,36),(0x1a153e97e877534da4be,24,49),(0xb7f57ee4478211ce4cbc,24,55),(0x49106fc089104748f98,25,26),(0x10ecd3381557d4a1e434,25,50),(0x239d06750cf3b37a194,25,52),(0x14c8cbd2f2e72e3e0ec,28,43),(0xc6fbefc45d4ade11db6,28,48),(0xc8a46bb5acb0bcf3edc,29,29),(0xfd4a78e68322b36c8da,29,40),(0x1b5635f550bc718f550,29,43),(0x1d777e963fe7a09ab0ca,29,51),(0x256cc477d4492a41252e,29,53),(0x12f7a1ab47b1a8fbe34,31,43),(0x1e808f71cf44da14c114,31,60),(0x2069d60ff8c2b8970e44,31,61),(0x3fcf44e88e759001e50c,32,36),(0x5c0a35cf508b2d04208,32,48),(0x2e8952bf58b55d121b2,32,50),(0x14947b33d96b18a30a02,32,59),(0x1c6d37eb5b2726361dc0,32,60),(0x40d02f58093d9e197d28,34,52),(0x1a4f1260f5797f280454,34,53),(0x537af260ddb213d6ad3e,35,48),(0xa8f3d26a8336825c6e6,36,40),(0xe7f8cc17fd9a04e79c6,36,43),(0xe20970b5f85ca983a5ca,36,52),(0x9596ddb0820c5cf4a506,36,56),(0x219ffd2aabfa7f265ca,38,51),(0x1a085a7bb7f475462a,39,43),(0x6cbc6519b96efabd1044,40,40),(0x49efd476fd1188dcc3b1,40,58),(0x90392f91b09483ddbd,43,43),(0x108bd20b9b44b12336f,43,45),(0xdb34d08bd197f65f033,43,51),(0x3827fae38150eec50db,43,55),(0x2d58c8cd36ef7357ed7d,46,59),(0xcd2d119be128773f24ff,48,49),(0x2d523ac648011d27633e,48,60),(0x121f5e80cd7f8789e042,49,56),(0x20bdec1553c43d09e36,49,60),(0x28b653e35512f062d220,50,52),(0x1716653e6f22a6e1fb46,50,53),(0x1459d947d0be3e1651,51,52),(0x4720512ad2df6a4456b,51,58),(0x184272bcba156c4a9b86,54,57),(0x31a5515c09f6a702986b,55,59),(0x3203af47e4efdd122067,57,59),(0x27e329a2a1e347aacbc7,58,58),(0x60c5a56d68efc5577c89,59,60),(0x4d9f0f818f6b556e7413,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3211

namespace W113Vega13.C04.N3212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb940e9f4b963d27ef6,0x1001010100120,[.raw 2 0x1f777df 14 0x1380137013206013d0224020a06]⟩,⟨2,0x17f1d53e50da1480f72,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x3b15246eadbc6bf09e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x8411fb8b55ed538a5a,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1380137013206013d013c0131020a08]⟩,⟨2,0x2c3ed767852bc13d1e,0x1001010201110,[.raw 2 0x1f77f57 31 0x23370a342d33052f022b0e18021714161012041046035f170131020a020006]⟩,⟨2,0xe750d8c404c6808f6,0x1010110100120,[.raw 2 0x1dd77df 28 0x323c029337042b032a042902260390241e1d1e18321403c215013d02]⟩,⟨2,0x7af7cac1ea60f81a0e,0x110121100,[.raw 2 0x3fd775f 10 0x13502013d0137013606]⟩,⟨2,0x3864d758d77cc08994,0x101001021011,[.raw 2 0x377df75 10 0x13d0201370136013506]⟩,⟨2,0x130b7067945879973c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x1bce4ea010031ef52e,0x1111001020011,[.raw 2 0x157dff5 10 0x13d0137013606013502]⟩,⟨2,0x2c714151b5166283ca,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xaa6a202df5e94b6334,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013a020304]⟩,⟨2,0x9beb7292abb74d9c70,0x101021010010,[.raw 2 0x377ddf7 29 0x1af3d01963a01af3502c533072b012901263c0f01820d03f413013c02]⟩,⟨2,0x53f5e62b0b8eb270ec,0x101201010010,[.raw 2 0x377ddf7 30 0x143d503314310530282f032b2824301d101806120e0f320c018c19013c02]⟩,⟨2,0x2077381bb3a4ae7a64,0x1101211000,[.raw 2 0x3f5dd7f 21 0x13a020304013d013c013b023701360222020b020f]⟩,⟨2,0x22ca4ce8dfdc9066e6,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020137020b04]⟩,⟨2,0x3c578ef7386230e0c6,0x1110010201111,[.raw 2 0x15f7f55 12 0x13d013c0137020b08013a02]⟩,⟨2,0x2d3662c021d1c953e8,0x201001011011,[.raw 2 0x3f7dd75 14 0x13d02013c01370136013301300a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3212.length) := [(0x915d02db5f0fec3f8e,0,55),(0x1db0b29fc8315b1f9e4,3,15),(0x43219079eba151a2b0,3,24),(0x562588b4a6ec9d81684,3,29),(0x28d5d268ea64162c1e,3,38),(0xfc90a9c20df3edd304,3,43),(0x7939321b5926342520c,3,48),(0x3aadbd62541f5510ac4,12,18),(0x1a5e90047192eabc114,12,23),(0x13639c27c2e88e3bff0,12,25),(0x13e8aa429481be95f98,12,43),(0x75311c98c3043a569c,12,61),(0x2d434606aac9ff349c,13,13),(0xb3d4ae4b4e3c2fb48c,13,54),(0x5520505cd3c7fc85290,14,36),(0x1a805fead6a8a9c9ffa,14,55),(0x4ee760c1769f90ab6,16,43),(0x267f1c8ff5a8525afe,18,43),(0x79ddb8e54d28fac13c,18,47),(0x1c0d9566ca6335843e,21,51),(0x1962b2baad4e538e54,22,22),(0x9d48c05c46ee607b78,22,34),(0x2567b98c9b576562ea,22,55),(0x12798ead1ced50a7c34,22,58),(0x1d6bef61affb9ac544,23,24),(0x122e04e310ac4510c0,23,34),(0x22240bed159a337e0fa,23,51),(0x300bbe5177a07cf7aa0,24,36),(0x210ccefb475ae41b0c,24,51),(0x4e24f4f63736ad30b3c,24,55),(0x2166e58ce05d6833176,24,60),(0x378cdd14e9aa8176fea,24,61),(0x90b0a160f61ba86402,27,51),(0x40c77e71237c863070,29,29),(0x1357dbf6e98b90cc11c,29,51),(0x4afaae9ec624b2715c,32,32),(0x13a5d8bce42a059c808,32,60),(0x28516f48ec5c8842bb4,33,51),(0x92a00fd7c1ce467aa8,33,54),(0x90199beec31020dfde,34,43),(0x10ad12638add3d18bc2,34,53),(0x36eaf95e4e7a890544e,34,58),(0x4e956efc4386ad49d10,35,48),(0x25814ebbd0927abc8c,36,43),(0x88eeaa265e5c7a00cee,36,54),(0x154a3e59729217dfbac,36,61),(0x1676bde4493b48d857,38,51),(0x2d08a4adc7636c4032,40,51),(0x16a3c80ad1f565583d,42,60),(0x908afe02c472d1b4c,43,43),(0xa00ec5dcbdaec98246,43,45),(0x603daa47dd6334d750,43,49),(0x1e3517fdf8ab1f918d,43,50),(0x3924f8c88cdb7c3c96,43,51),(0x30e8e98887500ee0b2,43,54),(0xb853040d959291e3d0,43,60),(0x229be0f502fb2da338,45,45),(0x7f8e226c6ffdaeb302,47,56),(0x99b8f9d5cc29fb6d100,48,49),(0x24bd0ba9c707afd7e50,48,55),(0x274ab77e21c356a4e88,48,60),(0x1ab820f652684dee1dc,49,52),(0x1087e50bd029a545137,49,56),(0x18943cbd48194e121c3,49,60),(0x19fdc6422cdfc9af51e,50,55),(0x45439a81ee1dd2f7ba6,51,52),(0x5a7088a86ad80c4c662,53,60),(0x1db8faaab1abc99c543,54,61),(0x1927f588055207dbab1,55,56),(0x198d7ab030507034090,55,59),(0x21a54925aca395cce00,57,57),(0x8090acad9bd469378df,58,58),(0x122b41b424d36bba5f9,59,59),(0x5ab253595ee59bcea8d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3212

namespace W113Vega13.C04.N3213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x288ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x32fd0,0x1011010200110,[.raw 2 0x1d77fd7 29 0x3237193619331931012b01260a1d0a181e164b1301380130012f020008]⟩,⟨2,14687,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5370a22021d021802160215020e0a000f1101380130012f06]⟩,⟨2,0x38723,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,0x207dc,0x1001010201110,[.raw 2 0x1f77f57 35 0x23370a342d33052f022b0e18021714161012041046035f17013801370136013001280a]⟩,⟨2,0x1f96f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,36348,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,13972,0x110010200111,[.raw 2 0x35f7fd5 8 0x12e022204012f02]⟩,⟨2,34425,0x101101010021,[.raw 2 0x375ddfd 28 0x19354132032b322406212e1d101806131e120a0d019b150137020304]⟩,⟨2,31980,0x101101011021,[.raw 2 0x375dd7d 28 0x1e331432012b32240a21021f201d0c1a0a1816120196036917013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3213.length) := [(14430,0,0),(29837,0,1),(29871,0,2),(28983,0,3),(28741,0,4),(28969,0,5),(28944,0,6),(28988,0,7),(29066,0,8),(28964,0,9),(29028,0,10),(28942,0,11),(0xf1963,0,12),(0x78b55,0,18),(0x155b99,0,50),(14435,1,1),(28880,1,2),(28959,1,3),(29729,1,4),(28980,1,5),(28987,1,6),(29025,1,7),(28876,1,8),(28954,1,9),(28995,1,10),(29004,1,11),(29031,1,12),(14462,2,2),(28967,2,3),(29749,2,4),(28982,2,5),(28935,2,6),(29027,2,7),(28970,2,8),(28858,2,9),(28975,2,10),(28970,2,11),(29003,2,12),(14608,3,3),(28989,3,4),(29246,3,5),(29240,3,6),(29236,3,7),(29237,3,8),(29252,3,9),(29234,3,10),(29212,3,11),(0x4054e6,3,12),(0x107057,3,22),(0xdc863,3,36),(0xbeabe,3,48),(0x4988a5,3,54),(0x3b583,3,56),(14400,4,4),(29015,4,5),(29001,4,6),(28997,4,7),(29025,4,8),(29018,4,9),(29004,4,10),(28999,4,11),(29013,4,12),(0x65708,4,22),(14612,5,5),(29212,5,6),(29232,5,7),(29268,5,8),(29243,5,9),(29219,5,10),(29205,5,11),(29217,5,12),(14638,6,6),(29198,6,7),(29182,6,8),(29277,6,9),(29214,6,10),(29251,6,11),(29211,6,12),(14596,7,7),(29262,7,8),(29209,7,9),(29220,7,10),(29208,7,11),(29214,7,12),(0x6e8b6,7,22),(14667,8,8),(29219,8,9),(29259,8,10),(29202,8,11),(29248,8,12),(14643,9,9),(29203,9,10),(29269,9,11),(29229,9,12),(0x242571,9,56),(14623,10,10),(29195,10,11),(29210,10,12),(0x2e5968,10,36),(58853,10,43),(0x9b8cf,10,54),(0x29760,10,55),(0x1bf7b0,10,56),(14604,11,11),(29208,11,12),(0x446c78,12,12),(0xdc996,12,24),(0x36303b,12,34),(0x22a7e,12,43),(0x1069d5,12,48),(0x1ef15e,12,50),(0x2e21b7,12,52),(0x89737,12,54),(80524,13,22),(20980,13,43),(0x267ae,13,56),(20947,14,43),(0x11a8cc,14,56),(0x8744e,15,56),(25638,16,43),(9147,19,43),(16955,20,43),(0x61e66,20,56),(5070,21,22),(3488,21,43),(0x1af2a,22,24),(45353,22,33),(1413,22,38),(0x2a04e,22,45),(0x7eedf,22,47),(0x53f82,22,53),(0xaea63,22,55),(0x3958f,23,34),(0x1d144,24,24),(0x8e242,24,29),(62052,24,34),(0x59940,24,55),(17643,24,56),(10150,28,54),(30649,29,43),(0x3bb09,29,52),(0x22fbc,29,55),(0xd8235,29,56),(50083,31,56),(0x71de8,32,36),(3766,33,43),(0x3a33f,33,56),(49593,34,47),(0x51054f,34,54),(70387,36,38),(0x2249b,36,48),(0x1586ac,36,52),(0x25391,36,55),(1270,39,43),(9709,39,54),(0xf4874,40,51),(0x1a73e,43,54),(0x18d5e,45,54),(33277,47,47),(0x33a9e,47,51),(0x3e67ce,47,54),(0x25aabe,54,54),(0x37606e,54,56),(0x27601,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86106,![0,3,-4,0,-3,1,2,-2,0,3,-4,-1,0]),(94075,![0,3,-3,0,2,-3,-1,4,2,3,-1,-4,0]),(18913,![3,1,-2,0,0,1,0,-2,0,1,-4,1,0]),(0x2303c,![4,-1,2,0,0,0,-2,1,3,-2,1,-1,0]),(552,![40,-5,16,0,-4,2,-21,11,33,-24,10,-11,0])]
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
theorem conclusion : AffineWireTree.Solves t3213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3213

namespace W113Vega13.C04.N3218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x220b0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2a4a9,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,6008,0x1011012000111,[.raw 2 0x1d77fd5 14 0x13a020c02000601380131012806]⟩,⟨2,0x2d1df,0x110101000210,[.raw 2 0x35ddff7 10 0x1390224040134020004]⟩,⟨2,80699,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,27849,0x100100111200,[.raw 2 0x37df57f 10 0x13002013a020c020006]⟩,⟨2,0x3aaaf,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13a0222020c0601370131012806]⟩,⟨2,9328,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,88138,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,42337,0x111001000211,[.raw 2 0x357dff5 10 0x1390200040135020c04]⟩,⟨2,7874,0x101101010021,[.raw 2 0x375ddfd 30 0x19354132032b322406212e1d101806131e120a0d019b150136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3218.length) := [(30530,0,0),(59929,0,1),(59680,0,2),(59738,0,3),(59412,0,4),(59093,0,5),(59843,0,6),(60100,0,7),(59635,0,8),(59713,0,9),(60065,0,10),(59981,0,11),(58478,0,12),(0x16c87e,0,22),(0xd888e,0,34),(0xa59f9f,0,36),(0x1647ad,0,51),(0x3b120c,0,57),(29991,1,1),(59671,1,2),(59333,1,3),(60269,1,4),(59482,1,5),(59350,1,6),(60209,1,7),(59619,1,8),(59391,1,9),(59788,1,10),(59388,1,11),(59469,1,12),(30285,2,2),(59316,2,3),(58966,2,4),(60153,2,5),(60015,2,6),(59605,2,7),(59744,2,8),(58975,2,9),(59696,2,10),(59587,2,11),(59594,2,12),(30381,3,3),(59282,3,4),(59549,3,5),(59925,3,6),(59347,3,7),(59694,3,8),(60557,3,9),(59646,3,10),(60399,3,11),(0x2ec0fc,3,12),(30616,4,4),(59249,4,5),(58850,4,6),(60301,4,7),(59522,4,8),(59900,4,9),(59718,4,10),(59136,4,11),(60127,4,12),(0x128c0c,4,56),(30178,5,5),(60018,5,6),(59224,5,7),(59849,5,8),(59464,5,9),(59514,5,10),(59612,5,11),(60227,5,12),(30148,6,6),(59294,6,7),(59877,6,8),(59662,6,9),(59732,6,10),(60066,6,11),(59575,6,12),(30091,7,7),(59573,7,8),(59627,7,9),(59875,7,10),(59456,7,11),(59339,7,12),(29868,8,8),(59725,8,9),(59695,8,10),(59751,8,11),(59821,8,12),(30255,9,9),(59679,9,10),(60186,9,11),(59900,9,12),(0x4960f2,10,10),(59737,10,11),(59388,10,12),(40869,10,13),(0x1b28f,10,22),(0x12663e,10,29),(0x14a3a3,10,34),(0x64f9f0,10,36),(0x1cc47,10,44),(0xd680b,10,45),(0x518996,10,54),(0x141e27,10,58),(30139,11,11),(59499,11,12),(30453,12,12),(0x27a75,12,26),(0x200cf9,12,29),(0x121e7f,12,36),(56907,12,43),(0xe01d7,12,47),(0x6e1f4,12,48),(0x15af69,12,54),(0xc7ed7,12,55),(0x1d8e1,13,22),(19619,13,29),(0xaa4da,14,36),(0x4e324,14,56),(0x4674d,21,56),(0x2e67b,22,24),(20844,22,43),(0x97bb3,22,52),(0x43eab,22,58),(0x1d191,23,56),(0x11205b,24,36),(0x5911f,24,49),(0x48725,24,54),(0x23dcd,25,56),(2765,29,43),(33767,29,47),(0x738c1,29,52),(0x38154,29,58),(0xfb970,32,36),(0x1d53b,32,49),(0x27784,32,56),(0x24330,32,57),(0x5685c,33,34),(13251,33,49),(67738,33,51),(0x1abda,33,57),(76429,34,43),(0x128ab6,34,52),(78604,36,43),(0x148674,36,52),(0x1af4f1,36,55),(0x297f3a,36,58),(15679,38,56),(0xa9b97,40,49),(31220,43,45),(13621,43,47),(32910,43,49),(30736,43,51),(11121,43,54),(68007,43,56),(2006,43,57),(0xa13f9,45,58),(13402,46,56),(48242,47,49),(21993,51,52),(0x3b1dd,52,56),(0x7c224,54,57),(0x636c6,56,56),(0x3568d,56,58),(0x4f4e2,57,57),(0x1a65f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1182,![1,-18,14,17,-40,14,24,-20,5,3,-2,18,-2]),(1174,![0,9,32,-40,-11,17,7,2,3,-38,2,-21,-5]),(0x24c1d,![1,-3,1,3,2,3,-4,0,2,-3,0,1,-1]),(1824,![40,9,2,1,-10,-20,2,13,-4,-2,11,8,-38])]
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
theorem conclusion : AffineWireTree.Solves t3218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3218

namespace W113Vega13.C04.N3219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,91919,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1cbf5,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,746,0x210100111100,[.raw 2 0x3ddf55f 10 0x130020a040132020c04]⟩,⟨2,0x1dabc,0x1200100111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907012c02]⟩,⟨2,0x20d2e,0x110101000120,[.raw 2 0x35ddfdf 25 0x1390224040a3a0f36052f041d021a021802170416060d1413]⟩,⟨2,60077,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,51055,0x1010120111100,[.raw 2 0x1ddf55f 10 0x135020c020a06013202]⟩,⟨2,0x1d31a,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,61231,0x110101000210,[.raw 2 0x35ddff7 10 0x1390224040134020004]⟩,⟨2,13802,0x1001010111201,[.raw 2 0x1f7757d 10 0x1340200040139022404]⟩,⟨2,0x19b2c,0x111001000211,[.raw 2 0x357dff5 10 0x1390200040135020c04]⟩,⟨2,86555,0x1001010201110,[.raw 2 0x1f77f57 43 0x1963a01963801963601963402ac3301962f122b0d270a1a3c19781801f0163c1208b31b0131020a020006]⟩,⟨2,20311,0x1011010201110,[.raw 2 0x1d77f57 25 0x19381934192f192d012b01290a201e160a1464130131020004]⟩,⟨2,15739,0x101101010021,[.raw 2 0x375ddfd 34 0x193a46321931042b08210a1f3a1d1c180a17081314120a0d01be190136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3219.length) := [(18615,0,0),(37125,0,1),(37999,0,2),(37153,0,3),(37786,0,4),(38143,0,5),(37317,0,6),(37561,0,7),(38212,0,8),(38098,0,9),(37729,0,10),(37230,0,11),(37823,0,12),(0x10b423,0,22),(0x41beb,0,29),(0x37dadf,0,36),(0xcf6ff,0,47),(0x1c3e65,0,51),(0x111483,0,57),(0x26dcba,0,58),(19016,1,1),(36567,1,2),(38155,1,3),(39468,1,4),(37485,1,5),(37313,1,6),(37315,1,7),(37079,1,8),(37168,1,9),(37459,1,10),(37090,1,11),(37753,1,12),(18768,2,2),(38654,2,3),(37202,2,4),(37390,2,5),(37939,2,6),(37596,2,7),(37839,2,8),(37581,2,9),(37499,2,10),(38252,2,11),(37104,2,12),(18526,3,3),(37448,3,4),(37762,3,5),(37227,3,6),(37382,3,7),(37757,3,8),(37655,3,9),(37518,3,10),(37152,3,11),(0x13176e,3,12),(0x41d19,3,49),(19081,4,4),(37026,4,5),(37727,4,6),(37679,4,7),(36418,4,8),(37022,4,9),(37472,4,10),(37482,4,11),(37801,4,12),(18739,5,5),(38057,5,6),(37936,5,7),(37513,5,8),(37677,5,9),(37769,5,10),(38146,5,11),(37632,5,12),(18684,6,6),(37598,6,7),(38097,6,8),(37921,6,9),(37727,6,10),(37305,6,11),(37816,6,12),(18828,7,7),(37972,7,8),(37881,7,9),(37782,7,10),(37545,7,11),(37814,7,12),(18915,8,8),(37885,8,9),(37712,8,10),(38326,8,11),(37484,8,12),(18880,9,9),(37762,9,10),(38068,9,11),(37645,9,12),(18878,10,10),(37719,10,11),(37791,10,12),(0xd117a,10,15),(0x3ee6e,10,18),(0x920ff,10,23),(0x465a3,10,24),(0xb01ff,10,31),(92604,10,38),(0x1c3e1b,10,40),(0x23a99a,10,52),(0xddab1,10,54),(18645,11,11),(37719,11,12),(18930,12,12),(0x1c240,12,43),(0x34fd6f,12,47),(0x14bdff,12,54),(0x156f1c,12,56),(0x20528f,12,58),(7467,13,22),(2386,13,47),(0x23052,13,56),(4114,14,43),(0x23670,21,56),(0x2e728,22,32),(69298,22,33),(20912,22,43),(0x40b98,22,46),(0x24a90,22,52),(911,24,43),(0x1c846,24,49),(0x4cc47,24,54),(54648,24,58),(35068,25,47),(64751,25,56),(75962,29,32),(75011,29,52),(0x21247,29,55),(0x136b0e,32,36),(33760,32,45),(0x4fbdc,32,51),(0x3eb5d,32,54),(0x85840,32,57),(0xd3b8a,32,58),(0x1e524,33,45),(0x215a6,33,57),(69253,34,43),(0xdf84b,36,36),(0x47cc55,36,53),(0x1a1ed3,36,55),(0x3430b6,36,57),(26877,37,43),(0x43792,40,49),(0x64e7b,40,57),(896,42,43),(42814,43,51),(65284,43,56),(18077,43,57),(30097,43,58),(0x89e9b,45,55),(40465,46,47),(48345,46,57),(0xb55f1,47,49),(0x443e4,49,57),(40089,49,58),(0x1792f9,52,54),(0x20279c,52,58),(0x4c76f,53,57),(0x26af5,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1334,![6,-32,30,2,-40,5,3,1,24,13,0,13,-12]),(60698,![4,1,-3,3,-3,-3,3,2,-3,-2,0,4,-1]),(91,![40,12,-27,26,-30,-28,31,17,-28,-16,0,39,-7]),(3567,![19,-3,-1,2,8,9,-9,-11,25,-40,0,7,5])]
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
theorem conclusion : AffineWireTree.Solves t3219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3219

namespace W113Vega13.C04.N3222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,85968,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2f168,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907012c02]⟩,⟨2,45598,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1e86a,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e02053b0a39052f0a2d021d061802160a0c1411]⟩,⟨2,0x22306,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,9818,0x100100211000,[.raw 2 0x37dfd7f 27 0x13b02012a0329012703261e210a1f1e1a0a160188150a1202d415]⟩,⟨2,24730,0x1210010001110,[.raw 2 0x1df7f57 21 0x13802053a0f310a280a22021d0218060e14001411]⟩,⟨2,20561,0x210100111100,[.raw 2 0x3ddf55f 10 0x130020a040132020c04]⟩,⟨2,11900,0x210100111000,[.raw 2 0x3ddf57f 23 0x13b020a040f391432012b021702120611020f100e2811]⟩,⟨2,45865,0x1201011000111,[.raw 2 0x1f75fd5 23 0xf391432012b021702120611020f100e2811013b020a04]⟩,⟨2,0x1b081,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,14306,0x110100211000,[.raw 2 0x35dfd7f 34 0x13b020a040196367d3401962e112b0c2a0a1a3c19781778156e120a113c0e05ee19]⟩,⟨2,44084,0x1001010201110,[.raw 2 0x1f77f57 43 0x7d3b02ac3801fa367d3402f7337d2f1b2b1127781901dc1802f21601aa1201960c0cc01b0131020a020006]⟩,⟨2,47972,0x1011010201110,[.raw 2 0x1d77f57 30 0x193b1938192f192d022b02260a200a19321614140a0d0196170131020004]⟩,⟨2,20980,0x1211010001111,[.raw 2 0x1d77f55 21 0x53a05380a370528021d02180216040e0f11013102]⟩,⟨2,17223,0x111021000110,[.raw 2 0x357dfd7 11 0x192c012b01261907013902]⟩,⟨2,42331,0x101101010021,[.raw 2 0x375ddfd 32 0x193946321931042b08210a1f3a1d1c1808131e120a0d01be170136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3222.length) := [(3830,0,0),(8555,0,1),(7838,0,2),(7661,0,3),(8700,0,4),(7714,0,5),(7564,0,6),(8631,0,7),(8181,0,8),(8266,0,9),(8053,0,10),(7592,0,11),(8151,0,12),(0xb9063,0,29),(0x5ec30c,0,36),(0x976a2,0,45),(24812,0,50),(0x192b8b,0,54),(0x28e00,0,56),(0x90807,0,59),(3939,1,1),(8658,1,2),(8459,1,3),(7729,1,4),(8176,1,5),(8413,1,6),(7527,1,7),(7806,1,8),(7753,1,9),(8005,1,10),(8395,1,11),(7863,1,12),(3985,2,2),(7627,2,3),(9122,2,4),(7221,2,5),(7354,2,6),(8631,2,7),(7792,2,8),(8069,2,9),(7936,2,10),(7352,2,11),(7939,2,12),(3802,3,3),(8823,3,4),(7690,3,5),(7519,3,6),(8794,3,7),(8209,3,8),(8362,3,9),(8145,3,10),(7585,3,11),(8254,3,12),(0xfb890,3,49),(3271,4,4),(9012,4,5),(9140,4,6),(6946,4,7),(8055,4,8),(7776,4,9),(8105,4,10),(9088,4,11),(7968,4,12),(0x25c5c,4,59),(3864,5,5),(7578,5,6),(8918,5,7),(8294,5,8),(8469,5,9),(8198,5,10),(7596,5,11),(8337,5,12),(3687,6,6),(8998,6,7),(8293,6,8),(8428,6,9),(8128,6,10),(7412,6,11),(8270,6,12),(3654,7,7),(8174,7,8),(7882,7,9),(8206,7,10),(8912,7,11),(8098,7,12),(4122,8,8),(8241,8,9),(8246,8,10),(8283,8,11),(8239,8,12),(4054,9,9),(8198,9,10),(8442,9,11),(8158,9,12),(4095,10,10),(8158,10,11),(8161,10,12),(0xc954e,10,20),(0x12d290,10,23),(0x84610,10,27),(0x46350,10,29),(0xdbd95,10,30),(0x8348f,10,32),(0x3d444,10,33),(7325,10,36),(3755,11,11),(8248,11,12),(4110,12,12),(0x1298aa,12,13),(0xc47c0,12,33),(0x35b3b7,12,35),(0x14b478,12,40),(76255,12,43),(0x2b0c04,12,47),(0x1d603,12,52),(0x85df6,12,56),(0x17e6fa,12,57),(0x1ea11a,12,59),(15331,13,43),(5743,13,47),(9639,15,43),(0x3252d,15,59),(27300,16,43),(34337,18,59),(2250,19,43),(2320,20,43),(0x3a35d,21,59),(14099,22,32),(0xd4e88,22,52),(0x7d1df,22,57),(30047,24,43),(0x52db9,24,47),(0x4fc49,24,49),(0xa248c,24,57),(0x1ebbf,24,59),(40244,29,32),(0x5cb25,29,35),(31959,29,40),(18954,29,43),(98419,29,52),(0x71713,29,57),(0x55787,29,59),(0x31f72,32,36),(0xceb18,32,59),(0x589cf,34,47),(28063,36,43),(0x44c65,36,46),(0x161a75,36,52),(0x1b2ad3,36,53),(0xe419c,36,55),(0x48271,36,57),(2826,39,43),(0xf2483,40,49),(426,41,43),(686,43,43),(37576,43,49),(50804,46,56),(0xc8c41,47,57),(0x19992,54,55),(0x19f47,55,55),(0x2fea9,56,57),(0xdd8cf,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32056,![0,2,-2,4,2,-3,3,0,-3,-2,0,0,1]),(770,![19,-15,25,22,-40,24,29,-32,-2,-10,0,27,-4]),(61532,![0,1,-1,0,2,1,-3,-4,-2,2,0,2,1])]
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
theorem conclusion : AffineWireTree.Solves t3222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3222

namespace W113Vega13.C04.N3223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x277a2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x39fc1,0x1011010200111,[.raw 2 0x1d77fd5 12 0x13b02220401380131012806]⟩,⟨2,0x1cafb,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,47145,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2c2a5,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1939012b01261907012c02]⟩,⟨2,32816,0x1011012000111,[.raw 2 0x1d77fd5 10 0x13b0201380131012806]⟩,⟨2,16654,0x100101211000,[.raw 2 0x37ddd7f 12 0x1380131012806013b022204]⟩,⟨2,41293,0x111021000011,[.raw 2 0x357dff5 11 0x12c021939012b01261907]⟩,⟨2,46223,0x1011010201110,[.raw 2 0x1d77f57 35 0x193a323801962f01962d072b02261420141901a0161e14320f0a0d03c2190131020004]⟩,⟨2,44702,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130136020c04]⟩,⟨2,73563,0x101101010021,[.raw 2 0x375ddfd 32 0x193946321931042b08210a1f3a1d1c1808131e120a0d01be170136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3223.length) := [(7448,0,0),(14397,0,1),(14831,0,2),(14266,0,3),(14338,0,4),(14741,0,5),(14941,0,6),(15068,0,7),(15102,0,8),(14220,0,9),(14835,0,10),(14608,0,11),(0x36bdb2,0,12),(0xeeecf,0,22),(0x863e1,0,36),(56500,0,43),(0x6136d9,0,45),(0x474be5,0,57),(7434,1,1),(13962,1,2),(15489,1,3),(15560,1,4),(14416,1,5),(14451,1,6),(13865,1,7),(13913,1,8),(15498,1,9),(14086,1,10),(14826,1,11),(14919,1,12),(7425,2,2),(14685,2,3),(14641,2,4),(14836,2,5),(14735,2,6),(15195,2,7),(15327,2,8),(13900,2,9),(14966,2,10),(14188,2,11),(14166,2,12),(7501,3,3),(14942,3,4),(14495,3,5),(14264,3,6),(13928,3,7),(13855,3,8),(15442,3,9),(14303,3,10),(14913,3,11),(14679,3,12),(0xd3e7b,3,51),(7488,4,4),(14377,4,5),(14383,4,6),(13874,4,7),(13816,4,8),(15471,4,9),(14167,4,10),(14960,4,11),(14926,4,12),(7438,5,5),(14677,5,6),(15023,5,7),(14982,5,8),(14387,5,9),(15042,5,10),(14606,5,11),(14379,5,12),(7485,6,6),(15048,6,7),(15064,6,8),(14299,6,9),(14802,6,10),(14645,6,11),(14870,6,12),(7876,7,7),(15816,7,8),(13423,7,9),(15303,7,10),(14285,7,11),(14320,7,12),(7940,8,8),(13318,8,9),(15386,8,10),(14251,8,11),(14292,8,12),(8140,9,9),(14010,9,10),(15304,9,11),(15182,9,12),(0x3d84ad,10,10),(14479,10,11),(14181,10,12),(0xbfb87,10,22),(0x1ab44,10,43),(0x1b9f96,10,44),(0xad331,10,46),(0x14bef9,10,53),(0x697e6,10,54),(0x4260f,10,55),(0x12a475,10,56),(0x1ba4cb,10,57),(7508,11,11),(15003,11,12),(0x5d1c7b,12,12),(0x74bb6,12,24),(0x29043,12,29),(0x77d33,12,33),(0x261c3e,12,40),(23023,12,43),(0x13a267,12,49),(0x2853a9,12,52),(0x20a86e,12,57),(4788,13,22),(7327,13,43),(0x2ef59,14,36),(0x7f341,14,56),(91492,14,57),(1691,15,43),(4126,16,43),(15710,20,43),(12115,21,43),(26336,22,32),(4682,22,33),(5225,22,43),(0x22be5,22,52),(57308,22,55),(0x91234,22,57),(0xa152b,22,59),(0x37f1b,24,29),(0x75b20,24,36),(0x1e9e1,24,47),(0x7debe,24,49),(0xd4cbc,24,54),(0x3d7d6,24,56),(0x85475,24,57),(0x1a882,29,29),(0xb6a89,29,36),(13224,29,43),(0x1ea73,29,47),(0xdaa7e,29,57),(0x7edfc,29,59),(14182,32,34),(0x15ba50,32,36),(0x633ea,34,40),(40344,34,55),(0x85df1,34,56),(33146,36,43),(0x35979,36,48),(0x1f5cec,36,52),(0x44dd2,36,53),(0x1f1e4d,36,55),(2261,42,43),(36063,43,55),(0x19bae,45,55),(0x463b9,45,59),(0x5ef70,46,56),(0x80df1,47,58),(0x99000,51,59),(0x461cc,54,56),(0x35a47,55,57),(0x49253,56,59),(0x973c4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54740,![1,2,-2,-2,3,-3,-4,3,1,1,1,-2,0]),(1167,![11,-21,21,-21,-23,9,9,32,34,-40,20,-15,-15]),(765,![14,7,-3,-19,-2,-18,20,4,4,-9,-22,1,40]),(71113,![4,0,0,1,1,2,-3,-2,0,-3,-1,2,0])]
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
theorem conclusion : AffineWireTree.Solves t3223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3223

namespace W113Vega13.C04.N3224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1d518e0fe66484190f37df8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x139e320b34aa7a94afd9030,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a1422021d021802160215020e0f0f01380131012806]⟩,⟨2,0x31b423cceb7a63fe5dd667c,0x1001010101120,[.raw 2 0x1f7775f 42 0x1e3814361e330f2f022b01270a230a22081914181a160e127819053a053905380a310221061d02160f0f]⟩,⟨2,0x665e721330e87fb71ad890,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x14902b362fef9203c88d2b0,0x1011012000111,[.raw 2 0x1d77fd5 12 0x13a02090401380131012806]⟩,⟨2,0x37edad16bb367cebb503b8,0x1110012000110,[.raw 2 0x15f7fd7 31 0x3a93a03c23803a931192f192d092b0627082619255a0e460d06d217012802]⟩,⟨2,0x1631e354155ba98886f884c,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13802012802]⟩,⟨2,0x7b56e6b00d432efa3e31a8,0x1100012000110,[.raw 2 0x17f7fd7 14 0x13a01330130020c080128020a04]⟩,⟨2,0x18e3d9ffd28264c25ce5214,0x1000010101120,[.raw 2 0x1ff775f 26 0x136020c040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x26bddd2b761af5b2f72c4c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x5007f13c87984df0388b328,0x100100111200,[.raw 2 0x37df57f 8 0x13002013a020904]⟩,⟨2,0x11624632b36580fcae76328,0x110021000110,[.raw 2 0x35fdfd7 21 0x13a0130012d060a39052c021d0418021602120f0d]⟩,⟨2,0x2d48b2baf3ce4a40f72a38c,0x111021000011,[.raw 2 0x357dff5 11 0x12c021939012b01261907]⟩,⟨2,0x3df0ab10e3b7926c63983b8,0x1001010121100,[.raw 2 0x1f7775f 19 0x13402053a053905380a310221061d02160f0f]⟩,⟨2,0x2a086755e294776987458fc,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13802012b012919281907]⟩,⟨2,0x494e9a23415480932da894,0x100100211100,[.raw 2 0x37dfd5f 25 0x130020f3a05390f31052f0a2d0525041d02190c1602121915]⟩,⟨2,0x1adc3b29a1a1a6503915d50,0x110101020011,[.raw 2 0x35ddff5 19 0x53a053905380a310221061d02160f0f013402]⟩,⟨2,0x18e8b80518d9b694551e2d4,0x101101010020,[.raw 2 0x375ddff 48 0x143901af3802ca3301c33101af2f0b2b2824262101e21d7c181e132012080d05a81b053a053905380a31022108160f0d]⟩,⟨2,0x1204d48883d929dfef4d8f4,0x101101010021,[.raw 2 0x375ddfd 39 0x193946321931042b08210a1f3a1d1c1808131e120a0d01be17013a01380136012f0222020a020d]⟩,⟨2,0x1b16dca1cfc1936ad828df8,0x101101011020,[.raw 2 0x375dd7f 23 0x53805360533052f0221041d021802120a11013a022204]⟩,⟨2,0x695ff13d82fc5a895dcff4,0x101101210001,[.raw 2 0x375ddfd 21 0x1310209020006013a01380136012f0222020a020d]⟩,⟨2,0x15a64be65b913ad1fa1a68,0x110010200110,[.raw 2 0x35f7fd7 14 0x13a0130012d022208012f020004]⟩,⟨2,0x73f6298c5c168a6d641c40,0x1101101010020,[.raw 2 0x175ddff 39 0x6e38019b335a316e2f082b0182247c1d3e180813241208111a0d04c40c02f71b0136020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3224.length) := [(0x9a41041f95cf046c87bf20,10,31),(0xc709e50bbedf66a4f0df78,10,42),(0x1157650db562095269e21a0,12,18),(0x215d2ebafa3c293483dd606,12,43),(0x185d9ccb3e78ec054edf9d8,13,18),(0x724fd8ea8af68703df2a3c,13,47),(0x5085f9128fa18f0dae42500,14,51),(0x197ce01a42c4dae06415664,14,58),(0x1370b11ec15b00a71b5e67c,15,40),(0x1ad1cc6cc8ecd752a4c5540,18,18),(0x3ce679fc16b58af8254610,18,43),(0x66816778c9b4c03b04746a8,18,47),(0x2db41624048d63d8ca6e780,18,56),(0x2225ce372711b1c7b541cd0,18,58),(0x5bb0e5e4895d33af28410,19,47),(0x874ab16a652647c6b3efe8,20,24),(0x10191bda6427fae026d2288,20,49),(0x3abc8829e19026e5a1082a0,21,22),(0xe1e6081a879b1bb7a27d4,22,42),(0x4742ddad9a603567aa56250,22,46),(0x109965a3018040d9c03879d0,22,54),(0x3718d4d30d0b8422a2dc600,24,24),(0x85156fa7ed3ed5fea53ce8,24,41),(0x2d915c43525b91ccce10f70,24,54),(0x26bae00e56e0a3340eeae9c,24,57),(0x14909b72580c801106e46ac,26,57),(0x38f58235d72a631442381e8,26,58),(0xfd854d39dd419625c687e0,27,32),(0x5dc5c04db11f50c20fdfe98,27,58),(0x39bf43171f61087ba7b3598,28,32),(0xa4d125eff2f85e971bd4494,28,49),(0x67958bc175d55b9f7145bbc,28,58),(0x81ebea9bb8baa8ba8c59518,29,29),(0x2c1eed952e7c4b69ddbc768,29,36),(0x478c1c9aff99efea292918,29,41),(0x1231183770c68312e477ee,29,43),(0x56a1236160fb98cf12adbd0,29,49),(0x5b20e7d53e5fb6b82cabf28,29,51),(0x4658e2c3bac9ef702571e2c,29,57),(0x3a1d3f2b1bfd926e068302c,29,58),(0xc2e537cbaae0ae8e90af50,31,56),(0xa5d2c7050aa6c2f397fc0,32,32),(0x3f4fe6a559cd5555a65bc,32,42),(0x46b92e207f82cd1e4ff4610,32,48),(0x46bc8c0189a8b1d6776f064,33,49),(0x166f81bb731c001d3f1881a8,33,56),(0x455ffb2fb2b89ad1c92f30c,33,57),(0x25a8c8439cce43036cd0f64,36,38),(0x5ab24b9e886149f18e49b6,36,43),(0xffaf299bade9fa340fe6,38,39),(0x139583b6efdfa010d9aaae,38,47),(0x896250ebde2e1c5936fb96,38,51),(0x159ca9dbdc97f43536bb9c0,38,54),(0x1067d00a84ca057f448327e,39,58),(0x180097c554d77e4ca45e2c,40,41),(0x248a538fc6d96e26d3574a,40,42),(0x6884cd972c8100854b7604,41,47),(0x9dc57d047110056cb3a6f,42,43),(0x457824f1e994496daaec,42,45),(0x64473c90f297ff1fc71ec,42,56),(0x13f8194947ab2ff379a97ce,42,58),(0x6561fffe2687174088cdd,43,43),(0x27cb2b617b5722307069bf3,43,49),(0x5b2f7733f9cb8e5d5fc66b,43,51),(0xb58c0a17eb896a06d82c20,43,56),(0x47f945667e3c0b174f3034,43,57),(0x184a791221caddcb2b039e0,50,58),(0x7ac90e8465f6fc08cb7c584,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3224

namespace W113Vega13.C04.N3227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,38229,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,52926,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2aa4a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02012f02]⟩,⟨2,3593,0x1210010000111,[.raw 2 0x1df7fd5 24 0x13a0250335030502f01260a1e0a1d201c0a1a0a1201b913]⟩,⟨2,41560,0x110010001112,[.raw 2 0x35f7f57 8 0x139020138020c04]⟩,⟨2,8160,0x1110020000111,[.raw 2 0x15fffd5 21 0x13a0219360a35052f0a2d052801260a1d0c172811]⟩,⟨2,40393,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,19366,0x1110010000121,[.raw 2 0x15f7fdd 15 0x13a020a360f2f021e061d021a0f0b]⟩,⟨2,40118,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,26737,0x1001010200111,[.raw 2 0x1f77fd5 42 0x5a33a03f4387d3601fa337d31112b072a461901aa18028e16781201960c07cf1901390131012f020a08]⟩,⟨2,0x2d80a,0x1001010201110,[.raw 2 0x1f77f57 42 0x323701e13602933403f43302932f162b022714196e1802b6166e126e1002de0c0aad1b0131020a020006]⟩,⟨2,38677,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩,⟨2,1599,0x100010200111,[.raw 2 0x37f7fd5 33 0x18c3a413950385a363c324b313c30032a28232822161a041201cd19012f020a04]⟩,⟨2,0x29e23,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,36022,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,11797,0x10120111100,[.raw 2 0x3ddf55f 10 0x135020a040132020c04]⟩,⟨2,7732,0x1011101210001,[.raw 2 0x1d5ddfd 36 0x138020c020a064b390191364b334b324b30032b019623021e021a1e121e101e0f02ac19]⟩,⟨2,32359,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,68134,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3227.length) := [(3178,0,0),(5714,0,1),(5791,0,2),(5280,0,3),(5971,0,4),(6125,0,5),(6132,0,6),(5477,0,7),(6020,0,8),(6192,0,9),(5954,0,10),(6037,0,11),(5961,0,12),(2893,1,1),(6439,1,2),(5842,1,3),(5671,1,4),(6119,1,5),(5610,1,6),(5827,1,7),(6008,1,8),(5786,1,9),(5822,1,10),(6007,1,11),(5893,1,12),(3084,2,2),(5969,2,3),(5871,2,4),(5784,2,5),(5985,2,6),(6035,2,7),(5665,2,8),(5727,2,9),(5765,2,10),(5664,2,11),(5835,2,12),(3421,3,3),(5650,3,4),(5823,3,5),(5680,3,6),(6050,3,7),(5654,3,8),(5854,3,9),(5944,3,10),(6407,3,11),(5934,3,12),(2591,4,4),(6227,4,5),(6261,4,6),(5644,4,7),(6203,4,8),(5986,4,9),(5929,4,10),(6094,4,11),(5942,4,12),(3028,5,5),(5639,5,6),(5277,5,7),(5621,5,8),(6099,5,9),(5912,5,10),(6328,5,11),(5913,5,12),(3366,6,6),(6700,6,7),(5983,6,8),(5830,6,9),(6016,6,10),(5245,6,11),(5950,6,12),(3406,7,7),(5838,7,8),(6125,7,9),(5933,7,10),(5535,7,11),(5898,7,12),(2924,8,8),(6322,8,9),(5967,8,10),(5920,8,11),(5930,8,12),(2841,9,9),(5946,9,10),(5585,9,11),(5971,9,12),(3010,10,10),(5941,10,11),(5918,10,12),(71544,10,22),(0x63793,10,24),(0xa0bbc,10,27),(0x8cd87,10,31),(97701,10,39),(0x3c5ead,10,53),(0x17fcce,10,54),(0xd4888,10,55),(3157,11,11),(5923,11,12),(2948,12,12),(0x20605,12,43),(0x37e46d,12,56),(0x39863,13,22),(9314,14,45),(34775,14,47),(35282,14,49),(0x8233f,14,54),(17272,15,43),(25900,16,43),(0x1b6cd,17,47),(21494,20,56),(0x6ae05,20,58),(0x19736,21,47),(0x34f4d,22,54),(20974,23,54),(81105,24,29),(0x155bb3,24,36),(13310,24,43),(0x23e24,24,45),(0xdfdc0,24,47),(0x1d2c6,24,49),(0x107ca8,24,54),(0xa5155,24,56),(0x266cf,25,47),(0x3543b,26,47),(0x4d7ea,26,58),(35834,27,58),(36417,29,32),(12131,29,43),(38894,29,47),(0xe8d36,29,56),(0x4c6f2,30,58),(83729,31,58),(56952,32,32),(0x5171c,32,36),(0x80952,33,36),(89018,33,49),(48929,34,40),(49435,34,55),(0x49e8b,34,56),(0x1de19e,36,40),(29603,36,43),(0xbf315,36,48),(0x1b07ec,36,52),(0x1c3ae,36,56),(0x194539,40,54),(2152,43,43),(38759,43,45),(25567,43,47),(1295,43,48),(74086,43,51),(35594,43,54),(30711,43,55),(0xdd99d,45,56),(0x71805,49,57),(0x1700e6,54,56),(0x53952,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(372,![9,25,-21,8,40,-24,-15,24,0,0,0,-28,0]),(283,![4,2,-5,2,13,10,-40,-26,4,4,0,18,0]),(762,![2,-15,14,3,-24,37,6,-40,-13,-11,0,37,0]),(54561,![0,1,-1,0,-3,0,4,1,0,0,0,-1,0]),(1583,![0,14,-13,1,-34,-1,40,9,-2,-4,0,-9,0]),(426,![9,-10,10,7,-10,26,-13,15,31,-40,0,-24,0]),(1304,![25,0,0,-40,7,7,10,-14,9,6,0,-12,0])]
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
theorem conclusion : AffineWireTree.Solves t3227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3227

namespace W113Vega13.C04.N3231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e31c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,58436,0x110010001112,[.raw 2 0x35f7f57 8 0x139020138020c04]⟩,⟨2,14754,0x1100010001112,[.raw 2 0x17f7f57 8 0x13c020138020a04]⟩,⟨2,24349,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,21467,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013a02]⟩,⟨2,21671,0x1100020001111,[.raw 2 0x17fff55 36 0x13c0201c83d7d3a323801af2d0229032603c224141d0a190a1832171415058a0a02f71b]⟩,⟨2,94471,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1899a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,29930,0x1210100111100,[.raw 2 0x1ddf55f 10 0x130020c020a06013202]⟩,⟨2,27255,0x1011010200111,[.raw 2 0x1d77fd5 25 0x53d0a240a22021d04160215020e0a0c0f11013a0137013106]⟩,⟨2,99126,0x1010201110,[.raw 2 0x3f77f57 41 0x5bc3605a3331b2b0127012602981c0a1b1e1a0284180284160a140af817013801370131020c020a0a]⟩,⟨2,91026,0x1001010201110,[.raw 2 0x1f77f57 38 0x193c0a361e3428332d2f022b01271e22041908181c160212061001871b013801370131020a08]⟩,⟨2,76704,0x1010111200,[.raw 2 0x3f7757f 15 0x13d013a013901340209013b022404]⟩,⟨2,78671,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,894,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012e020c04]⟩,⟨2,1872,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13a02013702]⟩,⟨2,20178,0x1110101000211,[.raw 2 0x15ddff5 15 0x13b022404013d013a013901340209]⟩,⟨2,20620,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,8233,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013502]⟩,⟨2,85906,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3231.length) := [(560,0,0),(1860,0,1),(2509,0,2),(1659,0,3),(1358,0,4),(1844,0,5),(1979,0,6),(1665,0,7),(1814,0,8),(1796,0,9),(1744,0,10),(1916,0,11),(1770,0,12),(0x570967,0,36),(0x508cc,0,45),(647,1,1),(1657,1,2),(2045,1,3),(2546,1,4),(1710,1,5),(1641,1,6),(1501,1,7),(1607,1,8),(1663,1,9),(1667,1,10),(1930,1,11),(1676,1,12),(603,2,2),(2066,2,3),(2401,2,4),(1669,2,5),(1610,2,6),(1894,2,7),(1570,2,8),(1642,2,9),(1715,2,10),(1533,2,11),(1664,2,12),(0x364cae,2,36),(816,3,3),(1684,3,4),(1827,3,5),(1705,3,6),(1720,3,7),(1839,3,8),(1820,3,9),(1821,3,10),(1772,3,11),(1816,3,12),(131,4,4),(1519,4,5),(2666,4,6),(2457,4,7),(1793,4,8),(1767,4,9),(1676,4,10),(1213,4,11),(1678,4,12),(918,5,5),(1982,5,6),(2065,5,7),(1938,5,8),(1905,5,9),(1885,5,10),(1851,5,11),(1913,5,12),(544,6,6),(1392,6,7),(1919,6,8),(1876,6,9),(1877,6,10),(2137,6,11),(1914,6,12),(564,7,7),(1774,7,8),(1762,7,9),(1913,7,10),(2439,7,11),(1894,7,12),(943,8,8),(1830,8,9),(1917,8,10),(2088,8,11),(1907,8,12),(916,9,9),(1910,9,10),(2051,9,11),(1884,9,12),(940,10,10),(1886,10,11),(1921,10,12),(0x2fce1,10,20),(0x88d85,10,24),(0xdd789,10,31),(66934,10,39),(0x7e8b0,10,40),(0xfd49a,10,54),(0x76b90,10,60),(574,11,11),(1909,11,12),(968,12,12),(0x13dd35,12,22),(0x35921,12,24),(0x1b60c,12,43),(0x99cdb,12,47),(0x1e9cd8,12,52),(28109,14,22),(0x32854,14,54),(0xe6162,22,36),(15966,22,43),(3957,22,46),(0x28110,22,55),(0xdf618,22,61),(0x2f0d6,24,36),(0xb5bfc,24,49),(0xf4cf5,24,54),(0x28fdc,28,36),(0x8822f,29,61),(0x12a2e4,32,36),(30408,32,54),(0x356c0,33,34),(78516,33,51),(0x1c378,33,54),(70885,34,43),(0x174b6f,34,56),(6380,36,40),(17848,36,42),(0x25d89,36,43),(0x767fa,36,48),(0x4916e,36,59),(99512,36,61),(109,39,43),(295,42,43),(24405,43,45),(13886,43,49),(92226,43,51),(21305,43,54),(34958,43,59),(0xc2d43,44,57),(0x1083b4,45,56),(17269,45,57),(0xf36f7,47,61),(0x3ed94,51,56),(0x188ee6,54,57),(0x28846,54,59),(0x29284,54,61),(83909,55,59),(0x1d8ec,56,57),(0xb2769,57,59),(0x2a0a8,58,61),(15415,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15510,![1,2,-2,0,4,-1,-3,1,0,0,0,-2,0]),(130,![40,0,-6,-9,-12,22,2,3,-7,-7,0,-11,0]),(81920,![0,0,0,0,4,-1,-4,-1,1,1,0,1,0]),(176,![4,-3,5,-4,40,-8,-39,-8,6,6,0,11,0]),(0x2b672,![1,2,-2,-2,0,-4,0,4,2,2,0,-2,0]),(12222,![4,1,0,-1,-1,2,-1,-1,0,0,0,-2,0]),(69,![40,6,-5,-12,-6,22,-12,-5,-1,-1,0,-21,0]),(401,![3,9,-5,2,-38,-11,23,40,8,8,0,-29,0]),(1075,![40,19,-27,-4,17,4,-19,3,-1,-1,0,-21,0]),(330,![23,-7,-18,31,-8,-17,10,14,-17,-17,0,40,0]),(448,![12,25,14,-40,-11,-21,4,-5,-9,-9,0,17,0])]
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
theorem conclusion : AffineWireTree.Solves t3231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3231

namespace W113Vega13.C04.N3232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x38d4d,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,94822,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,2703,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013a02]⟩,⟨2,0x30bdc,0x1111001000211,[.raw 2 0x157dff5 6 0x13b02013502]⟩,⟨2,27354,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,0x19aa4,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013a02]⟩,⟨2,10735,0x1100010001112,[.raw 2 0x17f7f57 8 0x13c020138020a04]⟩,⟨2,67112,0x1110010001112,[.raw 2 0x15f7f57 6 0x13702013802]⟩,⟨2,82545,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,49428,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012c022404]⟩,⟨2,0x1a2e7,0x1001010201110,[.raw 2 0x1f77f57 38 0x193c0a361e3428332d2f022b01271e22041908181c160212061001871b013801370131020a08]⟩,⟨2,20514,0x101101010021,[.raw 2 0x375ddfd 30 0x193c3c321931022b0e21361d18180a170e130a1201aa150136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3232.length) := [(7726,0,0),(14714,0,1),(14815,0,2),(14452,0,3),(14455,0,4),(15043,0,5),(15144,0,6),(14819,0,7),(15147,0,8),(14927,0,9),(14958,0,10),(14726,0,11),(14623,0,12),(0x20027a,0,61),(6913,1,1),(14875,1,2),(15674,1,3),(14785,1,4),(14855,1,5),(15260,1,6),(14655,1,7),(14835,1,8),(14977,1,9),(14675,1,10),(14802,1,11),(14643,1,12),(6985,2,2),(15701,2,3),(16284,2,4),(14709,2,5),(14136,2,6),(14832,2,7),(14570,2,8),(14574,2,9),(14687,2,10),(14537,2,11),(14980,2,12),(7204,3,3),(14413,3,4),(14564,3,5),(14685,3,6),(14737,3,7),(14631,3,8),(14699,3,9),(14642,3,10),(14698,3,11),(14713,3,12),(6554,4,4),(14644,4,5),(15634,4,6),(14723,4,7),(14904,4,8),(15049,4,9),(14726,4,10),(14941,4,11),(14485,4,12),(7421,5,5),(14983,5,6),(15021,5,7),(15025,5,8),(14930,5,9),(14924,5,10),(14770,5,11),(14811,5,12),(7145,6,6),(14857,6,7),(14814,6,8),(14669,6,9),(14950,6,10),(14820,6,11),(15040,6,12),(7358,7,7),(14809,7,8),(14846,7,9),(14929,7,10),(15126,7,11),(14956,7,12),(7497,8,8),(14824,8,9),(14932,8,10),(14881,8,11),(14846,8,12),(7403,9,9),(14926,9,10),(14912,9,11),(14966,9,12),(7463,10,10),(14934,10,11),(14874,10,12),(0x4d4d1,10,15),(0x4752e,10,20),(0x720fe,10,27),(0x3e4ff,10,30),(0x26058,10,32),(0x86c53,10,34),(0x8be9b,10,36),(14355,10,39),(35435,10,45),(0x20e309,10,53),(0x2594c9,10,54),(7465,11,11),(15013,11,12),(0x766cfb,12,12),(0x86f7f,12,22),(0x1b2d11,12,24),(0x1c662d,12,29),(0x284321,12,36),(1234,12,43),(0xd3048,12,47),(0x615fec,12,54),(0x4043af,12,56),(0x4105d,13,61),(0xbe7da,14,61),(11734,16,43),(1527,18,43),(1781,19,43),(52595,20,56),(97813,20,58),(3021,21,43),(38515,22,33),(5946,22,43),(39806,22,59),(0x54f95,22,60),(1086,23,43),(0x2bdd3,24,34),(3674,24,43),(0x3a160,24,49),(0xc4937,24,54),(0x5dcd3,24,61),(45438,32,32),(75568,32,49),(0x7529e,32,54),(0x3fe22,32,61),(0x7be6c,33,34),(0x49482,33,61),(0x22e72,34,36),(16288,34,43),(0x2397b3,34,53),(0x257149,34,56),(94299,35,36),(0x3848d3,36,48),(0x32f8c,36,49),(0xfee10,36,54),(0x26bb8,36,61),(2424,38,56),(18286,39,56),(2611,42,43),(13034,42,57),(242,42,58),(79677,43,51),(17545,43,54),(2716,43,60),(0x1f715f,45,56),(0x1cf01e,45,57),(0x82d38,45,58),(0x24553,48,54),(0xfa94f,49,57),(0x1274d0,49,58),(0x6d49e,53,61),(0x14f96e,54,55),(0x2d322,56,59),(83118,57,57),(0x3afb2,57,59),(0x69244,57,61),(55396,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78310,![1,2,-2,0,4,0,-3,0,-1,-1,0,-1,1]),(907,![5,24,-23,1,40,0,-28,0,-6,-11,0,-6,7]),(2298,![5,-11,11,11,3,28,-11,-40,-11,-11,0,24,2]),(2286,![40,4,-2,-13,-3,10,5,-9,13,-3,0,-16,-18])]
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
theorem conclusion : AffineWireTree.Solves t3232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3232

namespace W113Vega13.C04.N3234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1a452,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,21711,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013a02]⟩,⟨2,43974,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2334c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,33137,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,43363,0x1210010001111,[.raw 2 0x1df7f55 37 0x137024b3d7d3c01963801e133019631019630032a072601fa22321d0a181e121e1104f11b]⟩,⟨2,75889,0x110010001112,[.raw 2 0x35f7f57 8 0x139020138020c04]⟩,⟨2,0x1d991,0x111001020011,[.raw 2 0x357dff5 12 0x13d013c0139060134022404]⟩,⟨2,46583,0x1101001020011,[.raw 2 0x177dff5 10 0x13d02013c0137013506]⟩,⟨2,81992,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,22351,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,978,0x10120111100,[.raw 2 0x3ddf55f 12 0x13c01370135060132020c04]⟩,⟨2,76977,0x1101110002,[.raw 2 0x3f5d5ff 6 0x13802013702]⟩,⟨2,1438,0x1011010201110,[.raw 2 0x1d77f57 29 0x534192f192d012b0220161602140210080f020d3c1501380137013106]⟩,⟨2,46079,0x1001010201110,[.raw 2 0x1f77f57 36 0x323d4b3619343233192f022b02271e1832160a120a10320c01e119013c01380237013108]⟩,⟨2,61422,0x11010101120,[.raw 2 0x3d7775f 19 0x536052d0220021d021804160a0d013d022404]⟩,⟨2,65091,0x1001010101120,[.raw 2 0x1f7775f 36 0x323d4b3619343233192f022b02271e1832160a120a10320c01e119013d013c0139022408]⟩,⟨2,5975,0x100101210001,[.raw 2 0x37dddfd 29 0x13801370131060534192f192d012b0220161602140210080f020d3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3234.length) := [(15355,0,0),(30847,0,1),(30942,0,2),(30974,0,3),(31038,0,4),(30663,0,5),(30865,0,6),(30732,0,7),(30818,0,8),(30744,0,9),(30741,0,10),(30781,0,11),(30734,0,12),(0x1839bd,0,34),(15339,1,1),(31625,1,2),(30121,1,3),(29600,1,4),(30639,1,5),(32072,1,6),(31633,1,7),(31210,1,8),(31075,1,9),(30908,1,10),(30799,1,11),(30965,1,12),(15423,2,2),(30060,2,3),(30608,2,4),(31388,2,5),(29950,2,6),(30408,2,7),(30841,2,8),(30863,2,9),(30995,2,10),(31245,2,11),(30979,2,12),(15663,3,3),(31399,3,4),(31310,3,5),(30483,3,6),(30502,3,7),(30903,3,8),(30950,3,9),(31045,3,10),(31256,3,11),(30965,3,12),(0x15a364,3,49),(0x345d8,3,59),(15283,4,4),(30845,4,5),(31863,4,6),(31385,4,7),(31058,4,8),(31105,4,9),(30970,4,10),(30881,4,11),(31009,4,12),(15760,5,5),(30143,5,6),(29758,5,7),(30665,5,8),(30680,5,9),(30689,5,10),(31336,5,11),(30716,5,12),(15073,6,6),(31215,6,7),(30633,6,8),(30659,6,9),(30860,6,10),(30174,6,11),(30757,6,12),(0xc8921,6,60),(15928,7,7),(30788,7,8),(30805,7,9),(30847,7,10),(29926,7,11),(30723,7,12),(15339,8,8),(30717,8,9),(30733,8,10),(30618,8,11),(30726,8,12),(15370,9,9),(30762,9,10),(30695,9,11),(30753,9,12),(15369,10,10),(30669,10,11),(30762,10,12),(53950,10,42),(0xe4a73,10,59),(15593,11,11),(30752,11,12),(15372,12,12),(0x38653,12,19),(9020,12,26),(0x23ab5c,12,34),(28448,12,43),(0x161769,12,48),(0x21922b,12,59),(26462,13,56),(0x1a917,13,57),(7294,13,59),(0x258bd,14,36),(23128,14,55),(0x37fdf,14,56),(0x76439,15,36),(91648,16,57),(36646,20,60),(57921,21,57),(20595,21,60),(0x1c2e7,22,23),(14723,22,24),(4465,22,38),(0x41de2,22,52),(0x55a46,22,53),(0x45b52,22,54),(55905,22,60),(0xb86dc,24,36),(0x6474a,24,49),(0x81ee5,24,54),(0x2ba7f,24,56),(0x1bf8c,28,54),(0x67293,28,60),(28113,29,29),(6417,29,43),(0x1e1c2,29,55),(0x7a95c,29,56),(87182,29,59),(0x730fb,31,57),(45611,31,60),(0x21138,32,34),(0x84d18,32,36),(0x4a461,32,48),(70034,34,43),(0x1eda0,34,47),(0x2fa65a,34,56),(0x1aea0,36,43),(0x14b15c,36,46),(0xa1caf,36,52),(0x40de40,36,56),(3282,37,43),(44465,37,57),(2449,38,54),(1867,42,43),(59558,43,45),(4056,43,50),(25228,43,51),(17915,43,59),(0xe075b,45,57),(0x616b2,46,57),(0xcf509,48,54),(0x2747b,49,58),(0x16688f,51,56),(0x75763,51,60),(0x165a11,54,59),(0x2ae8b,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(879,![2,31,-31,-11,33,0,-40,-10,-5,-5,3,-2,0]),(38048,![0,1,-2,-1,1,-3,2,4,0,0,0,-3,0]),(832,![1,15,-15,-14,6,-32,24,40,3,3,3,-26,0]),(11030,![1,-4,0,2,2,2,-3,4,1,0,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t3234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3234

namespace W113Vega13.C04.N3235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1d0fac7f8caae952f07f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x21c797b781b333d230afc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1ae0b66aff1b038f5430c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x64af29be645152663290,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,0xab67e84f1553974922bc,0x1100100211100,[.raw 2 0x17dfd5f 18 0x130020c04013c013801370136012c020c0c]⟩,⟨2,0x2a3534f4eb7d17b28c58,0x10120101100,[.raw 2 0x3ddf75f 23 0x13d020f3719320f31022b06180a170a12040f1a0d4113]⟩,⟨2,0xe139c351bc0382c42148,0x1010210101100,[.raw 2 0x1df775f 28 0x13d020c0419354132032b322406212e1d101806131e120a0d019b15]⟩,⟨2,0x28b232d4a8a1bfd280c0,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13d020c040538053505330a3205300221021a060d1411]⟩,⟨2,0x85b5d0554b5a4f2c8200,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13d020c040f320f31012b2823041d081c061a04130212040d2d15]⟩,⟨2,0x67396e30d2dded88c0ec,0x110020001111,[.raw 2 0x35fff55 35 0x139020a3d019b3c5f3346310226192502a2243a1956182617260e0e0d01d20c038b1b]⟩,⟨2,0x7aa0d935cb3f9be91cd8,0x110010201110,[.raw 2 0x35f7f57 37 0x2c53902ac3602ac2d0c2b0129012604d8230a20781c0a1a0182106e0f079d190138020c04]⟩,⟨2,0x1401e15d1b92ca3c68750,0x120010001111,[.raw 2 0x37f7f55 8 0x13902013c020c04]⟩,⟨2,0xb7786d915b991aa6c834,0x11010200111,[.raw 2 0x3d77fd5 31 0x143d053c0a39193805340a2c012b28220616060e060d281701370131012f06]⟩,⟨2,0x3e83b6ce2f3aa48b0010,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012e020c04]⟩,⟨2,0x1065033a011e35cb544c,0x1001101210001,[.raw 2 0x1f5ddfd 37 0x138020c0402c53902ac3602ac2d0c2b0129012604d8230a20781c0a1a0182106e0f079d19]⟩,⟨2,0x275fc4f589f236cffff0,0x211010001111,[.raw 2 0x3d77f55 21 0x53b0f390533021d021c041802160f0f0131020c04]⟩,⟨2,0x205ee2c26e0d3d6ec641c,0x1001010201110,[.raw 2 0x1f77f57 44 0x323701e13602933403f43302932f162b022714196e1802b6166e126e1002de0c0aad1b013c01380237013108]⟩,⟨2,0xff2e854f0f7e5816a45c,0x101201010011,[.raw 2 0x377ddf5 28 0x19354132032b322406212e1d101806131e120a0d019b15013d020c04]⟩,⟨2,0x13abbebe3ee9b21310a0c,0x101021010011,[.raw 2 0x377ddf5 23 0x538053505330a3205300221021a060d1411013d020c04]⟩,⟨2,0x4210735a0d692ca98e0,0x1201110001,[.raw 2 0x3f7d5fd 39 0x1380204a63d06873703a9337d3002ac2f0c2b022602de2401f01d46181410320f0ac60c06871b]⟩,⟨2,0xa4eced7a09c86252a318,0x1010010101120,[.raw 2 0x1df775f 32 0x13c01370136020c0819354132032b322406212e1d101806131e120a0d019b15]⟩,⟨2,0x6b8bdb5afbc553affb8,0x11011200011,[.raw 2 0x3d75ff5 18 0x13c013801370136012c020c0c0130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3235.length) := [(0x66c7354aeafde68cd110,0,41),(0x67556ddd57e683c66be0,10,38),(0x12ee824f2844e367d09dc,12,38),(0x41eb393bf5295d9cb2c4,12,39),(0x1563ad40b9d6c12abfa8,12,42),(0x862f4f0d57348bbac204,13,13),(0x30444a42543a4ae9d818,13,22),(0x19624e848ad7de26cad7c,13,51),(0x22169dc5c61885abdc90,13,58),(0x276aa5336cc6a0e30308,14,33),(0xac4c507ddc32d04c0c24,14,46),(0x12315a8a2d1de5ce0fe34,14,47),(0x21ddd20e0bd820a1e0670,14,54),(0x3a783b45bcb52862e1304,15,55),(0x5a97643ae7e2387e3568,16,43),(0x169429b8db5808e968684,18,18),(0x2bcb8ad67cbd9221724,18,43),(0x370f670737e8d627ac440,18,48),(0x483c60b10ba6e61e569bc,18,49),(0x41c077230e7ec0705fa8,19,43),(0x1b3f15a1cec5d48d7cf8,21,23),(0x6b0dff9fb2952b325fc4,21,51),(0x73707af0ed63307fabcc,21,54),(0x16b0e23985ea3ac59ab98,22,23),(0xad5628f0f87a78ca5e78,22,36),(0x149c0161157cc523a2d68,23,25),(0x165a4ad525f8bac62d200,24,29),(0x4497ff0416c45353c9d90,24,35),(0x108b2327097e8e45788750,24,36),(0xc257555b8a48c7704918,24,49),(0x7200645870b581557a414,24,54),(0x709c0081c3c2c8676fa64,24,60),(0xed80c9b14bddbf4e448,26,43),(0xcfb8961865d19e5a71cc,26,54),(0x1e9da538dac13674f4cf0,26,55),(0x3efb8b66245babbec82b0,27,60),(0x472f0d6291e9c17a6f4,28,43),(0x10e86cbb24c2994e01aa0,29,29),(0xfd944ec8a414f9c62864,29,52),(0xc6b0e9b1b17acacb0d2c,30,57),(0x328ee8c5d19e061221a8c,31,46),(0x236344737449b07bfb57c,31,57),(0x1c8d0973418596f8bc288,31,59),(0xfe4dfc9b2fb48b5214b8,31,60),(0x1aa611a72cc8912218b10,31,61),(0x2ff466e1a28fff4055f8,32,32),(0x5dd3b503707a07aa0a344,32,49),(0x1a0f014b386c3ca178800,32,61),(0x4228c9be7fd95918dc60,33,33),(0x188453836357effb37f4,33,57),(0x63e1b2a4acde9c494174,35,43),(0x9603ba8e271a69e11742,38,47),(0x6b40f8f6a713e6aa6bfc,38,54),(0xf981e34c955df847df5a,38,55),(0x1b9e725d9a848055dce,39,43),(0x6a6e62262c7cebdf01f6,39,56),(0x1e4dd0201816d2ee4b36,40,41),(0x477e0003e7b160e24c86,41,52),(0xd45cb93a08c19154fa30,41,56),(0x8f42b2db541245b2e308,41,57),(0x7ebb2ec0e1d1d937c76,42,43),(0x77487bd17a45798c63ec,42,55),(0x1c48a090df2ff3f91f6c,42,61),(0x7b996f2867492391f3,43,43),(0x36d5f1ecb0f9e6609f6a,43,50),(0x52eb61d1593050c48344,43,51),(0x16447cd293a03b951618,43,57),(0x2acab2c0e3852211d8810,48,48),(0x87ab6837f2ceed7cc7c14,51,59),(0x936c777a0b606baecf775,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3235

namespace W113Vega13.C04.N3236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38e41,0x1011010200111,[.raw 2 0x1d77fd5 31 0x143b1938012b0a243c2202180c160215140e020d280c320a3c190131020304]⟩,⟨2,0x20de1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,81646,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,41928,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02012e020c04]⟩,⟨2,54861,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,18223,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902012f02]⟩,⟨2,38672,0x1011010201110,[.raw 2 0x1d77f57 29 0x534192f192d012b0220161602140210080f020d3c1501380137013106]⟩,⟨2,12451,0x1001010201110,[.raw 2 0x1f77f57 44 0x323701e13602933403f43302932f162b022714196e1802b6166e126e1002de0c0aad1b013801370131020a08]⟩,⟨2,96112,0x110021000111,[.raw 2 0x35fdfd5 19 0x12e020a3b052d021d041802160212140c0f0f]⟩,⟨2,38441,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,0x21935,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x1b259,0x101101010021,[.raw 2 0x375ddfd 32 0x41321930032b322406212e1d10180a17061314120a0d019b170136020c020a06]⟩,⟨2,1298,0x100101210001,[.raw 2 0x37dddfd 29 0x13801370131060534192f192d012b0220161602140210080f020d3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3236.length) := [(3703,0,0),(8685,0,1),(8969,0,2),(9012,0,3),(9422,0,4),(8614,0,5),(8332,0,6),(7759,0,7),(9384,0,8),(8082,0,9),(9016,0,10),(8227,0,11),(8514,0,12),(61343,0,20),(0x1ba677,0,22),(0x206081,0,29),(0xb2bb4,0,45),(0x62902,0,51),(0x4dfc3f,0,59),(4251,1,1),(8233,1,2),(7928,1,3),(8225,1,4),(8516,1,5),(9155,1,6),(9011,1,7),(9056,1,8),(8697,1,9),(8855,1,10),(8724,1,11),(8741,1,12),(4219,2,2),(8306,2,3),(8238,2,4),(9169,2,5),(8616,2,6),(8390,2,7),(8788,2,8),(8952,2,9),(8728,2,10),(9135,2,11),(8776,2,12),(4558,3,3),(8821,3,4),(9171,3,5),(8259,3,6),(8312,3,7),(8449,3,8),(8873,3,9),(8564,3,10),(8974,3,11),(8731,3,12),(4109,4,4),(8825,4,5),(8664,4,6),(8968,4,7),(7707,4,8),(9174,4,9),(8169,4,10),(8993,4,11),(8667,4,12),(4634,5,5),(7774,5,6),(7654,5,7),(8347,5,8),(8670,5,9),(8410,5,10),(8864,5,11),(8557,5,12),(4481,6,6),(9225,6,7),(8831,6,8),(8163,6,9),(8656,6,10),(7977,6,11),(8483,6,12),(4608,7,7),(9252,7,8),(8004,7,9),(8930,7,10),(7841,7,11),(8544,7,12),(3533,8,8),(9237,8,9),(7757,8,10),(8796,8,11),(8466,8,12),(4027,9,9),(8885,9,10),(8337,9,11),(8513,9,12),(4073,10,10),(8655,10,11),(8501,10,12),(0x23fa03,10,14),(0x224722,10,22),(0xd2972,10,29),(0x409bd7,10,36),(0xb3c68,10,51),(0x39888a,10,59),(4262,11,11),(8477,11,12),(4292,12,12),(0x10836d,12,18),(0xedf3e,12,24),(0x26d055,12,26),(28006,12,42),(0x197291,12,48),(0x68698,12,53),(0x1be305,12,56),(29813,13,29),(5047,13,43),(72895,14,29),(0xab464,14,36),(0x30857,14,45),(0x38e94,14,55),(0x97b7a,14,57),(13123,20,43),(0x2a2b4,20,56),(77378,20,59),(66688,22,22),(11311,22,43),(0x8488a,22,52),(0x3c9de,22,59),(84577,24,29),(0x2f930,24,36),(0xafcdb,24,49),(85719,24,51),(0x9f173,24,54),(25688,24,55),(0xb8405,24,59),(14706,27,43),(0x200b9,27,59),(0x43220,28,59),(30719,29,33),(7169,29,43),(0x6838f,29,52),(0x4c634,29,56),(0x6eb7d,29,59),(24216,31,57),(9394,32,34),(0xabfea,32,36),(0x5650d,32,48),(0x50deb,33,34),(0x6432e,33,36),(40854,34,43),(0x249f2,34,47),(45237,34,56),(37292,36,43),(0x12568c,36,52),(0x10d100,36,57),(1320,42,43),(148,43,43),(36542,43,45),(1026,43,50),(42302,43,55),(11813,43,59),(0x283c8,45,56),(0x74eaf,45,57),(27046,47,48),(0x58b99,47,57),(43413,48,59),(0x1094f0,51,56),(0x72539,51,57),(0xe8da3,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(442,![8,-13,16,21,5,35,-32,-40,-8,9,-4,20,0]),(52219,![1,4,-3,1,4,-3,-4,0,-1,4,0,-2,0]),(1797,![40,1,3,-13,-1,1,-21,9,20,-20,5,-5,0]),(1367,![32,2,-2,-5,-27,1,5,18,-40,22,-21,13,0])]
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
theorem conclusion : AffineWireTree.Solves t3236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3236

namespace W113Vega13.C04.N3238
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3238.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5fc3fcc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xb006a0e,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13a0139013606013701310128020a08]⟩,⟨2,0x5fa2ad2,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13a01390136020a0801370131012806]⟩,⟨2,0x63b3929,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x26e67a5,0x1211010000111,[.raw 2 0x1d77fd5 8 0x13a020131020304]⟩,⟨2,0x646278,0x1110020001111,[.raw 2 0x15fff55 27 0x137020f39193823351e2d05250a24021902180217020e020d3217]⟩,⟨2,0x1a44c76,0x1110010001121,[.raw 2 0x15f7f5d 28 0x137021e3919385036322f022b022901270a202a1d0a190a18018217]⟩,⟨2,0x38d7b9,0x2110010001111,[.raw 2 0x35f7f55 6 0x13702013902]⟩,⟨2,0x33c6c5f,0x1110010001112,[.raw 2 0x15f7f57 6 0x13702013802]⟩,⟨2,0x1fe256b,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,0xc25d482,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x18c82eb,0x1121110000,[.raw 2 0x3f5d5ff 27 0xf39193823351e2d05250a24021902180217020e020d3217013702]⟩,⟨2,0x27513b1,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,0xae8833,0x100101211001,[.raw 2 0x37ddd7d 16 0x1370131012806013a01390136020a08]⟩,⟨2,0x3a848c5,0x101101010021,[.raw 2 0x375ddfd 30 0x19354132032b322406212e1d101806131e120a0d019b150136020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3238.length) := [(0x1f847,0,0),(0x3f192,0,1),(0x3f284,0,2),(0x3f0db,0,3),(0x3f096,0,4),(0x3f110,0,5),(0x3f108,0,6),(0x3f021,0,7),(0x3f03d,0,8),(0x3f03f,0,9),(0x3f053,0,10),(0x3f0f8,0,11),(0x3f0c2,0,12),(0x35ca9202,0,51),(0x1f561,1,1),(0x3ee88,1,2),(0x3f2b5,1,3),(0x3ef58,1,4),(0x3f5f6,1,5),(0x3f4d6,1,6),(0x3ef81,1,7),(0x3efcd,1,8),(0x3efb1,1,9),(0x3f1cb,1,10),(0x3f4b4,1,11),(0x3f330,1,12),(0x1f5aa,2,2),(0x3f21f,2,3),(0x3f437,2,4),(0x3ef82,2,5),(0x3ef29,2,6),(0x3f47d,2,7),(0x3f44b,2,8),(0x3f410,2,9),(0x3f28a,2,10),(0x3f0ab,2,11),(0x3f279,2,12),(0x1f808,3,3),(0x3eff6,3,4),(0x3f00b,3,5),(0x3f0d4,3,6),(0x3f0b6,3,7),(0x3f0ca,3,8),(0x3f121,3,9),(0x3f16d,3,10),(0x3f07e,3,11),(0x3ef6a,3,12),(0x5a3934b8,3,48),(0x2b418857,3,58),(0x1f5c0,4,4),(0x3f5ad,4,5),(0x3f695,4,6),(0x3ec88,4,7),(0x3ed3a,4,8),(0x3ed97,4,9),(0x3f188,4,10),(0x3f41b,4,11),(0x3ef3c,4,12),(0x1f53f,5,5),(0x3eb09,5,6),(0x3f555,5,7),(0x3f4a5,5,8),(0x3f4aa,5,9),(0x3f0ae,5,10),(0x3ec55,5,11),(0x3f033,5,12),(0x1f58f,6,6),(0x3f566,6,7),(0x3f496,6,8),(0x3f44a,6,9),(0x3efd7,6,10),(0x3eca0,6,11),(0x3f183,6,12),(0x1f679,7,7),(0x3ed02,7,8),(0x3ed2f,7,9),(0x3f075,7,10),(0x3f3ca,7,11),(0x3f088,7,12),(0x1f70e,8,8),(0x3edea,8,9),(0x3f090,8,10),(0x3f383,8,11),(0x3f052,8,12),(0x1f709,9,9),(0x3f068,9,10),(0x3f355,9,11),(0x3f0c3,9,12),(0xd19cfd81,10,10),(0x3f087,10,11),(0x3f1ac,10,12),(0x8b7f72c,10,14),(0x2fd58bcf,10,24),(0x115bba9c,10,27),(0x7a3c4ee,10,31),(0xe0a2f6fa,10,36),(0x248ed6b,10,38),(0xd85591da,10,54),(0x1f6d5,11,11),(0x3f065,11,12),(0x1f76d,12,12),(0x2c84dd88,12,23),(0x512db64f,12,24),(0x1a67730,12,36),(0xf6a4357,12,43),(0x5e07b9f0,12,47),(0x2dd1ce08,12,54),(0xa08d8ea,13,22),(0xfaf2b3d,13,55),(0x1a2f51e2,13,57),(0x141384ca,14,54),(0x1087eacc,14,55),(0xfe1f067,15,36),(0x1326ce,15,43),(0x8c8489,16,43),(0x76ffb8,20,43),(0x9e4d52c,20,55),(0x1ae29ca,20,56),(0x39c820e,22,22),(0x8170889,22,24),(0x803a491,22,51),(0x127c9d09,22,52),(0x549a0de,22,54),(0x6f98056,22,56),(0x26ec19e,22,58),(0x2fccd86,24,29),(0x3d0b6a78,24,36),(0xa7cc498,24,40),(0xfdee329,24,47),(0x25243ada,24,49),(0x38e8ebf4,24,54),(0x3d728a6,24,57),(0x10990ab,25,55),(0xc926aea,26,57),(0x2ddcae,27,55),(0xc17c77b,29,52),(0x9d21594,29,54),(0x34272bde,29,57),(0xa8d101f,31,55),(0x417a9f98,32,36),(0x18c34ff,32,48),(0xb5d9d08,34,40),(0x1c9a650,34,43),(0x24dcdbf8,34,56),(0xa49b888,36,43),(0x1dfe071c,36,48),(0x6158b8d2,36,52),(0xa3be20b9,36,55),(0x13996098a,36,56),(0x3b0dd791,36,58),(0x1ef32,41,43),(0xdc60f6,41,55),(0xf148a,43,43),(0x29568b8,43,45),(0x233a590,43,51),(0x28f7bca,43,54),(0x136c658,43,58),(0x6551dd2,47,48),(0xf994a41,51,56),(0x210be4f3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x113894,![8,-10,11,10,39,14,-40,-32,-6,-6,0,15,0]),(0xdf9ff,![3,24,-19,-3,34,-40,-37,33,26,26,0,-28,0]),(0xab927c,![0,1,-2,-2,2,-2,0,4,-1,-1,0,-2,0]),(0x1b263,![1,-12,24,17,-18,16,-5,-40,10,5,3,20,-5]),(0x2b3fc14,![1,-1,2,-3,1,2,-2,0,3,-4,1,-1,0]),(0x95e70,![5,20,3,-28,-33,-6,21,-1,-3,5,29,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t3238 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3238

namespace W113Vega13.C04.N3239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xea346803e772f1e61d84,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3ce5afc6aa801225639fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x12db34230bb48e96d3a02,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x26ea74a87cb1d4eebbee8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,0x21fb6037b39cecd58dafa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x94266251dd8d7549da50,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020904012e020c04]⟩,⟨2,0x873fc2ff6921a07ae4,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,0xf6ccc6f2d84f29b6cd66,0x1110010001211,[.raw 2 0x15f7f75 11 0x137021938012b01261907]⟩,⟨2,0x430697331301f44af728,0x1110010001121,[.raw 2 0x15f7f5d 29 0x1370202ac3a7d397d33182b0c290227461d781c46194618321404d817]⟩,⟨2,0x190f10226e2850c5e2020,0x1111010002111,[.raw 2 0x1577fd5 8 0x137020904013a02]⟩,⟨2,0x3392308ecfc0d61ddcc68,0x101101010021,[.raw 2 0x375ddfd 30 0x19354132032b322406212e1d101806131e120a0d019b150136020c020a06]⟩,⟨2,0x82ddb8991332a5ffdb4,0x200100111101,[.raw 2 0x3fdf55d 10 0x130020004012d020c04]⟩,⟨2,0x1176ea6178cecc0735676,0x110101020011,[.raw 2 0x35ddff5 34 0x1963a019637019631062b012902ac240a21781d3c0d02ac0a02ac0003db17013402]⟩,⟨2,0x2ea5951e15d5f2211834,0x101101210000,[.raw 2 0x375ddff 33 0xa3919381e3319310a30012632220a1d021c0811020e55170136020c020a020008]⟩,⟨2,0x97af4018941d2d2a787a,0x101101210001,[.raw 2 0x375ddfd 31 0x3738143205312d3001290a22021d061c0812020f0e0e5a170136020c020a06]⟩,⟨2,0xcfbf1c5f4d938a222d1c,0x1001010121100,[.raw 2 0x1f7775f 34 0x1340201963a019637019631062b012902ac240a21781d3c0d02ac0a02ac0003db17]⟩,⟨2,0xb2da9fbdb2c3eba97ac,0x1111010200110,[.raw 2 0x1577fd7 25 0x192d062b0527062604d8223c0e320d320c02ac11013a020004]⟩,⟨2,0x6355215962b1a6e87d74,0x1101010200110,[.raw 2 0x1777fd7 33 0x37346433042b022a01c822021314120210140f160e5a0c019b17013a020a020006]⟩,⟨2,0x2aa1bfe8b434ff1026b16,0x1001010101120,[.raw 2 0x1f7775f 66 0x323701e13602933403f43302932f162b022714196e1802b6166e126e1002de0c0aad1b01963a019637019631062b012902ac240a21781d3c0d02ac0a02ac0003db17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3239.length) := [(0x27ea7550bb19629b46668,0,18),(0x24ddf65535ce3697851b8,0,41),(0x1b8b61ece37e817cb89e8,10,27),(0x2f7591df53fed6756e58c,10,42),(0x6d4a1f112315cbb28ee74,13,29),(0x14aed63d15132c05c96dc,13,36),(0x6f77acefb44f8adebd772,13,57),(0x277cd376881477b503180,14,14),(0x41dfa86c82d290241d20,14,31),(0x1f4b39498e0ae00030e6,14,39),(0x1518238c232b0ba489a0,14,42),(0x89a670040619db50650be,14,51),(0x303ce95e745b3bfee17f8,15,36),(0xe76dda2866b3ae4c8814,17,55),(0xbf43ae4411c2a13f9ef34,18,35),(0x42f029559b8a38779772,18,43),(0x813fadf375681914f4a2,18,49),(0xc5e212639cb3db50b41d2,18,55),(0xa778653072dab48a0b59e,18,57),(0x1e85718007e3e699358a8,19,58),(0xb715fffc77315709a118,20,46),(0x297fd031979eb0334262a,21,51),(0x253706ab974e6f1fe2720,21,55),(0x80019d879567ede76e810,22,35),(0x34a9ffd59906e8998d10,22,38),(0x9e106711ac4ae3bdbc1a0,22,52),(0x4ee066ae74554d4cd5956,22,54),(0x7d4573685e6e97fc52d5a,23,56),(0x19db1f779b614650c2de8,24,24),(0x6901e42b4b2492ae81c38,24,36),(0x8ef3315a957cf6755424,24,41),(0x20b14ee1a2c77f1db2b20,24,51),(0x56595df2cb0298d8145de,24,57),(0x43bc7f99cf01d5eb1bb7e,25,55),(0xe36f267ab3704d1a1ee4,25,57),(0xd95849fb2f05fe742a20,26,55),(0x1361715e05753d04f0654,26,58),(0x14aed63d15132c05c96dc,27,36),(0x3507195ac8f4f2a3751f8,28,49),(0x4ecd8e62aa7b798271a0,28,56),(0x47671b2d2d09cb8f72212,28,58),(0x15f6dfb032055cf60c7fc,29,29),(0x3be8e55484889a1374f40,29,36),(0x14ec5b71afdbd6796820,29,43),(0x7219a5a82cee9f781f86c,29,49),(0x1d87c17c233f10a5d1510,29,56),(0xdfcccc59325828ee946a,29,57),(0x5543aa44bb05ac4845a82,29,58),(0x29a3f71f94c82673dc2e6,30,55),(0x31e2b75356c746bb81350,32,34),(0x4d8be95ad5635f748f50,32,42),(0xf854d35f76bc214539a2,32,48),(0x15b8741927d37f00a56d8,33,36),(0xbd9a6af69fd104993df86,33,55),(0x14d2542f9d4649f5ba65c,34,43),(0x10f614471ab39765a1874,36,38),(0x816e4655d061a65c972,36,41),(0x17fcb4ee2e16de97dac92,36,43),(0xe615aec5424799d885d1,38,55),(0x2dbecad93172c456d9d60,38,58),(0x660ec030bccd0efca15,39,43),(0x96ef6e43c1ed58ea34c8,39,56),(0x73f711c106fb17591da5,39,58),(0x7cac72f4b13ea673ed9a,41,55),(0x9de9f4e1a0ed5b4300d3,41,58),(0xb26afebe5e2cbfecc27,42,43),(0x3bb28c5a12831152eea2,42,48),(0x18d5485658ac69ba1f5d,43,48),(0x1c1b43b868fc4dcf1201,43,49),(0x31aa90acb158d3743eba,43,51),(0xc883c2b139100b89b84e,43,57),(0xd3702d0c7bc7f0fd1fae,43,58),(0x13c1a5dee7a952f6d8ac7d,48,49)]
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
theorem conclusion : AffineWireTree.Solves t3239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3239

namespace W113Vega13.C04.N3244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,83541,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,20365,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,58864,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040137020c04]⟩,⟨2,31376,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013702]⟩,⟨2,10180,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020304013702]⟩,⟨2,29043,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,39432,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,29197,0x120111100,[.raw 2 0x3fdf55f 8 0x13502012c020c04]⟩,⟨2,36998,0x110010201111,[.raw 2 0x35f7f55 12 0x12e02220203060137020c04]⟩,⟨2,97642,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13801370136020c080131020a0203020008]⟩,⟨2,0x1b799,0x1001010100120,[.raw 2 0x1f777df 16 0x13801370136020c08013b0224020306]⟩,⟨2,7276,0x1110210001111,[.raw 2 0x15f7f55 10 0x1380224020306013702]⟩,⟨2,87847,0x1000110121100,[.raw 2 0x1fd775f 8 0x135020c04013b02]⟩,⟨2,44979,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012e020c04]⟩,⟨2,35853,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370200040136020c020b020a08]⟩,⟨2,0x2cd0b,0x111001020011,[.raw 2 0x357dff5 8 0x13b020135020c04]⟩,⟨2,88377,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,2930,0x1110010201110,[.raw 2 0x15f7f57 14 0x136020c020b020a080137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3244.length) := [(4675,0,0),(9324,0,1),(9462,0,2),(9463,0,3),(9442,0,4),(9444,0,5),(9302,0,6),(9359,0,7),(0x3175f,0,8),(9346,0,9),(9384,0,10),(9428,0,11),(9351,0,12),(0x3de0b,0,18),(0x285fb,0,20),(0xeb6f8,0,24),(0x52b81,0,29),(7296,0,31),(0x6cb450,0,36),(0x12f2a0,0,51),(0xe3db4,0,56),(0x155680,0,57),(5275,1,1),(9043,1,2),(9309,1,3),(8856,1,4),(8984,1,5),(9786,1,6),(9022,1,7),(9406,1,8),(9759,1,9),(9296,1,10),(8846,1,11),(9392,1,12),(4862,2,2),(9224,2,3),(9380,2,4),(9503,2,5),(9394,2,6),(9497,2,7),(9317,2,8),(9223,2,9),(9459,2,10),(9672,2,11),(9389,2,12),(0x2135ae,3,3),(9428,3,4),(9377,3,5),(9502,3,6),(9473,3,7),(9435,3,8),(9457,3,9),(0x14e5f7,3,10),(9374,3,11),(9386,3,12),(0x1ce96,3,13),(5044,4,4),(9762,4,5),(8680,4,6),(9422,4,7),(9410,4,8),(9282,4,9),(9407,4,10),(9729,4,11),(9415,4,12),(5090,5,5),(8748,5,6),(8788,5,7),(9365,5,8),(9374,5,9),(9477,5,10),(9712,5,11),(9407,5,12),(5159,6,6),(9860,6,7),(9424,6,8),(9418,6,9),(9346,6,10),(8997,6,11),(9416,6,12),(5194,7,7),(9444,7,8),(9177,7,9),(9326,7,10),(9408,7,11),(9345,7,12),(4723,8,8),(9426,8,9),(9399,8,10),(9341,8,11),(9417,8,12),(4750,9,9),(9379,9,10),(9222,9,11),(9372,9,12),(4696,10,10),(9412,10,11),(9409,10,12),(0x105cee,10,14),(0x9f12f,10,22),(0x37a7d,10,31),(0x13f850,10,57),(4855,11,11),(9400,11,12),(4668,12,12),(0x94ca7,12,17),(0x937f3,12,18),(0xcacef,12,24),(0xae5f1,12,40),(37687,12,43),(0x69000,12,47),(0x273560,12,52),(0x14eaf4,12,56),(0x1b5ce9,12,57),(0x26a08,13,29),(0x2896c,14,36),(5245,14,43),(56260,14,46),(0x59506,14,54),(11584,15,36),(44501,18,55),(0x45d9a,18,58),(56241,22,25),(68306,22,33),(0x3e1be,22,35),(0x5f52a,22,36),(0x26698,22,46),(0x31eac,22,49),(0x1ef1d,22,54),(94553,22,55),(0x4a1de,22,58),(90946,22,59),(0x6113c,24,36),(0x11c01a,24,54),(53194,24,58),(0x35df6,28,54),(0x53384,31,36),(6946,31,54),(0x10c60b,32,36),(0x5999b,32,48),(0x2b3b9,32,54),(0x82355,34,55),(0x1c3ca,36,43),(0x279b7,36,52),(0xd9630,36,58),(23740,43,45),(21709,43,46),(6026,43,49),(53485,43,51),(10375,43,57),(0x27b81,48,48),(0x10d435,54,56),(0x7406c,54,57),(0xbbfb5,55,55),(0x46da2,55,58),(83519,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81,![1,19,-30,3,40,-24,-30,22,5,9,-8,-8,0]),(2556,![1,-29,11,3,4,-16,13,40,0,-12,0,9,0]),(193,![3,-35,12,-3,31,33,-40,-13,-3,-9,3,25,0]),(81832,![0,2,2,1,0,-2,-1,-1,0,-2,4,2,0]),(1038,![14,-6,-13,40,-2,6,3,0,-8,11,13,2,0])]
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
theorem conclusion : AffineWireTree.Solves t3244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3244

namespace W113Vega13.C04.N3245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x7c23267c2620928a597e0,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x974e6834e4facd832de3e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x491a1be99e5fb7c0d9178,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13b020f3a0a36061f021e061d061c021a120d2d11]⟩,⟨2,0x5481e23b0b254e4b5c22a,0x1001010200110,[.raw 2 0x1f77fd7 48 0x4bf3b05a33a01c83904bf3706d233392b1029012701af2501c82305ee2203a41617ea0c11fc1b0131020a0203020008]⟩,⟨2,0x2b9c96bbe94ae8b985a8e,0x1001010200111,[.raw 2 0x1f77fd5 41 0x1af3b323a02c539019637092b042a02ac225a19641628150a12320c03900006871b0131020a020306]⟩,⟨2,0x21a0b47ee92898399baae,0x200100111101,[.raw 2 0x3fdf55d 10 0x130020004012d020c04]⟩,⟨2,0x26d2ee124977aac4d663a,0x120110100,[.raw 2 0x3fdf5df 12 0x13a022404012c020c020306]⟩,⟨2,0xa1d1105c1f2302a106c,0x10120110100,[.raw 2 0x3ddf5df 14 0x13a0224020a060132020c020306]⟩,⟨2,0x5cb245eaf540c5e219adc,0x1000010101120,[.raw 2 0x1ff775f 26 0x136020c040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x7115327d88070aca6911e,0x1201010000111,[.raw 2 0x1f77fd5 10 0x139020131020a020306]⟩,⟨2,0x24d8706d336eb39e056d0,0x1010201110,[.raw 2 0x3f77f57 39 0x5bc3605a3331b2b0127012602981c0a1b1e1a0284180284160a140af8170131020c020a020008]⟩,⟨2,0x2656b1ca2ffabff1f1aa2,0x1010201111,[.raw 2 0x3f77f55 27 0x536193537321e30012b1e28021b021a22165a130131020c020a06]⟩,⟨2,0x7d15f39d261795d034c84,0x1000010201110,[.raw 2 0x1ff7f57 23 0x136020c04053805370531021d041c0215020f0a000f11]⟩,⟨2,0x83ffccdb2cd8baf3c5c8,0x201011000011,[.raw 2 0x3f75ff5 10 0x132020130020c020a06]⟩,⟨2,0x17f6e398681f5a6185ae8,0x10010101120,[.raw 2 0x3df775f 31 0x136020a0401af3b072b0421021f461d0418021406134812020e4a0d01be17]⟩,⟨2,0xc4b5f61e4b08c295df670,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x6b1cee93a7ecf3c71a18,0x1000120101101,[.raw 2 0x1fdf75d 19 0x13b0200040536052d0220021d0218040d0a0d]⟩,⟨2,0x9e36e63575f514c07932,0x110010201110,[.raw 2 0x35f7f57 14 0x136020b020a060137020c020006]⟩,⟨2,0x33df3f25530d4cdc0518,0x1110010201110,[.raw 2 0x15f7f57 14 0x136020c020b020a080137020004]⟩,⟨2,0x6a19cd9bc6f3982d5a2ae,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012e020c04]⟩,⟨2,0x101c8a2b4fbe3c528b802,0x1020110100,[.raw 2 0x3f7f5df 12 0x13a02012c0224020c020308]⟩,⟨2,0x135b4c4c8d7cb6e512fd6,0x1011011200011,[.raw 2 0x1d75ff5 16 0x1370136012c040c020a02000c013002]⟩,⟨2,0x41553bb4504904af74eb8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x267ee121fa979806f1b66,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x6016c77c298b8be7f662,0x111021001011,[.raw 2 0x357df75 12 0x12c020304013a0224020c06]⟩,⟨2,0x2ae6253daa913759c8d4e,0x111021010010,[.raw 2 0x357ddf7 19 0x536052d0220021d0218040d0a0d013b020004]⟩,⟨2,0x1ac231a89ae0698ac2116,0x100101211001,[.raw 2 0x37ddd7d 42 0x131020302000601af3b02ac3a01af3702de2d162b022a05294b2502de2201aa160a940c07b60a078419]⟩,⟨2,0xcc97ef12f2da783199a6,0x2101111000,[.raw 2 0x3fdd57f 8 0x137020304013802]⟩,⟨2,0x10e7c0f3fb597672c7c0,0x1000110201101,[.raw 2 0x1fd7f5d 32 0x13b02000401e12f01e12d0b2b012903902303c2225a20461d141c640d03c215]⟩,⟨2,0x285d6b07dc620261d274,0x1100101211001,[.raw 2 0x17ddd7d 42 0x131020c02030200087d3b02c53a01963701af3602ac2d0c2b072a02ac223c1d78160a1407b60a06a019]⟩,⟨2,0x1c2d2be20ec65379eae4,0x1001011200011,[.raw 2 0x1f75ff5 16 0x1370136012c040c02000a0130020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3245.length) := [(0xb6fde2ed580fcdc4c3bc,0,39),(0x77e95d1d2b8516d9acb26,0,41),(0xd7b7d5b047ea903b07b20,3,25),(0x15c48a0efc8e1c6362a84,3,26),(0x3ee732f9aa652ccdfd8c,3,38),(0x44ef489a7f7e36a646cd4,3,41),(0x2da08b4fcd64624ffb70c,10,42),(0x7d65e555fdcee5812be1a,12,38),(0x7b2c1143e9b1bc8b334de,12,43),(0x60f52ad3dba14afdb9a54,13,13),(0x17c2d9c4eefdaff00f8c7c,13,14),(0x9f0961c857f93615ed5c,13,18),(0x4b78753f5252f241018a,13,43),(0xa15d859ba112ade81198,14,14),(0x7d555ea2a5b88fce29ba4,14,33),(0x7290b834c7ab23694e8f0,14,51),(0x3cf857f7e915bfd6752f0,15,33),(0x94ea12c606dd712e01bcc,15,48),(0x3a39b2e15ddd73f0a9d6,16,43),(0x1486a63cebc5552a45d806,16,52),(0x2d1a3e10c4b185e9b621c,18,18),(0x5a30355896d9960f0248,18,24),(0x128c8bf9ba0787d0caeac,20,22),(0x969669d729840ecc92c92,21,59),(0x219fdf40cd8d7371635f8,22,22),(0x11dc5ce30000ae4eb1aa0,22,23),(0xadcb36213b228954b8b8,22,24),(0x45df964f6cc73a89870e8,22,31),(0x161a5cd306cebaa60c3a,22,43),(0x58e765964c43b87f2eb68,22,54),(0x1802f894a178c99e0b3220,24,35),(0x121149a0cee0a615f9f0ec,24,54),(0x1f80032af925b15c0538d2,25,52),(0xdd73390482380a8ca034,26,26),(0xb8e4e52c008dddedaec8c,26,54),(0xe77aaa642e497b690f7da,28,49),(0x2853afd89af777d9c58fe,28,55),(0x2780019ec54327eb2dc54,29,29),(0xc87ff9d7ad8417e2adfc,29,43),(0xb5ed715d0e19771c89d0,29,49),(0x1f488886ff4866197d7330,29,55),(0x527fe008fc0774d85b9d0,30,58),(0x11d0c7889dca6bab82a94,31,32),(0x2030f071b5a445b20e10,31,43),(0xaca89f5727ad8e38d376a,31,46),(0xda4a4ec11c699d4feb878,32,32),(0xde3d980fda32daa8626c,33,46),(0xed3969321fbc3e90a67ee,33,54),(0x32f75ecda31b39189c8ae,36,43),(0x2824da6e2ce211be7abb5,38,54),(0xac1717a7a6d270835961,38,59),(0x21453fbfcf7b82c13b30,39,43),(0x3a20bedc16d23b959c5b,41,43),(0x222099ccedb3c08f90732,41,58),(0x8e4aff98f3d65c97d20c,42,55),(0x2065373c17a5f5cad25e8,42,59),(0x321ee055c4cfa7acbc81,43,43),(0x326221fa9f9af745c51ac,43,50),(0x21b695a4d7bd857e0fda6,43,59),(0x37d0a245600220b5eb334,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3245

namespace W113Vega13.C04.N3246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,79272,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x22ce3,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2c7a9,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,34840,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020137020304]⟩,⟨2,0x325fb,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,68885,0x1110012001111,[.raw 2 0x15f7f55 10 0x13a0134012e06013702]⟩,⟨2,11142,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0138013506013702]⟩,⟨2,0x34701,0x1001010200110,[.raw 2 0x1f77fd7 18 0x13801370136020c080131020a0203020008]⟩,⟨2,3694,0x1011010200110,[.raw 2 0x1d77fd7 18 0x13801370136020c020a0a01310203020006]⟩,⟨2,54251,0x1011010200111,[.raw 2 0x1d77fd5 18 0x13801370136020c020a02000c0131020304]⟩,⟨2,2053,0x1101210000,[.raw 2 0x3f5ddff 31 0x13702323a0f390f360a30372e32233222081a121608120210140f040d691b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3246.length) := [(12959,0,0),(25864,0,1),(25800,0,2),(26073,0,3),(26094,0,4),(25851,0,5),(25872,0,6),(25922,0,7),(25872,0,8),(25890,0,9),(25932,0,10),(25885,0,11),(25920,0,12),(27294,0,20),(0x90dfd,0,22),(0x13f037,0,24),(0x21550,0,31),(0x54108b,0,36),(0x26642,0,37),(40066,0,42),(0x90a3f,0,50),(0x1f1754,0,51),(24463,0,54),(0x3067c,0,55),(0x13ea37,0,58),(13055,1,1),(27445,1,2),(25228,1,3),(24415,1,4),(26172,1,5),(26258,1,6),(25719,1,7),(25698,1,8),(25892,1,9),(26016,1,10),(26299,1,11),(25639,1,12),(13097,2,2),(25221,2,3),(25855,2,4),(25587,2,5),(25443,2,6),(26074,2,7),(26005,2,8),(25831,2,9),(25725,2,10),(25446,2,11),(26058,2,12),(13113,3,3),(26268,3,4),(26053,3,5),(26065,3,6),(26071,3,7),(26055,3,8),(26067,3,9),(26048,3,10),(26066,3,11),(0x53e758,3,12),(0x20e86a,3,36),(0x48821,3,57),(12718,4,4),(26422,4,5),(26579,4,6),(25853,4,7),(25893,4,8),(26085,4,9),(26211,4,10),(26585,4,11),(25813,4,12),(12877,5,5),(25684,5,6),(25943,5,7),(25947,5,8),(25879,5,9),(25779,5,10),(25657,5,11),(25970,5,12),(12793,6,6),(26009,6,7),(26006,6,8),(25856,6,9),(25793,6,10),(25588,6,11),(26055,6,12),(12925,7,7),(25831,7,8),(25879,7,9),(25975,7,10),(26004,7,11),(25849,7,12),(12914,8,8),(25889,8,9),(25897,8,10),(26008,8,11),(25838,8,12),(12929,9,9),(25887,9,10),(25871,9,11),(25902,9,12),(12958,10,10),(25814,10,11),(25932,10,12),(0xa25dd,10,22),(0xf27b3,10,31),(0x5d45be,10,36),(0x158e9e,10,54),(0xb95d6,10,57),(12798,11,11),(26036,11,12),(12914,12,12),(0xd936d,12,13),(0x16ec96,12,22),(0x1c59c9,12,24),(0xd95a4,12,29),(0x1b64c,12,43),(0x2a8683,12,52),(76610,13,22),(48361,14,31),(8066,14,43),(66599,14,45),(83018,14,51),(24693,14,54),(0x7b23b,14,58),(0x24982,18,58),(87915,22,23),(96505,22,33),(58040,22,43),(0x1d136,22,46),(0x389f8,22,52),(0x406f5,22,53),(23127,22,54),(0x320df,23,58),(0x2d540,24,24),(0x55a63,24,29),(0x1439b1,24,36),(0x172e6c,24,54),(0x335f8,24,55),(0x64c4c,24,58),(24248,29,29),(11609,32,32),(0x560dc,32,36),(88864,32,48),(0x580cf,32,54),(0x5d3d2,32,58),(0x18a20c,34,40),(6772,34,43),(0x25cbb,34,55),(16526,36,40),(0x2bbe8,36,43),(0x2117e,40,55),(189,42,43),(960,43,43),(58984,43,49),(0x1ab07,43,51),(30440,43,55),(16603,43,57),(72850,43,58),(0x7388e,49,58),(0xa6d67,50,58),(0x766b4,52,55),(0x41944,52,58),(0x1885b,53,55),(0x1b287,54,55),(0x15b2a6,54,56),(0x1d9c3,54,58),(0xa3d39,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50026,![0,4,-3,0,4,-2,-2,1,1,0,-1,-3,1]),(517,![1,-38,33,1,-40,17,24,-10,-8,1,8,25,-12]),(0x368d7,![0,1,-3,1,-2,-2,3,2,-2,4,-1,0,-3]),(10563,![2,0,0,-1,0,-1,0,1,-3,-1,-4,3,4])]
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
theorem conclusion : AffineWireTree.Solves t3246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3246

namespace W113Vega13.C04.N3247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e387,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,14311,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2f8b2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,60829,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,16987,0x1211010000111,[.raw 2 0x1d77fd5 8 0x138020131020304]⟩,⟨2,85,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020137020304]⟩,⟨2,0x369dc,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13801370136020c080139020b020006]⟩,⟨2,56126,0x1011010200110,[.raw 2 0x1d77fd7 18 0x139023801370136020c0a01310203020006]⟩,⟨2,14772,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012e020c04]⟩,⟨2,27269,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012e020304]⟩,⟨2,15155,0x111101010021,[.raw 2 0x355ddfd 26 0x329012702261e21661d0a1b141a0a160a120298130136020c04]⟩,⟨2,45347,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1aabc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040137020304]⟩,⟨2,95577,0x101101010021,[.raw 2 0x375ddfd 34 0x41321930032b322406212e1d10180a17061314120a0d019b17013901380136020c08]⟩,⟨2,2068,0x101101210001,[.raw 2 0x375ddfd 31 0x1438193705321e310530061c041b041a061232003715013901380136020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3247.length) := [(1572,0,0),(2988,0,1),(3144,0,2),(0x3af4b1,0,3),(3128,0,4),(3485,0,5),(3395,0,6),(2941,0,7),(3115,0,8),(3119,0,9),(3112,0,10),(3258,0,11),(0x1d4f8e,0,12),(0x874d2,0,13),(0x3f91d,0,22),(0x57660,0,24),(0x1935b3,0,34),(0x75c0e1,0,36),(18325,0,45),(0x1362a2,0,51),(0x5c252,0,54),(3496,0,56),(1316,1,1),(5102,1,2),(2951,1,3),(3477,1,4),(3892,1,5),(2165,1,6),(2691,1,7),(3527,1,8),(2126,1,9),(3130,1,10),(3357,1,11),(3047,1,12),(1347,2,2),(3021,2,3),(3259,2,4),(2177,2,5),(3180,2,6),(3040,2,7),(2874,2,8),(4194,2,9),(2536,2,10),(2647,2,11),(3014,2,12),(1568,3,3),(3221,3,4),(3094,3,5),(3201,3,6),(3516,3,7),(3442,3,8),(3041,3,9),(3389,3,10),(3307,3,11),(0xf46df,3,12),(0x733b8,3,14),(23277,3,15),(0x1e6d8,3,24),(0x619f5,3,32),(16196,3,43),(0x69ff4,3,49),(16987,3,52),(0x965aa,3,54),(0x1e5a4,3,57),(1011,4,4),(2795,4,5),(4596,4,6),(3043,4,7),(2045,4,8),(2823,4,9),(4393,4,10),(3927,4,11),(3251,4,12),(897,5,5),(3629,5,6),(4475,5,7),(3025,5,8),(3756,5,9),(4322,5,10),(3340,5,11),(3212,5,12),(733,6,6),(3665,6,7),(4699,6,8),(3237,6,9),(2585,6,10),(2850,6,11),(3280,6,12),(1261,7,7),(2978,7,8),(3204,7,9),(2005,7,10),(2626,7,11),(3239,7,12),(939,8,8),(3349,8,9),(4023,8,10),(3553,8,11),(3275,8,12),(959,9,9),(3856,9,10),(3835,9,11),(3226,9,12),(324,10,10),(2317,10,11),(3239,10,12),(1500,11,11),(3269,11,12),(58641,12,12),(0x18bf99,12,13),(0x2668d,12,18),(83418,12,22),(0x2a5435,12,24),(0x8ba4e,12,26),(0x25893e,12,36),(0x3902b,12,43),(0x1a2156,12,56),(65803,13,24),(39282,13,29),(99061,14,22),(0xd961a,14,36),(0x42e75,14,54),(94608,14,56),(0x2ace1,15,36),(75520,18,48),(36924,18,57),(12709,22,43),(86499,22,46),(0x37b8d,22,52),(0x2a05e,22,54),(0x190cd,22,57),(0x42fbf,24,29),(0x7e1f9,24,34),(0xe909e,24,36),(0x10e527,24,54),(0x75d9a,24,57),(35321,28,54),(0x1f04f,29,52),(29410,29,54),(0x43346,29,57),(0x1626c7,32,36),(13723,33,36),(63439,34,43),(0x14351b,34,57),(0x38d77,36,43),(0x9e612,36,52),(0xc7e96,36,57),(1556,43,43),(64114,43,45),(49118,43,51),(6256,43,54),(1573,43,56),(0xae0fe,46,56),(35414,48,48),(0x3aafd,50,57),(0x139679,54,56),(0xabd21,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1048,![6,23,-38,0,33,-14,-26,7,27,37,-40,-25,0]),(232,![9,-22,13,0,23,-15,-40,30,20,2,40,11,0]),(375,![3,3,13,0,23,1,-10,-40,1,3,-2,21,0]),(975,![5,-12,14,-18,-3,-16,-18,40,30,-34,16,6,0]),(41662,![0,3,-2,0,-3,-4,3,3,-3,1,4,0,0]),(903,![3,32,-23,-2,-30,-40,31,28,-26,14,37,5,0])]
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
theorem conclusion : AffineWireTree.Solves t3247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3247

namespace W113Vega13.C04.N3248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x73636260afee9c0064c,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x7e678e1ffeca29850a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x14492ba5b10a059f32ac,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0x96ea40f1fc664a21d7e,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020c04]⟩,⟨2,0x15c5f2e85aee9cc693ea,0x101101010021,[.raw 2 0x375ddfd 30 0x19354132032b322406212e1d101806131e120a0d019b150136020c020a06]⟩,⟨2,0x3827b87fa1dc88022f2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x28b57590fd5c11e9dd8,0x111012000111,[.raw 2 0x3577fd5 28 0x7d3401962e01962c062b01263c1c3c1b0a1a3c0e03c2130138020c04]⟩,⟨2,0x8eae47ce1ae284cc240,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013802]⟩,⟨2,0x5cd7e3ab77560eb9d68,0x1111010200110,[.raw 2 0x1577fd7 25 0x192d062b0527062604d8223c0e320d320c02ac110138020004]⟩,⟨2,0x214113d08086ffa6c42,0x1111012000110,[.raw 2 0x1577fd7 22 0x192d062b052706263c0e320d320c02ac0f0138020004]⟩,⟨2,0x3af036dec7a733770ac,0x1001010201110,[.raw 2 0x1f77f57 36 0x4b364b340196334b2f062b01270a1a1e185a161e121e1001960c0390190131020a020006]⟩,⟨2,0x1a47261df34d4c3aef2,0x1011010201110,[.raw 2 0x1d77f57 27 0x534192f192d012b0220161602140210080f020d3c150131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3248.length) := [(0xfd2b4f6ff8e7918b344,0,13),(0x183bd7b7e05ae5bd53e0,0,15),(0x33ed60ab2c2970252f18,0,16),(0x596b80d2622b0e46031c,0,18),(0xf454c40b4dd3ac17354,0,22),(0x3b9d2574f94c75813250,0,24),(0x8382779e8ad745ecac0c,0,29),(0x2b43a6e301c03ca71dd0,3,13),(0x1b20ac306323965b0a10,3,14),(0x87b79e485dde180c600,3,15),(0x7980b2d7d9b8dd437e8,3,46),(0x866b4430bdc204b3eb2,3,49),(0x26a54f7f4dfcbb6e02e4,10,16),(0x9b39a15c501336af91c,10,31),(0x60fecf49f91c064f52ec,10,36),(0x7b3b984d7e3b498906ee,10,51),(0xafeecd06e42c0c503fe,10,54),(0x7b062ad6291d7ceb112c,12,13),(0xe8baf97bd07f28688a8,12,15),(0x4ba2d86b903c430988e0,12,18),(0x75e4bffb4d750ced3c0,12,19),(0x33e5bdfe68e07577cc2c,12,22),(0x715d6bf2bdfb596d89b4,12,24),(0x1962fb4953b943881740,12,26),(0x5edc33801dc9d0781a8,12,29),(0x10194ccf2c09b0c006018,12,34),(0xcec5e90a589a4286138,12,43),(0xb453f1a48fe81918db4,13,18),(0xd7bc9e3af7f8e793bd4,13,29),(0xbdeb7adf13d51ef75c0,13,48),(0x6c716dd868a2fc16ba0,14,22),(0x3d64ae7d9c04082ec1c,14,31),(0x4766c9201c13aa358fb0,14,36),(0x15e1170d6edea697804,14,43),(0x74f3a9ade30142a2b98,14,51),(0x1298f222179c462c2ef0,15,36),(0x263294fc077edad36fe,18,43),(0x189af270f08351df1322,18,52),(0x5311bba9f65f908e3e50,18,56),(0x1f7b0d8601aced307ec,20,43),(0x24c06e602dd5071cd172,20,56),(0x81a32024b3faa832274,22,22),(0xd24987c6f1c6c85c918,22,35),(0xc4a783b26eb9b58094,22,43),(0x2bfaca39322178d68670,22,46),(0x18b1baaa4177f06b59bc,22,52),(0x2aebab1fdc727353680,22,54),(0x2452704b45702e13ed66,22,56),(0x12e98178797a228cfc8,24,24),(0x31966f5aaa99ae20ab14,24,34),(0x536361f65437cfa56d0,24,54),(0x4028b8b5a0d44d54003a,24,56),(0x41dc1dd37e6425900da,28,54),(0x757b8fd242dc16e4e5c,28,56),(0x130fbdf88ffcaa32b1a2,29,46),(0x1b0197c66dd52fe20058,29,48),(0x5fb67f9fcdfc9b4db48,29,49),(0x79c2887bc1acc2382c2,29,50),(0x173dfda624afedbe901e,29,52),(0x1750f20db62a6b3fc38,29,54),(0x67179bd10309eb9b3c58,29,56),(0x57308d7348d0ac8ed41c,32,36),(0xacccb840b3b7ed07d84,33,34),(0x3760c179e3edce201020,33,36),(0x9aa45a426eaeefb5430,33,51),(0x73f77b9909f450a8d2a6,34,48),(0x2b2fe67bf383279be488,34,56),(0x1d68a71e5ff6bfba124,36,43),(0x14efd7f28f0a3e88a7056,36,48),(0x39490af805484fb34c38,36,52),(0x1596655a65b35a0b412,37,43),(0x3865fa34831e391d009,43,48),(0x4268ea656c1bea82d2b,43,51),(0x49ce938a376842cc5fc,48,49),(0x1d5fa49d0518d2be3e2c,48,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa2cc9431fa2321ea708,![0,2,-2,-1,3,-2,-3,2,3,3,-2,-4,0]),(0xa213f26aff76b4d6b80,![0,1,1,3,-1,1,0,-3,-3,-3,2,4,0]),(0x19629538df3537ef34,![1,-2,-8,-4,40,5,-25,-28,15,10,15,3,11]),(0xc136b0571c204a1ec7c,![0,2,1,-4,0,-3,1,-1,1,-1,1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3248

namespace W113Vega13.C04.N3250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x53e04,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a350532052d0a2402170216020f020e020d1413]⟩,⟨2,79414,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,15994,0x100100211100,[.raw 2 0x37dfd5f 23 0x1300205350531052d0a2402190217041602150a0a0f13]⟩,⟨2,0x1baf1,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201360134012d022408]⟩,⟨2,0x1a727,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,44754,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,79929,0x2111001000011,[.raw 2 0x357dff5 8 0x135020134022404]⟩,⟨2,6163,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5350531052d0a2402190217041602150a0a0f13013002]⟩,⟨2,53376,0x1001010201110,[.raw 2 0x1f77f57 43 0x1c83602ac3402ac330d2b082702de2401c8230a1778160a1001c80c01c80304f11901360131012e020a08]⟩,⟨2,0x21ad1,0x1001010201111,[.raw 2 0x1f77f55 23 0xf341432012b1e24021710160812020f28110131020a04]⟩,⟨2,17157,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3250.length) := [(9028,0,0),(17821,0,1),(18094,0,2),(0x39a6d1,0,3),(18275,0,4),(18713,0,5),(18355,0,6),(18575,0,7),(18490,0,8),(18482,0,9),(18747,0,10),(18379,0,11),(18791,0,12),(0x1990bb,0,22),(0x2e7486,0,36),(0x12e642,0,51),(9053,1,1),(17905,1,2),(19568,1,3),(20069,1,4),(18236,1,5),(17671,1,6),(18768,1,7),(17835,1,8),(17684,1,9),(18511,1,10),(17997,1,11),(18234,1,12),(8993,2,2),(18672,2,3),(18262,2,4),(17946,2,5),(18608,2,6),(17713,2,7),(18753,2,8),(18695,2,9),(17762,2,10),(18286,2,11),(18027,2,12),(0x1c52c7,2,36),(8843,3,3),(18183,3,4),(17863,3,5),(18242,3,6),(18304,3,7),(18252,3,8),(18316,3,9),(0x31e62d,3,10),(17982,3,11),(18036,3,12),(23176,3,13),(0x97503,3,14),(0x50562,3,23),(0x378bf,3,32),(0x183d06,3,46),(0x11848e,3,49),(0x31c5e8,3,52),(0x20e521,3,53),(9637,4,4),(17577,4,5),(17859,4,6),(18855,4,7),(17689,4,8),(17725,4,9),(18184,4,10),(17929,4,11),(18377,4,12),(0x4302fe,4,54),(9069,5,5),(18947,5,6),(17992,5,7),(18806,5,8),(18832,5,9),(17997,5,10),(18675,5,11),(18458,5,12),(9192,6,6),(18371,6,7),(18464,6,8),(18501,6,9),(18748,6,10),(18504,6,11),(18467,6,12),(9348,7,7),(18187,7,8),(18196,7,9),(18284,7,10),(18397,7,11),(18548,7,12),(9209,8,8),(18452,8,9),(18503,8,10),(18606,8,11),(18499,8,12),(9235,9,9),(18534,9,10),(18635,9,11),(18520,9,12),(9020,10,10),(18679,10,11),(18510,10,12),(0x7d008,10,13),(0xbe633,10,23),(0x8eb4c,10,31),(0x11fc34,10,47),(0x1413bf,10,51),(9168,11,11),(18321,11,12),(8998,12,12),(0x4b3a9,13,53),(59406,15,36),(14811,16,43),(37132,17,54),(10757,18,43),(6122,20,43),(5616,21,43),(0x4f939,22,24),(99679,22,32),(0x3759d,22,33),(8562,22,43),(370,23,43),(57377,23,53),(0xe25b8,24,35),(0x288442,24,36),(15555,24,43),(0x5924c,24,45),(0x9660e,24,51),(0xc3cd4,24,54),(6321,25,43),(0x21ee5,25,52),(0x199c3,25,54),(0x1b4ffc,26,36),(1720,26,43),(0xd4391,28,36),(25187,28,54),(0x241a0,29,51),(0x1eb49,30,54),(0x52462,31,36),(0x25ff7,32,32),(0x43d5f,32,35),(0xa542d,32,36),(85515,32,48),(0x2d500,32,49),(0x1439b2,33,36),(0x1f643,33,45),(0x8324d,33,51),(0x3e509,33,53),(0xc9ab7,35,40),(66612,35,43),(0xdc306,35,54),(56397,36,38),(0x3a7f1,36,40),(0x176c40,36,46),(1403,39,43),(36055,40,49),(0xcdf42,40,51),(0x69f23,40,54),(541,42,43),(0xa3897,45,52),(0x1af4d6,46,51),(0x1575bf,46,53),(1351,47,52),(0x2e19c,47,54),(0xdd8cc,51,52),(0x2afcd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1499,![0,24,-20,9,40,-14,-12,21,-15,-15,3,-8,3]),(592,![4,-2,8,30,-6,-12,7,-13,-20,-20,-20,35,40]),(442,![40,-4,10,7,7,7,1,-1,-9,-9,-5,12,-31]),(1416,![20,28,-38,-22,-10,-40,28,-15,18,18,-34,8,-6])]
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
theorem conclusion : AffineWireTree.Solves t3250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3250

namespace W113Vega13.C04.N3254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13b1ee6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x73cc733,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3b72f0c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x78bfe01,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a350533052c0a2402170216020f020e020d1413]⟩,⟨2,0x5c8e9d4,0x100100211100,[.raw 2 0x37dfd5f 23 0x1300205350531052d0a2402190217041602150a0a0f13]⟩,⟨2,0x2e9fa43,0x1110002000111,[.raw 2 0x15fffd5 12 0x139020134012d0128022408]⟩,⟨2,0x1a045d6,0x1110012000110,[.raw 2 0x15f7fd7 8 0x136020c04012802]⟩,⟨2,0x89a7495,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0x73709e,0x110101210001,[.raw 2 0x35dddfd 29 0x131020a020006143428331430142f012b1e24021718160210280c4115]⟩,⟨2,0x18e64e5,0x100102011100,[.raw 2 0x37dfd5f 23 0x1380205350531052d0a2402190217041602150a0a0f13]⟩,⟨2,0x12f042d5,0x1001010201110,[.raw 2 0x1f77f57 29 0x143428331430142f012b1e24021718160210280c41150131020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3254.length) := [(0x1601b3,0,0),(0x2c040a,0,1),(0x2c0808,0,2),(0x750e8990,0,3),(0x2c05c5,0,4),(0x2c0546,0,5),(0x2c08ba,0,6),(0x2c0570,0,7),(0x2c03d0,0,8),(0x2c03b2,0,9),(0x24464aec,0,10),(0x2c08db,0,11),(0x2c0962,0,12),(0x11bf2179,0,45),(0x64493a29,0,53),(0x160275,1,1),(0x2c07aa,1,2),(0x2c0774,1,3),(0x2c0650,1,4),(0x2c0586,1,5),(0x2c0873,1,6),(0x2c03b0,1,7),(0x2c073e,1,8),(0x2c0701,1,9),(0x2c0756,1,10),(0x2c0532,1,11),(0x2c0874,1,12),(0x16036a,2,2),(0x2c0883,2,3),(0x2c07b3,2,4),(0x2c0907,2,5),(0x2c0029,2,6),(0x2c0c3b,2,7),(0x2c04fa,2,8),(0x2c04d4,2,9),(0x2c03c9,2,10),(0x2c0491,2,11),(0x2c0551,2,12),(0x1d32607f3,2,36),(0x160482,3,3),(0x2c04a1,3,4),(0x2c079a,3,5),(0x2c02ee,3,6),(0x2c0bc2,3,7),(0x2c06df,3,8),(0x2c06ec,3,9),(0x2c0513,3,10),(0x2c0274,3,11),(0x2c01ce,3,12),(0x101750d,3,24),(0x680c8404,3,52),(0xab252662,3,57),(0x16014d,4,4),(0x2c0563,4,5),(0x2c0a87,4,6),(0x2c0543,4,7),(0x2c094b,4,8),(0x2c0972,4,9),(0x2c08f1,4,10),(0x2c0220,4,11),(0x2c0145,4,12),(0x160586,5,5),(0x2c02f6,5,6),(0x2c0938,5,7),(0x2c058d,5,8),(0x2c057c,5,9),(0x2c069b,5,10),(0x2c02a2,5,11),(0x2c04e8,5,12),(0x16034c,6,6),(0x2c0386,6,7),(0x2c059c,6,8),(0x2c05bc,6,9),(0x2c04a7,6,10),(0x2c0c8c,6,11),(0x2c09fa,6,12),(0x1602df,7,7),(0x2c05df,7,8),(0x2c05f4,7,9),(0x2c0629,7,10),(0x2c0420,7,11),(0x2c06a8,7,12),(0x10d1bb7c,7,22),(0x160282,8,8),(0x2c051c,8,9),(0x2c0596,8,10),(0x2c06ac,8,11),(0x2c0bf8,8,12),(0x160295,9,9),(0x2c059b,9,10),(0x2c06d1,9,11),(0x2c0c19,9,12),(0x160251,10,10),(0x2c07be,10,11),(0x2c082f,10,12),(0x565e587,10,49),(0x491881f8,10,50),(0x1605ea,11,11),(0x2c0156,11,12),(0x15fdcb,12,12),(0x17a496a,12,43),(0x92bb8ac,13,22),(0x12727537,13,51),(0x1e486c7d,15,36),(0xc5b40,15,43),(0x23b2699,21,53),(0x9bc53,22,22),(0x16440c1,22,23),(0x80b37ae,22,24),(0x127ed50,22,25),(0x47f81cd5,22,36),(0x3077ad6,22,43),(0xbf3dbb6,22,45),(0x6184b7d,22,51),(0xf1abd22,22,52),(0xbc18fef,22,54),(0x1596047,23,51),(0x575d655,24,25),(0x4806a5de,24,34),(0x2851b11e,24,35),(0x171ee552,24,36),(0x3d62fa3,24,40),(0x265d5fc,24,43),(0x11fed5c5,24,51),(0x32b499f2,24,53),(0x6494347,25,53),(0x337e1c89,26,36),(0x27332edd,27,36),(0x1285519,28,36),(0x1d16881d,29,51),(0x316be1f,29,53),(0x440c4e4,32,36),(0x38032769,34,40),(0x5f25929,34,43),(0x3865945d,34,53),(0x4e4af3c,34,55),(0x323edd9a,34,56),(0x7901e4,36,38),(0x60b78a8,36,43),(0x402f7761,36,48),(0x517471c4,36,52),(0x87af2f4a,36,55),(0x1b9207,37,43),(0x1c1bf3,43,45),(0xe5454d,43,49),(0x6bcd403,43,51),(0x1f8a169,43,53),(0x4d91eb9,43,57),(0xf611b65,45,50),(0x386cf5a1,46,53),(0x16ebce77,49,53),(0x7299313,50,53),(0x4058c3d4,51,56),(0x441dd26c,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4c13db4,![3,-3,3,1,-4,2,1,-1,-2,-2,0,4,-4]),(0x1b088,![29,-35,30,13,-39,15,8,-11,-16,-16,4,40,-39]),(0x2cc61ba,![2,0,-1,1,-1,-3,1,4,1,1,-1,0,-1]),(0x5da96,![22,27,-38,-4,40,1,-33,8,3,3,-38,-3,31]),(41168,![0,1,15,-8,-5,20,-8,-40,1,1,-15,-2,5]),(0x9939f0,![0,1,-1,-1,-2,0,3,0,2,2,-2,-4,-1]),(0xed3fe,![4,10,-13,-12,-16,2,25,5,20,20,-18,-40,-14]),(0x280fe8b,![3,-3,-3,1,2,4,0,-2,1,1,4,-1,-1]),(0x37604,![10,28,-27,20,23,-23,1,8,12,12,-40,-26,28]),(0x1fa4b,![2,-2,12,27,9,-40,-8,29,-14,-14,12,30,2]),(0x7b5d6,![12,17,-15,-18,-13,-9,-4,30,11,11,2,-4,-40]),(0x198b8,![5,6,-31,-34,3,-34,39,-34,3,3,5,40,7]),(0x2e83c,![27,-10,12,-7,-20,13,4,-22,19,19,4,-7,-40]),(0x6148d,![14,4,-30,-16,28,22,-7,-26,22,22,-21,-40,34]),(0x61c12,![3,21,-26,-11,-18,-16,-11,40,18,18,-25,1,-15])]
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
theorem conclusion : AffineWireTree.Solves t3254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3254

namespace W113Vega13.C04.N3255
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3255
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3255.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x45e0a,0x200100111100,[.raw 2 0x3fdf55f 23 0x130020a350533052c0a2402170216020f020e020d1413]⟩,⟨2,0x264d5,0x100100211100,[.raw 2 0x37dfd5f 23 0x1300205350531052d0a2402190217041602150a0a0f13]⟩,⟨2,1325,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x1b154,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020139020c04]⟩,⟨2,12466,0x100102011100,[.raw 2 0x37dfd5f 23 0x1380205350531052d0a2402190217041602150a0a0f13]⟩,⟨2,69306,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x20032,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0x2b21b,0x1001010201110,[.raw 2 0x1f77f57 29 0x143428331430142f012b1e24021718160210280c41150131020a020006]⟩,⟨2,15566,0x1001010201111,[.raw 2 0x1f77f55 23 0x14320f30012b081710160212020f1e0c28110131020a04]⟩,⟨2,39514,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3255.length) := [(16425,0,0),(32654,0,1),(32685,0,2),(0x5bcac1,0,3),(32717,0,4),(32821,0,5),(32877,0,6),(32840,0,7),(32858,0,8),(32856,0,9),(32879,0,10),(32887,0,11),(0x2a860c,0,12),(61806,0,15),(0x238d4c,0,34),(56573,0,35),(0x2b630a,0,51),(16329,1,1),(32591,1,2),(33127,1,3),(33225,1,4),(32736,1,5),(32691,1,6),(32758,1,7),(32643,1,8),(32754,1,9),(32679,1,10),(32655,1,11),(32734,1,12),(16257,2,2),(33144,2,3),(33219,2,4),(32792,2,5),(32714,2,6),(32769,2,7),(32688,2,8),(32746,2,9),(32704,2,10),(32683,2,11),(32761,2,12),(16298,3,3),(32592,3,4),(32712,3,5),(32740,3,6),(32715,3,7),(32761,3,8),(32684,3,9),(0x6f2812,3,10),(32742,3,11),(32745,3,12),(0x1d035,3,21),(0x4641c,3,24),(0x75660,3,25),(0x258c3,3,46),(0x209875,3,52),(16284,4,4),(32695,4,5),(32683,4,6),(32689,4,7),(32744,4,8),(32661,4,9),(32695,4,10),(32707,4,11),(32725,4,12),(16402,5,5),(32855,5,6),(32819,5,7),(32866,5,8),(32822,5,9),(32826,5,10),(32858,5,11),(32825,5,12),(16420,6,6),(32844,6,7),(32842,6,8),(32851,6,9),(32857,6,10),(32849,6,11),(32836,6,12),(16403,7,7),(32829,7,8),(32836,7,9),(32857,7,10),(32851,7,11),(32830,7,12),(16444,8,8),(32829,8,9),(32839,8,10),(32852,8,11),(32826,8,12),(16429,9,9),(32860,9,10),(32856,9,11),(32829,9,12),(16444,10,10),(32869,10,11),(32837,10,12),(0x33dc41,10,35),(0x316efc,10,36),(0xd1bef,10,57),(16425,11,11),(32865,11,12),(16423,12,12),(89898,12,43),(21888,13,13),(22237,13,22),(0x20081,13,51),(0xe4424,13,53),(0x70129,13,57),(15124,14,22),(0x37aac,14,53),(43215,15,22),(32624,15,36),(0x288bd,17,36),(0x723a4,20,36),(11415,20,43),(54354,21,22),(42250,21,57),(45456,22,23),(22581,22,24),(82620,22,27),(4103,22,38),(40831,22,43),(0x2ab86,22,46),(0x39563,22,52),(0x34468,22,55),(0xa7aea,22,56),(2794,23,43),(0x84808,23,53),(0x7274f,24,34),(0xd62d8,24,36),(16194,24,43),(0x23fba,24,51),(0xdc107,24,53),(0xdeae8,24,57),(14906,25,43),(0x84011,25,57),(0x251451,26,36),(0x1026dc,27,36),(0x60c81,31,53),(0x3d7c2,33,36),(79716,34,43),(91533,34,52),(0x38acc,34,55),(13834,36,42),(2025,36,43),(0x4a633b,36,55),(11821,37,43),(0x425db,40,40),(306,42,43),(0x1a6e1,43,51),(93380,43,53),(16525,43,57),(0x40df0,45,57),(36347,46,53),(0x1a83d4,48,56),(0x96102,49,56),(0x9caa4,50,53),(0x4f4a9,51,53),(0x100fa1,51,55),(0x86341,51,56),(0x11d0a2,53,55),(0x86140,53,56),(0x117fee,54,56),(0x52196,56,56),(53258,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b92d,![0,2,-1,2,4,-3,-2,1,-1,-1,0,0,3]),(0x1bd13,![0,0,0,2,-2,-2,-1,3,0,0,0,4,-3]),(0x21c1b,![0,0,0,1,0,3,-3,-4,0,0,0,2,0])]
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
theorem conclusion : AffineWireTree.Solves t3255 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3255

namespace W113Vega13.C04.N3256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,90673,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x272b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x24a3a,0x200100111100,[.raw 2 0x3fdf55f 21 0x1300205380a350533021f0217020f020e020d1411]⟩,⟨2,35303,0x100100211100,[.raw 2 0x37dfd5f 23 0x130020f3805360535052f0220021f0219021702151413]⟩,⟨2,0x2c53a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,12783,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1938012b0126190701310203020006]⟩,⟨2,31275,0x120101011100,[.raw 2 0x37ddd5f 6 0x13702013802]⟩,⟨2,24504,0x1011010200111,[.raw 2 0x1d77fd5 29 0x32380530012b0820021d0a1802160415020f0a0e32003c170131020304]⟩,⟨2,47468,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x35f45,0x1001010201110,[.raw 2 0x1f77f57 31 0x143428331430142f012b1e24021718160210280c4115013801370131020008]⟩,⟨2,36378,0x1001010201111,[.raw 2 0x1f77f55 25 0x14320f30012b081710160212020f1e0c281101380137013106]⟩,⟨2,8551,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13801360130020c08012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3256.length) := [(4811,0,0),(9233,0,1),(10166,0,2),(0x1b2f80,0,3),(9950,0,4),(9248,0,5),(9645,0,6),(11253,0,7),(9284,0,8),(9272,0,9),(10906,0,10),(10720,0,11),(10497,0,12),(0xe5288,0,22),(0xbc6e5,0,48),(0x3093db,0,51),(0x8885c,0,55),(5968,1,1),(11224,1,2),(9636,1,3),(9993,1,4),(9188,1,5),(9134,1,6),(9373,1,7),(9284,1,8),(9376,1,9),(9387,1,10),(9311,1,11),(10137,1,12),(5844,2,2),(9164,2,3),(8897,2,4),(9604,2,5),(9483,2,6),(9685,2,7),(9436,2,8),(9489,2,9),(9398,2,10),(9662,2,11),(9003,2,12),(0xa6892c,2,36),(4990,3,3),(10388,3,4),(9824,3,5),(9857,3,6),(9868,3,7),(10203,3,8),(10140,3,9),(9537,3,10),(9889,3,11),(0x661844,3,12),(9090,3,13),(0x4bcbd,3,14),(0x2d55c,3,21),(0x7ff4e,3,24),(35761,3,25),(0x5fab0,3,49),(0x2cc101,3,52),(0x1070a3,3,56),(5492,4,4),(8876,4,5),(9717,4,6),(10837,4,7),(10016,4,8),(9969,4,9),(9815,4,10),(9883,4,11),(10467,4,12),(5050,5,5),(10703,5,6),(10205,5,7),(10280,5,8),(10275,5,9),(10190,5,10),(9634,5,11),(9631,5,12),(5014,6,6),(9296,6,7),(10089,6,8),(10061,6,9),(10037,6,10),(9955,6,11),(10048,6,12),(4673,7,7),(9780,7,8),(9761,7,9),(9359,7,10),(10565,7,11),(9914,7,12),(4882,8,8),(9724,8,9),(10651,8,10),(10010,8,11),(10274,8,12),(4858,9,9),(10649,9,10),(9976,9,11),(10261,9,12),(4284,10,10),(9764,10,11),(9387,10,12),(0xbbe2f,10,36),(5101,11,11),(9425,11,12),(4689,12,12),(0x45920,13,53),(0x3f429,13,56),(17719,14,43),(0x78d73,15,36),(17984,16,43),(79,19,43),(5426,20,43),(0xe8bea,22,36),(21686,22,43),(0x57e99,22,46),(74419,22,48),(73232,22,49),(0x2cd11,22,53),(0x3e30e,22,55),(70059,23,29),(23804,23,34),(0x62874,23,56),(58669,24,25),(0x7fe18,24,35),(24708,24,43),(0x427e9,24,49),(12745,24,50),(0x20b56,24,51),(0x12c9d7,24,56),(7192,25,43),(76479,25,53),(0x2d780,26,36),(1056,26,43),(70299,26,53),(0x53c5f,28,36),(0x6473c,29,36),(75772,29,40),(0x49fad,29,51),(99347,29,53),(30532,29,56),(0xaa72a,33,36),(48993,34,53),(0x30045,35,53),(26003,35,55),(26234,36,46),(0x5be88,36,48),(0x144608,36,52),(0x1cbdd,40,40),(354,43,43),(2153,43,50),(76247,43,51),(61496,43,56),(24183,44,53),(0x1563fa,46,53),(0x1a364,48,55),(0x1fe27,50,53),(0x63baa,51,51),(0x2f51e,51,53),(0x1226f7,51,55),(0x4115c,53,56),(0x32003,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1044,![1,-23,16,-11,-40,28,18,-11,2,2,10,2,-25]),(329,![35,-8,17,-1,-2,-20,-7,40,-14,-14,11,22,-19]),(587,![2,5,-10,-8,17,21,-18,-40,10,10,-25,-1,17]),(1090,![4,7,-11,-8,-10,-27,8,21,27,27,-40,-14,0]),(35001,![1,-3,3,0,-3,2,0,-1,-2,-2,1,4,-1]),(131,![40,1,-5,-8,-1,11,6,-17,11,11,-25,-8,-35]),(3453,![11,8,-5,-2,-9,-14,-2,40,-3,-3,18,0,-24])]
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
theorem conclusion : AffineWireTree.Solves t3256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3256

namespace W113Vega13.C04.N3257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2bd13,0x200100111100,[.raw 2 0x3fdf55f 21 0x1300205370a35052d021f0217020f020e020d1411]⟩,⟨2,6681,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,37848,0x1211001000011,[.raw 2 0x1d7dff5 8 0x135020130020704]⟩,⟨2,0x20377,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,53636,0x2111001000011,[.raw 2 0x357dff5 8 0x135020134022404]⟩,⟨2,0x23354,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1937012b012619070131020a0203020008]⟩,⟨2,5057,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937012b0126320a190901310203020006]⟩,⟨2,61662,0x1001010200111,[.raw 2 0x1f77fd5 31 0x2ac37019630062b012a0a1a3c183c153c0e02ac0003db130131020a020306]⟩,⟨2,43158,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1937012b3222021d0a1802160c15020f0a0e5a0a320050170131020304]⟩,⟨2,0x1dbf4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x19ef2,0x110101010120,[.raw 2 0x35ddddf 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110137020304]⟩,⟨2,1867,0x110101011120,[.raw 2 0x35ddd5f 32 0x4a62f048d2d162b022603c2210a1e0a1d0a1a0a1001d20f0a0d08e517013702]⟩,⟨2,49676,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,56700,0x1001010201110,[.raw 2 0x1f77f57 19 0x19371934012b01273203320b0131020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3257.length) := [(6093,0,0),(12868,0,1),(12756,0,2),(0x547de5,0,3),(12408,0,4),(12076,0,5),(12129,0,6),(12314,0,7),(12220,0,8),(12228,0,9),(12273,0,10),(12191,0,11),(12372,0,12),(0x3b3a79,0,36),(0xdfdb5,0,55),(5433,1,1),(10967,1,2),(12618,1,3),(12302,1,4),(13027,1,5),(12979,1,6),(12597,1,7),(12673,1,8),(12719,1,9),(12731,1,10),(12845,1,11),(12547,1,12),(5333,2,2),(0xc4c03,2,3),(13053,2,4),(12516,2,5),(12729,2,6),(12906,2,7),(12726,2,8),(12719,2,9),(12738,2,10),(12827,2,11),(12963,2,12),(0x41949d,2,36),(6159,3,3),(12281,3,4),(12274,3,5),(12199,3,6),(12259,3,7),(12306,3,8),(12253,3,9),(0xf206b,3,10),(12205,3,11),(12240,3,12),(0x247fb,3,14),(0x3f6c2,3,21),(0x7585d,3,22),(0x1a8917,3,24),(0x10f98f,3,40),(14101,3,43),(0x4bd5fb,3,52),(0xdacfa,3,53),(5607,4,4),(13102,4,5),(12569,4,6),(11736,4,7),(12291,4,8),(12246,4,9),(12253,4,10),(12244,4,11),(11592,4,12),(5772,5,5),(11887,5,6),(12630,5,7),(12242,5,8),(12237,5,9),(12234,5,10),(12173,5,11),(12723,5,12),(6049,6,6),(12373,6,7),(12181,6,8),(12239,6,9),(12226,6,10),(12204,6,11),(12417,6,12),(5997,7,7),(12247,7,8),(12264,7,9),(12216,7,10),(12195,7,11),(11947,7,12),(6145,8,8),(12247,8,9),(12231,8,10),(12177,8,11),(12241,8,12),(6144,9,9),(12221,9,10),(12175,9,11),(12262,9,12),(6131,10,10),(12230,10,11),(12248,10,12),(74614,10,22),(0xaceaf,10,24),(6126,11,11),(12225,11,12),(5914,12,12),(0x38e59,12,29),(4870,13,43),(88519,13,51),(10854,13,53),(0x229e7,13,55),(0x79aab,14,36),(0x563af,15,36),(5322,15,43),(11486,16,43),(29988,22,22),(14290,22,31),(0x14d8dd,22,36),(14058,22,43),(0xac19c,22,46),(0x5a968,22,53),(65617,22,54),(0x25951,23,29),(0x39f3b,23,45),(26817,23,51),(0x4b8ee,23,55),(69889,24,25),(0x10ea40,24,36),(0x188ec,24,40),(36072,24,43),(8838,24,47),(92230,24,49),(0xe95e3,24,55),(75817,25,53),(0x76715,26,53),(0x813d5,29,36),(13310,29,43),(0x1cd31,29,47),(0x2735c,29,52),(64768,29,54),(0x3d0a2,31,51),(0x4c625,31,53),(0x2c53e,31,54),(61577,32,48),(0x1d0399,33,36),(0x4e18a,33,51),(0x5f80d,33,53),(49855,36,38),(13392,36,46),(0x97cff,36,48),(0x11e3e6,36,52),(0x777fc,40,48),(1448,43,43),(479,43,45),(32820,43,51),(67169,43,55),(0x65afb,48,54),(39441,50,51),(0x60b35,50,53),(63568,51,51),(0xdffb9,51,53),(0x355ec,51,54),(0x6e32f,52,55),(0x1017f2,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1117,![8,-16,10,0,-40,33,15,-18,1,1,1,2,-24]),(78970,![4,0,0,0,0,-1,-1,3,-1,-1,1,1,-3]),(432,![1,-13,13,0,5,15,-18,-8,-25,-25,-5,40,22])]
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
theorem conclusion : AffineWireTree.Solves t3257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3257

namespace W113Vega13.C04.N3259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x377f9,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,24053,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,31863,0x100100211100,[.raw 2 0x37dfd5f 23 0x1300205350a340531052d02190217041602150a0c0f13]⟩,⟨2,9247,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,24473,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x34039,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,37401,0x1001010201110,[.raw 2 0x1f77f57 35 0x1e330a300a2f012b0a2414230818021710160210280c14033719013501340131020008]⟩,⟨2,44116,0x1011010201110,[.raw 2 0x1d77f57 34 0x2933502932f02932d0b2b01270a200a1a01e6160a146e100a0d06eb170131020004]⟩,⟨2,55326,0x110101010021,[.raw 2 0x35dddfd 31 0x1340204041e330a300a2f012b0a2414230818021710160210280c14033719]⟩,⟨2,61884,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,45238,0x1010120111100,[.raw 2 0x1ddf55f 8 0x135022404013202]⟩,⟨2,84857,0x1001010101120,[.raw 2 0x1f7775f 31 0x1e330a300a2f012b0a2414230818021710160210280c140337190134020404]⟩,⟨2,34226,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,0x1a1c1,0x101021000011,[.raw 2 0x377dff5 8 0x132020135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3259.length) := [(16729,0,0),(32865,0,1),(32547,0,2),(0x1a2344,0,3),(33837,0,4),(32749,0,5),(32898,0,6),(32662,0,7),(32857,0,8),(32400,0,9),(32243,0,10),(33691,0,11),(0x71535,0,12),(0x6b405,0,13),(0x6ce5f,0,15),(0xa28ea,0,22),(0x3165a2,0,35),(0x4a9cf7,0,36),(0x1d7c4d,0,51),(0x1cbe3e,0,52),(16324,1,1),(32304,1,2),(33021,1,3),(33891,1,4),(32728,1,5),(32799,1,6),(33394,1,7),(33455,1,8),(33380,1,9),(33463,1,10),(32527,1,11),(32895,1,12),(16986,2,2),(33326,2,3),(31654,2,4),(33677,2,5),(33726,2,6),(32368,2,7),(32017,2,8),(32618,2,9),(32093,2,10),(34418,2,11),(33359,2,12),(16449,3,3),(33139,3,4),(32964,3,5),(32687,3,6),(32680,3,7),(33005,3,8),(32126,3,9),(32370,3,10),(33484,3,11),(0x6b0539,3,12),(0x27a7f,3,21),(0x1bd8f,3,24),(0x5bcee,3,32),(0x26ebdd,3,35),(0x287554,3,36),(13099,3,38),(0x43f7d,3,49),(17144,4,4),(32200,4,5),(31898,4,6),(33768,4,7),(33869,4,8),(33478,4,9),(34303,4,10),(31128,4,11),(33035,4,12),(16451,5,5),(33574,5,6),(32907,5,7),(32238,5,8),(32535,5,9),(32017,5,10),(34217,5,11),(33030,5,12),(16188,6,6),(33233,6,7),(34014,6,8),(32485,6,9),(33841,6,10),(31954,6,11),(32924,6,12),(16004,7,7),(32470,7,8),(33564,7,9),(32463,7,10),(33038,7,11),(32751,7,12),(15808,8,8),(34134,8,9),(32117,8,10),(33658,8,11),(32635,8,12),(16953,9,9),(34139,9,10),(31042,9,11),(32183,9,12),(15957,10,10),(33489,10,11),(32460,10,12),(57478,10,13),(0x299a6,10,23),(0x2433d0,10,51),(16488,11,11),(33633,11,12),(0x228bd7,12,12),(51692,12,14),(84454,12,22),(0xc7f9e,12,29),(86280,12,43),(0x2f06c,13,52),(0x217ab,14,51),(0x56d3d,14,52),(12581,15,43),(93695,15,53),(71356,18,52),(0x27da4,22,24),(0x1d4eb,22,32),(42219,22,33),(37978,22,43),(0x66da0,22,46),(0x1c7ef,22,53),(0x258c2,23,52),(0x6715a,24,34),(0x13ee41,24,35),(85386,24,36),(0x31d48,24,47),(0x9c07a,24,52),(0x3fe48,29,36),(0x3384d,32,48),(0x699eb,32,52),(0x48a53,33,34),(0x2c85d,33,35),(0x97b70,33,52),(0x2d0ae,34,40),(0x243cf,34,53),(11760,35,43),(0x1faa7,36,43),(0x1412a0,36,48),(0x293990,36,53),(2110,38,43),(0x267ab,40,49),(0x7b173,40,51),(42655,43,46),(14621,43,48),(9436,43,50),(81912,43,51),(40402,43,52),(0x2b855,47,47),(0x4d21d,47,48),(0xa8762,49,52),(0x2d915,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(127,![7,18,-20,4,40,-14,-24,6,-3,-7,6,-3,-6]),(43063,![1,-1,1,0,-1,-2,0,4,1,-1,1,0,0]),(2917,![5,-8,12,3,-7,-19,-2,40,9,-11,6,3,-4]),(249,![28,-3,9,23,3,1,-1,-10,-19,-36,-30,40,24]),(649,![8,-14,15,13,6,27,-3,-4,-18,-14,25,2,-40]),(895,![38,18,-24,40,-27,-1,10,13,-30,29,26,-15,16]),(1504,![11,16,-34,0,40,-23,-4,7,9,25,10,-27,1]),(0x18c7b,![1,0,-2,0,1,4,0,-4,1,-1,-3,-2,0]),(23968,![0,0,1,0,-2,2,-3,1,4,-1,4,-4,0]),(967,![3,-3,12,-4,-22,17,-27,14,37,-11,38,-40,1])]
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
theorem conclusion : AffineWireTree.Solves t3259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3259

namespace W113Vega13.C04.N3260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,96115,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3140f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,8540,0x210100111100,[.raw 2 0x3ddf55f 10 0x130020a040132020c04]⟩,⟨2,2401,0x100100211100,[.raw 2 0x37dfd5f 23 0x1300205340531052d02190217041602150a0c0a0a0f13]⟩,⟨2,9005,0x110100211100,[.raw 2 0x35dfd5f 23 0x130020a0405350533053102190217041602150a0c0f11]⟩,⟨2,0x2c86c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2454d,0x1201011000011,[.raw 2 0x1f75ff5 10 0x132020c040130020a04]⟩,⟨2,34699,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013402]⟩,⟨2,51204,0x110101010021,[.raw 2 0x35dddfd 36 0x1340204041935018733282f062b01a0234018061746160612161001a00c01a00302b619]⟩,⟨2,0x245fa,0x1001010101120,[.raw 2 0x1f7775f 36 0x1935018733282f062b01a0234018061746160612161001a00c01a00302b6190134020404]⟩,⟨2,43617,0x110201000011,[.raw 2 0x35fdff5 24 0x13402012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,67655,0x100201000011,[.raw 2 0x37fdff5 30 0x1350201260a210a20141d34180a1714160a150a14140f0a0d6e0a019b19]⟩,⟨2,4840,0x1001010201110,[.raw 2 0x1f77f57 38 0x1935018733282f062b01a0234018061746160612161001a00c01a00302b6190131020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3260.length) := [(8281,0,0),(16545,0,1),(16686,0,2),(16448,0,3),(16369,0,4),(16774,0,5),(16406,0,6),(16277,0,7),(16278,0,8),(16526,0,9),(16344,0,10),(16108,0,11),(0x9a4af,0,12),(0xac597,0,13),(0x3faa9,0,15),(0x1188c9,0,22),(0x239ac,0,34),(0x1e7193,0,35),(0x4fdff3,0,36),(0x2e28ab,0,51),(0x51b0c,0,52),(0x25c5eb,0,53),(8586,1,1),(16795,1,2),(15901,1,3),(16510,1,4),(16274,1,5),(16038,1,6),(16173,1,7),(16248,1,8),(16280,1,9),(16374,1,10),(16087,1,11),(16219,1,12),(8592,2,2),(16790,2,3),(15761,2,4),(16628,2,5),(15854,2,6),(16423,2,7),(16299,2,8),(15484,2,9),(16263,2,10),(16568,2,11),(16692,2,12),(7795,3,3),(16561,3,4),(17433,3,5),(16076,3,6),(16487,3,7),(16865,3,8),(16448,3,9),(16834,3,10),(15607,3,11),(0x32c3c9,3,12),(0x1c515,3,13),(0xb65e0,3,22),(94312,3,23),(0x68be9,3,25),(0x3d6bea,3,35),(0x57591,3,45),(0x121793,3,47),(0x1ad159,3,52),(8624,4,4),(15617,4,5),(16870,4,6),(16404,4,7),(16158,4,8),(17015,4,9),(16392,4,10),(16890,4,11),(17247,4,12),(8034,5,5),(16487,5,6),(17495,5,7),(16341,5,8),(16450,5,9),(16225,5,10),(16729,5,11),(16635,5,12),(8353,6,6),(16519,6,7),(16704,6,8),(16880,6,9),(16653,6,10),(16299,6,11),(15963,6,12),(7695,7,7),(16336,7,8),(16258,7,9),(16483,7,10),(16353,7,11),(16715,7,12),(8214,8,8),(16367,8,9),(16307,8,10),(16906,8,11),(17083,8,12),(8657,9,9),(16517,9,10),(16150,9,11),(16786,9,12),(8144,10,10),(16760,10,11),(17098,10,12),(16618,10,26),(0x222b5,10,31),(0x262e0d,10,46),(0x3df56,10,51),(0x136b08,10,53),(8156,11,11),(15477,11,12),(0x40196,12,12),(0x1ae9b,12,14),(0x418b9,12,29),(25299,12,43),(0x184cb4,12,48),(30232,13,13),(44263,13,29),(0x38e74,13,52),(0x3889f,13,53),(98136,14,22),(94318,14,51),(0x22ecd,14,53),(19040,15,43),(2358,22,22),(0x4a17d,22,24),(0x46da5,22,32),(25075,22,43),(0x4b662,22,46),(1062,23,43),(0x1c6ed,24,34),(0x16ac84,24,35),(0x12c8a4,24,36),(0x326cb,24,45),(87661,24,47),(63638,24,51),(0x72992,24,52),(0x415e6,28,36),(0x206c8,28,53),(0x21533,29,36),(0x200e8,32,32),(0x55376,32,48),(0x3c0eb,32,52),(0x50e0b,32,53),(0x2e9ef,33,52),(0x96698,34,40),(69494,35,43),(64225,36,43),(1376,38,43),(0x41ae0,40,51),(0x5db6c,40,53),(25719,43,46),(67973,43,51),(25811,43,52),(95231,43,53),(0xad937,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39810,![1,1,-2,0,4,1,-3,-2,-1,-1,0,1,0]),(1138,![10,5,-7,5,18,-31,-5,40,6,0,2,-3,-15]),(2964,![7,-1,34,18,-12,8,-19,8,-4,-40,-3,14,-15]),(563,![8,8,-9,37,-9,-17,10,2,-16,0,-13,21,40]),(198,![40,-11,-24,36,-12,31,11,1,-14,19,-7,-18,-35]),(83789,![1,0,-1,0,2,3,0,-4,0,-1,0,-1,0]),(1686,![5,2,-14,4,16,35,1,-40,-5,-10,0,-13,0]),(503,![8,9,-25,1,40,-25,7,1,-11,15,0,5,9]),(3498,![4,5,6,8,-5,8,-12,9,-11,11,0,-18,40])]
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
theorem conclusion : AffineWireTree.Solves t3260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3260

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3260 : AffineWireTree.Solves t3260 goal := N3260.conclusion
theorem solve3259 : AffineWireTree.Solves t3259 goal := N3259.conclusion
theorem solve3258 : AffineWireTree.Solves t3258 goal := AffineWireTree.combine t3258 l3258 goal solve3259 solve3260
theorem solve3257 : AffineWireTree.Solves t3257 goal := N3257.conclusion
theorem solve3256 : AffineWireTree.Solves t3256 goal := N3256.conclusion
theorem solve3255 : AffineWireTree.Solves t3255 goal := N3255.conclusion
theorem solve3254 : AffineWireTree.Solves t3254 goal := N3254.conclusion
theorem solve3253 : AffineWireTree.Solves t3253 goal := AffineWireTree.combine t3253 l3253 goal solve3254 solve3255
theorem solve3252 : AffineWireTree.Solves t3252 goal := AffineWireTree.combine t3252 l3252 goal solve3253 solve3256
theorem solve3251 : AffineWireTree.Solves t3251 goal := AffineWireTree.combine t3251 l3251 goal solve3252 solve3257
theorem solve3250 : AffineWireTree.Solves t3250 goal := N3250.conclusion
theorem solve3249 : AffineWireTree.Solves t3249 goal := AffineWireTree.combine t3249 l3249 goal solve3250 solve3251
theorem solve3248 : AffineWireTree.Solves t3248 goal := N3248.conclusion
theorem solve3247 : AffineWireTree.Solves t3247 goal := N3247.conclusion
theorem solve3246 : AffineWireTree.Solves t3246 goal := N3246.conclusion
theorem solve3245 : AffineWireTree.Solves t3245 goal := N3245.conclusion
theorem solve3244 : AffineWireTree.Solves t3244 goal := N3244.conclusion
theorem solve3243 : AffineWireTree.Solves t3243 goal := AffineWireTree.combine t3243 l3243 goal solve3244 solve3245
theorem solve3242 : AffineWireTree.Solves t3242 goal := AffineWireTree.combine t3242 l3242 goal solve3243 solve3246
theorem solve3241 : AffineWireTree.Solves t3241 goal := AffineWireTree.combine t3241 l3241 goal solve3242 solve3247
theorem solve3240 : AffineWireTree.Solves t3240 goal := AffineWireTree.combine t3240 l3240 goal solve3241 solve3248
theorem solve3239 : AffineWireTree.Solves t3239 goal := N3239.conclusion
theorem solve3238 : AffineWireTree.Solves t3238 goal := N3238.conclusion
theorem solve3237 : AffineWireTree.Solves t3237 goal := AffineWireTree.combine t3237 l3237 goal solve3238 solve3239
theorem solve3236 : AffineWireTree.Solves t3236 goal := N3236.conclusion
theorem solve3235 : AffineWireTree.Solves t3235 goal := N3235.conclusion
theorem solve3234 : AffineWireTree.Solves t3234 goal := N3234.conclusion
theorem solve3233 : AffineWireTree.Solves t3233 goal := AffineWireTree.combine t3233 l3233 goal solve3234 solve3235
theorem solve3232 : AffineWireTree.Solves t3232 goal := N3232.conclusion
theorem solve3231 : AffineWireTree.Solves t3231 goal := N3231.conclusion
theorem solve3230 : AffineWireTree.Solves t3230 goal := AffineWireTree.combine t3230 l3230 goal solve3231 solve3232
theorem solve3229 : AffineWireTree.Solves t3229 goal := AffineWireTree.combine t3229 l3229 goal solve3230 solve3233
theorem solve3228 : AffineWireTree.Solves t3228 goal := AffineWireTree.combine t3228 l3228 goal solve3229 solve3236
theorem solve3227 : AffineWireTree.Solves t3227 goal := N3227.conclusion
theorem solve3226 : AffineWireTree.Solves t3226 goal := AffineWireTree.combine t3226 l3226 goal solve3227 solve3228
theorem solve3225 : AffineWireTree.Solves t3225 goal := AffineWireTree.combine t3225 l3225 goal solve3226 solve3237
theorem solve3224 : AffineWireTree.Solves t3224 goal := N3224.conclusion
theorem solve3223 : AffineWireTree.Solves t3223 goal := N3223.conclusion
theorem solve3222 : AffineWireTree.Solves t3222 goal := N3222.conclusion
theorem solve3221 : AffineWireTree.Solves t3221 goal := AffineWireTree.combine t3221 l3221 goal solve3222 solve3223
theorem solve3220 : AffineWireTree.Solves t3220 goal := AffineWireTree.combine t3220 l3220 goal solve3221 solve3224
theorem solve3219 : AffineWireTree.Solves t3219 goal := N3219.conclusion
theorem solve3218 : AffineWireTree.Solves t3218 goal := N3218.conclusion
theorem solve3217 : AffineWireTree.Solves t3217 goal := AffineWireTree.combine t3217 l3217 goal solve3218 solve3219
theorem solve3216 : AffineWireTree.Solves t3216 goal := AffineWireTree.combine t3216 l3216 goal solve3217 solve3220
theorem solve3215 : AffineWireTree.Solves t3215 goal := AffineWireTree.combine t3215 l3215 goal solve3216 solve3225
theorem solve3214 : AffineWireTree.Solves t3214 goal := AffineWireTree.combine t3214 l3214 goal solve3215 solve3240
theorem solve3213 : AffineWireTree.Solves t3213 goal := N3213.conclusion
theorem solve3212 : AffineWireTree.Solves t3212 goal := N3212.conclusion
theorem solve3211 : AffineWireTree.Solves t3211 goal := N3211.conclusion
theorem solve3210 : AffineWireTree.Solves t3210 goal := AffineWireTree.combine t3210 l3210 goal solve3211 solve3212
theorem solve3209 : AffineWireTree.Solves t3209 goal := N3209.conclusion
theorem solve3208 : AffineWireTree.Solves t3208 goal := AffineWireTree.combine t3208 l3208 goal solve3209 solve3210
theorem solve3207 : AffineWireTree.Solves t3207 goal := N3207.conclusion
theorem solve3206 : AffineWireTree.Solves t3206 goal := AffineWireTree.combine t3206 l3206 goal solve3207 solve3208
theorem solve3205 : AffineWireTree.Solves t3205 goal := N3205.conclusion
theorem solve3204 : AffineWireTree.Solves t3204 goal := AffineWireTree.combine t3204 l3204 goal solve3205 solve3206
theorem solve3203 : AffineWireTree.Solves t3203 goal := N3203.conclusion
theorem solve3202 : AffineWireTree.Solves t3202 goal := AffineWireTree.combine t3202 l3202 goal solve3203 solve3204
theorem solve3201 : AffineWireTree.Solves t3201 goal := AffineWireTree.combine t3201 l3201 goal solve3202 solve3213
theorem solve3200 : AffineWireTree.Solves t3200 goal := N3200.conclusion
theorem solve3199 : AffineWireTree.Solves t3199 goal := N3199.conclusion
theorem solve3198 : AffineWireTree.Solves t3198 goal := N3198.conclusion
theorem solve3197 : AffineWireTree.Solves t3197 goal := N3197.conclusion
theorem solve3196 : AffineWireTree.Solves t3196 goal := AffineWireTree.combine t3196 l3196 goal solve3197 solve3198
theorem solve3195 : AffineWireTree.Solves t3195 goal := N3195.conclusion
theorem solve3194 : AffineWireTree.Solves t3194 goal := AffineWireTree.combine t3194 l3194 goal solve3195 solve3196
theorem solve3193 : AffineWireTree.Solves t3193 goal := N3193.conclusion
theorem solve3192 : AffineWireTree.Solves t3192 goal := AffineWireTree.combine t3192 l3192 goal solve3193 solve3194
theorem solve3191 : AffineWireTree.Solves t3191 goal := AffineWireTree.combine t3191 l3191 goal solve3192 solve3199
theorem solve3190 : AffineWireTree.Solves t3190 goal := AffineWireTree.combine t3190 l3190 goal solve3191 solve3200
theorem solve3189 : AffineWireTree.Solves t3189 goal := AffineWireTree.combine t3189 l3189 goal solve3190 solve3201
theorem solve3188 : AffineWireTree.Solves t3188 goal := AffineWireTree.combine t3188 l3188 goal solve3189 solve3214
theorem solve3187 : AffineWireTree.Solves t3187 goal := AffineWireTree.combine t3187 l3187 goal solve3188 solve3249
theorem solve3186 : AffineWireTree.Solves t3186 goal := AffineWireTree.combine t3186 l3186 goal solve3187 solve3258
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
    have v3186 : Valid t3186 x := by
      refine push_valid 38 t3094 ⟨negLinear l3094, true⟩ x v3094 ?_
      change 0 < evalLinear (negLinear l3094) x
      rw [evalLinear_neg, e3094]
      exact neg_pos.mpr (hneg 5437 (by decide))
    exact solve3186 x (fun j => hw.nonneg _) (weights_mass w hw) v3186
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
