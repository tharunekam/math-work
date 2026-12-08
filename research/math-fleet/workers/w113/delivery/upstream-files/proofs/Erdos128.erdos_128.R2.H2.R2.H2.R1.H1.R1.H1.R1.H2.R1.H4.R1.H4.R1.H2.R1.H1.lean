import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
def t2889 := AffineClosure.positive t2888 l2888
def l2889 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2890 := AffineClosure.positive t2889 l2889
def l2890 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2891 := AffineClosure.positive t2890 l2890
def l2891 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2892 := AffineClosure.positive t2891 l2891
def t2893 := AffineClosure.negative t2891 l2891
def l2893 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2894 := AffineClosure.positive t2893 l2893
def l2894 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2895 := AffineClosure.positive t2894 l2894
def l2895 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2896 := AffineClosure.positive t2895 l2895
def t2897 := AffineClosure.negative t2895 l2895
def l2897 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2898 := AffineClosure.positive t2897 l2897
def t2899 := AffineClosure.negative t2897 l2897
def l2899 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2900 := AffineClosure.positive t2899 l2899
def l2900 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2901 := AffineClosure.positive t2900 l2900
def t2902 := AffineClosure.negative t2900 l2900
def l2902 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2903 := AffineClosure.positive t2902 l2902
def t2904 := AffineClosure.negative t2902 l2902
def l2904 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2905 := AffineClosure.positive t2904 l2904
def t2906 := AffineClosure.negative t2904 l2904
def l2906 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,-1,1,-1]
def t2907 := AffineClosure.positive t2906 l2906
def l2907 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2908 := AffineClosure.positive t2907 l2907
def t2909 := AffineClosure.negative t2907 l2907
def t2910 := AffineClosure.negative t2906 l2906
def l2910 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2911 := AffineClosure.positive t2910 l2910
def t2912 := AffineClosure.negative t2910 l2910
def t2913 := AffineClosure.negative t2899 l2899
def l2913 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2914 := AffineClosure.positive t2913 l2913
def t2915 := AffineClosure.negative t2913 l2913
def t2916 := AffineClosure.negative t2894 l2894
def t2917 := AffineClosure.negative t2893 l2893
def t2918 := AffineClosure.negative t2890 l2890
def l2918 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2919 := AffineClosure.positive t2918 l2918
def l2919 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2920 := AffineClosure.positive t2919 l2919
def l2920 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2921 := AffineClosure.positive t2920 l2920
def l2921 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2922 := AffineClosure.positive t2921 l2921
def t2923 := AffineClosure.negative t2921 l2921
def t2924 := AffineClosure.negative t2920 l2920
def t2925 := AffineClosure.negative t2919 l2919
def t2926 := AffineClosure.negative t2918 l2918
def l2926 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2927 := AffineClosure.positive t2926 l2926
def t2928 := AffineClosure.negative t2926 l2926
def l2928 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t2929 := AffineClosure.positive t2928 l2928
def l2929 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t2930 := AffineClosure.positive t2929 l2929
def t2931 := AffineClosure.negative t2929 l2929
def l2931 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2932 := AffineClosure.positive t2931 l2931
def t2933 := AffineClosure.negative t2931 l2931
def t2934 := AffineClosure.negative t2928 l2928
def l2934 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t2935 := AffineClosure.positive t2934 l2934
def t2936 := AffineClosure.negative t2934 l2934
def t2937 := AffineClosure.negative t2889 l2889
def l2937 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2938 := AffineClosure.positive t2937 l2937
def l2938 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2939 := AffineClosure.positive t2938 l2938
def l2939 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2940 := AffineClosure.positive t2939 l2939
def l2940 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2941 := AffineClosure.positive t2940 l2940
def t2942 := AffineClosure.negative t2940 l2940
def l2942 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2943 := AffineClosure.positive t2942 l2942
def t2944 := AffineClosure.negative t2942 l2942
def l2944 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2945 := AffineClosure.positive t2944 l2944
def t2946 := AffineClosure.negative t2944 l2944
def t2947 := AffineClosure.negative t2939 l2939
def l2947 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2948 := AffineClosure.positive t2947 l2947
def t2949 := AffineClosure.negative t2947 l2947
def l2949 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2950 := AffineClosure.positive t2949 l2949
def l2950 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2951 := AffineClosure.positive t2950 l2950
def l2951 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t2952 := AffineClosure.positive t2951 l2951
def t2953 := AffineClosure.negative t2951 l2951
def l2953 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2954 := AffineClosure.positive t2953 l2953
def l2954 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t2955 := AffineClosure.positive t2954 l2954
def l2955 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t2956 := AffineClosure.positive t2955 l2955
def t2957 := AffineClosure.negative t2955 l2955
def t2958 := AffineClosure.negative t2954 l2954
def l2958 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2959 := AffineClosure.positive t2958 l2958
def t2960 := AffineClosure.negative t2958 l2958
def t2961 := AffineClosure.negative t2953 l2953
def l2961 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t2962 := AffineClosure.positive t2961 l2961
def l2962 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,1,-1,1]
def t2963 := AffineClosure.positive t2962 l2962
def t2964 := AffineClosure.negative t2962 l2962
def l2964 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2965 := AffineClosure.positive t2964 l2964
def t2966 := AffineClosure.negative t2964 l2964
def l2966 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2967 := AffineClosure.positive t2966 l2966
def t2968 := AffineClosure.negative t2966 l2966
def t2969 := AffineClosure.negative t2961 l2961
def t2970 := AffineClosure.negative t2950 l2950
def t2971 := AffineClosure.negative t2949 l2949
def l2971 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t2972 := AffineClosure.positive t2971 l2971
def l2972 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,-1]
def t2973 := AffineClosure.positive t2972 l2972
def l2973 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2974 := AffineClosure.positive t2973 l2973
def l2974 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2975 := AffineClosure.positive t2974 l2974
def l2975 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2976 := AffineClosure.positive t2975 l2975
def t2977 := AffineClosure.negative t2975 l2975
def t2978 := AffineClosure.negative t2974 l2974
def l2978 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2979 := AffineClosure.positive t2978 l2978
def t2980 := AffineClosure.negative t2978 l2978
def l2980 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2981 := AffineClosure.positive t2980 l2980
def t2982 := AffineClosure.negative t2980 l2980
def t2983 := AffineClosure.negative t2973 l2973
def t2984 := AffineClosure.negative t2972 l2972
def t2985 := AffineClosure.negative t2971 l2971
def t2986 := AffineClosure.negative t2938 l2938
def l2986 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2987 := AffineClosure.positive t2986 l2986
def l2987 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2988 := AffineClosure.positive t2987 l2987
def t2989 := AffineClosure.negative t2987 l2987
def l2989 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2990 := AffineClosure.positive t2989 l2989
def l2990 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2991 := AffineClosure.positive t2990 l2990
def t2992 := AffineClosure.negative t2990 l2990
def l2992 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2993 := AffineClosure.positive t2992 l2992
def t2994 := AffineClosure.negative t2992 l2992
def t2995 := AffineClosure.negative t2989 l2989
def l2995 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2996 := AffineClosure.positive t2995 l2995
def t2997 := AffineClosure.negative t2995 l2995
def t2998 := AffineClosure.negative t2986 l2986
def t2999 := AffineClosure.negative t2937 l2937
def l2999 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3000 := AffineClosure.positive t2999 l2999
def t3001 := AffineClosure.negative t2999 l2999
def l3001 : Linear 13 := ![1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t3002 := AffineClosure.positive t3001 l3001
def t3003 := AffineClosure.negative t3001 l3001
end W113Vega13.C04

namespace W113Vega13.C04.N2892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x12dfef39362b5e372c8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x23cdb1f3f1f41a48a20,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x1daa361c65f84202728,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1334c04820866c6d098,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x1e15a8856b6ce00068,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x13def4bcb33c3b2fc78,0x1110010200110,[.raw 2 0x15f7fd7 31 0xf3428330f30232d012b0f25282446231422021904180210280c411b012802]⟩,⟨2,0x19e1f62d78e63a22750,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xfb6cc8063501825cb8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x5843bc12a758e8ffe8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2892.length) := [(0x47bfdda4fcc9b2bec0,0,39),(0x414cfcaf1fdf8d0532,13,43),(0x3779c6c605d519ab0e0,13,49),(0x300a2c12b0422b65b8,14,51),(0x2eb0bea65da7d730d8,15,43),(0x2303390f8df2789aeb8,15,52),(0x2cdfd1d3f6c360e1ae,16,43),(0x6253e08d5256d76bba,17,43),(0x162f150460f282d9880,18,18),(0x2342f63b7ab2a4d8c4,18,43),(0x2097ae7621cadd8d0,19,43),(0x479da0a1ad45c15240,20,51),(0x1cc3c43dcee94619dd0,21,24),(0xdf6eba99c2aa915e0,21,36),(0x319e8491d6c79367990,21,45),(0x1d41fc4a464d654ed60,22,24),(0x1b178f7f0b19205834,22,43),(0x462fa254cb3c92afcb0,22,46),(0x2b257501e7f0c8553f8,22,48),(0x651bbe3d8008e3ac998,22,50),(0xa8d9a10a3dbaceb0f0,23,23),(0x2c6a2d6f21c68afaf0,23,25),(0x9b8658f5b9e16ab0f10,23,36),(0x74a04f98e38c2ca6858,23,49),(0x1031dcd7fe660c340,24,25),(0x9491a623d48806b1bb8,24,36),(0x8bc23abbe77130f6d1a,24,45),(0x5b99c7f6a8e16351058,24,52),(0x248bfca36fc7ab74df0,25,25),(0xc471e1a63b7094e390,25,29),(0xa354b8e7746e78d8600,25,36),(0x41b1496ce3a1db886f8,25,49),(0x5f406deff43bc707158,25,52),(0x586616d58e138dfee28,26,36),(0x42f6079530899812fb6,26,45),(0x5d4c2e53799df64270,26,52),(0x44fee08bd39bad8ee78,27,36),(0x572ae3b779f872e2f7a,27,45),(0x481f55ded3edcb26808,27,52),(0xa8e94c26b76f777e60,28,28),(0x10a6379add3ca995aa0,28,32),(0x549781dbdf6c5ba14a0,28,34),(0xf110d5d4bb2f64f80,28,43),(0x52e4205d3a8918e2cda,28,45),(0x367c0ddcdf2b258f648,28,48),(0xc34b0405f2811d68c0,29,29),(0x41dcc772e7ad5aff5d0,29,34),(0x3fe4f0ae94304379510,29,36),(0x2349645ffe2a0f38a0,29,40),(0x11762b1b59459c2248,29,41),(0x83d333d5d1ec4ef10,29,43),(0x599a434fbd060a300d0,29,45),(0x59774d2defcdd12910,29,46),(0x27a541a5e04f8dd08b0,29,48),(0x674ea83615a11eda660,29,50),(0x6429e2acb3fa9322998,30,52),(0x1535784a1efd87b0a8,31,49),(0x1406d30623a68a55620,31,50),(0xf9fafacf36b1ba7ed8,31,52),(0x21e8ee5df6923e242de,32,45),(0x1c66cb66814ab211520,33,50),(0x100115c51434f524f70,34,34),(0x29cabe672f7109af0,34,42),(0x2b0a1910e8cd772c560,34,48),(0xa2e571a457c7c391dd0,35,48),(0x24f3ec62fb3523dbd970,36,46),(0x11fd24e6438c7222e0,38,45),(0x710db38526421455d0,39,40),(0xb3d3c85ea53ea63f8,39,43),(0x9e430249844aff9898,40,41),(0x96e3df7545df1f23dc,41,50),(0x8d79bd48cc374b2218,41,52),(0x4cf982298da1ae83e8,42,51),(0x2e5c9845d14217179b,43,48),(0x6391b7093b9bb3ce32,43,51),(0x1b702fbd215ce88b1427,45,46),(0x35328add89e33708290,45,50),(0x77ef48209e88f8ce78,46,49),(0x2bf78c9bde255c9f690,46,50),(0x1ec89ed69a11bcfa734,48,52),(0x292747217b905f6c074,50,50),(0xe14dcf3984fc42e60cc,50,52),(0x69ec20c1cc9c2e99e4c,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2892

namespace W113Vega13.C04.N2896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x22bd3,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06013002]⟩,⟨2,0x1890c,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x1a345,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,11481,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,75337,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,78504,0x1011011000211,[.raw 2 0x1d75ff5 10 0x136012f012e06013002]⟩,⟨2,0x22a69,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,82983,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,86047,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1360214340f330f300f2f012b102008170212020f2813]⟩,⟨2,0x2a5a3,0x210100111100,[.raw 2 0x3ddf55f 12 0x130020a0401340133012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2896.length) := [(7322,0,0),(14466,0,1),(14565,0,2),(14553,0,3),(14385,0,4),(14514,0,5),(14651,0,6),(14425,0,7),(14607,0,8),(14623,0,9),(14583,0,10),(14642,0,11),(14518,0,12),(0x5342b,0,55),(7328,1,1),(14527,1,2),(14463,1,3),(14677,1,4),(14542,1,5),(14391,1,6),(14687,1,7),(14395,1,8),(14577,1,9),(14523,1,10),(14400,1,11),(14662,1,12),(7291,2,2),(14477,2,3),(14316,2,4),(14597,2,5),(14440,2,6),(14501,2,7),(14486,2,8),(14625,2,9),(14464,2,10),(14459,2,11),(14742,2,12),(0x86b1b,2,45),(7298,3,3),(14592,3,4),(14576,3,5),(14584,3,6),(14578,3,7),(14593,3,8),(14530,3,9),(14548,3,10),(14575,3,11),(14549,3,12),(0x7a530,3,18),(0x42c3f,3,29),(7715,4,4),(14443,4,5),(14440,4,6),(15046,4,7),(14412,4,8),(14356,4,9),(14621,4,10),(14357,4,11),(14531,4,12),(7329,5,5),(14539,5,6),(14462,5,7),(14583,5,8),(14510,5,9),(14612,5,10),(14564,5,11),(14425,5,12),(24727,5,43),(7339,6,6),(14488,6,7),(14633,6,8),(14625,6,9),(14572,6,10),(14655,6,11),(14547,6,12),(7367,7,7),(14486,7,8),(14433,7,9),(14539,7,10),(14451,7,11),(14485,7,12),(7317,8,8),(14583,8,9),(14568,8,10),(14652,8,11),(14551,8,12),(7277,9,9),(14505,9,10),(14598,9,11),(14496,9,12),(7321,10,10),(14542,10,11),(14426,10,12),(0x14c4bf,10,24),(27393,10,25),(0x70b034,10,36),(0x839188,10,40),(0x5f41c6,10,50),(7339,11,11),(14550,11,12),(7256,12,12),(0x2d913,13,29),(0x2d2bb,13,54),(0x66a85,13,55),(0x1f68b,14,45),(24626,14,49),(0x80ea3,15,36),(2931,15,43),(17877,16,43),(23890,17,43),(0x3e21b,17,47),(41868,18,29),(0x1e20f,18,47),(0x4879c,18,55),(0x483d9,21,36),(0x39b78,21,50),(13461,22,43),(0x205e6,23,36),(0x3de17,23,45),(0x9e077,23,54),(0x611a7,23,55),(36118,24,29),(0x1925e,24,45),(0x3da13,24,51),(28108,24,54),(0xf1b99,24,55),(7649,25,25),(0x1c70a,25,47),(0x12eb25,26,36),(5605,26,43),(62402,26,45),(0x24baf,26,55),(0xbe874,27,36),(71148,27,47),(0x38796,28,36),(15156,28,43),(13926,28,47),(80959,28,50),(10734,29,29),(15083,29,47),(49316,29,49),(0x4c352,29,51),(0xa328c,29,52),(48069,29,55),(4572,30,43),(5806,32,43),(0x903a2,32,45),(0x2b618,32,50),(0xc9a4e,33,36),(3845,33,43),(0x39400,33,45),(0x5a466,33,47),(51178,33,50),(0x86ed3,33,55),(0xce93a,35,50),(25322,36,38),(21940,36,41),(163,39,50),(30627,39,54),(0x7cc4c,40,45),(0x12c1ca,40,47),(0x30d2a,40,55),(30,42,50),(0xba69b,45,49),(0x80793,45,53),(0x247c8,47,52),(0x1f8614,49,51),(0x181b35,49,52),(0x76037,52,55),(0x1d10dc,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(876,![9,-11,7,0,-40,5,7,-22,9,9,-2,11,1]),(2084,![9,-3,5,0,1,-40,12,9,2,2,-25,11,29])]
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
theorem conclusion : AffineWireTree.Solves t2896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2896

namespace W113Vega13.C04.N2898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x33c0d0b2ced01f9a9ea18,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x1d8b8c81727e481db2b580,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xe5d362e76eff581c58f6b0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x630fe01068cf16bad0a928,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x686b06965e65a2a5f3b138,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x548e1f8234f5a9c1d32218,0x110010001121,[.raw 2 0x35f7f5d 11 0x13202192f012b01291907]⟩,⟨2,0x1ac5659d7d174b1f663a00,0x110210000110,[.raw 2 0x35f7fd7 16 0x1360130012d0224080133012f012806]⟩,⟨2,0x5a599702e621ffae335ac8,0x1010010201110,[.raw 2 0x1df7f57 35 0x138020a046e370f3650340530012a41280a2401be22041d0c1902180217201201961b]⟩,⟨2,0x108c9b40ad7798634d7620,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1330130012f06012c02]⟩,⟨2,0x5694055f9f271ed2c0e8e0,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x240aab7c0d1ab026f36408,0x1000010201110,[.raw 2 0x1ff7f57 27 0x138022837193605340f30012a012905281e22201c0a1902125a17]⟩,⟨2,0x47affe9a11a8629b34fe20,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,0x62bce96f3749ed0783b178,0x100100211100,[.raw 2 0x37dfd5f 14 0x130020136012f012c022402230a]⟩,⟨2,0x153cdd5cdecf57da4d1a7c0,0x1000010101210,[.raw 2 0x1ff7777 23 0x1380223371936053405300528061c041b041a06122313]⟩,⟨2,0x10b005da2bf12da444c890,0x1011010000121,[.raw 2 0x1d77fdd 23 0x136020f3805340530052f0a240220041d021c020d0a13]⟩,⟨2,0x48a8757bcd116fa219d318,0x1001011000211,[.raw 2 0x1f75ff5 20 0x1380137013601340133012f01280e0130020a04]⟩,⟨2,0x3a06a997d7c0b92c491358,0x110101011200,[.raw 2 0x35ddd7f 43 0x1370132012f0604bf3803903705d53602c5344b30012b062a029328322405ee2246190a1801821205bc1b]⟩,⟨2,0x229e0432807bf75b6cd658,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012f06012c02]⟩,⟨2,0x300fda463c4ab55054e998,0x1100100111200,[.raw 2 0x17df57f 21 0x1330130012f06013801370236012e012d0228020d]⟩,⟨2,0xa1b897ccdf6842c008a20,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x192f012b01291907013202]⟩,⟨2,0x78692f86db14cd338c3da8,0x201011000011,[.raw 2 0x3f75ff5 12 0x1340201330130012f020a08]⟩,⟨2,0x4649767e0d36b3ec762ce0,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x22a4b9766404a36a51c828,0x111101010201,[.raw 2 0x355ddfd 23 0x23371936053405300528061c041b041a06122313013802]⟩,⟨2,0xda5977d8b00d0b846f4b0,0x101101210001,[.raw 2 0x375ddfd 35 0x6e370f3650340530012a41280a2401be22041d0c1902180217201201961b0138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2898.length) := [(0x1ddb8a7c25a5a4cbce047b8,12,43),(0xda39e9c4ba770a24926440,13,13),(0x2bedf2dfa42bbf5d7ae1c0,13,23),(0x45fd96e0e3f49346a21120,13,24),(0xa5f03a22794bcdaadb8410,13,29),(0x4250a078c498571d1cffc0,15,24),(0xa8a585130babdc97a86d50,15,50),(0x9ec1340b481f8b78062240,16,55),(0x185aa5f7f0a619c67112720,18,18),(0x1b63ab9d96c77cf0dd6c8,18,39),(0x15200edc1bf9191dfd7008,18,45),(0xda570173769b279a30a5a0,18,51),(0x1280cfb8d5515211bf086a0,19,55),(0x549b930f536eefd8a677b0,20,23),(0x307ef66211ae5462eafaa0,20,40),(0x278288f0b02bac244b22e0,21,54),(0x14fdad767be526af42534a8,22,50),(0xaf1aac24ad74dcedcfcba0,23,23),(0x33a8b66cd663c670e254c6,23,45),(0x18e4c65af94f032fa6137f0,23,53),(0x648fd356a2c3f16f296f40,24,29),(0x16317173a159ad51c39670,24,33),(0x10f48b5cd915e885286af0,24,41),(0x21be2c8100f6c67433dac0,24,43),(0x197121fa3c93afa85e1fd10,25,54),(0x2247f5c170e23a497c0ac70,26,36),(0x11f7354d2a18b0a0fbcc2e8,26,54),(0xcd02d2c1ec250a87afbd58,27,54),(0x41b7b2e908b4bd7948afb0,28,32),(0x7278341e89f1c79dca4446,28,45),(0x1630bc02db64cc2f06f3d80,28,55),(0x4eafc8041bdf044c8fe60,29,29),(0x156278df0f656c4c52fa58,29,43),(0x2b307ff1a85eaf7f8767d88,29,52),(0x7d54d9005e1d652e6e9028,31,49),(0x183b533077633b2e954a938,31,50),(0x24c89844db2c41ac794cac0,31,54),(0x8fe351a1fc67eba3789290,32,48),(0x33f675cf2d5fd5c3b37e970,33,36),(0x981a429113af47cfc7460,33,50),(0x27693f3a5d58d693e615250,33,55),(0x36436bacdbd18e364f8748,35,42),(0x18782aab74385dd99be548,36,38),(0xf3c6354b4ad0ad9d5c1c90,36,41),(0x9a45cb23452a3a9c8d260,36,43),(0x25122074c840bdcaa6aec,38,40),(0x3f3412e81e364ad6b2eab0,38,50),(0x77b07399979e0d1d8f60c,38,54),(0x100ab723df5b0008199a50,38,56),(0x1ee685c029cc121e5cda84,39,40),(0x14fe428f21477212f02f4,39,47),(0x789c12dc534da15a17750,39,52),(0x5ee41b2518c75b20f5006c,39,54),(0x84900e698a56fb214e5dc4,39,55),(0x2e698adc2472b765313be0,39,56),(0x4b9386e57541d51c1625e4,40,41),(0x53ad4bba2e8a6900845b551,40,45),(0x200e0c8f036717ccb77ee8,41,50),(0x588a0ac302810b5b3891b4,41,54),(0x4166bfad859cc5e4467d8c,41,55),(0x243e3e950e53229c4ea718,42,45),(0xf91ee0b6d4e285744a9b4,42,47),(0x2755485066eeb27fc77ecc,42,56),(0x56696f58713d93ea16d2cb,43,45),(0x3122339c512fe84cd104b0,43,48),(0x451e28348ed7a4d0aaa064,43,51),(0x38d4f2210e901f037067c8,43,52),(0x2d1918d6415a867508c010,43,55)]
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
theorem conclusion : AffineWireTree.Solves t2898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2898

namespace W113Vega13.C04.N2901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x378d2366f9e4356c7b6ae6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1860ed5159fdb34dcec5a42,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,0x1d049dbe214a54b7f8e0310,0x110002000111,[.raw 2 0x35fffd5 21 0x139021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0x1e389422594a7ccf77cf048,0x210100001110,[.raw 2 0x3ddff57 27 0x13a0205380a370a340f33052d1e230419041804170612020f1917]⟩,⟨2,0x24f226e5814fe1736a00664,0x110200001110,[.raw 2 0x35fff57 28 0x13a0232384b371933042a01293224322232191e1850173200029317]⟩,⟨2,0x9ae8537bdf9779456a0544,0x110100001120,[.raw 2 0x35dff5f 24 0x13a0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x5ebe1be4bfe264283d38d4,0x110101011200,[.raw 2 0x35ddd7f 39 0x1370132012f064b3902c53601c8344b2f062b012a03902403c22301c82250180a17321202de19]⟩,⟨2,0x72d477858f5f4a87ade0da,0x100200111100,[.raw 2 0x37ff55f 12 0x130020136012f012c022408]⟩,⟨2,0x1906c3baa0eca3193ebf812,0x1110010000121,[.raw 2 0x15f7fdd 25 0x13302283a0f2f0a2d14280420021e021d021a101904182315]⟩,⟨2,0x2b17b20e2db4f64efa8cf8,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x46365fd16615f889135dde,0x102010000111,[.raw 2 0x37f7fd5 12 0x1360134013006012f020a04]⟩,⟨2,0x194330ac966997e572964,0x100210000111,[.raw 2 0x37f7fd5 14 0x13601340130022408012f020a04]⟩,⟨2,0xa82c67748e2a7e1b8c6cfe,0x201011000011,[.raw 2 0x3f75ff5 12 0x1340201330130012f020a08]⟩,⟨2,0x581c2378c22ac61c1e9c56,0x1201011000011,[.raw 2 0x1f75ff5 12 0x1340133012f060130020a04]⟩,⟨2,0x240ff0c666854958101300,0x110100210100,[.raw 2 0x35dfddf 16 0x13702220401340131012f022402230a]⟩,⟨2,0x57e6c3d1be18523e99e50e,0x1001010100211,[.raw 2 0x1f777f5 39 0x4b3902c53601c8344b2f062b012a03902403c22301c82250180a17321202de1901370132012f06]⟩,⟨2,0xa00a1c731c1569ce5b04ac,0x1001011200011,[.raw 2 0x1f75ff5 16 0x1360134012f022402230a0130020a04]⟩,⟨2,0x830f6b8736e10c47cf707e,0x1012100111100,[.raw 2 0x1ddf55f 12 0x1370131012f022208013402]⟩,⟨2,0x2571e85457ee9b9d36b16a,0x101012000011,[.raw 2 0x3777ff5 14 0x1340201370131012f022402230a]⟩,⟨2,0x8f2a954bab8203396940e2,0x101101011020,[.raw 2 0x375dd7f 16 0x13a0134012f02040801360224022306]⟩,⟨2,0x26bd05d5333115943f5972,0x1201101110000,[.raw 2 0x1f5d5ff 14 0x13701340133022f02220a013202]⟩,⟨2,0x9a2dc8a760901f6dd75f4,0x1101111020,[.raw 2 0x3f5d57f 25 0x283a0f2f0a2d14280420021e021d021a101904182315013302]⟩,⟨2,0x4376a8f1aa1d0be545902c,0x110200110100,[.raw 2 0x35ff5df 14 0x13702220401340131012f022408]⟩,⟨2,0x3b3969c818ebf1a0aa5d6,0x102101110000,[.raw 2 0x37dd5ff 12 0x1370134012f022208013102]⟩,⟨2,0x278a2932c6ed14eee95006,0x102101111000,[.raw 2 0x37dd57f 30 0x1a030502f01a02d032b021e021d201c021a20172012021101f517013602]⟩,⟨2,0x18d93051b8aa71047de82,0x1012101111000,[.raw 2 0x1ddd57f 12 0x12f020a0401360134013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2901.length) := [(0x1917fc2fde5b4779089e200,13,13),(0xcb90b531be9406a1960bfc,13,18),(0xab2044b16c0c47a0efff70,13,29),(0x3978b185e6b520c106edc2,13,52),(0xa54bdb31a811cd28c787e4,15,16),(0xce8c249ff0906e4530d0a0,15,28),(0x2f27c7ec9efe3c6abcae252,16,48),(0x173dd600622a6991f8f06bc,18,18),(0x3d50e5dd03804db05f4a82,18,43),(0x7c3df1989b5435167588a,18,51),(0x2abec23b2973ea2c596678,18,57),(0x4bd23774cf625af792bca8,19,57),(0x6f9f034e4ba3d2506af0,20,24),(0x418998f9c95ad457e43bdc,21,23),(0xce7440703abe5352a358a8,22,22),(0xb5e8f72a8aae4cfd1c87f4,22,24),(0x38526f4b6fd739ae5f0040,22,27),(0x66d08f2ec7e03fdc025f0,22,38),(0x78c2800c8d728af954ffa,22,42),(0x1de20a875813860f5331a4,23,38),(0x385af007aa17623aae94a,23,39),(0x12dda3e57a4c801e20af00,24,39),(0x985c0b4b65a14149176d0,24,41),(0x3e2a382d8b20082c2a1bbc,25,29),(0x137395c78efcdcb8fdd36,25,41),(0x2cf3c0b98602bc1f6a230dc,26,45),(0xc49c7274382768cd0d400c,26,58),(0x241c5ec3ff848784843abde,27,45),(0x927d203dce503a0367112c,28,28),(0x113ae40cd20100d6f3a0cc8,28,32),(0x23ff6cb0cba39196d984a6,28,50),(0x17ead4319b494745762b030,30,56),(0x1ef345f40cb15c4bb310d64,31,54),(0x11ef92ccf4ad3bd5562d3e2,31,56),(0x97f08628dc093adca5d924,32,32),(0x150fb8c95742cf410024ff8,33,51),(0x389355dfe99797409d4716,33,57),(0x49c16d32085616e4589333a,33,58),(0x319faaad45d1de65308052,34,38),(0x106420f4d5f41388d58b7c,34,41),(0x180fca11a9baf11449095c2,34,43),(0x362c0feefd5065b50e2e18,35,39),(0x6e6bd177d102b3e081c00a,35,41),(0x137fdbb0f24c987d8d95e50,35,43),(0x49af21b042133369bd55da,36,38),(0x2fa6ff365baf1e8e691bf8,36,42),(0x211b9697f7e2264e94114b,38,40),(0x1ca47e0b813ce2b60fd966,38,45),(0x530f2898d9936d84135f24,38,47),(0x84e200da22b047ba4b7b4a,38,58),(0x4fe41a582aca0386af4fb3,39,54),(0x53809eb35ced9ddf59c570,39,55),(0x8d54918016fa495d88ab89,39,57),(0x62cf73648a5fab903a14f9,40,41),(0x17261bb6fa976e88bd14bd,41,45),(0x100c599f3004282efe1db7,41,50),(0x1e9e7dc6eed571b2f3f482,41,55),(0xba0fbe53496d29feee466,42,47),(0x429389c6c9c0b66cb9fe7d,42,54),(0x57c8d8042181f6ae278cc,43,43),(0xe52dc0741a7cba96e4de02,43,45),(0xf90899c5a7955707ce9dd2,43,47),(0x14b34bf9a908ab4ffb4000,43,48),(0x1071190ef7e1c7ddacd0677,43,51),(0xa72e351313e30d96cef5d2,43,55),(0x5554a8ee7000b5e5ce642a,43,57)]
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
theorem conclusion : AffineWireTree.Solves t2901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2901

namespace W113Vega13.C04.N2903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x56b2c50b4b3e8a8eac067f6,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13b0205382332052d012602200c1d0e190218020d2813]⟩,⟨2,0x62a4fd1f6491bea09d2acf8,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0xa5d9d90dcf744fe5e0bc3de,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x6cc5a7b46642b1e06f8fe24,0x1002010101110,[.raw 2 0x1ff7757 29 0x323b1e310a30192f3c2d022b1e231e220e1a02160a12140c5519013802]⟩,⟨2,0x17bb9d8706dee20d75fafae,0x111001010211,[.raw 2 0x357ddf5 24 0x4b396438082b03260a20281c281a0a0e280d01c813013b02]⟩,⟨2,0x4b61f18481fdc66dfef62b8,0x110102000110,[.raw 2 0x35dffd7 34 0x2ac3b02c53901af3701962f01962d072b0227322401821d3c10048d15013a020304]⟩,⟨2,0x36cf63700d553f0b2ee4c82,0x110101010200,[.raw 2 0x35dddff 29 0x1370203a93b03a934112b062a06273c1f02de1a03901601e6120dbd13]⟩,⟨2,0x1c38e698744ac545f4debce,0x210010001111,[.raw 2 0x3df7f55 14 0x1320201370134012f0222020c0a]⟩,⟨2,0x5f351539e51f1e07e928f18,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x49f6d33882226fc4ce560c4,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x56fc833e339635e22ec3274,0x110100200110,[.raw 2 0x35dffd7 39 0x4d83b04d83902ac3702932f02932d0d2b012902270eba220a2001fa1d781007b619013a020304]⟩,⟨2,0x545deefd93fd56b8f00a318,0x1000210100110,[.raw 2 0x1ff77d7 13 0x193b012b012919070138020304]⟩,⟨2,0x2f20fe2a6ed04ac4c379f1a,0x110101010201,[.raw 2 0x35dddfd 33 0x1370133012806323b1e310a30192f3c2d022b1e231e220e1a02160a12140c5519]⟩,⟨2,0x3489bc36038f68204770b8,0x210101110,[.raw 2 0x3ff7757 40 0x1e13b7d32053002892d0d2b01cd2803ea2402c022082022192818021401f00303861b0138020c04]⟩,⟨2,0x5111be363279310672e6332,0x101201010011,[.raw 2 0x377ddf5 30 0x41341930032b322406212e1d10180a17061314120a0d019b17013b020a04]⟩,⟨2,0x1a8dc5faafdc1b8615a5798,0x1010010201111,[.raw 2 0x1df7f55 16 0x131022402230601370134012f022208]⟩,⟨2,0x12130d6b47efa4f0ceef7f2,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x181413cfdb45c3587463450,0x1110010000121,[.raw 2 0x15f7fdd 29 0x13302142f142d012b0f28192419220120031d031901180a0428031e19]⟩,⟨2,0x114941bcd2e6636df178aa8,0x1001010111201,[.raw 2 0x1f7757d 36 0x13a013101300602ac3b02c53901af3701962f01962d072b0227322401821d3c10048d15]⟩,⟨2,0x87a61e0625ce62e4ef99372,0x100200111100,[.raw 2 0x37ff55f 12 0x130020136012f012c022408]⟩,⟨2,0x13de0b7951bceedb3ea27aa,0x1001010110201,[.raw 2 0x1f775fd 38 0x13a013601300602ac3b02ac3901963701962f01962d062b01270a21781d3c1007840303db17]⟩,⟨2,0x8ce8b3894f0b6b6f4a78,0x1201011000011,[.raw 2 0x1f75ff5 10 0x134020c040130020a04]⟩,⟨2,0x1364945ba1ff09522f50b16,0x101021000011,[.raw 2 0x377dff5 10 0x13402013b020a020406]⟩,⟨2,0x1e2f3a8a4f7498dc1eef344,0x1012100111100,[.raw 2 0x1ddf55f 12 0x1370131012f022208013402]⟩,⟨2,0x12eef8582afc05a4f49a520,0x1001012100011,[.raw 2 0x1f777f5 21 0xa3b0539052d021d0419021602120a0f0137020304]⟩,⟨2,0x3425d241b706264eb0cd370,0x100012000111,[.raw 2 0x37f7fd5 31 0x463b193a2d391437463414321930052e012b0a2108190a0d5f19012f020a04]⟩,⟨2,0x21a268f756d18ead485e80,0x1001011200011,[.raw 2 0x1f75ff5 21 0xa3b0539052d021d0419021602120a0f0130020a04]⟩,⟨2,0x15a68a87a5d9c70e3191128,0x102011000011,[.raw 2 0x37f5ff5 12 0x1340201370131012f022208]⟩,⟨2,0xde74590bd6be7f40256d6,0x101101210000,[.raw 2 0x375ddff 16 0x1370134012f02220801310224022306]⟩,⟨2,0xdd6f4636de46bde7c13452,0x1001201111001,[.raw 2 0x1f7d57d 39 0x128020c0402de3b0196377d3301af3202932d072b022901c82401fa2201821d32180a0f03c219]⟩,⟨2,0x1a72da978310a6eda4100a6,0x1101211001,[.raw 2 0x3f5dd7d 38 0x1280203a93b03a93705a333058a2d1c2b122919250e882306d22201b410640f0a940c0e8819]⟩,⟨2,0x844029d0ba349714af9d9a,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x13a02373b1e321e2d012b0221161d021802100a0f32033c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2903.length) := [(0x37d65c73e397405f7100482,3,38),(0x13530153ba55400d56d5fe44,13,13),(0x16839cdff9949ef65418978,13,14),(0xa6535194c6aeec1533f72d0,13,18),(0x2c10d536e0ecad428cf5ea,13,43),(0x1066e4a2acc52a043ac14232,13,52),(0x43c431071dcfc20ed3223a4,14,50),(0x911c7e18aaebe7dad3a6524,15,16),(0x160f459db67c22535bb3d38,15,32),(0x2d45c7c86d5beec8ea4392c,15,50),(0xa0bd71b456a1d7294b57e7c,18,18),(0x187cd4e3e14268aadd16384,18,43),(0x12ece34fd652af77f9c4492,19,43),(0x32f46f19cb8008ecc934c,20,43),(0x48b5d0a4df3df93bfdbed48,22,22),(0xf5a125c29465c26a05c4d0,22,23),(0x1bf302b3226d31f5c2c5d80,22,25),(0x3ecae2a7abb31fe7d750088,22,31),(0x5462a668659103c64ce48cc,23,25),(0x5d1abef1413a9f84842bb3c,24,25),(0x121aeb58f4900d852dc4260,24,43),(0x16a2e3e436adf7647521c96,27,45),(0xe02c229b404622637c22e90,28,29),(0xe0c15fe1fd4b355b833c46,28,38),(0x4797eb75231e87166ae08ec,29,32),(0x3df1a6736967867bde9c40,29,43),(0x3efaecddcfe4f47e0d91c9c,31,50),(0x119d167129e16d6de94f0,32,32),(0x13d7f1e192618ba275a1238,33,50),(0x684d2f1fd8a4a30cf8007ec,33,52),(0x29e7f0e6208287999b98516e,33,57),(0x2e616a5989c61518e54568a,34,38),(0xfdb46db04a9b115c777724,34,42),(0x26b4e4bebe28eaf8c05fed8,36,38),(0x130e2ba13546ae2bd1d63ac,38,40),(0x1720b7b9cd84192773e80ea,38,45),(0x19d8c97ebe8485e524bf885,38,47),(0x3d8bfa7399f9660cf5d1c21,38,57),(0x5b3cf522e57fb0136ac6ef1,38,59),(0x3fe8f5c3e9c930c24684cb,39,43),(0xeb8152c0f716c38b9a15bd,39,47),(0x1ebbbc36583163fa636784b,39,49),(0x1fba750ca4562244033ca77,39,55),(0x1548c59c0421158f95c9eb3,39,57),(0x30ae4b0f43caa03f06ad714,40,41),(0x58b0738c7a1beb90327669,41,45),(0x17155832d8662885f6718,41,48),(0x1aa60a8dea3f5a9d63bbf57,41,55),(0x104dc5de07bd2f5917f654d,41,56),(0x2db924f7db7183b1d97e905,41,57),(0x1526f977c12a9981f2c633a,41,59),(0xdb464b1b05d4ae78f674c4,42,45),(0x6be70baf6aaaf55435a0e4,42,50),(0x16bbe080c49df5c3d9f0685,42,54),(0xa0d3e3d7dd03f5f333437,42,59),(0x8068342e426ccd827bf45,43,43),(0x39bdbbc991546d04d51e9b1,43,45),(0x6965a476f6250e2a89955de,43,51),(0xc4f8f2114743bb682eda4,43,54)]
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
theorem conclusion : AffineWireTree.Solves t2903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2903

namespace W113Vega13.C04.N2905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a7942dffac0fab2efd6dd64,0x110102000110,[.raw 2 0x35dffd7 20 0x13901360130012f012d02240c013c013a012806]⟩,⟨2,0x7616caa3f470ed9f4fb8032,0x1110010001210,[.raw 2 0x15f7f77 19 0x13c02193a193719361930012b012a3228320f]⟩,⟨2,0xcbc8edb9562029b13257070,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13c02012b012919281907]⟩,⟨2,0xbfcfd81ca7187a91f14f85c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x8377d93cabe1078b573acfe,0x110001000211,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2b46d98cd9dd910cbd2d0830,0x110002000111,[.raw 2 0x35fffd5 21 0x139021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0x23ef12f0e77d3451cf78fa2,0x110120000110,[.raw 2 0x35dffd7 16 0x1360130012d022408013c013a012806]⟩,⟨2,0x6b86b2f34ebd5352e49ce62,0x110120001110,[.raw 2 0x35dff57 12 0x1310130012d022408013a02]⟩,⟨2,0x97a5282f0e07b65c306d06e,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x1f6122225e26b611e1dcac38,0x1200010101110,[.raw 2 0x1ff7757 33 0x2c53c323901c834322f062b012703c22403f42301962250183c1202de17013802]⟩,⟨2,0xf43afa314e0e0abe6ec3b1a,0x100100111200,[.raw 2 0x37df57f 19 0x1300205390a360a35022104170215020e190f]⟩,⟨2,0x165de797ad1567a22750e56,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x183ff95cdd835044a86e6652,0x1001010100211,[.raw 2 0x1f777f5 41 0x7d3a01af39643601c8344b2f062b012a01c824039022501832160a1201c80c02de1b013c0137012806]⟩,⟨2,0x58626306bb6619f4b7994c4,0x201011000011,[.raw 2 0x3f75ff5 10 0x134020130020c020a06]⟩,⟨2,0x39e8ecbb743d68f9eca2dc0,0x1201011000011,[.raw 2 0x1f75ff5 10 0x134020c040130020a04]⟩,⟨2,0x108b442d4e787454b4de1a9c,0x110100201110,[.raw 2 0x35dff57 18 0x13901310130012f012d022402220e013a02]⟩,⟨2,0x2204aabb9eb1c9855b7c498,0x101012000011,[.raw 2 0x3777ff5 14 0x1340201370131012f022402230a]⟩,⟨2,0x36b4a357daeee5830dbb80c,0x1001011000211,[.raw 2 0x1f75ff5 31 0xf3c0f3a3c392336053528341e2f012b1e2410180c17140c41190130020a04]⟩,⟨2,0xc468695b1cfb091434bc560,0x211101010001,[.raw 2 0x3d5ddfd 33 0x1380202c53c323901c834322f062b012703c22403f42301962250183c1202de17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2905.length) := [(0x1ab517bd4db4481bfdc75e4,3,41),(0x7a9694e0287872ec1469f2f4,15,36),(0xb83f66725bfedaa0ab78ca6,15,48),(0x23073c29995f8dd1b987b35a,15,50),(0x9eb6d12a203fc6c37c5df04,17,34),(0x719f56487110e17ccfc1ca,17,43),(0x19f1d15c33498a235e690c46,17,47),(0x3fe5f86d37d67d671bed1068,17,60),(0xd6791f8598d68fb233640a8,18,18),(0xf32305b4ec0e256d27a16dc,18,29),(0x1ec1b9b90ea264d6216864a,19,43),(0x379110adbc193e4b279c790,20,24),(0x1f4d783fb5d4acab938fceac,20,58),(0x46768cd130d39e616c7fa2c,22,22),(0x2ea2d1ac29f0e4ff7bb4770a,22,50),(0x15c12a1a77fda6e724dd5066,23,45),(0x70331c44f6962b01f0300da,23,60),(0x17ed20a44b43215e14c234e,24,43),(0x1415b143a20317db85afde58,24,47),(0x1d0b0cb8352e810c851d0e94,25,25),(0x2d4f0fb530987842a550fd38,25,36),(0x1da3cb8b342d0a8f44bc90b0,25,47),(0x6ff518c5972eccb9c22341e4,26,34),(0x33d6ecd3a84fba2fea5ad092,26,45),(0x7c386a48fec13968c780b42,26,54),(0x455129ae68023927bf1da3c8,26,60),(0x101c9beb53574efd51f5c85e,27,45),(0x2d6feb7590f150e814ec3df8,27,54),(0x95fbaeecc156b5808f8b79e,28,45),(0xd508361ab2581e32783dac0,28,54),(0x599da23ce007374f9514079c,28,55),(0x1562139a62e2f3d12a49c5be,28,56),(0x2df3bf4f71015c195fadba2,29,43),(0x309851ced892aa2431510eb0,29,48),(0x24f31d9ddaa0cee576fb96f8,29,52),(0x54c94e2dbfd35b22cd707af6,29,56),(0xffee9da395fd7a75f50ceaa,29,59),(0x345c5c4a343de122236cfdd4,30,36),(0x9cdfc2c202a05dad75c2a04,30,54),(0x1b11648057726613e3790a6c,30,57),(0x169fcda149dcbdcf38f92250,31,45),(0xd12153101ce93c61cba7088,31,54),(0x12229682a6bd6fa8692f140c,32,32),(0x3301581284c131b68adaf1e,32,55),(0x16237ddde68e71c8a8567254,33,51),(0x886849177707193ea7e33f04,33,60),(0x234eccfae3f41748f4fb1e70,34,38),(0x9056287092f755ccd853a02,34,42),(0x1436e43df6436796a14311ba,34,43),(0x1db4476433f09b7b328fd42e,36,38),(0xab858c849c4d8ffa7faa8e4,36,41),(0x11ba21c88245d29215d0992,37,43),(0x651efd9b90e23cd566d6f9,38,43),(0xe91117787ea50655e654380,38,45),(0x6e34274669977d617a02fb6,38,47),(0x94778a25e6591f5a2b1f77,38,48),(0xa32ad9ea34674e74d20f0af,38,60),(0x499db61902f5ea38f9459a4,39,54),(0x7eaa12f17e9796d1d612a61,39,57),(0x62d8021730f3784427c0c36,41,49),(0x39aae2b62a3c24aa54512c8,41,50),(0x8dd4fada528dc0901395a2,41,57),(0x2fd0d746bc5427bf167c83b,41,60),(0x4458bd75384d492e580b75f,42,47),(0x1c2de8d73595e5062344488,42,49),(0x19c8a6d5e470125f832c760,42,57),(0x3ad71464d73d2815a5c14d5,42,60),(0x605703c9b445a9aaa3a8dd,43,43),(0x4d795f7d5af7c26fb869871,43,45),(0x135672bbaebd5b3e2156a00e,43,51),(0x15ebb3a7f81a22337e4f436b,43,55),(0x485fe98e0666538e810b0b4,43,56),(0x72b6812dc2f8c785b603db2,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2905

namespace W113Vega13.C04.N2908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29eff999f4c85a86ac58,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xacea2596e6d51124d94,0x110020001111,[.raw 2 0x35fff55 25 0x13202053c053a0537052f0a2d05251424041906180a0c1915]⟩,⟨2,0x8f95e30ec6e80ad2a34,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x12392c2ccb86d0d7d7b6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x342d396fe3f76bfd39e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x238ed3ef24cb391bde94,0x100100111200,[.raw 2 0x37df57f 19 0x1300205390a360a35022104170215020e190f]⟩,⟨2,0xe2e5bf774943f83b468,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x315378b37164a607c538,0x110101000210,[.raw 2 0x35ddff7 20 0x13901360130012f012d02240c013a0131013006]⟩,⟨2,0x193a115ff309655e0e18,0x110102001110,[.raw 2 0x35dff57 16 0x13901310130012f012d02240c013a02]⟩,⟨2,0xd7cf1a41a10855e4460,0x110120001110,[.raw 2 0x35dff57 12 0x1310130012d022408013a02]⟩,⟨2,0x37e51848166c21da95dc,0x1012010100110,[.raw 2 0x1df77d7 8 0x135022204013e02]⟩,⟨2,0x10e55b5587e464cebf40,0x1010210100110,[.raw 2 0x1df77d7 10 0x1350224022206013e02]⟩,⟨2,0xa031322538a770468ec,0x110100201110,[.raw 2 0x35dff57 18 0x13901310130012f012d022402220e013a02]⟩,⟨2,0x2548138b05d7755364a8,0x201011000011,[.raw 2 0x3f75ff5 10 0x134020130020c020a06]⟩,⟨2,0x1b2c7abc6a50ebc70f04,0x1201011000011,[.raw 2 0x1f75ff5 10 0x134020c040130020a04]⟩,⟨2,0xc9450c174f8586b1b24,0x100101011201,[.raw 2 0x37ddd7d 21 0x13e013d013a0137013101300224020f0135022204]⟩,⟨2,0x9ce017721c57e5eac8,0x102101011001,[.raw 2 0x37ddd7d 8 0x13e020135022204]⟩,⟨2,0x44982854c749a535fb0,0x101201011001,[.raw 2 0x377dd7d 10 0x13e0201350224022206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2908.length) := [(0x49468feddcb07c3c160,3,43),(0xd19558674848007d0d68,10,32),(0x4a35a4ac3bd017c3aa2,10,43),(0x15601883b9bc0f8976f0,13,13),(0x1468da66afb67c408ff8,13,29),(0x382e395b37867739232,13,43),(0x9cfb86950fe0833e738,13,45),(0x1ed241a958a50f5edb8c,13,50),(0x826c32c9db85a4aca16,15,43),(0x88a869cc3a791b2c7be0,15,49),(0xb36d6e5bb5f46d19f160,15,50),(0xae73708eccf44f610ecc,16,55),(0xb53114a5d1c0f6c86d7c,17,47),(0x39893cb761a11c7eb3c0,18,48),(0xc23af601dfb3c5dee074,18,51),(0x6147d68491b1204c08f8,18,61),(0x1128c3f3559fd985b7c10,21,36),(0x4dd3113133f0304ffe18,21,45),(0x9426233fe2f1157b6478,21,54),(0xe04cf77c2163a75a190,22,24),(0x4fd81b586988ac4a9158,22,50),(0xa9b88d7e5b38155b3008,23,34),(0x8c010b5890f79ea1fc80,23,36),(0x11ea62ce35502aff6270,24,47),(0x2651096e24e313e676fc,24,51),(0x72e03ed4d02f958b8700,24,54),(0x8469c9700b50433ac48,25,25),(0xfd303ebc51cf7dc1698,25,34),(0x37d6d783cc5ff6239858,25,54),(0x8a7a0c678db6f6f9ef80,26,34),(0xd60191c9f902d030458,26,36),(0x8eff18a8678e1d12ae0,26,45),(0x3464128b72a6651411bc,27,45),(0x168216ceeec3c9194d90,28,36),(0x247a60970779f932210,29,45),(0x6fef657f40d3b9c48684,29,50),(0x4b4d285f4ade55a7dac,29,55),(0x132cc438e6cdd76c7b04,29,59),(0x47fe7a76cdde88d1cd94,29,61),(0x4a9d5d3e874934dfc9b4,29,62),(0x2e71debf4f89cdceb7bc,31,54),(0xe98fa65b8176a1229560,32,34),(0x6d64924d1ec0a605fe6,32,43),(0x59bb52c2aad516b80004,32,55),(0x853e09e22644da5ba0dc,32,57),(0x4a9c0ad6250331bb65b8,33,36),(0x2aa13277f742ef487d68,34,38),(0x6e0bd02ef15587826f8,34,42),(0x1076c59489d0cb8e589e,35,43),(0x3f00fce42c717046e0e0,36,38),(0x7f8cd296ada912e2e58,36,41),(0x1a78cba573aba3a345e6,38,45),(0xbc2adefc05b8121b5ed,38,47),(0x3c2c0755cb67040af5e,38,54),(0x28048fde2cef31d3e72,38,57),(0x11edebfc01ed8a2c863c,39,54),(0x16066ebc6c4ed5c215f0,39,61),(0x1547cba918ad5b140a65c,40,45),(0x853752585f56221453e,42,54),(0xbb12e24796886d3bf1,43,43),(0xe7aa2bc6ce36e38c727,43,45),(0x8db7dd44298051ff8bd,43,47),(0x624a6e41cf9c2fa80d7,43,49),(0x2c60e5c7ada289882a84,43,51),(0x7ff5ba6d82e742f0ba,43,59),(0xc80ade0bccb777dfb944,45,49),(0x44f7f188cad8712251ac,45,53),(0x70d6153a65a0d385a3c,45,59),(0x25a6cd5d35b991ac8afb,47,47),(0x3322a9a6e1e6f05d48b4,48,48),(0x5d508af7f09ee6150544,49,50),(0x4833ed21585e75c8a990,50,50),(0x2840a8f7d59e0242dffe,51,51),(0x663411324ee54c2653aa,52,54)]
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
theorem conclusion : AffineWireTree.Solves t2908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2908

namespace W113Vega13.C04.N2909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x2984ea36be8d3bf9cff3e876,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x118fbf6eb571b5ebab1d69b8,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x859ac11d884795fc174e7140,0x110102000110,[.raw 2 0x35dffd7 18 0x13901360130012f012d02240c013a020304]⟩,⟨2,0x5fc9d4761318e843f2926ae4,0x111001010021,[.raw 2 0x357ddfd 33 0x13b02553e2d3d5a3428315a2f022b029824502202192618041616105a0301be1b]⟩,⟨2,0x32be935eea728ea520e42ea8,0x110210000110,[.raw 2 0x35f7fd7 14 0x1360130012d0224080128020c04]⟩,⟨2,0x33960f980018860cca19f6e,0x110102001110,[.raw 2 0x35dff57 16 0x13901310130012f012d02240c013a02]⟩,⟨2,0x21dd6d9391aada767622af02,0x120010001111,[.raw 2 0x37f7f55 10 0x13202013e0138012f06]⟩,⟨2,0x233ff419ab9a47a2ea0628,0x110101011021,[.raw 2 0x35ddd7d 18 0x13b0224020306013e013601340130012f0a]⟩,⟨2,0xaf5000bcdbd805f4f1445a4,0x110101000210,[.raw 2 0x35ddff7 20 0x13901360130012f012d02240c013a0131013006]⟩,⟨2,0x237af24ae2a790e5c581998e,0x110001000211,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xc6760bb08a0ae8f277ccb9c,0x1010010201110,[.raw 2 0x1df7f57 35 0x13e02030401e13c323b01963a01963801af3402f730082a0229321c28131e1205d517]⟩,⟨2,0x5b1e5f92047124e20f59b7b6,0x1001010200110,[.raw 2 0x1f77fd7 20 0x13e013601340130012f0a013802240223020308]⟩,⟨2,0x747db4b979fc8769ff8fc8e4,0x1002010100110,[.raw 2 0x1ff77d7 16 0x13e013601340130012f0a0138020304]⟩,⟨2,0x138ca4e1db48bb3dbf8ded7c,0x110002000111,[.raw 2 0x35fffd5 21 0x139021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0x26ab19600e12eaf2b3e3534e,0x110120001110,[.raw 2 0x35dff57 12 0x1310130012d022408013a02]⟩,⟨2,0x10021cc02fec6f5c0f3fb494,0x1200010100110,[.raw 2 0x1ff77d7 14 0x13e01340130020c080138020304]⟩,⟨2,0x1925b0a4da1c1ecfb57c636,0x100100111200,[.raw 2 0x37df57f 19 0x1300205390a360a35022104170215020e190f]⟩,⟨2,0x2d9b2e8f74fd10a0fdbe66ce,0x1110010000121,[.raw 2 0x15f7fdd 37 0x13302553e6e3001b92f01b92d082b01aa2801c8245a223e1d32190c180a1403fe0302c51b]⟩,⟨2,0x663fdee3e69e815fa6811ed6,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x12936871a242e2dd7b767bc2,0x1000210100110,[.raw 2 0x1ff77d7 18 0x13e013601340130012f02240c0138020304]⟩,⟨2,0x3deca6f7998ebd7a53fedc48,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x35b2e74f0d264eb4d1b14f32,0x1000110101120,[.raw 2 0x1fd775f 33 0x553e2d3d5a3428315a2f022b029824502202192618041616105a0301be1b013b02]⟩,⟨2,0x11152195ebed134e258d60ca,0x1201011000011,[.raw 2 0x1f75ff5 10 0x134020c040130020a04]⟩,⟨2,0x186652d7fb37ff5075e5ef88,0x100012000111,[.raw 2 0x37f7fd5 36 0x373e733d0a3c463a3737019634233314321930412e012b018c241c1801eb1b012f020a04]⟩,⟨2,0x1ce98be8edd073a9368d298a,0x102011000011,[.raw 2 0x37f5ff5 12 0x1340201370131012f022208]⟩,⟨2,0x8bd99d53d6e0ae927aa9ece,0x101012000011,[.raw 2 0x3777ff5 14 0x13402013e01370128020c02030a]⟩,⟨2,0x1b79e706924e077ce76e7aa2,0x101101010021,[.raw 2 0x375ddfd 30 0x41341930032b322406212e1d10180a17061314120a0d019b17013e020304]⟩,⟨2,0x7b38e06156cbd071f8ee84c,0x101101011021,[.raw 2 0x375dd7d 31 0x1e3d14340a300f2f14241c1d061a0a18041702120610040d4603411b013e02]⟩,⟨2,0x2d1a37b0b4af7524482272f0,0x101101210001,[.raw 2 0x375ddfd 35 0x1e13c323b01963a01963801af3402f730082a0229321c28131e1205d517013e020304]⟩,⟨2,0x1eb0b2e96a4c37a961c275f4,0x110100201110,[.raw 2 0x35dff57 18 0x13901310130012f012d022402220e013a02]⟩,⟨2,0xf4d67a14e29fcfb0b5296f4,0x1001010111201,[.raw 2 0x1f7757d 20 0x13a0131013006013901360130012f012d02240c]⟩,⟨2,0x120f74dc207d0b5725c5e6b6,0x101101011201,[.raw 2 0x375dd7d 21 0x503d503801260a210a1b0a1a20180a126911013e02]⟩,⟨2,0x1925b0a4da1c1ecfb57c636,0x1100001001211,[.raw 2 0x17fdf75 27 0x13d020c04283e233c053805372332052d01260c1d021c12182815]⟩,⟨2,0x184ccbba64edf530a85e654e,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013c0135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2909.length) := [(0x67eae01bd6638b23fe033992,12,43),(0xe9f2793c65d913f9f2422288,13,13),(0x77de0fdd5f0bb9c82e688ee,13,43),(0x167258657883b6d10f1f555c,15,15),(0x5c50e67fd7521521fe3578d0,15,16),(0x3be2e03212452f2ccae8eadc,16,50),(0x84dd3287d5d93fdade8d8c1c,18,18),(0x353d80e2e9a5c4cdffc41fa6,19,55),(0xcb3ee346366a1b5949ee467e,19,61),(0x2081d95b230833ee014ea988,20,24),(0xb333235f20024a5fad24ded8,20,45),(0x88cdd17c868e0677fecfc17e,21,45),(0x36468a14cb37eb33391c1f08,22,24),(0x531cda19d64f74e3765bbbe,22,45),(0xce4f16e38a636d366c883112,22,62),(0x49e16b03cf5f1d8e0a8cc3a4,23,45),(0xe407e8cd48f15324f4b80206,23,54),(0xbb6421f7be58391f9e60d96,23,62),(0x696ba1800450462361812390,24,25),(0x9be83d3028c88decd067de2,24,39),(0x10c2c49e0e087a97825009a8,24,41),(0x1475af4257a59234736dd2ee,24,43),(0x2c71d5d87f3dd71dbf0c180,26,45),(0xe995ceb8d63f49fea8b129bc,26,62),(0x27775f2a446b822c6892847c,27,45),(0xe4ed2ca351674dc13815fba6,28,55),(0x18a82307bc946161c018fbea,29,52),(0xa10b2089c59e64f0bfada0a,29,55),(0xff64b5d08d32866b3316d882,31,50),(0x27d70694aa218138fc15b028,32,32),(0x1014cfdaf6ccc12d0acfca48a,33,51),(0x2ffef913f8611a72a6ebb31a,34,38),(0x9433d41190f35d9f91c1adfc,36,38),(0x567c0028498f94e98a589314,36,42),(0xef4083c2d3614e735e3e212,38,45),(0xd044e16dcfdb3afc2a578de,38,48),(0x103685fda4293bb1af579d13,38,61),(0x263d45763cece77dc0e41d71,39,47),(0x53da981210879c3c1386a2c,39,49),(0x30d3d708a9f8651106789274,39,54),(0x1cd73912aa9c49b4e148b23f,39,55),(0x2e0772cad0b01598938c6371,39,61),(0x76c0340544a4c97cc02f80e,39,62),(0x1ae62c15a131794bf4c0abb5,41,56),(0xdf2f17b4cd24364270dea2f,41,60),(0x31344dc78069d140c9462879,41,61),(0x2286392b0e0bd2e76c48a1a,42,48),(0x1112df163c8ae44d4fbe5db4,42,50),(0x9eb7ac504f47094185f388b,42,55),(0x21ea9cd6781f5c88b23991e,42,57),(0x3ca665c823c4c22df69fae9f,42,62),(0x17264ab475173d1386a734c,43,43),(0x36d4445ebdb9e686736044e1,43,45),(0x2a14e72ed9a465319fb24987,43,48),(0x44472b6376f0dc992b92dac4,43,51),(0x272cfe6abe9f59de9d7fb29b,43,55),(0x1499940aa6b3d1f7666ce22a,43,61)]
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
theorem conclusion : AffineWireTree.Solves t2909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2909

namespace W113Vega13.C04.N2911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9da02a01b12b76c1979fe,0x210010001111,[.raw 2 0x3df7f55 40 0x1320209c93e02933d04d83005a32f04a62d1b2b022903902505bc240bdc2301962216a20c0c8e19]⟩,⟨2,0x2770b68b6498c11c7bafc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x168e2ca3844d8c2c50204,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0xb56e8375485c6d0891c80,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x6856bb71772edfb3abffc,0x110102000110,[.raw 2 0x35dffd7 18 0x13901360130012f012d02240c013a020304]⟩,⟨2,0x99ba4cb5085f830e8a10c,0x110102001110,[.raw 2 0x35dff57 16 0x13901310130012f012d02240c013a02]⟩,⟨2,0x72c747c783af17ede14a2,0x110101000210,[.raw 2 0x35ddff7 20 0x13901360130012f012d02240c013a0131013006]⟩,⟨2,0xc97e50156c9263904def4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x4cf1398c9aac4cc5f3c98,0x100100111200,[.raw 2 0x37df57f 19 0x1300205390a360a35022104170215020e190f]⟩,⟨2,0x219e5874fdcb9a5741238,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x24c572cb26e1e0827f2b8,0x1010210101110,[.raw 2 0x1df7757 31 0x53d0535142f142d012b6e2402200219141602140410080f1403411b013e02]⟩,⟨2,0xb11c75c2e5cecbe5291d2,0x1012010100110,[.raw 2 0x1df77d7 17 0x193d1936012b01273223320b013e020304]⟩,⟨2,0x659e04b586546eb118f2,0x1012010101110,[.raw 2 0x1df7757 29 0x2932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815013e02]⟩,⟨2,0x1595407d51cf815f44c40,0x1201011000011,[.raw 2 0x1f75ff5 10 0x134020c040130020a04]⟩,⟨2,0x59e955822a065e61f2386,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x372ea7bbd6632677113be,0x201011000011,[.raw 2 0x3f75ff5 10 0x134020130020c020a06]⟩,⟨2,0xcbd1d3e9753e39d037ec4,0x101201010001,[.raw 2 0x377ddfd 31 0x13e02053d0535142f142d012b6e2402200219141602140410080f1403411b]⟩,⟨2,0x8f66b7533b7f7c239deda,0x102101010001,[.raw 2 0x37dddfd 29 0x13e0202932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815]⟩,⟨2,0x84a31d4d5ef9ba7084d76,0x110100201110,[.raw 2 0x35dff57 18 0x13901310130012f012d022402220e013a02]⟩,⟨2,0x515d77c0dbbab5c660898,0x110100200110,[.raw 2 0x35dffd7 20 0x13901360130012f012d022402220e013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2911.length) := [(0xefe32ab6f244ff16f030,10,43),(0xc5b589a15272478c6192e,12,43),(0x247790323deb9770bcb80,13,13),(0x9c5347e5d02a8deb8dcc0,13,29),(0xb9e7f2e2f2a1e0651a10,13,43),(0x1e5863bca540e98236b3c8,13,50),(0x267304923835f75eafcfb4,15,36),(0x2e74cf05bf9e52f663b42,15,43),(0x19bc46d06c0b3855e7a7ce,15,49),(0x19d80b439b2d146b36940c,15,50),(0x12913faba274a1b89644c,16,43),(0x4bf33da61012695a88db4c,16,55),(0x5955563b591bedb5dfc6b0,17,47),(0x1d8fc25ca00fa72278d51c,18,48),(0x40bfe2e284b95df6e3f622,18,51),(0x29b50fce96c986e646ed8c,20,50),(0x234c6c03630d19aace457e,20,55),(0x2d3faa9a894e22bf01728,21,61),(0xe08e6d23b06d7f5e9d778,22,24),(0x71ad7c3a0339faaf4058,22,35),(0xcc70be949a8be5b868f24,22,50),(0x1de01ba73c7bdc584b0bc4,23,36),(0x44573c0346f0e127375f8,23,45),(0x105e837002a6a038045d6,23,61),(0x1eca77bbd13027b03f1204,24,45),(0x40d1fed4bb1f5b76ab4e32,24,54),(0x127fbf1be7e27c5d881c2c,24,61),(0x6a61b2d9df6626ea2f08,25,25),(0x158705b70fcdac21c0dd80,25,36),(0x59fb9bfd6e85173d0235a,25,54),(0x2644336d1454a7a35bbdf0,25,61),(0x16c846a8d691f5ab914c7c,26,36),(0xdb306d6238fd28cbdeac,26,45),(0x266f6cb4bdd6325d0d0ab8,27,57),(0x5270aa8cc40a3915a456c,28,57),(0xa225a812e7496a3f055f2,29,48),(0x1c477cb1eac28e33334630,29,55),(0xd933c1ece537241083b8c,29,57),(0x1e4cc14ada04928d3bbee,30,54),(0x171d5c375cff45337a430,31,54),(0xaf5de68466c3a809a12bc,32,32),(0x259102d875131a70a32844,32,34),(0xc75afda226e3fc5c571e,32,48),(0x1b6e9d17bf63b27cc1c740,32,50),(0x2920b1f8612aef4d32ecba,32,61),(0xf8a6323e085c58e018f26,33,45),(0x131ad07be9fb366cd994da,33,50),(0xbda2c99f5f2ac1b1dbb02,33,51),(0x9939dda7ccf748b1cbc5c,35,43),(0x104a242750bbdc28dd3478,36,38),(0x5ff8a3a003ace319516,36,41),(0x3cf825c46754866e97089,38,45),(0x3349c19d0f27b934b12b0,38,50),(0x46555d10a232920523774,38,57),(0x1f80e917055c3f6eb536a,39,54),(0xbf3160f129e8c9ee8ff8,39,57),(0x297cb53f03aa55652f3fcf,40,45),(0x20a91238439b26454087c,41,50),(0xc0c75cd6d96d240a3b0c,42,54),(0x3504298bb68b932c9469,43,43),(0x41823f1f6a5d13fbb4ffc,43,45),(0x2e4b2da8cb1709b1bf5f8,43,51),(0x6636d62cf90820e250d3,43,53),(0x82c09a1f967f516eef66e,43,57),(0x948601e65ee470f93a56,43,61),(0x71d401552810fb347a52bf,45,49),(0x515fc744b8a88013eec9b3,48,48),(0x6694b2d065b7865bdaf34,48,57),(0x243ac1474eec1b9a52eb1e,51,51),(0x12095958e53ceb25fb8263,58,61),(0x268b88866e1344a56556a9,59,59),(0x5d03929fb8d070568c1fda,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2911

namespace W113Vega13.C04.N2912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x82e875a82303988d6d382,0x110020001111,[.raw 2 0x35fff55 31 0x13202323d643a4b3732347d2f4b2d012b012a322501fa2428193c1802c519]⟩,⟨2,0x428712691d11d4ddfd3a06,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x6424010a498841d2d910ec,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x49dadcb45852cfa90f2b00,0x1110010000121,[.raw 2 0x15f7fdd 31 0x13302413e19342830412f282d022b372832240a221c1d0a1908183c03641b]⟩,⟨2,0xa60d5992fa1a1714a6c982,0x110102000110,[.raw 2 0x35dffd7 18 0x13901360130012f012d02240c013a020304]⟩,⟨2,0xa31e90bbce164d2aebe1e,0x110102001110,[.raw 2 0x35dff57 16 0x13901310130012f012d02240c013a02]⟩,⟨2,0x611e08469bf326bf1a84a,0x110101010021,[.raw 2 0x35dddfd 16 0x13b022404013e013601340130012f0a]⟩,⟨2,0x51a9e9f0cc524149b8b878,0x110210000110,[.raw 2 0x35f7fd7 14 0x1360130012d0224080128020c04]⟩,⟨2,0x698bcbf25c0985a55aadb8,0x110210001110,[.raw 2 0x35f7f57 14 0x1310130012d022408013c020c04]⟩,⟨2,0x208a785f7ffc08259c9e70,0x1002010101110,[.raw 2 0x1ff7757 14 0x13e013601340130012f0a013802]⟩,⟨2,0xbbe80262622276697d2824,0x1001010101120,[.raw 2 0x1f7775f 16 0x13e013601340130012f0a013b022404]⟩,⟨2,0x34a177c041d68f772cb06e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xc5ca8556fe13d29f99606,0x1020010101110,[.raw 2 0x1ff7757 6 0x13e02013802]⟩,⟨2,0x656ec0b3bb8f0730a329ea,0x1010010201110,[.raw 2 0x1df7f57 33 0x13e0201e13c323b01963a01963801af3402f730082a0229321c28131e1205d517]⟩,⟨2,0x796dff8ebb78b9dfc41916,0x110001000211,[.raw 2 0x35fdff5 24 0x13902012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5efa780d26c2916f25d1fe,0x110002000111,[.raw 2 0x35fffd5 21 0x139021e2f192d012b021e021816170a0f020d3c11]⟩,⟨2,0xc2a6eefb7b28606c1a6d86,0x111001010021,[.raw 2 0x357ddfd 16 0x13b02013e013601340130012f02240c]⟩,⟨2,0x32531448d8faf6ff3e8e2c,0x100200111100,[.raw 2 0x37ff55f 23 0x13002053914360a2f0f2d2824021d0417021602121413]⟩,⟨2,0x1613dfbce3ac0b67204e46,0x1201011000011,[.raw 2 0x1f75ff5 12 0x134020c04013e0138013006]⟩,⟨2,0x1c42e9929ffa7ec084f4fe,0x101021000011,[.raw 2 0x377dff5 21 0x13402013e013d013a013701310130022402030211]⟩,⟨2,0x26058a8670061b028e21c6,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53e053d053c0a390a2d0a2402190217041602120a0c0f17013002]⟩,⟨2,0xabbf6f7874b5e3d99d68,0x200010101110,[.raw 2 0x3ff7757 12 0x13e01340130060138020c04]⟩,⟨2,0x5e1cfdab3dd16f05351e5a,0x1200010101110,[.raw 2 0x1ff7757 12 0x13e01340130020c08013802]⟩,⟨2,0x3d6d1df22630d25fb4f134,0x1000110101120,[.raw 2 0x1fd775f 16 0x13e013601340130012f02240c013b02]⟩,⟨2,0xb7fd1331fecfbe34c88f0,0x110100200110,[.raw 2 0x35dffd7 20 0x13901360130012f012d022402220e013a020304]⟩,⟨2,0x73de138b68071f290c48bc,0x110100201110,[.raw 2 0x35dff57 18 0x13901310130012f012d022402220e013a02]⟩,⟨2,0x5d95d581f7458c95b3a610,0x101101010021,[.raw 2 0x375ddfd 28 0x41341930032b322406212e1d10180a17061314120a0d019b17013e02]⟩,⟨2,0x4f68b72d9df2fa764f3640,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c04013c0135013206]⟩,⟨2,0x16efa4439d43cbc9d413c2,0x1101111020,[.raw 2 0x3f5d57f 31 0x413e19342830412f282d022b372832240a221c1d0a1908183c03641b013302]⟩,⟨2,0x84af2b30c38fe876c824a8,0x210001000111,[.raw 2 0x3dfdfd5 14 0x13902013d01340130020c02030a]⟩,⟨2,0x36ec6d1ed43c984353dea,0x1001012110001,[.raw 2 0x1f775fd 16 0x13a02013901310130012f012d02240c]⟩,⟨2,0x3927b7d31a0348e4fbe54c,0x101101210001,[.raw 2 0x375ddfd 33 0x1e13c323b01963a01963801af3402f730082a0229321c28131e1205d517013e02]⟩,⟨2,0x1fba9c172345cc7ca6e6b0,0x101101010201,[.raw 2 0x375ddfd 29 0x233c2d393c383737283414332332032b281808171e12060e7319013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2912.length) := [(0x207763c6d17d5436231716,3,38),(0x111246940b28c059febd2f0,13,13),(0x182335b175e0217686a924,13,18),(0x11c5b5d56f4f1651301d18,13,43),(0x5a3a56a29bd8b6ae62540,15,16),(0xc0736068aca120ed64533a,15,48),(0x2954d532b4dd9307e11326a,15,50),(0xedd589d27ea088869a050,17,43),(0x148719a43da3a0760f9391c,18,18),(0x861e1146a2340c22ccc40,18,43),(0x1d1f248f73a4038543465e0,18,55),(0x43c08e58cbede3c3ad4ef8,19,55),(0x36147565cdce9faf5c9f98,22,22),(0x1594aca3da16b53d7e7bb68,22,45),(0xa80b77f757c8ef92a42020,22,62),(0x1f925fb89b56b1ebeb9903a,23,45),(0x4607a1288e300e69189e9c,23,61),(0x13b4dc911e54f10e2aac6e,24,39),(0x529e583c4b033fdfc1516,24,41),(0x1644a52ede4f9b2844b6594,24,61),(0xf3375f753a50c2d43c114,26,51),(0xa35e7b3125c7516a5bdb62,26,62),(0x17a1b11e474d9d43a3aeabe,27,45),(0x24078e06e7a5d280012a20,28,57),(0x665a23729666490b551b6,29,43),(0x12ad11b0937a6aa95b1bf72,29,52),(0x59b76c6840811f4237b9f56,29,55),(0xfb606867f4e37d67acbfea,30,54),(0x4e68691d9ee6895dfd34b0,30,57),(0x107d36afe69eb7b82c4aad4,31,36),(0xf0e43c427d50d290346d10,31,50),(0xc800ec7c6f2532f8d41efc,31,62),(0x3c1909375eacfe13c49fe8,32,48),(0xc5bddc8702c244a5dc3f20,32,50),(0xb62b3d439e46932d109138,33,36),(0xd75892f7a1dd5484dcf858,33,45),(0x10a113f97a6b03a7d290188,33,50),(0x2086b2960675e4449005cba,33,51),(0x41a1308693c14c55e67612,33,55),(0xb88905dba0ba1b7d9e3772,36,38),(0xdf97a30cdbed9973d2aca,36,39),(0x4f266d03095663a4556c96,36,42),(0x29ac098e7af8b85f877127,38,45),(0xc33814bf5eb1561cba147,38,47),(0x647dd3e9b3c594af04c7fe,38,48),(0x437e39b89ab77edf78014f,38,62),(0x634b6c173deb0ffa80137,39,54),(0x10bbd112e3453c4b4f1306,39,55),(0x524d3833099afcc899e61a,39,57),(0x4ca596bab801396fd7669e,39,62),(0x2be1ce0d61ba50891759d8,41,50),(0x59dec1779b6c3af9a0f3e,42,54),(0x209ff49d302e201cf577aa,42,62),(0x2664e99bf43c2896454d6,43,43),(0x692b2c5e13e2b6594672ef,43,45),(0x253474e96be1638ee9bbf4,43,47),(0x89306389677714a682ccb6,43,48),(0xb9f5021bb9e420afc2b943,43,51),(0x3537386132d3023da15a9a,43,61)]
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
theorem conclusion : AffineWireTree.Solves t2912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2912

namespace W113Vega13.C04.N2914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x6380b19ebeeb37e2968e4f6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1d6a45b86d7496132c00f04,0x210010001111,[.raw 2 0x3df7f55 14 0x13202013701340133022f02220a]⟩,⟨2,0x243e6cd9cab0e9e5c56ed16,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x54c431c10f922fbcf96d162,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,0x1f032dddfa7e87b2fd03140,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1330130012f06012c02]⟩,⟨2,0x305dd46cd56ccfdc4419ae4,0x100100111200,[.raw 2 0x37df57f 8 0x130020135020004]⟩,⟨2,0x51aae88e9b9a243fbaf20d6,0x100100211100,[.raw 2 0x37dfd5f 14 0x130020136012f012c022402230a]⟩,⟨2,0x2b930c859ef4264182e6898,0x110010001211,[.raw 2 0x35f7f75 18 0x132020137023601340130022f022402230e]⟩,⟨2,0x1ad1015d912cb62c5158890,0x110010001121,[.raw 2 0x35f7f5d 11 0x13202192f012b01291907]⟩,⟨2,0x23313cd478df5fcbed53b84,0x1110010200110,[.raw 2 0x15f7fd7 21 0x193a32331930192f192d012b012932233211012802]⟩,⟨2,0x56b546dbe8ba690f02b3d70,0x1010210101100,[.raw 2 0x1df775f 28 0x13a0241341930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,0x2c6f9986eaaa1815be0f82e,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13a020f340f30012b2823041d081c061904130212040d2d15]⟩,⟨2,0x18472f4925ba7387855baf8,0x1010120101100,[.raw 2 0x1ddf75f 31 0x13a0219391e374b3423322830052d012b1e280421021d121906181c0d731b]⟩,⟨2,0x578ae18f254936964590ffa,0x110210000110,[.raw 2 0x35f7fd7 14 0x1360130012d022408012f020004]⟩,⟨2,0x391f84c4fcc6a896f746982,0x1001010100211,[.raw 2 0x1f777f5 20 0x23601340130012f022402230c01370132012f06]⟩,⟨2,0x19b9f510b25424092554862,0x1010010201111,[.raw 2 0x1df7f55 16 0x131022402230601370134012f022208]⟩,⟨2,0x1e931aeddc722f644cbc32,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012f06012c02]⟩,⟨2,0x2bd5fdd752cd8424b4fd832,0x1001012100011,[.raw 2 0x1f777f5 18 0x1360134012f022402230a01370132012f06]⟩,⟨2,0xfb22f6b3f249cf88957574,0x1001012101011,[.raw 2 0x1f77775 14 0x1340131012f022402230a013702]⟩,⟨2,0x1d704716abd1a05b7d6e5fa,0x110101010200,[.raw 2 0x35dddff 29 0x1370202933a02933419320c2b012a012701821a0a177816781204f115]⟩,⟨2,0xf0d0f2b5c74a21985fe624,0x110101011200,[.raw 2 0x35ddd7f 20 0x1370132012f06023601340130012f022402230c]⟩,⟨2,0x14ca2f3516a6606d8c42414,0x110102010100,[.raw 2 0x35dfddf 14 0x1370201340131012f022402230a]⟩,⟨2,0xaede9669b653e0b84d5b2e2,0x101201010011,[.raw 2 0x377ddf5 28 0x41341930032b322406212e1d10180a17061314120a0d019b17013a02]⟩,⟨2,0x13bfcb4d23d578ac137590,0x101021010011,[.raw 2 0x377ddf5 31 0x19391e374b3423322830052d012b1e280421021d121906181c0d731b013a02]⟩,⟨2,0x23d4c5344af6b61b38c1d9e,0x1000210101110,[.raw 2 0x1ff7757 32 0x463a3739373414332332412f052b0182242823061904160a120a107d1b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2914.length) := [(0x514c393e9ff27780db4d0be,3,38),(0x22e88f4ebdf6ef611419214,10,38),(0x362f820fc6856f09e99d328,13,13),(0x40ac9c333d29895015bc2c0,13,18),(0xd73c67debd14d197293192,13,43),(0x694d5c8c1bd04e7a23d6ae8,13,49),(0x106a54d851755c6db063f78e,13,52),(0x4013463618a42ae7d50a22,14,51),(0x1a0874dd2717db7b0c85924,15,50),(0x58e7eec53639fc61f2f77b4,16,50),(0xc206039ff30f62137984c8,17,45),(0x168791417b5c0e7197c89948,18,18),(0x19b538bc164f2c53ca07bca,18,43),(0x11f64d8d8c30c73a2c380ea,19,43),(0x608bf5d15113bb83477e556,20,54),(0x554b9f09ac6948b50da460e,21,52),(0x78ed5d0c4acf1ba1be299f4,21,58),(0x1a0f06761aabe6881b9829c,22,23),(0x4cf95c77ab5c7a88ae07598,22,24),(0x565929bdca03aee8417ab92,22,49),(0x21809f3f4c255b1283569608,22,52),(0x58a9e0437f38ccffca84d08,22,54),(0x9b7e94a5c9b27d65dc16dc4,23,25),(0x151b2de9c2416853ff8322e4,23,45),(0x22aa6000b1152d17f10a58f0,23,58),(0x3d388f16d49f88ef638eed4,24,29),(0x27cb28eea6bd9bff7797576c,24,35),(0x8547f1076a1e4541026f50,24,43),(0x23c686d47898369e33c3d1c,26,29),(0x8a2b08c2137f687982c6da,27,45),(0x3f55fb2f4317275b4e40854,28,29),(0xd4db50b9885a28fce85cf84,28,45),(0x269b837c7187e23c08a45d8,28,52),(0x208a5e34e1e8e49312190a86,29,40),(0x136b8929571ea4565aa041e,29,43),(0x12f8e9ed4255dd0b74187612,29,52),(0x18319336007372e1db911d04,29,56),(0x3b1d560787e916cea3f8002,30,58),(0x533a1a552ec4ce74160f5a2,31,49),(0x1760c76f4f38f524ec2715e,31,50),(0x4346f2dbccaf4d320b08f0c,31,53),(0x4bfcef92b4529734a5b5700,31,58),(0x626fbeffcf634510d24a77c,32,48),(0x7f4bfa7a814dfbeef4ffdd6,32,55),(0xbf3dfb798a76360c80c5ac2,33,45),(0x194a54b61176b546ade8bf8a,33,50),(0x85bdc132d570cb4360cbdc6,33,51),(0x13e3a6f220f970f8fd2caf8,35,39),(0xb2f2982d1af836db0a088a,35,42),(0x30735682648a86c687764a4,36,38),(0x13ad580559a513977d87948,36,41),(0x7b29901722cfcfc4dafd3,38,43),(0xdde722c5a8969605ba9928,38,45),(0xbcfffe35771d13006fd464,38,47),(0x1cca493384cbc598fde4227,38,58),(0x445f84d49230b3e9a5fcea,39,43),(0x7bb10d8dbb0a6531b11092,39,49),(0x2267d00694fbf4a2648e0e8,39,55),(0x5201bf3ffa59dda3eb833,41,43),(0x156419aab8fec08eb86be25,41,50),(0x229e69278ba62625292cea,41,54),(0x77f3cc6d866fdff556793,42,43),(0x2e7f0029d26f9718b117d7a,43,51),(0x2657477543af64a521bb857,43,52),(0xa022be4ba5159d3601786d9,48,48),(0x296cfae8c4f129f697a8367,53,53),(0x1ee838b845823061c26b13e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2914

namespace W113Vega13.C04.N2915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x31013e34a7ff84aabcd240,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x19da65ef731f5f25099d4e,0x210010001111,[.raw 2 0x3df7f55 14 0x13202013701340133022f02220a]⟩,⟨2,0x7fb6744eb448192f058a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x1af22678602ea99a86af1e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1cef31fcc76527397a9d0c,0x100100111200,[.raw 2 0x37df57f 8 0x130020135020004]⟩,⟨2,0x1c872c072b28ba8226a860,0x1110010200110,[.raw 2 0x15f7fd7 36 0x7d3703f43301fa2f01fa2d062b0127192502de24058a2302de2232182810048d19012802]⟩,⟨2,0x13b7ca81b0ac5b35d87ea8,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,0x8b6519feddb1762cb2d50,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1330130012f06012c02]⟩,⟨2,0xa0883c5878605f415bffe,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1360214340f330f300f2f012b102008170212020f2813]⟩,⟨2,0x10358b54cf6eec10ffc2f0,0x100100211100,[.raw 2 0x37dfd5f 14 0x130020136012f012c022402230a]⟩,⟨2,0xe666df0b7940b18ea26de,0x110101011200,[.raw 2 0x35ddd7f 20 0x1370132012f06023601340130012f022402230c]⟩,⟨2,0x88b788d82293558ddfc5c,0x1110210000110,[.raw 2 0x15f7fd7 16 0x13601330130012f012d02240c012802]⟩,⟨2,0xa5b7ad5a5eef160f2cc30,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c022402230a013002]⟩,⟨2,0x9ec2146d3f0d06966c0b8,0x1001010100211,[.raw 2 0x1f777f5 20 0x23601340130012f022402230c01370132012f06]⟩,⟨2,0x117ee98d5da3515c0eb130,0x1001012100011,[.raw 2 0x1f777f5 18 0x1360134012f022402230a01370132012f06]⟩,⟨2,0xf0bb5a5f9edae7f12c592,0x100101010021,[.raw 2 0x37dddfd 33 0x13a02240402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x157918861b4007c47bef54,0x101001010021,[.raw 2 0x377ddfd 31 0x13a020f390a350532142f0f2d012b6e240420021914160810040f140a461b]⟩,⟨2,0x7e9eab6e43e0a930c9812,0x1001010120011,[.raw 2 0x1f777f5 18 0x13a01390136022402230a01370132012f06]⟩,⟨2,0x36af271f33840fa90d452a,0x101001020011,[.raw 2 0x377dff5 14 0x13a02013901370131022402230a]⟩,⟨2,0x9a13283b49521a6323d32,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xbd1a92ba0a8d39298f268,0x1011010101120,[.raw 2 0x1d7775f 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2915.length) := [(0x614e02e18d02072a4a4a08,10,24),(0x86bf7af6af6065144b2878,10,27),(0x522a2027a9925926d85480,10,31),(0x324aef671ca1771966d7e,10,38),(0x6aa6528fd565e40637b7e8,13,36),(0x7975f2071ede59698a5aa4,13,50),(0x5f21651ad00dd6a8a80608,13,58),(0x797487f2faec2694202a28,14,36),(0x1c588526934de3ff6a90c,14,50),(0x25bee67629e4d96d4d2902,15,50),(0x7ebc381569e83ac024ccc,18,43),(0x15ac3932114f0a96575c94c,18,47),(0xedb7e87a694fc5c29438fc,18,51),(0x305bb2f1e2136dd501124c,20,54),(0x14fdcf6030f862b05ff25c,21,22),(0x25f1b95e97e1a54dc23f44,21,36),(0x86f48b09021bc10de19082,21,45),(0x65cde991a9380f3723a59c,21,54),(0x1e7efd3910d2724e27870c,22,22),(0x14d9ff514b0abdf96a9888,22,40),(0x601d328052f1c333caf132,22,52),(0x29916ee45a310e029a27e4,23,25),(0xd61d34917bf07abd79337c,23,36),(0x237c6874f081f5d0da6e92,23,45),(0xaf7d436906f27a815ed52,23,49),(0x611c8a51c0e96fbcae6034,23,54),(0x6a8d579b58345914dfb6ac,24,35),(0xb61d4de992f52ffff4a66,24,45),(0x58d7e19f682bb408f12ba4,24,54),(0xd3a4d5a26543c20566c90,25,36),(0x3727541e11232d0737a4f4,25,47),(0x238f6be14f4010070f6896,25,54),(0x21371ef59d560c481a054,25,57),(0x9d59071053249ca399ab54,26,36),(0x145b16b0fdb7c7d905a8a60,27,36),(0x926c389a98b6bc7005ac0,27,45),(0x47aed480e269f7a8dd8280,28,36),(0x1726f4c065f31aca4eabfc,28,50),(0x157dbd5d982159d9282a68,29,52),(0xa85794c778bc37409baf6a,29,58),(0x1c88b8d674aba0ceba3664,30,54),(0x3c258b01b3271b689cbbf6,31,49),(0x247a5863c516dbb9211710,32,32),(0x44fe77709f2a19d1fa8964,33,36),(0x72d4542a0f9ef9f6cb175e,33,45),(0x9d3459f5372c92cd3e370,33,50),(0x2c2175cf6dcb0920b2aab2,33,51),(0x651c0b6a1c0bac6fbf506,35,42),(0x3eb649b9eee37891e03b0,36,42),(0xb14a3d5f8436aac1b295c,38,50),(0xb0efccd8d90415edc22c,39,43),(0x4f6d52942c3ce116114c3,39,47),(0x24311e08fe05414e32b54,39,55),(0x5477bb2a9d7d86a439c7bb,40,45),(0x2516c63ba678b819fe8796,40,57),(0x168b3a4bc514b91351842,41,50),(0x410dc9aabdc39fb4425,42,43),(0x390e7b7063a7791637f64,42,45),(0x6b99c98ddc00179a4444,43,43),(0xed58464edd4fc5a99dc52,43,45),(0x1bd833cc4e61f5888a8613,43,47),(0xf589adb94391fae358215,43,48),(0x3951b8e67577acd96c6671,43,51),(0xb9718b0ce4ce6d5041c24,43,52),(0x17d8208c7129eac1b54ad,43,55),(0xbd72ee9b22d3ccb945209,45,54),(0x40df08b737ff4e6e234d2,45,56),(0x8709db9c6bfea43beb7f,47,52),(0xc30559d7b9b89986c0cb05,49,52),(0x7e72ccc20291ddf4421904,51,51),(0x462f1f248cb9e5c369a084,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2915

namespace W113Vega13.C04.N2916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,99467,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,71026,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,82768,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x3727a,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13502220401360133012806]⟩,⟨2,57636,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1330130012f06012c02]⟩,⟨2,0x1d1a5,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x3e499,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,48328,0x100100111200,[.raw 2 0x37df57f 10 0x1300201350133012806]⟩,⟨2,17347,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012f012c06013002]⟩,⟨2,23179,0x100101211001,[.raw 2 0x37ddd7d 12 0x13601330128060135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2916.length) := [(1288,0,0),(2263,0,1),(2911,0,2),(3163,0,3),(2929,0,4),(3573,0,5),(3612,0,6),(3573,0,7),(3091,0,8),(3153,0,9),(3770,0,10),(2998,0,11),(3401,0,12),(0x2a2d4f,0,50),(0x2dbe6f,0,54),(1832,1,1),(4464,1,2),(3220,1,3),(2748,1,4),(3188,1,5),(3003,1,6),(2984,1,7),(2668,1,8),(2434,1,9),(2929,1,10),(2905,1,11),(2788,1,12),(2075,2,2),(2526,2,3),(3080,2,4),(2600,2,5),(2631,2,6),(2562,2,7),(3142,2,8),(2926,2,9),(2703,2,10),(2712,2,11),(2658,2,12),(0x4d5653,2,36),(1008,3,3),(3250,3,4),(2846,3,5),(3305,3,6),(3094,3,7),(3763,3,8),(3833,3,9),(3653,3,10),(2596,3,11),(3456,3,12),(1456,4,4),(3293,4,5),(3325,4,6),(3360,4,7),(3050,4,8),(3127,4,9),(3537,4,10),(3148,4,11),(3008,4,12),(0x178455,4,34),(0xab3ae,4,45),(0x1cea75,4,47),(20216,4,54),(1435,5,5),(3053,5,6),(3018,5,7),(3468,5,8),(3542,5,9),(3176,5,10),(3162,5,11),(3126,5,12),(1516,6,6),(3133,6,7),(3228,6,8),(3288,6,9),(3101,6,10),(3382,6,11),(2943,6,12),(1483,7,7),(3364,7,8),(3440,7,9),(2859,7,10),(3270,7,11),(3536,7,12),(1384,8,8),(2824,8,9),(3022,8,10),(3384,8,11),(3210,8,12),(1448,9,9),(3068,9,10),(3432,9,11),(3286,9,12),(0x184c13,10,10),(3514,10,11),(4173,10,12),(0x6c626,10,20),(0x1689d7,10,34),(0x55bae5,10,36),(0x6c5e3,10,45),(0x335fa,10,48),(0xf1852,10,49),(0x507386,10,50),(1424,11,11),(3468,11,12),(747,12,12),(68711,12,50),(0x4161c,13,49),(0x24fa8,13,51),(5938,14,43),(14278,15,43),(14101,16,43),(0x1d1a5,16,49),(13315,17,43),(5473,20,43),(7731,20,49),(0x5efec,21,36),(0x6e68f,22,24),(34174,22,43),(78795,24,29),(0x246d2,24,34),(0x189818,24,36),(0x9e153,24,45),(0xeb558,24,47),(0x67481,24,50),(0x83667,24,51),(0x890e1,24,54),(0x88494,25,49),(0x87c5c,26,36),(23023,26,49),(0x38582,27,36),(0x25e09,27,49),(0x3989d,29,34),(0x1cacd,29,35),(0x3cffa,29,36),(2864,29,43),(0x79781,29,45),(0x3c908,29,50),(0x681b4,29,51),(0x1e7df,29,54),(48301,31,49),(0x9c9ca,32,34),(13805,32,43),(0x22e40,32,45),(0x25399,32,51),(0x3b15b,33,36),(0x6c497,33,45),(0x76eaf,33,47),(0x2e71d,33,54),(0xe471f,34,40),(13221,34,43),(0xadde9,35,48),(0x8cc3e,36,40),(0x219bc7,36,46),(0x5e322,36,49),(0xd2f11,40,45),(652,43,43),(50678,43,45),(6353,43,50),(70098,43,51),(0x122e64,44,49),(0xc6397,45,53),(0xaaa2f,47,51),(0x192da7,50,51),(0x7df2e,50,53),(0x1db43,51,51),(0x43dd2,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18240,![1,2,-2,0,3,-3,-4,0,2,2,-3,2,0]),(44,![5,-5,9,27,6,10,0,-4,-17,-17,-40,10,34]),(1472,![10,-4,3,31,-2,4,-11,6,-12,-12,4,19,-40]),(1316,![3,-16,19,37,-30,-16,10,-31,3,3,-21,40,14]),(1265,![40,25,-23,-12,20,-23,-16,-21,18,18,-25,6,3])]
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
theorem conclusion : AffineWireTree.Solves t2916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2916

namespace W113Vega13.C04.N2917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3a6f7,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012f02]⟩,⟨2,0x5fafb,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1330201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,41334,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x36b9a,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012c06]⟩,⟨2,58664,0x210100111100,[.raw 2 0x3ddf55f 12 0x130020a0401340133012f06]⟩,⟨2,18944,0x1201011000011,[.raw 2 0x1f75ff5 12 0x1340133012f060130020a04]⟩,⟨2,25622,0x1201011000110,[.raw 2 0x1f75fd7 17 0x19341933192f012b0126190b0135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2917.length) := [(815,0,0),(1623,0,1),(1604,0,2),(1567,0,3),(1568,0,4),(1588,0,5),(1588,0,6),(1608,0,7),(1611,0,8),(1633,0,9),(1572,0,10),(1576,0,11),(1610,0,12),(0x7a9c41,0,47),(897,1,1),(1717,1,2),(1422,1,3),(1523,1,4),(1473,1,5),(1511,1,6),(1599,1,7),(1482,1,8),(1462,1,9),(1549,1,10),(1617,1,11),(1603,1,12),(809,2,2),(1493,2,3),(1566,2,4),(1502,2,5),(1540,2,6),(1632,2,7),(1484,2,8),(1496,2,9),(1571,2,10),(1610,2,11),(1631,2,12),(855,3,3),(1667,3,4),(1677,3,5),(1661,3,6),(1577,3,7),(1672,3,8),(1628,3,9),(1638,3,10),(1617,3,11),(1574,3,12),(808,4,4),(1619,4,5),(1617,4,6),(1563,4,7),(1638,4,8),(1628,4,9),(1633,4,10),(1602,4,11),(1563,4,12),(0x44815e,4,36),(0x1f532,4,53),(817,5,5),(1630,5,6),(1618,5,7),(1625,5,8),(1651,5,9),(1641,5,10),(1608,5,11),(1613,5,12),(808,6,6),(1591,6,7),(1626,6,8),(1640,6,9),(1620,6,10),(1598,6,11),(1591,6,12),(802,7,7),(1607,7,8),(1602,7,9),(1584,7,10),(1577,7,11),(1603,7,12),(817,8,8),(1659,8,9),(1636,8,10),(1600,8,11),(1607,8,12),(822,9,9),(1620,9,10),(1620,9,11),(1604,9,12),(0x54047d,10,10),(1580,10,11),(1582,10,12),(0x1f50b8,10,22),(0x2ec5c1,10,24),(0xd4ec9,10,29),(0x3f30b,10,32),(0x1ee216,10,36),(0x24da39,10,40),(0x932a06,10,46),(0x6d6b1f,10,50),(0x1b59bb,10,53),(779,11,11),(1579,11,12),(801,12,12),(0xda483,12,29),(0x4240fa,12,49),(0x269d75,12,51),(4650,13,43),(0x3fcf3,13,49),(13743,15,43),(9595,16,43),(30144,17,43),(0x2d375,18,49),(4801,19,43),(0x1bdb4,19,49),(10689,20,43),(0xce847,21,36),(0x99370,21,53),(0x5f7d6,22,24),(2255,22,29),(73709,22,32),(0x4ee97,22,40),(4654,22,43),(84094,22,51),(0x33ef0,22,53),(0x25ce2a,23,36),(8236,23,43),(81256,23,49),(24892,24,25),(83981,24,34),(0x82748,24,36),(0x4a669,24,45),(0x4a669,24,47),(16189,24,53),(0x27301,25,25),(5382,25,29),(0x33e6a,25,36),(0x8d648,25,49),(31748,28,43),(0x1c836,28,53),(74046,29,29),(0x790c9,29,34),(0x5e1bf,29,36),(0xc7a46,29,45),(0x5a804,29,47),(0x59d1e,29,53),(34945,30,43),(0x4747a,31,49),(2574,32,39),(21738,32,42),(2731,32,43),(0x104ac6,32,45),(0x104ac6,32,47),(0xd44d0,32,53),(9773,33,43),(0x7681c,33,53),(3657,36,41),(0x166488,36,49),(0x3e34f2,36,51),(0x59a35e,40,45),(0x1c553e,40,47),(0x28b977,40,53),(7314,42,51),(0x3e8b84,45,51),(0x2ca45,49,51),(0x216833,49,52),(0x121157,51,52),(0x244473,51,53),(0x1dc199,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42769,![0,1,-1,0,4,0,0,1,-2,-2,0,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t2917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2917

namespace W113Vega13.C04.N2922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9e6e51bb311651d9cecc0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2781f9d6fb5362fc14f0,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x859523f3de96bf4887cb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x3c5fd6b767ee1218a2314,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x12621b4181ea0d06d16c8,0x100100111200,[.raw 2 0x37df57f 10 0x130020134012f012e06]⟩,⟨2,0x28e7c73012e8f1dbe038c,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c0401360134012806]⟩,⟨2,0xc38c82671a448fd8d4886,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x45bcd736792550ee5891a,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x137020c042d302d2c022b50230e1d041c121902131012020d5a15]⟩,⟨2,0x3916d34ee60a2fe6ea39e,0x110010001121,[.raw 2 0x35f7f5d 11 0x13202192f012b01291907]⟩,⟨2,0x462b397331f50835427c,0x1110010001121,[.raw 2 0x15f7f5d 13 0x132020c041933012b01291907]⟩,⟨2,0x2d7f6f7a5ba386e4db7c6,0x110210000110,[.raw 2 0x35f7fd7 14 0x1340130012d022408012f020004]⟩,⟨2,0x14c1cb59dd58d3162ec46,0x110210000111,[.raw 2 0x35f7fd5 12 0x1340130012c022408012f02]⟩,⟨2,0x53b0387ea06f181247aa0,0x110010200110,[.raw 2 0x35f7fd7 10 0x136022204012f020004]⟩,⟨2,0x26b1aa9ab1c4f426d1e8,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360222020c06012802]⟩,⟨2,0x3c6ddeb834a3b7f1aca4,0x11010000211,[.raw 2 0x3d77ff5 21 0x1350214360f30012b082008170a12020f460c2811]⟩,⟨2,0x3c81527073c2ce89bcd54,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1340219361e30012b0c20021f02190a170a1202113c13]⟩,⟨2,0x541d7dc14fa01f821d64,0x1010010200111,[.raw 2 0x1df7fd5 26 0x134022402230650335030502d01260a1e0a1d0a1a2a1201b911]⟩,⟨2,0x19eff82908563f7a26ee2,0x1011011200011,[.raw 2 0x1d75ff5 14 0x134012f012c022402230a013002]⟩,⟨2,0x160f96bc7cb12ddb9dd0,0x11011200010,[.raw 2 0x3d75ff7 18 0x135012f012d022402230a0130020c020006]⟩,⟨2,0x1e8c8a269c05b77db2ec6,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2922.length) := [(0x3bb5970ec616b49d386ec,3,26),(0x2d85af1e65f594fe79c88,3,38),(0x138dd60b5ca3216f54e80,4,41),(0xd84e4447bec14fd578994,10,23),(0x44b714d19bce2c86c41428,10,24),(0x1a62928e0347fce999b910,10,31),(0x675ac3cf3b6be017cbd06,12,38),(0x25d1fbb53bf54cda8c0b8,13,23),(0x2eeb4c9f8d46ad0fc9dd80,13,50),(0x182822a6415dbc521366c,14,43),(0x7f0c707178ab730860af6,14,45),(0x168e2b02634f94a0fef6c8,15,34),(0x867a574d6a56c2eeb7e90,15,35),(0xe1a431a406ae123ed974,15,43),(0x82c15d70ffab4ad995a06,15,47),(0x85919c53012a20a646c28,16,33),(0x7472f8de607ffdc044630,16,35),(0x13d780abfc239bf255b02,16,43),(0x11bc329ec4b9cd171142,17,43),(0xd7f8d3f5db067f3c399f8,17,45),(0x183b00a6a26e2f89c83070,18,18),(0x431d97ece779eeabbb0fe,18,43),(0x3a4d3c3d00570bf143922,18,45),(0x7cac6b180f6a90a7fa89e,20,53),(0x44cc7c17946534e857da8,22,33),(0x10b587b9bdcd00265755e0,22,36),(0x2779f210dc4f116f87d66,22,51),(0x8a628f0a9a80c5227353a,22,55),(0x356196a4aba5b5752fea6,23,51),(0x3a98b5940938d06370994,24,29),(0x3677e595d8e0d713ccdcd8,24,35),(0x6aca48cd1d0857a7e7d0,24,43),(0x6770f2f0f7e0f80c87bf6,24,47),(0x8767c452f2846ddc55a24,25,25),(0x14cc15f903580ba643628,25,43),(0x97fafc7ed64caf1c73c10,26,36),(0x111ee170eab1a6c6dbd70c,26,50),(0x723e962cd521232b80ecc,28,36),(0x554cfe62507cd4d654530,29,29),(0x348b2a95366739427bd84,29,48),(0x31d620d6e00514a2639ac,30,50),(0x37f385d22c697b06ef3cc,31,33),(0x23698413e6a12bb1d1ebcc,31,35),(0x44992b4b232d04693e78a,31,49),(0xe05d9abe41f70a71dd986,31,52),(0x11b5b18113cd83ea2536ec,31,53),(0x5d4a562e95fcf42718a6c,32,32),(0x30881adf61fe0ef32dc7dc,32,36),(0x137614170282be20ef175e,32,45),(0x676e0e7fe99510dc97b06,32,50),(0x3a57e39e85fd805ab4e70,32,51),(0x97b901de5ccaaa3ba7218,32,55),(0x7bfecf6e28e9e639ff60,33,33),(0x1da795b95d35d63b3c0150,33,36),(0x1679462769bc060f2e891a,33,45),(0x184e8e0c8bf489074cb96,33,50),(0x250cb4cc69baf85010de,33,55),(0x273a9ca08fc13766692fd4,34,48),(0x1498d331dc92eb20e977d,38,50),(0x3396b51143b50ecfebb6,39,50),(0x17f27502bb23245f5e44b,39,53),(0x9c61bd889fcaf5b42ac7,41,53),(0xca2a160b8a652d6ab9f,42,43),(0x209935a92aff1bc6e44b,43,43),(0x2aa637bcc08fc3cbc3cb3,43,45),(0x3d10148199f0ca620ea4d,43,48),(0xdd20bf6d2ebd90ff5703d,45,53),(0x65350298c36d26ebff9ec,49,55),(0x976e4d652602ceffe200e,52,52),(0xbe701858e0df72a435652,53,53),(0x17fd821167d46a9117f33c,53,55),(0xc57f393c1d5b93573562e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2922

namespace W113Vega13.C04.N2923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1bebd67c883c5fb4a016e8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa17d9e150dc5d39565b8,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x3aa17d7251d148ce96c48,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x1d416a1c034994a46f0b2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2ba2750ebb7d7c4e67926,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x70781b80e447e5701b7b8,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c0401360134012806]⟩,⟨2,0xa836b6aecb04b55d7b9b8,0x1011011200011,[.raw 2 0x1d75ff5 14 0x134012f012c022402230a013002]⟩,⟨2,0x6cccd0cad41ffae284bd8,0x110010200110,[.raw 2 0x35f7fd7 10 0x136022204012f020004]⟩,⟨2,0x14967660898bbedb75eaf0,0x110010001121,[.raw 2 0x35f7f5d 11 0x13202192f012b01291907]⟩,⟨2,0x8cc23317987f80d1b91f0,0x110210000110,[.raw 2 0x35f7fd7 14 0x1340130012d022408012f020004]⟩,⟨2,0x2c963b516cffa3657e418,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x22e56594559097f368c9c8,0x1101001010021,[.raw 2 0x177ddfd 30 0x137021e3537330f32192d012b018224142302200219101608100a0f4619]⟩,⟨2,0x57b19e593836bffc17102,0x11010000211,[.raw 2 0x3d77ff5 21 0x1350214360f30012b082008170a12020f460c2811]⟩,⟨2,0x417346793890483832876,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1340219361e30012b0c20021f02190a170a1202113c13]⟩,⟨2,0x78509545f8c512ed6718,0x102101111000,[.raw 2 0x37dd57f 22 0x50335030502d01260a1e0a1d0a1a2a1201b911013402]⟩,⟨2,0x669b640aa653e85891158,0x1100101111200,[.raw 2 0x17dd57f 21 0x14360f30012b082008170a12020f460c2811013502]⟩,⟨2,0x61ded39b82473bc91c0ce,0x11010100120,[.raw 2 0x3d777df 18 0x1360135012f02220801370132012f022408]⟩,⟨2,0x944e335c747189cbf82ca,0x1011010100120,[.raw 2 0x1d777df 18 0x1360134012f022208013701330132022408]⟩,⟨2,0x11f2fe6d367b76f473248,0x1101110020,[.raw 2 0x3f5d5ff 13 0x1933012b012919070132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2923.length) := [(0x21a08590908be3fcbf8400,10,18),(0xc49d3c39e7f5b26d9bbb50,10,23),(0xef53e67d8d405ff364140,10,33),(0x16837a98552afeae48e048,12,43),(0x12ba2ab6458d7ba14eba40,13,13),(0x173d7d4c7d219a25dad438,13,52),(0x6259dce76318433054820,13,53),(0x2db5c5b8846a3aad0a5130,13,55),(0x56d76651e9fcc2c137aa40,15,35),(0x8a54e828c7cc701ecebb8,15,55),(0x6f8af36299bab61f5f440,16,22),(0x28249a909dfb299ea62420,16,52),(0x15c42ba132cf7b4b971660,17,35),(0x1d793159640eb32127868,18,43),(0x5b41b4dbe1fa40798d6800,18,51),(0x528af655b3bf1a88e7bf0,19,35),(0x26e8b1c9993a94706d8c20,21,36),(0x922f55607c4557100fe38,21,50),(0x4c286db366f338255bd40,21,53),(0x5ff31fb02fd6b08e45d40,22,22),(0xde35569e4dd1be4781a0,22,24),(0x159b7a29b90083104a7f80,22,50),(0x3d65a98efd72f1035a998,22,53),(0xd39e70c8d6419fe896860,22,54),(0x1a5ae1d666906fa0369000,23,49),(0x1ad0ce0a71060cf5407490,24,35),(0x2d299307cf720a0a9c5f8,24,45),(0xca1464423b95aa71a4200,25,25),(0x2fe9cc4f98c7a9e2101518,25,51),(0x64b541c4bca3fdcf5263d8,25,53),(0x5fcfd0647db09ee1afcff4,26,36),(0x28c8bb967a0f8d7165973c,28,36),(0x9bb2e1d2f396430e84330,29,32),(0x3f6e1140db10903dd4d8a8,29,55),(0x569fbd5888df44545c756c,31,36),(0x4a52272d4c5650ffb99d38,31,45),(0xdd8c6b6c40511928f1120,31,49),(0x20f45f1e8a71386248a598,31,50),(0x2ee3432853651900769748,31,53),(0xdf857fbe347307144f9a0,32,32),(0x49e8f09a764d5c9d151410,32,35),(0x6bf4cb5dbbda11fb170728,32,45),(0x311fa5f3670cb7f193c68,32,55),(0x6cd28ff4c6ad8e0af46e58,33,36),(0x383406c347450cef98c718,33,50),(0x5113627a750bc005ecdfb0,34,48),(0x151cb0b1f62cb3c0a8b8,35,38),(0xc9b3844a269e5e478e588,35,42),(0x34a917aff24ac9b496220,35,43),(0x17e5f37e0e9acdc6ff948c,36,38),(0x1ed807ff91b7ed90e42ee,36,39),(0x1089158ff08d192b188d2c,36,41),(0x15ac3f381508112c8b9a46,36,42),(0x57a79dfd4a860ec63fe18,37,43),(0x24e8ec1c15c9d257b2eac,38,45),(0x331815340c3b3cf761cc8,38,50),(0x42ce8eda4ee00f60ab30,39,43),(0x2939eb7fcc62ce059f260,39,51),(0xb1f0a35df5022b9ca3d8c,39,53),(0x5bb89ed66fc304ac9b2dd8,40,45),(0x888db5e34e1cd8f13658,41,50),(0x360f2fba2d57c4599631c,41,53),(0x7852c3475dadb27cc6c,42,43),(0x632edc1ce2ade9ce2ac,42,50),(0x836404a0cf08f4179d8bc,42,51),(0x6210e806aaa2ec1c07064,42,53),(0x1fba3ceefd6fc7ed71a98,43,45),(0x8518b3b82c00dd77ddac8,43,48),(0x790d1a07c095590844138,43,54),(0x4c8bf4f00f0882483b8d88,45,49),(0x36bbc23837b3ec6d2a215,45,52),(0x16255a33d0b81d1067739b,45,53),(0x785a28f3fb9056b39fb73c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2923

namespace W113Vega13.C04.N2924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6d772623aa24d763781d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x49adaceba8de6d8f00e10,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2e35b6e7c7fe1cbdce660,0x100100211100,[.raw 2 0x37dfd5f 14 0x130020134012f012c022402230a]⟩,⟨2,0xcc0549c7dbd21f3c3b00,0x11011000211,[.raw 2 0x3d75ff5 10 0x1350206040130020c04]⟩,⟨2,0x53bc6db63222da19799b0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x5017fe3577b5a4f43d60,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x5ff7fea269ed188dc5260,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x224581941814164270510,0x110010001121,[.raw 2 0x35f7f5d 11 0x13202192f012b01291907]⟩,⟨2,0x92a4f41687cee4b8a0970,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x5d84209cc68e095cb9b0,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c040135020604]⟩,⟨2,0x13ba474c7ee7e61748920,0x12010000111,[.raw 2 0x3df7fd5 19 0x1350205300a2f052d041202110210020d140f]⟩,⟨2,0x51749e358a71368bf7fb0,0x11010000211,[.raw 2 0x3d77ff5 10 0x135020130020c020606]⟩,⟨2,0x33b389a3131d0fe8c6930,0x11010200011,[.raw 2 0x3d77ff5 18 0x1360135012d022402230a0130020c020606]⟩,⟨2,0xc3aecf5c140f99b924d0,0x1011010200011,[.raw 2 0x1d77ff5 16 0x1360134012d022402230a0130020604]⟩,⟨2,0x11ae0a66edff49dee3ad0,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x192f012b01291907013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2924.length) := [(0x58fbeb6ec58f0d0787b460,10,25),(0x12011d68621156fb65f0,10,41),(0x9730f79825d6c42387dc0,12,14),(0x1153daf0771072410b5c0,12,38),(0x133032edde3fd2054b330,12,39),(0x429ea78b0350b6efd266e,12,43),(0x662ae0d5f3843f5d1d4a0,13,13),(0xe14e85e30c1f2230b2e0,13,22),(0x790fcc0c546ac96d99a0,13,50),(0x1336e8075612f5990ae7a0,13,54),(0x98d2ae3b121cad5204c8,14,43),(0x1337bc02431195e7704c40,14,45),(0x3e20a2b1378f5b6e87d00,15,22),(0x9227857e3727762f2dc0,15,25),(0x94b0494cbfa354afe4740,15,35),(0x128321caa657ebbd0ba260,15,36),(0x15567b15ca7dac949ab7a,15,43),(0x9c27a7a55da44c1136540,16,32),(0x349a45b3243854b61110,16,43),(0x3e33a72baa7c64d08ca0,17,43),(0x1328d2f500421816bdca30,17,45),(0xaba1504e32e3ab6840cc0,17,54),(0x40c5057136648847ed260,18,18),(0x1eed32a3d5f92a06d44ea,18,43),(0x8c6d1e38401b6604ae630,18,54),(0x74886b93e88197fe579c0,20,25),(0x70efdc44a3bc4b2a68c70,20,36),(0x602627d1888d31a387090,20,53),(0x168f1695fc1dcc91a48570,21,36),(0x6847ba3be308fcb2b0a40,22,24),(0x64dac7cbd242c87472e0,22,33),(0x20a1d4270cdbcafedea70,22,49),(0x1e3b8aed11288837ffca60,22,50),(0xaf45f22b5476086f39ad0,23,36),(0xa1b0a94070514d0919f10,23,49),(0x13ebe21bbcc18085857f60,24,45),(0x77e83e9b90d0350f58180,25,25),(0x7347275c357ad33bb26e0,25,36),(0x59957b1daeaa6758b860,25,43),(0xf95164d9facea59e46f90,25,45),(0x11dfc9ec2b3ddf48dd580,25,51),(0x20d5e383c795fc6154b370,26,36),(0x16e6328bcbae8e2df8570,26,45),(0x4c62977663ab50eae4e60,26,54),(0x11f38ceab10a3c35e91de0,27,45),(0x3ad19485801943b81b7e0,28,51),(0x176d7a4d54dc049a40300,29,29),(0x1b12be6a9d10eb6af8ae80,29,35),(0x63e8c4cdaee9ba7b6240,30,51),(0xd3ad9f13a165a59664420,30,53),(0x1764c9ebfa00b632d20d10,31,52),(0x9490ef0d6ce2dff349f80,31,53),(0x8d6a05465f50bcd4e6c60,32,32),(0x9079445b830c40e2240c0,32,51),(0x5ce0f8bff35403d1acae0,33,35),(0x5588849af2ed495c21fa60,33,36),(0x3ad11f3f34259cdcac0610,33,45),(0x21ead9492498f7467cac20,33,50),(0x181935815575c63459ab70,33,54),(0x1f29a21ed1070313e0ae0,35,38),(0x1270e03bcf6d37e425c18,35,43),(0x77bac3daefddc65c623d8,36,38),(0x8c121cb02f1ef8b4a6638,36,41),(0xf057a4396243c6976e80,37,43),(0x18e1d059ef56c73e995f0,38,45),(0xda6ea38b92f22e54b4c0,38,54),(0x17a5967975e394c1097a0,39,54),(0x3cd12c61aa7cc21ca9c08,41,50),(0x7313b5005e3196420ee8,41,51),(0x2d06b01c8bbeb68adf850,41,53),(0x44ea7fe1303ddcf91b5d8,41,54),(0xa3c25570f75981988cc,42,43),(0x6aa850d813aac9975748,42,51),(0x28017a7f30193a0e5819,43,43),(0x79df4b2535d66fd8f41f,43,48),(0xb3cd6781614e3c8fe4120,49,49),(0x2cccbf4916a09927689948,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2924

namespace W113Vega13.C04.N2925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27a83,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x31660,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1350134013206013302]⟩,⟨2,73707,0x100100111200,[.raw 2 0x37df57f 10 0x130020134012f012e06]⟩,⟨2,0x33441,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012c06]⟩,⟨2,0x187b2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,5520,0x1011011200011,[.raw 2 0x1d75ff5 14 0x134012f012c022402230a013002]⟩,⟨2,13153,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350134012c06013002]⟩,⟨2,0x36cd9,0x11010200110,[.raw 2 0x3d77fd7 18 0x23401330130012d022402230c0135020004]⟩,⟨2,8116,0x1100101211001,[.raw 2 0x17ddd7d 18 0x135020004023401330130012d022402230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2925.length) := [(2878,0,0),(5829,0,1),(5460,0,2),(6012,0,3),(5152,0,4),(6294,0,5),(6202,0,6),(6347,0,7),(5921,0,8),(5884,0,9),(5595,0,10),(5881,0,11),(5928,0,12),(0x15c6a5,0,53),(2750,1,1),(6033,1,2),(5721,1,3),(6441,1,4),(6017,1,5),(4975,1,6),(5810,1,7),(6265,1,8),(6356,1,9),(5906,1,10),(6288,1,11),(5949,1,12),(3046,2,2),(5750,2,3),(4943,2,4),(5979,2,5),(7293,2,6),(6243,2,7),(5583,2,8),(5688,2,9),(6069,2,10),(5586,2,11),(5978,2,12),(2974,3,3),(6067,3,4),(5999,3,5),(5709,3,6),(5809,3,7),(5905,3,8),(5892,3,9),(5965,3,10),(5882,3,11),(5856,3,12),(3481,4,4),(5539,4,5),(6144,4,6),(7762,4,7),(5283,4,8),(5268,4,9),(5300,4,10),(5284,4,11),(5999,4,12),(0x11b9bf,4,34),(0xe0c7e,4,36),(0x1721ac,4,45),(2247,5,5),(6408,5,6),(5224,5,7),(6278,5,8),(6288,5,9),(5463,5,10),(6290,5,11),(5943,5,12),(2683,6,6),(4342,6,7),(5728,6,8),(5714,6,9),(7302,6,10),(5697,6,11),(0x12077f,6,12),(2522,7,7),(6108,7,8),(6069,7,9),(6143,7,10),(6141,7,11),(5747,7,12),(2965,8,8),(5917,8,9),(5435,8,10),(5941,8,11),(5862,8,12),(2938,9,9),(5413,9,10),(5938,9,11),(5821,9,12),(3065,10,10),(5421,10,11),(5932,10,12),(0xa57b7,10,24),(35137,10,25),(0xb0ef5,10,34),(0x991675,10,36),(0x2450a4,10,50),(0xc43c7,10,51),(0x33ac1c,10,52),(2976,11,11),(5870,11,12),(2900,12,12),(0x6ffa6,13,34),(0x4b11f,13,45),(1258,15,43),(0x1f6cc,15,50),(0x4df28,15,51),(30995,16,43),(40724,16,51),(0x280a5,20,51),(1342,21,43),(0x4d94f,21,50),(26459,21,52),(0x6dc4b,22,24),(0x6fa1f,22,52),(0x51be1,24,35),(0x23ee39,24,36),(0x41e5c,24,45),(0x21750,25,34),(0xd09eb,25,36),(0x48ce9,25,50),(0x330b3,25,51),(0xd925b,25,52),(0x385e7,27,36),(0x69115,28,36),(59261,28,50),(0x7d22a,29,34),(0x44478,29,36),(0x3d983,29,45),(0x956ef,29,50),(0x21f1f,29,51),(0xb2ff8,29,52),(0x585d2,30,50),(0xe3ab0,32,34),(0x52f67,32,36),(18244,32,43),(0xc8c85,32,45),(0x3bebb,32,50),(0x79397,32,51),(89215,32,53),(0x2150a,33,45),(0x5da4c,33,53),(0x100d6d,34,35),(0x38dd2a,34,36),(13686,34,43),(0xb6253,34,50),(41330,34,51),(25860,35,43),(0x2151c,35,52),(15770,36,38),(0x55d57,36,45),(0x524047,36,46),(0x3a05e9,36,52),(961,38,43),(57943,41,51),(1408,42,43),(534,43,43),(15999,43,45),(61399,43,52),(0xb3b16,44,50),(0xb4e62,45,46),(0x2437e9,45,51),(0x3a2484,45,52),(0xa515c,46,49),(0xb4515,50,50),(0x227e6c,50,52),(0x1338c0,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(574,![12,-8,7,0,-40,3,2,-25,17,17,-6,17,0]),(740,![10,25,-25,2,18,-24,-35,7,20,20,-40,21,2]),(695,![14,32,-24,-1,40,3,-5,1,-10,-10,5,-10,-1]),(1189,![6,16,-17,5,-6,-40,14,4,13,13,-29,13,5]),(189,![20,-13,15,-2,22,-16,-34,-40,18,18,7,18,-2])]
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
theorem conclusion : AffineWireTree.Solves t2925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2925

namespace W113Vega13.C04.N2927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xba5d4f9217265c454,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x4726a75a1f8725128,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xe89a72ce916244ee0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x11cf4f7c3543bde744,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xd1172e13601753024,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xad04596a071a73370,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x654593619c04878d0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x8c6ed451f9134f2d0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2927.length) := [(0x6918d0781a36f4f2c0,0,12),(0xad528da79512e4e80,0,16),(0x22d4743c85bc226bb0,0,22),(0x2176172b3a414041740,0,34),(0x35a04ca4137370624b8,0,36),(0xd592d98568e34aac4,0,45),(0x12c60db78160168aa44,0,49),(0x1c7ccf650dd18e3f260,12,12),(0x1d833a66d9244334bc,12,43),(0x217438898f18fc750c,12,50),(0xbf22b41595d1b8c50,13,25),(0x2d1b2372d66823916,13,29),(0x19fc6dba0b549b4400,13,34),(0x175c4d27a33f3aa410,13,36),(0x457f123c693d9ada30,13,49),(0x4c8fbe3dbc43a61f8,13,50),(0x160a04e1411f0902c,14,49),(0x1ddce232c4821b7eec,16,50),(0x655a6fa98e6864ad0,18,18),(0x269a19beecd9e1dfc0,18,48),(0x1a06d531d005f78af8,21,50),(0x294a42b1720a20f100,22,24),(0x742f6420e7d985bd0,22,48),(0x2d9f1374b90e820c8c,22,50),(0x2b9acd5dd28474188,23,36),(0x17a5af6b1b34a6140,24,25),(0x2d5eeffae46d28e38,24,34),(0x37af3c1dd5d8e2498,24,35),(0xdf82c754c4bd8aa358,24,36),(0x17a80b92ef954be14,24,43),(0x54e1cebf5e35983c00,24,45),(0x19b04da4b4de6bdac4,24,53),(0x6effb6f2c197c3390,25,25),(0x50fe286a977accb20,25,29),(0x274c1e8827de1e7560,25,34),(0x67ec29b71d5b8ac638,25,36),(0xf9ba2e95e5354cebc,25,49),(0x82efb47f46e1a1a58,25,53),(0x179fe19e680267e5fc,27,45),(0x81ff80bd86a4024,28,42),(0xa320fb2a8fcb56528,29,29),(0x4184be5751cb4b8522,29,34),(0x66f52ebf819fdf8fc,29,35),(0x52a8a4565d641bc3fa,29,36),(0x722a440de92677265,29,44),(0x2373941709f016ab5c,29,45),(0x4dfec070678729e7af,29,50),(0x3c68ba2b97e6cf7e1c,30,53),(0x9041621dad0d4c7f0,32,34),(0x9e619c28d32d3891c,33,50),(0x4f16c6e5a403c9eb40,34,40),(0x16747e1f01d65cc24,34,43),(0x27f19d52525cf68db4,34,46),(0x476f0b479a03d1c864,34,48),(0x8a7485a52e8d12a5a8,34,53),(0x336ce03ecbabd17dc,35,43),(0x2e12a067d1f1253760,35,48),(0x6c7281154262054244,35,50),(0x619f18560a48860c24,36,40),(0x1a35116f694a5583738,36,46),(0x15abf757c74cf6891c8,36,50),(0x3986813a45fa2730d8,36,53),(0x8b6ba74b4d769d6,39,43),(0xceacbe826b8d64bde6,40,45),(0x3269936a23fdd7f0e,41,53),(0x10d3d19fd18e3cc2,42,42),(0x6328b00f0de91946,42,43),(0x242304b66f17978e6,42,51),(0x13746087e02d63808,42,53),(0xbbfea54ed722e28,43,43),(0x57e5a1901d3574326,43,45),(0x4c5907dff85e949f6,43,48),(0x76178f02f5cc63664,43,50),(0x2103d36e42b82f290,43,53),(0x2fbdc5b51e2d434a00,44,50),(0xddc30c3bd7063dbfa0,45,46),(0x4ea6cc1eebaf901340,45,48),(0xf724227e9d30879bc,45,50),(0xd603411868c23e626,45,53),(0x32ec1db271b2f8c786,46,49),(0xcb25ddac460fea2ce,46,51),(0xb0223988502932a60,48,53),(0x55cf42342b30168342,51,53),(0x6aef08bde284ebf30c,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2927

namespace W113Vega13.C04.N2930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2b7264f,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x6af01e7,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x6564788,0x100100121100,[.raw 2 0x37df75f 10 0x130020136020c020a06]⟩,⟨2,0x132c26bb,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x9ef774,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x929c272,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x8d60657,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x281849a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,0x391eeb0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2930.length) := [(0x27a7b,0,0),(0x4f604,0,1),(0x4f41e,0,2),(0x4f55a,0,3),(0x4f5e9,0,4),(0x4f4e3,0,5),(0x4f363,0,6),(0x4f418,0,7),(0x4f36a,0,8),(0x4f340,0,9),(0x4f4b7,0,10),(0x4f460,0,11),(0x4f4a6,0,12),(0x13c1ffd1,0,22),(0x24e9e0e48,0,34),(0x1e027b4e8,0,36),(0xb8e9da59,0,45),(0x613cdab5,0,50),(0xfbc5b941,0,55),(0x27bdc,1,1),(0x4f1db,1,2),(0x4f351,1,3),(0x4f7ae,1,4),(0x4f56e,1,5),(0x4f3fc,1,6),(0x4f5c1,1,7),(0x4f1c7,1,8),(0x4f242,1,9),(0x4f4df,1,10),(0x4f363,1,11),(0x4f5c3,1,12),(0x27cff,2,2),(0x4f435,2,3),(0x4ee27,2,4),(0x4f47d,2,5),(0x4f60d,2,6),(0x4f1de,2,7),(0x4f7d5,2,8),(0x4f85e,2,9),(0x4f553,2,10),(0x4f758,2,11),(0x4f2de,2,12),(0x57fd67cf,2,36),(0x27d3d,3,3),(0x4f63b,3,4),(0x4f5c4,3,5),(0x4f1b3,3,6),(0x4eff9,3,7),(0x4f3c6,3,8),(0x4f37b,3,9),(0x4f5a9,3,10),(0x4f86a,3,11),(0x4f38d,3,12),(0x27e39,4,4),(0x4f58a,4,5),(0x4f265,4,6),(0x4f613,4,7),(0x4f044,4,8),(0x4f00e,4,9),(0x4f439,4,10),(0x4f30a,4,11),(0x4f65a,4,12),(0x1a20b00f0,4,36),(0x27aa4,5,5),(0x4f315,5,6),(0x4f340,5,7),(0x4f3e4,5,8),(0x4f3cc,5,9),(0x4f444,5,10),(0x4f4e2,5,11),(0x4f47a,5,12),(0x27b60,6,6),(0x4f6ec,6,7),(0x4f654,6,8),(0x4f64e,6,9),(0x4f3f9,6,10),(0x4f31a,6,11),(0x4f4a9,6,12),(0x27d43,7,7),(0x4f475,7,8),(0x4f446,7,9),(0x4f4ab,7,10),(0x4f076,7,11),(0x4f6a4,7,12),(0x27bd0,8,8),(0x4f792,8,9),(0x4f431,8,10),(0x4f51a,8,11),(0x4f3a6,8,12),(0x27bb0,9,9),(0x4f42c,9,10),(0x4f519,9,11),(0x4f358,9,12),(0x27bda,10,10),(0x4f49a,10,11),(0x4f51f,10,12),(0xd21fea,10,22),(0x1055790e9,10,34),(0x5f5f309f,10,40),(0x2e14a64,10,42),(0x13da0a4,10,43),(0x219cc12a8,10,50),(0xe9c80432,10,51),(0x24f9f6db,10,55),(0x27bc6,11,11),(0x4f2d5,11,12),(0x27adc,12,12),(0x1f08935f,12,22),(0x404db14,12,29),(0x8cb0e6e,12,34),(0x235f33b44,12,49),(0xcda7f23,12,55),(0x9517bbe,13,29),(0x2c79ba6,13,49),(0x8225a1,14,43),(0xffd0f2b,14,49),(0x3fab65f5,15,36),(0x707f80,15,43),(0x2262572,16,29),(0x1618e73,16,43),(0x1dc1e0c3,22,24),(0xbfd6566,22,32),(0x14bd8f10,22,36),(0xa6b931,22,43),(0x2860129,23,29),(0x2dd2b6e,24,29),(0x159f6193,24,34),(0xa5dadaa,24,45),(0x1b5acace,24,55),(0x12dbd67,25,29),(0xfa18de2,26,36),(0xc5afafe,28,36),(0x1dc36f9,29,37),(0x22bc3a,29,41),(0x148b4db9,29,45),(0x8e2bc0e,29,47),(0x560ed71,29,52),(0xa513e02,29,53),(0x23ca4f17,32,34),(0xe806f4,32,43),(0x1a4ef0ad,32,45),(0x12453cc3,32,51),(0x139f92cc,32,55),(0x442ed13,33,36),(0xf5980b,34,43),(0x8634d0c5,34,49),(0x98cf5506,34,54),(0x1e83c7e,36,38),(0x404bb2de,36,40),(0x52b5b4e,36,42),(0x10c7b18c,36,46),(0xe5166955,36,49),(0x2d07c8,42,43),(0x21991a2,43,48),(0x2121c1a,43,50),(0x2489d26,43,55),(0x51c6931c,44,49),(0x3dbef170,45,49),(0x5294519,45,54),(0xc055364,48,51),(0x85de4f1,49,49),(0x7bb3e32c,49,53),(0x812f6bf1,49,54),(0x7eede97,50,54),(0x7741973,54,54),(0x25c1c099,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x59983,![5,23,-25,15,40,2,-16,0,-28,-28,0,-3,5]),(0x6eb46,![9,15,-14,-40,9,-11,-5,8,11,11,0,-8,19]),(0x2088731,![3,3,-3,1,3,4,-4,-2,-2,-2,0,-1,1]),(0x19f16,![31,29,-33,7,35,40,-39,-23,-23,-23,0,-11,14]),(0x224776,![0,10,-23,-36,12,-6,16,40,-2,-2,-2,-29,16]),(0x64ec6bc,![3,3,-1,-1,-2,-4,1,-1,-1,-1,-1,4,3]),(0x1f8d85,![4,-1,2,5,-6,-2,-2,6,-2,-2,40,0,9])]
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
theorem conclusion : AffineWireTree.Solves t2930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2930

namespace W113Vega13.C04.N2932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc26ccdc78d8f3cefd20c4,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x67325baeb3fa8daa39816,0x100100121100,[.raw 2 0x37df75f 10 0x130020136020c020a06]⟩,⟨2,0x4533274039f09e698f892,0x1010210101100,[.raw 2 0x1df775f 30 0x138020a04193678351930042b642412214e1d2618121328120a0d02a217]⟩,⟨2,0x91e17dd081df7f707c4a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x39b9401f84a9c8b86b092,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x59838c4faa60ae9a46250,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x614c8801fe250145d0d8,0x10120111100,[.raw 2 0x3ddf55f 14 0x13701340131020a080135020c04]⟩,⟨2,0x4267cb2312f982ba84468,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5370a22021d04160215020e0a0c0f0f013402]⟩,⟨2,0x1ead048fed7c093f560c4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013402]⟩,⟨2,0x2bf077fce8d5fb60602a6,0x110020001111,[.raw 2 0x35fff55 23 0x132020a380f370536142f0a25021d0219020e040d1e13]⟩,⟨2,0x3b45bc8d8133490ebb0b8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩,⟨2,0xb34933c085d6c3c50fce,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0x1793ca9e5da410666dd26,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x355fb51f816132465db78,0x101201010011,[.raw 2 0x377ddf5 30 0x193678351930042b642412214e1d2618121328120a0d02a2170138020a04]⟩,⟨2,0x1769e624bde876b32d1c,0x200100111101,[.raw 2 0x3fdf55d 10 0x130020004012d020c04]⟩,⟨2,0x4c1755dca75d85e3f66e,0x1011020011,[.raw 2 0x3f75ff5 10 0x136020130020c020a06]⟩,⟨2,0x1878e4de83b94da440a8c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x136020c040130020a04]⟩,⟨2,0x1e141ca919ab99abdbf4,0x1021010011,[.raw 2 0x3f7ddf5 17 0x136020138013201300125020c020a020d]⟩,⟨2,0x30907a38be2fc51778724,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x136020c04233805370f3205300f2d14220420041d061c020f040e0a0a2319]⟩,⟨2,0x1e661603859f5bab1ccc2,0x100101211000,[.raw 2 0x37ddd7f 19 0x1340205370a22021d04160215020e0a0c0f0f]⟩,⟨2,0x39222dd4e38a3d268a046,0x1011020001111,[.raw 2 0x1d7ff55 23 0x131020138073703350834012e032504240223020d0b13]⟩,⟨2,0x122e532f6afad4e0b78f8,0x111001210010,[.raw 2 0x357ddf7 30 0x1e12f01e12d0b2b012906d22301a01d141c5a0f0a0d03c2130138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2932.length) := [(0x12d698b809a658ddbd0e8c,0,16),(0x2836b1aeb4fb2d6e64504,0,39),(0x4e6908edfcfe73f89ba62,0,41),(0x31746b9b7e18cb4fe4da,10,41),(0x29f75f8163d5be7a82798,10,42),(0x4059463fe2d717f9e11aa,12,38),(0x36409841cae8f841f835c,13,13),(0x8a420de606dd3fb8cb970,13,14),(0x4ed32026db7d87d6474b2,13,50),(0x9937c65a3cf246ed96a0a,14,45),(0x4555494da1ae42fcb3e6e,15,50),(0x9266a0c994b424455a080,15,56),(0x83446bfefaeace3d1e18,16,32),(0xda8e54c08e0ed16906f8,17,43),(0x2e80b57d1888c52689bfc,17,50),(0x25f67e91d4eb417826f6,17,52),(0xc0a8cbeff24574c1dac58,18,18),(0xb8f1c6021bb30b8d9ab2,18,43),(0x816e2b0c2f2dc82a0e7b0,18,50),(0x87a0ee015c7417ba4604,19,43),(0x18b6cbe9ed89194afe1a0,19,50),(0xaa3c1d70d11ef84c0344,20,32),(0x328e3ffe775dd7d467888,20,35),(0xef5a03a638b5339011b2,20,40),(0x11e12e9bec3928815450ec,21,50),(0x9f910313ef470611ea6c4,21,51),(0x5b6aa1cbba568e5f7dc62,21,55),(0x3919616e5528491cffb68,22,26),(0x3118a50c21618b39950a0,22,33),(0xf6dbc8b3848f2958bb44c,22,55),(0x263ee872ac0d206596fda8,24,35),(0x17afe6ed7c16a9630510,24,43),(0x1c9c48bdae64dcba0fc3f0,25,47),(0x8298f1edc7ae7110a4068,25,49),(0x475315836771d5c29a480,25,54),(0x26dc09d84f9407236bc68,26,49),(0x6b35ea9850a559003a2aa,26,50),(0x116adafaabed8d6b58a17c,28,29),(0x1cba52089304b4d8ae40f6,28,51),(0x7acf7e1803669f7b8a268,29,29),(0x78a266fd902513c8df3c,29,32),(0x1b4ddc75280cc546e6d98,29,43),(0x47f707a3e69551c5b39f2,29,45),(0x15258c7eaf662b0e3d4a2,29,53),(0x1051ed2287205c392a7f2,30,49),(0x26ca9d4282d3477c66630,31,32),(0x1f653a0de330282847970,31,55),(0x2b649062eed80752f97c4,32,32),(0x2196017a640eceaf8e098,32,33),(0x33b98bc0f0c7499805ae,32,42),(0x14708923189f1696d640f8,33,35),(0xdc9bfa4e5b15fdf31dcd0,33,50),(0x40dab6209be7ad65daa56,35,41),(0x2b2385c07091109235a0,38,45),(0x6136318ab4fca2922d8ae,38,52),(0x35e320f197a14a7018d25,38,56),(0x10f533933f5e9be50f99,39,43),(0x28a7d07023636b066ae8d,39,49),(0x11a12f226808fa085038,39,54),(0x316c5d7de8e020f2fce54,40,41),(0x632761ac2db4cb94a3e,41,43),(0x20d55c9acd67291884cc,41,54),(0x122cbe404137bc61c956c,41,56),(0x35a81a2a9c1faaac4677,42,43),(0x309424f82ba7c03459ed,42,51),(0x827ff22f0e4dfed17ce7,42,56),(0x1e1c33a74cb40507962e,43,48),(0x1fd95226b09f019d659ae,43,51),(0x30df4874d23cb9ba857fa,43,52),(0x220d5d7d1ae3e071fbfe,43,53)]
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
theorem conclusion : AffineWireTree.Solves t2932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2932

namespace W113Vega13.C04.N2933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4465e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x36ca9,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,4673,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,54332,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,67784,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,6407,0x100100121100,[.raw 2 0x37df75f 10 0x130020136020c020a06]⟩,⟨2,89558,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5370a22021d04160215020e0a0c0f0f013402]⟩,⟨2,0x239e0,0x111001020011,[.raw 2 0x357dff5 12 0x13802013701340131020c08]⟩,⟨2,33492,0x1111001020011,[.raw 2 0x157dff5 12 0x138020c0401370134013106]⟩,⟨2,93283,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2933.length) := [(3374,0,0),(7920,0,1),(8213,0,2),(7057,0,3),(7073,0,4),(7062,0,5),(6955,0,6),(6996,0,7),(6946,0,8),(6962,0,9),(6984,0,10),(6943,0,11),(0xc87c9,0,12),(0x6c2026,0,34),(0x20a5e7,0,36),(0x39ea6b,0,45),(0x432e40,0,50),(0x4ef6a,0,52),(3791,1,1),(6429,1,2),(6923,1,3),(6881,1,4),(6670,1,5),(7541,1,6),(7192,1,7),(7484,1,8),(7534,1,9),(7236,1,10),(7361,1,11),(7201,1,12),(0x76607,1,49),(3066,2,2),(7306,2,3),(7318,2,4),(8001,2,5),(7122,2,6),(7553,2,7),(7099,2,8),(7111,2,9),(7511,2,10),(7384,2,11),(7422,2,12),(3669,3,3),(7350,3,4),(7471,3,5),(7130,3,6),(7271,3,7),(7170,3,8),(7104,3,9),(7254,3,10),(7204,3,11),(7274,3,12),(3681,4,4),(7499,4,5),(7128,4,6),(7287,4,7),(7150,4,8),(7110,4,9),(7260,4,10),(7208,4,11),(7280,4,12),(4302,5,5),(6461,5,6),(7362,5,7),(6459,5,8),(6473,5,9),(7261,5,10),(6949,5,11),(7216,5,12),(3784,6,6),(7069,6,7),(7568,6,8),(7590,6,9),(7135,6,10),(7300,6,11),(7196,6,12),(3607,7,7),(7078,7,8),(7086,7,9),(7200,7,10),(7149,7,11),(7180,7,12),(3789,8,8),(7576,8,9),(7130,8,10),(7294,8,11),(7195,8,12),(3795,9,9),(7141,9,10),(7312,9,11),(7192,9,12),(3601,10,10),(7149,10,11),(7163,10,12),(0x9b9df,10,14),(0x20b18,10,18),(0x1e9870,10,22),(20217,10,43),(0x26930,10,45),(0x3e883c,10,50),(0xabab5,10,53),(3595,11,11),(7186,11,12),(3602,12,12),(37064,12,18),(0x7f387,12,33),(0x3b23e2,12,35),(67792,12,43),(0x6e76f,12,56),(0x9f2d4,13,36),(0x56b5a,13,49),(0xa5714,14,36),(0x678e6,15,36),(60974,16,49),(0x21615,19,49),(4008,21,50),(59194,22,32),(0x51676,22,47),(0x2b61a,22,51),(0x3d551,22,54),(0x40325,22,55),(0x363cc,25,49),(0x12634f,28,36),(0x120cb0,29,35),(0xb266a,29,36),(9103,29,45),(49578,29,54),(0x853a1,29,56),(0x941ef,32,45),(0x1caea,32,47),(0x5a2ee,32,51),(40161,32,52),(0xb4a82,33,36),(0x985c3,34,40),(62812,34,43),(83111,34,49),(0x4452e,34,54),(0x3b28ec,35,48),(0x7abf8,35,49),(0x3fda2,35,55),(68786,36,42),(0x197851,36,48),(0x1fadcc,36,49),(0x13083f,36,50),(0x2e3fa4,36,55),(0x195442,36,56),(1558,38,43),(3897,42,43),(6713,42,51),(1077,43,43),(40924,43,45),(6424,43,48),(0x1c343,43,50),(5351,43,55),(0x947bd,44,49),(0x21437,45,46),(0x96c9c,45,55),(0xdd56f,45,56),(50540,46,50),(0x647f7,47,48),(2586,48,51),(0x3dd88,49,50),(4832,49,52),(0xf81ca,49,53),(0xa5abd,51,55),(0x9dbbf,53,54),(1914,54,54),(0x621b8,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35884,![4,4,-4,0,2,1,-3,-2,0,0,0,0,0]),(0x1cc67,![2,0,-2,-4,1,0,2,4,-1,-1,1,-3,0]),(1161,![2,-15,17,6,7,40,-21,5,-21,-21,2,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t2933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2933

namespace W113Vega13.C04.N2935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5897f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x2c061,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,88466,0x120111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,0x190be,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,11926,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x3d2fd,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,3197,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2935.length) := [(12504,0,0),(25249,0,1),(25116,0,2),(0x5473f1,0,3),(25332,0,4),(25074,0,5),(24861,0,6),(24899,0,7),(24940,0,8),(24950,0,9),(24968,0,10),(25014,0,11),(25058,0,12),(55991,0,29),(0x1e65db,0,34),(0x93f8fb,0,35),(0x1066285,0,36),(0x3e0526,0,45),(0x220b8e,0,50),(0x14cae8,0,51),(0x43ed0f,0,54),(12855,1,1),(25278,1,2),(24851,1,3),(24969,1,4),(25020,1,5),(24945,1,6),(25023,1,7),(24867,1,8),(24960,1,9),(25215,1,10),(25079,1,11),(25120,1,12),(12789,2,2),(24593,2,3),(24208,2,4),(24832,2,5),(25664,2,6),(25291,2,7),(25109,2,8),(25157,2,9),(25227,2,10),(25060,2,11),(25014,2,12),(13125,3,3),(25669,3,4),(24797,3,5),(25863,3,6),(24740,3,7),(24592,3,8),(24562,3,9),(25128,3,10),(25517,3,11),(25375,3,12),(13069,4,4),(25383,4,5),(24491,4,6),(24836,4,7),(24950,4,8),(24907,4,9),(25127,4,10),(25264,4,11),(25295,4,12),(12703,5,5),(24287,5,6),(25124,5,7),(25316,5,8),(25289,5,9),(25028,5,10),(24909,5,11),(25000,5,12),(13388,6,6),(24877,6,7),(24594,6,8),(24574,6,9),(24952,6,10),(25349,6,11),(25134,6,12),(12566,7,7),(25279,7,8),(25268,7,9),(24948,7,10),(24906,7,11),(24890,7,12),(12713,8,8),(25389,8,9),(24995,8,10),(24829,8,11),(24932,8,12),(12701,9,9),(24975,9,10),(24800,9,11),(24930,9,12),(12480,10,10),(25005,10,11),(0x1fd9f7,10,12),(0x8f446,10,25),(0x3bb004,10,34),(0x3f3ffd,10,36),(0x9e9d1,10,45),(0x2bec1c,10,47),(0x1c5dd5,10,52),(5529,10,53),(12594,11,11),(25147,11,12),(12190,11,43),(12529,12,12),(66831,12,33),(0x102913,12,50),(0x153709,13,36),(38375,13,49),(0x50938,14,36),(2958,14,43),(0x63eda,14,49),(0x4f33b,14,54),(8744,15,43),(0xb3ee2,15,49),(22105,16,43),(1274,18,43),(0x3a2b1,18,54),(0x358b4,21,49),(8687,22,32),(478,22,43),(65007,22,49),(0x2625a,23,54),(0x1aa68f,24,36),(15518,24,50),(0xaaba3,24,51),(0x88354,24,54),(0x26f4c,26,49),(35372,29,29),(0xca57b,29,34),(0x356c4,29,36),(0x7bd54,29,40),(0x33d5c,29,48),(0xb7154,29,50),(28801,29,55),(11024,30,43),(7387,31,43),(0xa6a57,32,34),(0x15cd71,32,36),(0x146ca3,32,45),(21011,32,49),(0x86377,32,51),(0xcf62b,32,54),(0xe4592,34,48),(0x1b0710,34,55),(0x1b7801,35,48),(0x45e0cd,35,55),(0x199045,36,36),(0xd4ed6,36,50),(0x592e55,36,55),(0x9356e,40,50),(0x40d89,40,51),(2244,42,43),(12400,43,48),(15678,43,50),(16037,43,53),(60651,43,54),(0x1e8a6b,44,49),(0x9689c,45,49),(0x51967,45,55),(0x34acb,46,49),(0x13d850,47,48),(0x2e4c9,49,49),(0x1f4b12,49,55),(0xafe33,50,54),(0x7470f,51,55),(0x4b4c4,53,54),(0x71f40,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1050,![9,21,-17,23,40,5,-25,-17,-16,-16,0,6,6]),(533,![0,0,6,27,-4,-18,40,-8,-16,-16,0,11,5]),(1560,![4,1,-1,1,-3,-2,-1,-4,2,2,0,4,-3])]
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
theorem conclusion : AffineWireTree.Solves t2935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2935

namespace W113Vega13.C04.N2936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4ecfc,0x200100111100,[.raw 2 0x3fdf55f 29 0x130020f3705350a320531052d0a250a2402190217020e040d0a0c2819]⟩,⟨2,74421,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2d28a,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf3705350a320531052d0a250a2402190217020e040d0a0c2819013002]⟩,⟨2,0x1a5e9,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,23443,0x2110111100,[.raw 2 0x3fd755f 17 0xa3305320a2e0a22021d08180f0d013702]⟩,⟨2,76950,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x20b0c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012f02]⟩,⟨2,23528,0x1001010110120,[.raw 2 0x1f775df 27 0xd2b0729012602ac230a1a78183c0d02c50f013701330132022408]⟩,⟨2,51966,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2936.length) := [(10839,0,0),(21611,0,1),(21735,0,2),(0x6a9299,0,3),(21614,0,4),(21672,0,5),(21786,0,6),(21783,0,7),(21735,0,8),(21778,0,9),(21690,0,10),(21652,0,11),(21671,0,12),(0x9db6e9,0,34),(0xb0fd77,0,36),(0x264f84,0,45),(0x195f48,0,50),(0x2001a9,0,51),(0x54a911,0,55),(10506,1,1),(22188,1,2),(22140,1,3),(21187,1,4),(22392,1,5),(21842,1,6),(21086,1,7),(21927,1,8),(21810,1,9),(21687,1,10),(22005,1,11),(21022,1,12),(10569,2,2),(21650,2,3),(22385,2,4),(21468,2,5),(21372,2,6),(21818,2,7),(21617,2,8),(21492,2,9),(21763,2,10),(21559,2,11),(22316,2,12),(10375,3,3),(21335,3,4),(20728,3,5),(21904,3,6),(22818,3,7),(22117,3,8),(22146,3,9),(21843,3,10),(21163,3,11),(22298,3,12),(10303,4,4),(21603,4,5),(22198,4,6),(22000,4,7),(22220,4,8),(22238,4,9),(21746,4,10),(21651,4,11),(21208,4,12),(0x503ac6,4,34),(0x1af832,4,36),(10298,5,5),(21784,5,6),(22840,5,7),(22003,5,8),(22018,5,9),(21821,5,10),(21113,5,11),(22500,5,12),(10763,6,6),(21535,6,7),(21407,6,8),(21460,6,9),(21651,6,10),(21763,6,11),(21839,6,12),(10172,7,7),(21136,7,8),(21172,7,9),(21503,7,10),(22408,7,11),(20854,7,12),(10602,8,8),(21254,8,9),(21543,8,10),(21889,8,11),(21548,8,12),(10655,9,9),(21580,9,10),(21924,9,11),(21582,9,12),(10816,10,10),(21766,10,11),(21619,10,12),(0x2f483,10,22),(0x3ef3a,10,23),(0x1d7d6,10,24),(0x9649e,10,35),(0x7f4785,10,36),(0x284656,10,40),(0x6f309c,10,50),(0xc0132,10,51),(0x195f65,10,54),(10668,11,11),(22148,11,12),(10408,12,12),(0x1058ed,12,49),(37108,13,29),(0xb5f40,13,49),(0x65b40,14,36),(13098,14,43),(0x766cd,14,49),(0x8acfb,15,36),(12758,16,43),(47553,16,49),(2193,19,43),(10985,20,49),(2777,21,43),(0x97923,22,24),(21081,22,32),(601,22,43),(40245,22,49),(0x19515f,24,36),(28866,24,45),(0x19a3b,24,50),(0xc35ea,24,51),(0xbfa39,24,55),(0x270d0,25,29),(0x5e02b,25,49),(0xa8ed5,26,36),(0x51b24,27,36),(0x9ff5a,28,36),(619,28,43),(0x80da1,29,45),(0x2667c,29,50),(0x4456d,29,51),(49131,29,53),(0x4c8ee,29,55),(3688,30,43),(33514,31,43),(0x2992b,31,49),(0x73ad0,32,34),(0x7d736,32,45),(13002,32,50),(0xcdfb4,32,51),(0x200ba,32,54),(0x6d1b7,32,55),(0x2fcc6,33,36),(3879,33,43),(0x1900c,34,43),(55473,35,43),(0x80de5,36,46),(0xc88bd,36,50),(0x1218dc,40,50),(71589,43,54),(8192,43,55),(0xe9a00,45,49),(17116,48,50),(67053,48,51),(0x187c05,49,53),(58312,49,55),(0x3eb3d,50,50),(0x819f3,50,54),(0x4c0ed,51,54),(0x19ebf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(902,![3,24,-24,9,40,-2,-18,-8,-20,-20,-3,0,18]),(80750,![1,0,0,1,-2,-4,0,-3,1,1,-3,4,3]),(1299,![1,-17,12,31,2,34,-4,-40,-14,-14,-6,19,-28]),(31669,![1,-1,1,0,-2,2,2,0,-2,-2,1,-1,4]),(120,![11,-7,14,0,-20,16,15,1,-22,-22,10,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t2936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2936

namespace W113Vega13.C04.N2941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b782,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x44612,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,94873,0x1210010000111,[.raw 2 0x1df7fd5 30 0x1360201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,15376,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602012f02]⟩,⟨2,78988,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,29863,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x18eb2,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201320130012c06]⟩,⟨2,37595,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,83911,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,16719,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,16942,0x1011010001211,[.raw 2 0x1d77f75 10 0x1310201320130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2941.length) := [(3479,0,0),(7479,0,1),(7774,0,2),(7919,0,3),(7555,0,4),(7479,0,5),(7973,0,6),(7634,0,7),(8045,0,8),(7035,0,9),(7083,0,10),(7123,0,11),(7509,0,12),(3979,1,1),(8237,1,2),(7176,1,3),(6966,1,4),(7576,1,5),(7988,1,6),(7695,1,7),(7626,1,8),(7200,1,9),(7438,1,10),(7462,1,11),(7660,1,12),(4146,2,2),(6703,2,3),(6487,2,4),(7443,2,5),(7537,2,6),(7586,2,7),(7302,2,8),(7848,2,9),(7711,2,10),(7711,2,11),(7611,2,12),(4027,3,3),(8062,3,4),(7146,3,5),(8082,3,6),(7541,3,7),(6793,3,8),(7617,3,9),(6782,3,10),(7760,3,11),(9390,3,12),(0x351643,3,54),(4387,4,4),(7638,4,5),(8467,4,6),(8729,4,7),(7061,4,8),(6978,4,9),(0xdb98a,4,10),(6896,4,11),(8254,4,12),(0x99001,4,34),(0x6629e,4,36),(0x423a0,4,50),(3934,5,5),(7484,5,6),(8421,5,7),(7488,5,8),(7684,5,9),(8149,5,10),(6956,5,11),(6578,5,12),(3493,6,6),(6657,6,7),(6654,6,8),(7248,6,9),(7375,6,10),(8118,6,11),(7856,6,12),(4021,7,7),(7348,7,8),(7074,7,9),(0x85e1f1,7,10),(7239,7,11),(5571,7,12),(0x6da9e,7,50),(3646,8,8),(8771,8,9),(7932,8,10),(7904,8,11),(7549,8,12),(3865,9,9),(7544,9,10),(7578,9,11),(6757,9,12),(3932,10,10),(6490,10,11),(6564,10,12),(0x53942,10,26),(0x1ac021,10,34),(0x843426,10,36),(0x25c468,10,40),(0x3fbc46,10,44),(0x1f9b4e,10,45),(0x3df5d4,10,48),(0x6335be,10,49),(0x553f20,10,51),(3745,11,11),(8686,11,12),(0x29b0a,11,43),(4369,12,12),(40109,14,43),(10382,15,43),(12549,16,43),(37828,22,24),(0xa03d1,22,40),(75830,24,25),(97645,24,35),(0x144e4e,24,36),(17850,24,43),(0x41d3e,24,45),(0xacb37,24,49),(85303,24,50),(0x509c6,24,53),(79911,25,25),(0x18f380,25,36),(0xc5046,25,49),(0x4ae66,25,50),(32004,25,54),(2440,28,29),(73499,28,40),(96458,29,29),(0x1c634,29,34),(0x813a5,29,35),(0x84429,29,36),(0x7a06e,29,40),(98279,29,44),(0x45aeb,29,45),(0x92ee4,29,48),(0xe8d5e,32,34),(0x4f8ff,32,53),(0x9233c,34,40),(43117,34,43),(94094,34,46),(0xd4ffa,34,54),(0x52527,36,36),(0x31a5f7,36,40),(0x41ada,36,46),(0x28a473,36,49),(0x1bdcf6,36,50),(0x6673ab,36,54),(0x18c50e,40,45),(0x128b93,40,50),(0x246bcc,40,53),(0x406cb,40,54),(3324,41,43),(221,42,43),(535,43,43),(65160,43,50),(66186,43,51),(0x265e4,43,53),(45820,43,54),(0x219ea,45,50),(0x21ae40,45,54),(0x7bca8,49,49),(0x9d42c,49,51),(0x1215a3,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29,![3,-9,7,-1,-40,-1,4,-22,13,18,-15,20,10]),(393,![3,7,-2,28,18,-17,19,-18,-20,-21,-26,10,40]),(688,![18,6,-2,15,21,2,-33,-40,-8,4,21,34,-19]),(413,![6,15,-7,15,-11,-40,34,4,-4,11,28,4,-19]),(3072,![25,13,-11,-29,-5,-5,-13,14,-40,30,4,2,26]),(1078,![1,-3,1,9,-16,-21,-10,-40,17,17,-11,26,23]),(73584,![0,1,-1,1,-1,-3,4,0,0,0,1,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t2941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2941

namespace W113Vega13.C04.N2943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x491cd,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x27dca,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340132012e06013602]⟩,⟨2,93859,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1320131013006012c02]⟩,⟨2,32454,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,22212,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1340133013206012802]⟩,⟨2,65902,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,83657,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340132012c06]⟩,⟨2,0x2ded9,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,51052,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201320130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2943.length) := [(22106,0,0),(44918,0,1),(44911,0,2),(44448,0,3),(44496,0,4),(44245,0,5),(44228,0,6),(44275,0,7),(44224,0,8),(44249,0,9),(44157,0,10),(44126,0,11),(44292,0,12),(0x1eb83,0,13),(0x628e4,0,14),(0x6c90e,0,25),(0xd14d4,0,53),(21816,1,1),(43708,1,2),(43911,1,3),(43850,1,4),(45022,1,5),(44932,1,6),(44943,1,7),(44973,1,8),(44911,1,9),(45107,1,10),(44918,1,11),(44704,1,12),(21759,2,2),(44111,2,3),(44136,2,4),(44795,2,5),(44949,2,6),(44789,2,7),(44865,2,8),(44803,2,9),(44935,2,10),(45097,2,11),(45092,2,12),(22298,3,3),(44599,3,4),(44598,3,5),(44502,3,6),(44746,3,7),(44602,3,8),(44528,3,9),(44426,3,10),(44190,3,11),(44575,3,12),(0x39dab7,3,55),(22253,4,4),(44680,4,5),(44480,4,6),(44717,4,7),(44636,4,8),(44580,4,9),(44605,4,10),(44285,4,11),(44252,4,12),(0xebf88,4,22),(0x225d9,4,29),(0xca813,4,34),(0x3f14b7,4,36),(0x213538,4,45),(22029,5,5),(44238,5,6),(44109,5,7),(44122,5,8),(44189,5,9),(44090,5,10),(44360,5,11),(44456,5,12),(22104,6,6),(44169,6,7),(44207,6,8),(44244,6,9),(44234,6,10),(44259,6,11),(44158,6,12),(21918,7,7),(44105,7,8),(44213,7,9),(44358,7,10),(44690,7,11),(44061,7,12),(0xd5602,7,36),(0xc5fc1,7,49),(0x1b76c3,7,55),(22085,8,8),(44180,8,9),(44127,8,10),(44326,8,11),(44340,8,12),(22117,9,9),(44151,9,10),(44280,9,11),(44396,9,12),(21943,10,10),(43977,10,11),(44691,10,12),(0x1dbc8c,10,51),(21808,11,11),(44459,11,12),(21735,12,12),(0x299f6,12,43),(0x52f5d,13,36),(0x50e2f,14,36),(0x24762,14,40),(14832,14,43),(0x62cd9,15,36),(22464,15,43),(0x188f1,16,49),(66484,18,49),(0x797e9,21,36),(0x23204,21,49),(25435,22,24),(18564,23,49),(0x5bed2,23,55),(0x32439,24,35),(9211,24,43),(0x41e4c,24,52),(0x68b4c,24,53),(0x246d0,24,55),(0x772e5,25,34),(0x5dc94,26,36),(0x40c0e,27,36),(0x6c855,28,48),(62577,28,49),(88241,29,29),(0x97bcf,29,34),(98926,29,45),(0x7b412,29,48),(0x50c5b,29,51),(0x2268c,29,53),(0x37258,29,54),(49966,30,36),(0x46984,31,36),(74295,31,49),(0x48de4,31,55),(0x130c7b,34,40),(34060,34,43),(0x5d04e,34,46),(0x114b76,34,51),(0x2e9ed0,34,55),(0x85a28,35,49),(0x1b7373,35,51),(0x1abcc0,36,46),(0x7df35,37,49),(0xe8625,40,51),(3224,42,43),(8204,42,49),(2750,42,54),(913,43,43),(35928,43,48),(20557,43,50),(11560,43,51),(0x22eac,43,53),(6325,43,55),(0x1c6822,44,49),(99852,44,51),(0x9eb6d,45,46),(0x6c750,45,51),(0x2fb9a,46,49),(0x13eca9,46,53),(56205,48,53),(0x570c3,48,55),(0x61ddb,49,52),(93206,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72030,![0,2,-3,-1,4,0,-3,3,0,-1,1,-1,-2]),(1410,![1,-17,19,-15,-32,25,-1,19,17,13,23,-19,-40]),(6284,![1,0,0,2,1,0,-1,-3,0,0,3,4,-3]),(1882,![7,-4,-4,19,6,-2,-5,-32,-4,1,25,40,-35])]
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
theorem conclusion : AffineWireTree.Solves t2943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2943

namespace W113Vega13.C04.N2945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2320f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,91592,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x1b550,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x2490f,0x1010210101100,[.raw 2 0x1df775f 28 0x1380241371930032b322406212e1d10180a17061314120a0d019b17]⟩,⟨2,85471,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1f6bf,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x19aae,0x2110010001110,[.raw 2 0x35f7f57 8 0x135020132020004]⟩,⟨2,47627,0x100100111201,[.raw 2 0x37df57d 12 0x13002000401330132013106]⟩,⟨2,15864,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,53456,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201320130012c06]⟩,⟨2,20543,0x101021010011,[.raw 2 0x377ddf5 8 0x137020404013802]⟩,⟨2,7024,0x1011010001121,[.raw 2 0x1d77f5d 30 0x1310205370f361e351e3241303c2d022b01d2246e23161d14190e126919]⟩,⟨2,38973,0x101201010011,[.raw 2 0x377ddf5 28 0x41371930032b322406212e1d10180a17061314120a0d019b17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2945.length) := [(15146,0,0),(30243,0,1),(30234,0,2),(0x1572e7,0,3),(30524,0,4),(30326,0,5),(30355,0,6),(30317,0,7),(30313,0,8),(30322,0,9),(30329,0,10),(30345,0,11),(30292,0,12),(0x29021,0,23),(0xa025a,0,25),(0x43c68,0,30),(0x193a0,0,31),(0x667b9,0,40),(26280,0,52),(15616,1,1),(31661,1,2),(29741,1,3),(29178,1,4),(30060,1,5),(30555,1,6),(29683,1,7),(30399,1,8),(30284,1,9),(30048,1,10),(30552,1,11),(30522,1,12),(15667,2,2),(29374,2,3),(29958,2,4),(30359,2,5),(29819,2,6),(30591,2,7),(30229,2,8),(30135,2,9),(30485,2,10),(30026,2,11),(29842,2,12),(15023,3,3),(31290,3,4),(30689,3,5),(30739,3,6),(31493,3,7),(30237,3,8),(30217,3,9),(30369,3,10),(29640,3,11),(30988,3,12),(31204,3,32),(14872,4,4),(30179,4,5),(31041,4,6),(29426,4,7),(30701,4,8),(30756,4,9),(30180,4,10),(31232,4,11),(31009,4,12),(0x242ae4,4,35),(0x4d38d,4,53),(0x17c20a,4,56),(15109,5,5),(30593,5,6),(29997,5,7),(30371,5,8),(30386,5,9),(30134,5,10),(30523,5,11),(30628,5,12),(14540,6,6),(30580,6,7),(30390,6,8),(30488,6,9),(31151,6,10),(30595,6,11),(28769,6,12),(14488,7,7),(30661,7,8),(30741,7,9),(30245,7,10),(31468,7,11),(30457,7,12),(15087,8,8),(30200,8,9),(30229,8,10),(29965,8,11),(30482,8,12),(15111,9,9),(30240,9,10),(29946,9,11),(30570,9,12),(14902,10,10),(30098,10,11),(31314,10,12),(80065,10,29),(0x281736,10,36),(0x371459,10,46),(0x201777,10,48),(0x28a06b,10,51),(0x449f87,10,54),(14604,11,11),(30841,11,12),(14212,12,12),(0xae1a0,12,53),(0x91fac,13,36),(0x488d7,13,49),(17995,14,43),(0x37921,15,49),(23857,16,43),(13678,17,43),(6023,19,43),(0x42b43,23,50),(0x10956a,24,35),(0x151a86,24,36),(8071,24,43),(0x454d6,24,49),(11647,24,50),(83870,24,53),(0x28148,24,56),(9155,25,25),(0x1895a,25,36),(11906,25,43),(0x1b55a,27,49),(2361,28,49),(0x31934,29,29),(14837,29,32),(0xa9f24,29,48),(49739,29,49),(0x508ae,29,54),(74851,31,49),(0x33af8,32,34),(0x791dd,32,48),(0x35dfa,32,53),(0x72624,32,54),(0x969b8,32,55),(0x51baf,33,34),(0x94a0c,33,52),(0x196053,35,36),(11269,36,43),(0x2a9ffc,36,46),(0x1e4d52,36,50),(0x165a7e,36,56),(36156,38,49),(1681,42,43),(75,43,43),(9565,43,45),(3454,43,55),(0x15e826,44,49),(0xd19d1,45,46),(0xbadfa,45,49),(76988,45,51),(0x73074,46,56),(0x25670,48,50),(0x88e9f,48,53),(96132,49,49),(0xe8169,49,56),(0xc17ed,50,53),(0x108580,50,54),(0xe483e,50,55),(0x3a299,51,51),(0x51fb3,54,56),(0xad558,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(607,![0,16,-18,-12,35,14,-36,34,-4,-4,23,-15,-40]),(7,![0,4,-2,-32,17,3,27,35,-12,-15,-18,-40,40])]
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
theorem conclusion : AffineWireTree.Solves t2945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2945

namespace W113Vega13.C04.N2946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,53674,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1ffb8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x38c53,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x21e8f,0x1001010101120,[.raw 2 0x1f7775f 39 0x1af371936019635323219307d2f062b0127642401962332223c18501602c51b01380224020a06]⟩,⟨2,0x3006f,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,1715,0x1011010100120,[.raw 2 0x1d777df 18 0x13301320131022208013801360134022408]⟩,⟨2,0x1c8aa,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x1cabb,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,5462,0x101001010021,[.raw 2 0x377ddfd 17 0x138020535142402200219021604140f0d]⟩,⟨2,5663,0x100101011021,[.raw 2 0x37ddd7d 18 0x13801360134022408013301320131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2946.length) := [(19457,0,0),(38371,0,1),(38158,0,2),(37771,0,3),(38127,0,4),(38067,0,5),(38670,0,6),(38406,0,7),(38109,0,8),(38170,0,9),(38524,0,10),(38570,0,11),(38284,0,12),(95947,0,22),(0x1f370c,0,44),(0x9d520,0,45),(0x1a0bd,0,49),(0x108d3d,0,50),(0x15f9b5,0,55),(19002,1,1),(37921,1,2),(38530,1,3),(38635,1,4),(37740,1,5),(38374,1,6),(38353,1,7),(38333,1,8),(38223,1,9),(37931,1,10),(38146,1,11),(38511,1,12),(19072,2,2),(39129,2,3),(39151,2,4),(38429,2,5),(37936,2,6),(37892,2,7),(38042,2,8),(37927,2,9),(38545,2,10),(38196,2,11),(37562,2,12),(19393,3,3),(38144,3,4),(39100,3,5),(37597,3,6),(37391,3,7),(38119,3,8),(38146,3,9),(38766,3,10),(38363,3,11),(37053,3,12),(18632,4,4),(38510,4,5),(38099,4,6),(37552,4,7),(38452,4,8),(38482,4,9),(38438,4,10),(38535,4,11),(37550,4,12),(0x375fe5,4,34),(0x15a32f,4,36),(19778,5,5),(38210,5,6),(37708,5,7),(37982,5,8),(37984,5,9),(39039,5,10),(38260,5,11),(37462,5,12),(19267,6,6),(38926,6,7),(38374,6,8),(38417,6,9),(38643,6,10),(38073,6,11),(37966,6,12),(19611,7,7),(38584,7,8),(38636,7,9),(37633,7,10),(37827,7,11),(39494,7,12),(19089,8,8),(38198,8,9),(37709,8,10),(38161,8,11),(39303,8,12),(19128,9,9),(37760,9,10),(38181,9,11),(39353,9,12),(19356,10,10),(38534,10,11),(38143,10,12),(0x1c6c9,10,24),(53570,10,27),(0x2f6d8,10,34),(0x2e1a30,10,36),(0x10dc79,10,40),(0x2ea69b,10,45),(0x104c74,10,48),(0x122222,10,51),(0x226289,10,55),(19513,11,11),(38063,11,12),(19107,12,12),(0x5cf02e,12,49),(0x8f4ce,14,36),(18813,14,43),(0x1846a5,15,36),(53787,17,36),(0x90ad0,21,36),(0x77cbc,22,24),(0x2cac1,22,32),(0x62ea8,22,35),(0x43ee0,23,50),(0x2ee7c,24,29),(65761,24,34),(0x656a6,24,35),(0x1973b,24,45),(0x90591,24,53),(35704,24,54),(0x1ec7f,25,34),(18693,25,50),(0xcb7e1,26,36),(0x1c03a,28,51),(0x22715,29,29),(32552,29,51),(0x26de0,32,34),(0x48c37,32,36),(8146,32,43),(0x26bc9,32,45),(0x51951,33,36),(72977,34,43),(29381,34,50),(18791,34,54),(55226,35,43),(0x36f550,35,49),(0x1d020,36,43),(0x4b9212,36,49),(0xcc9ac,36,52),(0x1ed0c,36,53),(16568,37,43),(0x33daf,40,50),(1653,42,43),(5089,43,45),(47142,43,50),(3505,43,51),(97963,43,53),(35392,43,55),(0x26e5fa,44,49),(0xcba24,45,46),(0x10c96b,46,49),(0x5f5ea,48,53),(0x16e85b,49,49),(75418,49,52),(0x487b0,49,55),(0x60f77,49,56),(0x22dcf,50,52),(0x9d5a1,50,55),(0xbecc2,50,56),(0x1f357,53,53),(0x477e7,53,54),(0x22df55,53,56),(0x6ef36,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1053,![2,-11,16,4,-40,7,20,-21,8,8,-8,9,14]),(110,![1,0,-6,-15,-21,0,-14,9,26,26,18,2,-40]),(386,![2,3,-3,4,10,-27,-25,-23,8,8,-11,40,5]),(1325,![3,17,-14,-38,-15,-40,8,38,15,15,-28,-14,36]),(793,![40,11,5,-21,-2,-14,23,-3,-17,-17,18,18,-12])]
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
theorem conclusion : AffineWireTree.Solves t2946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2946

namespace W113Vega13.C04.N2948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,62713,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340132013006]⟩,⟨2,0x36a2d,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340132012c06]⟩,⟨2,97542,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x1b887,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,54089,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,97192,0x1210010001111,[.raw 2 0x1df7f55 15 0x13402013501320130012d020b020b]⟩,⟨2,92455,0x1110010001112,[.raw 2 0x15f7f57 6 0x13402013502]⟩,⟨2,65944,0x1110210001110,[.raw 2 0x15f7f57 16 0x134013201310130012d02240c013502]⟩,⟨2,0x1fafc,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340132012c06013002]⟩,⟨2,31251,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,20794,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,11669,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2948.length) := [(10336,0,0),(20169,0,1),(20181,0,2),(20724,0,3),(20876,0,4),(20418,0,5),(20586,0,6),(20534,0,7),(20627,0,8),(20551,0,9),(20543,0,10),(20584,0,11),(20450,0,12),(10536,1,1),(21266,1,2),(19841,1,3),(19101,1,4),(20357,1,5),(20887,1,6),(20943,1,7),(20830,1,8),(20920,1,9),(20896,1,10),(20889,1,11),(20661,1,12),(10541,2,2),(19905,2,3),(19478,2,4),(20919,2,5),(20535,2,6),(20974,2,7),(20488,2,8),(20636,2,9),(20796,2,10),(20609,2,11),(20884,2,12),(10553,3,3),(21151,3,4),(21344,3,5),(20352,3,6),(20239,3,7),(20235,3,8),(20479,3,9),(0x63c7bb,3,10),(20404,3,11),(21007,3,12),(10465,4,4),(20882,4,5),(20862,4,6),(20446,4,7),(20805,4,8),(20900,4,9),(20632,4,10),(20868,4,11),(20856,4,12),(0xfe23a,4,34),(0xf3aa8,4,45),(10902,5,5),(19896,5,6),(19541,5,7),(19661,5,8),(20235,5,9),(19828,5,10),(20070,5,11),(21197,5,12),(10262,6,6),(20664,6,7),(20678,6,8),(20362,6,9),(20563,6,10),(20452,6,11),(20026,6,12),(10275,7,7),(20775,7,8),(20491,7,9),(0x1dbb8a,7,10),(20552,7,11),(19898,7,12),(10433,8,8),(20458,8,9),(20674,8,10),(20541,8,11),(19877,8,12),(10140,9,9),(20421,9,10),(20323,9,11),(20229,9,12),(10242,10,10),(20486,10,11),(20042,10,12),(0x250fa,10,24),(0xa1077,10,25),(0x3336c0,10,35),(0x52a770,10,36),(0x1990a3,10,48),(0xc1382,10,51),(10193,11,11),(20142,11,12),(10421,12,12),(0xf8bd4,12,49),(0x366f9,12,53),(0x1350eb,12,54),(0x70685,13,36),(0x2c4a5,13,49),(85936,13,54),(0x50f83,14,49),(0x7760b,14,54),(11201,15,43),(14423,17,43),(1629,18,43),(29494,18,53),(0x5f2cb,22,24),(0x484f3,23,50),(28699,24,32),(0x794a9,24,35),(0x9b477,24,36),(0x26f11,24,49),(0x46fd8,24,50),(0xc9334,24,52),(0x1e055,24,53),(0x5f6b0,24,54),(52142,25,29),(0x81236,25,36),(0x7f0e4,25,49),(0x70941,29,35),(0x19655,29,36),(0x5ef07,29,45),(0x69605,29,53),(2860,32,43),(0xad25d,32,54),(0x12813c,33,34),(0x4e382,33,54),(0x27eadf,34,36),(0x14ea70,34,48),(0x1e1c1,34,51),(0x1b154f,34,53),(39524,35,43),(0x2786cf,36,36),(31802,36,43),(0x1287f1,36,45),(0x4f40d7,36,49),(1108,36,50),(0x12619d,36,53),(148,38,43),(1562,39,43),(0x877e6,40,50),(2656,42,43),(3012,43,48),(12175,43,50),(25551,43,51),(18574,43,52),(0x2ed3ba,44,49),(0xaa431,45,49),(0x13bb89,45,53),(0xcc7e0,48,50),(0xb7e68,48,54),(0x98c1c,49,49),(0x72cae,49,50),(0x8b3d2,50,53),(0x160580,52,54),(0x1658f2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(136,![1,21,-21,1,40,-2,-14,19,-6,-18,12,-17,-15]),(21395,![2,-1,1,-4,-2,2,-2,3,1,-1,2,0,-2]),(72611,![4,1,-2,-3,0,3,0,-1,-1,-1,-4,-3,4]),(539,![11,36,-34,-24,40,18,-23,38,-11,-30,5,-19,3]),(0x2cda2,![0,2,-2,0,2,-3,0,-2,0,1,-3,1,4]),(0x212de,![0,1,-1,-2,0,-4,1,2,2,1,1,1,-2]),(837,![3,7,-6,-19,-3,-40,15,21,23,5,15,9,-24])]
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
theorem conclusion : AffineWireTree.Solves t2948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2948

namespace W113Vega13.C04.N2952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3efa847a6be76e20b08,0x1210010001111,[.raw 2 0x1df7f55 36 0x1340219390a37323601aa35323301aa3202b13002982d02290a1d0a1b0a13401203ea1b]⟩,⟨2,0x162f0a6ea071502dc10,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013202]⟩,⟨2,0x52cbff5fd39ff4bb400,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x34c99b74faf16c9a634,0x1110210001110,[.raw 2 0x15f7f57 35 0x2933909b03404bf2f04bf2d0c2b0127012609b02401821d01f0180a10079d17013502]⟩,⟨2,0x778a6e3a93c991065c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xb316e44985855731ec,0x1110010200110,[.raw 2 0x15f7fd7 31 0x233964370a360a333232282d022b01aa230a192a10100f080d01cd19012802]⟩,⟨2,0x7979c99911a9c82c54,0x1110010201110,[.raw 2 0x15f7f57 33 0x4bf3402932f02932d0b2b012608fe230a200a1a01fa10640f0a0d099717013502]⟩,⟨2,0x2f668c1e1621ab536b0,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1360224040134012d012806]⟩,⟨2,0xf16c7a3992afad8e60,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012c02]⟩,⟨2,0x2b1c62b1025c6eecd74,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x27e35f58870f3149c5c,0x1002100110100,[.raw 2 0x1fdf5df 14 0x13801320130060134012d012806]⟩,⟨2,0x49e435a02fe16e0421c,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340132012c06]⟩,⟨2,0x50afc5bdd50e884084,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x70d633fce7673a464,0x1012010000111,[.raw 2 0x1df7fd5 30 0x1380201a030502f01a02d032b021e021d201c021a20172012021101f517]⟩,⟨2,0x18baf334fc9d7cb0394,0x1012010001111,[.raw 2 0x1df7f55 36 0x1310219390a37323601aa35323301aa3202b13002982d02290a1d0a1b0a13401203ea1b]⟩,⟨2,0xc64be1f9816c1865de4,0x110100200100,[.raw 2 0x35dffdf 25 0x13902052f0221041e041a0a19021702160212040d28032315]⟩,⟨2,0x60ed36d0fa3e6b31c14,0x1001011210011,[.raw 2 0x1f75df5 26 0x3290127022614210a1f1e1a66190a150a120298130139020304]⟩,⟨2,0xd391f0c24b4fa8d294,0x1001011211011,[.raw 2 0x1f75d75 25 0x52f0221041e041a0a19021702160212040d28032315013902]⟩,⟨2,0x1ce0e060c3dead91df0,0x1001020110100,[.raw 2 0x1f7f5df 12 0x136020134012d0128022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2952.length) := [(0x5fce16d71fd813bd0fc,3,38),(0x225f0910f44395902230,10,24),(0x4d18fb7adb2e51af190,13,50),(0x6c1d9ee4a04c7a5a004,13,55),(0x15dbfb0f1a6d4a17bbe6,15,57),(0x161e0f4da4ae39a49fc,16,43),(0xf74ce1a0413d14d280,17,43),(0x51a9abbb6af773875e0,18,18),(0x2c523f77614b8846f40,18,29),(0x5ec84b3bdda7ab22b4,18,43),(0xda137e683de5358a8f4,18,47),(0xa5973ae0fed8f249c4,19,43),(0x3f90e1d3836d293e568,22,24),(0x3516507c593da2a9c44,22,48),(0x77962f51783ca84c43c,22,51),(0x837859fe06f27099fe4,22,53),(0x9a500a64fcdafdcfb8c,22,54),(0x19eea783ab75a664370,23,25),(0x692a2d80f843c7c03060,23,36),(0x151b436d69a2ca8f2d0,23,43),(0x83a1379e34d4f2a7d18,24,34),(0xba6f3b1a905c1142388,24,36),(0x2a8267d2afb3a46478,24,43),(0x6b98c7f57e672d20920,24,55),(0x944220456a9076de7a8,24,56),(0x4b43be9c252252caeb2,24,57),(0x1fafabaa9b0f30917cc4,25,36),(0x28afe2e42d16cf45d118,25,40),(0xde558f5ff561fc32d0,25,43),(0xa6ec69db0d9b1920cc,25,50),(0x338625e73fb58d644a8,25,53),(0x37f24f09c196002a66d0,26,36),(0xad3e933a6c3fe2fa9a4,26,49),(0x577afdd4cb09ce40680,27,49),(0x302eff3c1563012d82,27,57),(0x616f2bb0e456cdb34b0,28,57),(0x35408b55300031bdbe8,29,29),(0x66323b493b655954d0,29,32),(0x50e31307fee4672ab40,29,33),(0x6f8c19d64b0fface518,29,48),(0x211f8a1822d2ebfd69b6,29,57),(0x7e2c23f9ce171e960ac,30,36),(0x8684e48dc098d889c9c,30,49),(0xda61bc9dfbba12fa348,30,56),(0x875b87c7dc6645cd6bc,31,36),(0x10f70398bad318116c38,31,45),(0x180201a03b08bb4cbb10,31,49),(0x77962f51783ca84c43c,31,51),(0x2050ddc18e9fac5e2672,31,57),(0x25d90e2e861eeb22c510,32,36),(0xb0d73769d1fcde89630,32,45),(0x678a864171b935f9082,32,57),(0x11f71f6e209bfcdc71f8,33,36),(0x2384d0faa32d4fd0adc,33,45),(0x1673a7ebbbf58a3256,36,38),(0x268703c5aa98af935b2,36,41),(0x621a90d881fbed8632,36,43),(0x454f12efdc9e4aed88,38,49),(0x131336ab0b2425ef923,38,57),(0x209c61b4630cb91e0,39,43),(0x40d04d3549224e6994,39,56),(0x7df7bcad3643973d248,40,40),(0x295f0b199fc4b1af90c,41,56),(0x29d8eb1c3f7b54f2ed6,43,50),(0x3b8dbd5151cd8b72998,43,51),(0x3c7c80ca2bb4e10932e,43,55),(0x3eb18b6c83f3fe39fe5a,45,53),(0x87ff1b2cec9699d412,45,56),(0x36456f3e641e7c50cbe8,47,48),(0xea648e6742f4e5306b2,47,54),(0x53fa53d1f47477cf361e,48,57),(0x20c12868b419566f408c,55,55),(0x1e68ef5ff0be023ebb8d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2952

namespace W113Vega13.C04.N2956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x227dc946d5ed6d2eb038ee,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x14365b3da2d58deecea93e8,0x1200010000111,[.raw 2 0x1ff7fd5 27 0x13b0201af2f01af2d062b01270a200a1d018c1c0a1a460f02f713]⟩,⟨2,0x2cd18a91fd4c35ce85ec20,0x2100010000111,[.raw 2 0x37f7fd5 8 0x13b02012f020a04]⟩,⟨2,0x51ec48c465779a04d9a3c,0x1100010000112,[.raw 2 0x17f7fd7 8 0x13b020128020a04]⟩,⟨2,0x118066f4e5c5e17fc4a8994,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x186bc55e6f23e5b7adc7008,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020306]⟩,⟨2,0x9c1e5fcc5d16c6e427d188,0x1012010000111,[.raw 2 0x1df7fd5 35 0x13802193902bb3001912f02bb2d012b7828141e0a1d1e1c0a1914184e120a1104971b]⟩,⟨2,0x9ddf27310dd33c07da91f8,0x110001001211,[.raw 2 0x35fdf75 28 0x13a020304193b1938323632353232022b0229141b32181e0f01c815]⟩,⟨2,0xae4840d41eb717d62be2f4,0x110101001210,[.raw 2 0x35ddf77 20 0x13a01310130012f012d02240c01370136012806]⟩,⟨2,0x2290b88f8418c0ef78445a0,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13c020f30052d052c0a28021f041c021b021a021908122315]⟩,⟨2,0x16e16c5f6b55a0db16b8ad0,0x1010010100120,[.raw 2 0x1df77df 33 0x13c024b3b5a395a304b2d032b4b2828240e1f4a1d08180e142c1201e60301f01b]⟩,⟨2,0x1568ac75216de20a3e9fe76,0x1010010101120,[.raw 2 0x1df775f 27 0x13c020304193b05391e30192d022b201d021b141702130a125515]⟩,⟨2,0x260a745811dbe3ef54cea2e,0x1100010000121,[.raw 2 0x17f7fdd 25 0x13b020f3c05390530052f052d0a280220061d021414030f15]⟩,⟨2,0x11e6f5b419c195d08be348a,0x110002000111,[.raw 2 0x35fffd5 21 0x13a0205390532052f052d021e02180417020f1411]⟩,⟨2,0x130929cef1b34cb4683426,0x100100111200,[.raw 2 0x37df57f 25 0x130021e3a19393c3805331932052f01260a1f02170a155515]⟩,⟨2,0x1c10c3750e5388fb6a39e80,0x110210000110,[.raw 2 0x35f7fd7 14 0x1380130012d0224080128020c04]⟩,⟨2,0x1470fc3204cd25f64e804e,0x1001011200011,[.raw 2 0x1f75ff5 31 0xa3c0f3b053a0532052f0f2d0f280a24021902170416021214190130020a04]⟩,⟨2,0x40cceb2a55349d33422782,0x100200111100,[.raw 2 0x37ff55f 23 0x13002053a14380a2f0f2d2824021d0417021602121413]⟩,⟨2,0x283285eaff0597ed12afac,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012c020304]⟩,⟨2,0x101c29755128c8096386226,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012c02]⟩,⟨2,0x9c2d60d3de0645f840a9d6,0x1001010110201,[.raw 2 0x1f775fd 20 0x1370136012806013a01310130012f012d02240c]⟩,⟨2,0x7873e608b98c4bbab87438,0x1001010110200,[.raw 2 0x1f775ff 25 0x136020f3a05310530052f0a24041f021d021402120a031415]⟩,⟨2,0x108bc97ede2897adabfe746,0x210100111100,[.raw 2 0x3ddf55f 23 0x130020a04143b053a0a2f0f2d021d0417021602121411]⟩,⟨2,0x519f7e95f2cad60e53efb0,0x101012000011,[.raw 2 0x3777ff5 20 0x13b012d012806013a0136012f0224020a02030c]⟩,⟨2,0x12a2d2cd1b9b156021d0,0x110100211100,[.raw 2 0x35dfd5f 31 0x130020a040a3c0f3b053a0532052f0f2d0f280a2402190217041602121419]⟩,⟨2,0x462446e7a82457d26ab0,0x1000110110200,[.raw 2 0x1fd75ff 36 0x13602240401d23a01d2314130018c2d032b4128021f201c021a1c121e11018c03029d19]⟩,⟨2,0x68bf9639552969933ed33e,0x101101011021,[.raw 2 0x375dd7d 33 0x4b3b5a395a304b2d032b4b2828240e1f4a1d08180e142c1201e60301f01b013c02]⟩,⟨2,0x9d686237c46c2393e8ba2,0x1001010111021,[.raw 2 0x1f7757d 18 0x139022204013a01380130012f012d02240c]⟩,⟨2,0x1e880c12507de5e8194aa4,0x110100100120,[.raw 2 0x35df7df 18 0x13a01380130012f012d022402220e013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2956.length) := [(0xa2fe0dadd8986bbbf9be0c,3,38),(0xdf3240b8dc643835dbb0a0,3,39),(0xbbbfeeb5a03c8893f69f96,12,43),(0x8d90ae8064f61cce5f9248,13,29),(0x12f63cbf874655ab5a6010,13,43),(0x26d39ae2092f8a6632d1eca,13,49),(0x2d2777bc9b75b311850d29e,13,57),(0x345a5d1f037674750db218,13,59),(0x8ca08aca265155b14101a8,15,43),(0x40fdbce3e93594d503bbbdc,15,60),(0x1acfb134f18a178209d4ec4,17,47),(0x22e765ec640d80a40d74720,17,48),(0x614885ef8a4e98bcdf8d7c,18,18),(0x55dfbb5a8815d8738d7b044,18,47),(0x478743c1c3bf7bb0e8ce588,18,50),(0x84e9a28c056c2cd8da093c8,18,59),(0x63eeff50f09939921c2b510,20,24),(0x15713c06a02167e9720ef26,20,51),(0x1b70033b9012f170925bd72,20,57),(0x230e7a59b354bd03b8411d2,21,45),(0x2df2d901585ac7a9654bd14,22,35),(0x349a36a539a4be4ac5353ca,22,60),(0x139d658ff1be213d6cd47ee,23,45),(0x21e099ed767607fa938a186,23,60),(0x61840a06429214187373b8,24,29),(0xaf2e4d97ea8bf11e3a2ac,24,45),(0x28f01ed7053fa30d463e54,25,50),(0x1c6bf68e1778c7c2d978e50,25,56),(0x13a9c7a0dd693371b0b117c,25,60),(0x24c18fcd3828fcfd77b7f82,26,59),(0x38bf6c3c4ed8d49b963a830,26,60),(0x24120b5044f630d505927ac,27,45),(0x5498b4b16a92faa4c5edf2a,28,48),(0x2c762b0369fdc430d45a346,28,58),(0x194b66c8ae71d298d8534b0,29,33),(0x2e88ffeea25692a8694b274,29,51),(0x2a0279071b8b3836544a2c,29,57),(0x5272836d3cc53d0f0ab40b0,30,60),(0xa2b0fea967f100e2cd360f0,31,36),(0x62023c9fa15eac34cc94ca8,31,49),(0x3e49deca651200c662ef5fc,31,60),(0x2af79ca47d5ce9063d0b4e0,32,34),(0x197ed9c624638d429fb95a,32,43),(0xd4850104992bcb97c07f92,33,45),(0x1d92b9b904b349ad7590dfc,33,52),(0x3e284aa22180a2a0552426,34,38),(0xbe07d11c0809ee1016e1d0,36,38),(0x12cd9129ff30abca3699828,36,41),(0x6466e0227cd048516258cc,38,45),(0x17e2bc4302eef65a33c408,38,48),(0x31c9e3c74bb39832d49cd2,39,40),(0x1eebe0d8acc44135d1e7162,39,58),(0x3779789f68067c1481460c,41,54),(0x715ee53c7b13b7ad7a3867,41,56),(0x1a9cf4d1606aa96579a1c4,41,60),(0x4215131b778342fc265f56,42,45),(0xafda15fb0442ec131d7d6,43,43),(0xf932c3c42d58da44f8b24b,43,45),(0x3e660b95c41fe02d76de0,43,48),(0x12af9a9d4d8662e9aade714,43,50),(0xf7eaf75e71a7320f0eb67a,43,55),(0x5bfc3c176001a5741eb721,43,59),(0x2ca503ac390f6f606615635,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2956

namespace W113Vega13.C04.N2957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x6e3812aad27024abe1afe,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020306]⟩,⟨2,0x156829fabeb1a9dd074e2,0x111201000011,[.raw 2 0x357dff5 22 0x13c013a0138012f012d022402220e01360224020306]⟩,⟨2,0x3ece86485441345a145e4,0x1110020000111,[.raw 2 0x15fffd5 14 0x137020136012d0128022402030a]⟩,⟨2,0x24b0e8d08ada60d3d824e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x8cebb20067d4443427ce,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,0x365e4ee748ed92cc605dc,0x1011010200110,[.raw 2 0x1d77fd7 27 0x14380f332832192d012b2822101602150a0f4113013c0224022306]⟩,⟨2,0x593877623a62af65d968,0x1201011000011,[.raw 2 0x1f75ff5 23 0x143b053a0a2f0f2d021d04170216021214110130020a04]⟩,⟨2,0x1437d57ce9e1ec2e7dd64,0x110101000210,[.raw 2 0x35ddff7 20 0x13a01380130012f012d02240c01360134012806]⟩,⟨2,0x4ce2df3db4ca7fcb3069a,0x110101000120,[.raw 2 0x35ddfdf 18 0x13a01380130012f012d02240c0139022204]⟩,⟨2,0x433679ae955748dd177d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x65066711b7ebda2cfe08,0x100100111200,[.raw 2 0x37df57f 25 0x130021e3a19393c3805331932052f01260a1f02170a155515]⟩,⟨2,0x7cdcf51fdc68d76f9966,0x1100010001211,[.raw 2 0x17f7f75 29 0x13b02030464384b351932192d012b01263c200a1d0a190a180a147d17]⟩,⟨2,0x91c3726f71d34af51ad0,0x1001011200011,[.raw 2 0x1f75ff5 29 0xf3b053a0a32052f0f2d0a2814240a2302190217061614170130020a04]⟩,⟨2,0x69a715716a089211411b2,0x1012010100110,[.raw 2 0x1df77d7 23 0x14380f332832192d012b2822101602150a0f4113013c02]⟩,⟨2,0x1b7cce3690c24fbd8e978,0x1200010100110,[.raw 2 0x1ff77d7 39 0x2c53b0a3301a532553001962d032b01822403cc230a22021e04191e184410039a1b013c020a04]⟩,⟨2,0xe70b5ac48e038c4a0d4,0x1110010200110,[.raw 2 0x15f7fd7 36 0x3c23719367d3302933201962d062b012904d82301fa220a20018210320f05ee19012802]⟩,⟨2,0x4e049ddb7d9f978c60aa6,0x110101001210,[.raw 2 0x35ddf77 20 0x13a01310130012f012d02240c01370136012806]⟩,⟨2,0xa202b85b615fe2f7690c,0x110100211100,[.raw 2 0x35dfd5f 29 0x130020a040f3b053a0a32052f0f2d0a2814240a230219021706161417]⟩,⟨2,0x1ebee8915c28cf0d19be6,0x1010210100110,[.raw 2 0x1df77d7 33 0x1963801af3302ac327d2d062b012907842402ac2278160a143c0f03db17013c02]⟩,⟨2,0x25392c5c614c18fb497be,0x100101010201,[.raw 2 0x37dddfd 35 0x13c013a013602240802932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815]⟩,⟨2,0xb3e79e2b55b29034d4cc,0x100101011201,[.raw 2 0x37ddd7d 31 0x13c013a0136022402030a14380f332832192d012b2822101602150a0f4113]⟩,⟨2,0x3fb004bf4b4fb5c16ac74,0x210100111100,[.raw 2 0x3ddf55f 23 0x130020a04143b053a0a2f0f2d021d0417021602121411]⟩,⟨2,0x16e2c8ad1e272714a69e,0x110100100120,[.raw 2 0x35df7df 18 0x13a01380130012f012d022402220e013902]⟩,⟨2,0xec2ef7a23e1193e31fc6,0x102101011001,[.raw 2 0x37ddd7d 23 0x13c0214380f332832192d012b2822101602150a0f4113]⟩,⟨2,0x42efe3bd00e51bc332e4,0x101201011001,[.raw 2 0x377dd7d 33 0x13c0201963801af3302ac327d2d062b012907842402ac2278160a143c0f03db17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2957.length) := [(0x82bc938e4088a51c86dc,3,39),(0x105fb7f3d16ce995c755e6,13,57),(0x6a45be6dde78a930d8aa6,13,59),(0x7efe01bb9a810fa0c5dfe,14,45),(0x7f17991755acd7bfd80e,15,43),(0x93fad219fc9ab7ba84b50,15,55),(0x695549e7eaac088312e,16,43),(0x91246ddd41d5b9d968b04,16,49),(0x80014f76afcab0c409fec,16,54),(0x4c9024cf98cef177cc028,16,56),(0x7cbecfd7642f763a0d9d6,17,45),(0x4c3c524016e9e0e56c2e6,17,59),(0x5cc1fcf660b52427ef7ae,18,47),(0xff5aea1baa878f6ce56c6,18,59),(0x1694881d3d401c52566ec2,18,60),(0x5f6ada8b37ecb1ed6ea70,19,58),(0xaa6c81fc68cd4e47eac16,19,59),(0x3654691ac7fa7199b61a8,20,24),(0x278f94bbca9a7c44b0dc4,20,56),(0x35c7ed3eb5ee2dcecdc48,21,36),(0xe2100cf4087dea59f3400,22,24),(0xae8cb47fe41dfb5238f6c,22,51),(0x86d5f07c558b16618c1dc,22,59),(0x19b7d99abdc7528e9e2a2c,23,34),(0xc39c76f52f556d52a98ba,23,45),(0xd8691a196994ee334bc22,23,50),(0x1498fe3f649dec1b02fa0e,24,50),(0xe9d4ee48cfc3f242b06e4,26,34),(0x8b29ae0b84b20fef7c16,26,59),(0xb2a88b127d89f9cb08654,27,36),(0x1536cfd4f219296c81858,27,45),(0xf3c5df5f7991af5d0ae9a,28,58),(0x33ecb0aca88d4dd881e4,29,29),(0x13e2eacda93d8351200a20,29,45),(0xcf5561d2c3a56761725c,29,53),(0x74d4aa2a4d57675ce5480,29,57),(0x1508d8b35f72fab60ed1e8,31,36),(0xa5672fb347bbd182f9a46,31,56),(0x124451ba4fa18596236300,32,34),(0x454171f9fdb64ff810f38,32,48),(0x4831ba4b359cdf47fc0b2,32,58),(0xffe732deee034bdb42538,33,36),(0x39d25c8d278cc7f2f3b74,33,45),(0x40c20c75e0521384d9180,34,38),(0x22fe6afc5b09e90e8a104e,34,54),(0xc73741cbef0f4fdc30a7a,36,38),(0x3a51bbb93fdbe95ffe71a,36,41),(0x162ee0106769774bdaf8c,36,43),(0x3c4ad480f95ee8c961870,38,45),(0x1be1c918ead8993372d3f,39,47),(0x10493c8b2984253bf57,39,49),(0x371574830bd9c446759bc,39,58),(0x1d7ba544d71b1823964b3,41,58),(0x88e848e33092cadc06f5,42,58),(0x766a2cc34a84bc9a66b,43,43),(0x282c8bc5db3d4f47a5368,43,45),(0x3d527112a80dd845d21c8,43,50),(0x208b0c75fb40877e7b396,43,52),(0x175d5eda34c71d573de8a,43,55),(0xa40426fdeabe5a512e63,43,56),(0x8a50452ed6e32d0af7d0,43,58),(0xe4692674f142b120b95c5,45,49),(0xdb87cdc7b9e2b1975c740,47,47),(0x1297a3320f7540d6789da6,47,60),(0x108b95cbedd3ac044df28c,48,48),(0x127a339d242c1f8877ebf6,49,51),(0x10a0a98053939ee5eb8e17,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2957

namespace W113Vega13.C04.N2959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x179b91c2f3209edf850171a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x1775a16beb53bb14464d9d8,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xec954305f1fcff2e36a154,0x1210010000111,[.raw 2 0x1df7fd5 24 0x13702193c6930282f502d0129412801270126101201aa13]⟩,⟨2,0x5b23f555c427266642fa62,0x1210010001111,[.raw 2 0x1df7f55 30 0x134020a3719365f3519335f3201b430019b2d012a01290a1d2212028917]⟩,⟨2,0xff9e625836ab872a579bca,0x1110020000111,[.raw 2 0x15fffd5 14 0x137020136012d0128022402030a]⟩,⟨2,0x102b0b9a04a80d5d0ee9736,0x1120010000111,[.raw 2 0x17f7fd5 6 0x13702013b02]⟩,⟨2,0x1d42724bbd94326d865a344,0x111001021011,[.raw 2 0x357df75 12 0x13c013b0137060136022404]⟩,⟨2,0x25228ef4f0bdbe8795d31ee,0x110101000210,[.raw 2 0x35ddff7 20 0x13a01380130012f012d02240c01360134012806]⟩,⟨2,0x39fed777798c283e1563890,0x110101000120,[.raw 2 0x35ddfdf 18 0x13a01380130012f012d02240c0139022204]⟩,⟨2,0x6200d68114d569b525c45c,0x110101021011,[.raw 2 0x35ddf75 12 0x13c013b0137022408013602]⟩,⟨2,0x443c0a979aaae24e71e58bc,0x101001011021,[.raw 2 0x377dd7d 33 0x13c0201963801af3302ac327d2d062b012907842402ac2278160a143c0f03db17]⟩,⟨2,0x1173ac9ea6752d3d8c92832,0x101001021011,[.raw 2 0x377df75 12 0x13c02013b01370136022408]⟩,⟨2,0x3119ae3149ae41a4df9c67a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x3d6310a81dabd27f0ce056c,0x100100111200,[.raw 2 0x37df57f 25 0x130021e3a19393c3805331932052f01260a1f02170a155515]⟩,⟨2,0x171c525c3835a126d35515a,0x1110010200110,[.raw 2 0x15f7fd7 36 0x3c23719367d3302933201962d062b012904d82301fa220a20018210320f05ee19012802]⟩,⟨2,0xe4975be6945de57fb9e7de,0x1110010201110,[.raw 2 0x15f7f57 38 0x193c193908e534048d2f048d2d172b032712ae230a200a1603e01001f00f140d12c71b013502]⟩,⟨2,0x1e593cd7c4ead0625f04a10,0x110210001110,[.raw 2 0x35f7f57 14 0x1310130012d0224080135020c04]⟩,⟨2,0xbca480d2efb22a6f846e8,0x1010110100120,[.raw 2 0x1dd77df 33 0x1963801af3302ac327d2d062b012907842402ac2278160a143c0f03db17013c02]⟩,⟨2,0x32e867786577eadd6327318,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020306]⟩,⟨2,0x753444db48e43267efd216,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012c02]⟩,⟨2,0x46619943c85088f5983570,0x101101010020,[.raw 2 0x375ddff 20 0x13c013801320130012d02240c01310224022306]⟩,⟨2,0x11ffa66f54997a2dc14212,0x1011010100120,[.raw 2 0x1d777df 25 0x14380f332832192d012b2822101602150a0f4113013c022404]⟩,⟨2,0x1f4b6228fb345fc2597a8be,0x1100010020111,[.raw 2 0x17f7fd5 12 0x13c01370136022408013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2959.length) := [(0x144dc5c18decd074c45ce320,13,60),(0x2d2d9bc34b0fee99afd7b8,15,22),(0x89ee134b4451431facce196,15,52),(0x776e56905a7cfaa6166cfe2,15,60),(0xe56e7a5356166e0fc2a3ce,18,43),(0x10d0a57527138b9513a9b388,18,50),(0x98063d1b475f7f5233f68c2,19,58),(0x42dbd3e5977788b70dcfd6c,20,45),(0x27e4ff74f980cec566bb5ee,20,54),(0x564fd08f4d1519bb7c83554,21,34),(0x885c5b880dd3c70de6a3c40,21,45),(0xa639d594471dc7691db84,22,34),(0x66ade0319567f52b028429c,22,51),(0x968281d5094db07ade4cec,22,54),(0x2c8d155d8dc7b7abc8acff0,23,45),(0x73cafdd121f1a5b58cc482,23,50),(0xc20fb2b7df8d0b8098945a2,23,56),(0x2b48733b5f9d43d3c94b0a,23,59),(0xc4595429e96df6ba1545c4,24,24),(0x810f15410cb1360359b31a,24,43),(0xb1e34bc2b8bf95ee3f395c8,24,50),(0xa6772955a092714bc02308a,24,56),(0xcf52fbd19adc817b1355d8,25,25),(0x53436b1b06b3123400b01a4,25,56),(0x1fae59a7d106825e07b6d4e0,26,34),(0xb8859a467b4cb040ce1312c,26,36),(0xbebb2c93cf78a9e5c82d7b4,27,36),(0x121ff7e0ed756c4979b2100,28,28),(0x16abc4b37a31d6b9c5236b8,28,29),(0x300d09a6f0b790630dc2e98,28,32),(0x9bd22c193970cb16506f74,28,34),(0x11f0c1385efc43a49beca4c,28,48),(0x32e9146ffeceaced29b4812,29,58),(0x1c5f8fe7288c74df5a00180,29,60),(0x13bbe57f16feb8f86f41432,31,59),(0x6ebf9e54c9f59679e659a06,32,48),(0x307a43a0b5f3212b3f2f29c,33,34),(0x8faca56fbb7f67460511302,33,45),(0x6def17597abe87c1c3af3c0,33,48),(0x8b799e0d6d291cb62472ae,33,52),(0xc225b6c2a0c7a9507ca9c32,33,55),(0x1dc05633846565605147c26,34,38),(0x13f0636c3ac676aaadfccee,35,41),(0x4f53a20c66a6d59bec9b066,36,38),(0x66761ac7bf26fb6f0c4300,36,39),(0x3dbca48454da0d7cbf2c6fa,36,41),(0x38785242c1b02b1581683ca,36,42),(0x197134d73e3300b57c8f87e,38,45),(0xa8c359cc1317763e47e539,38,56),(0x674d7f7e5f9979a1d6d9c,39,43),(0x5bed3ebe8ad2ffff48c58,39,48),(0x1f07ca28ce45c9cb205d4b6,39,58),(0xb1914934bb82f918298806,41,45),(0x2a4e0f0acab67503e8cc78,41,53),(0x20e451eaeac7d3e6baff780,41,58),(0x2a039ca1ee88f764024be6,42,45),(0xf2f88a8048d040d98d6d62,42,50),(0x2dbef6ff940fb01c5f93177,42,56),(0x758d66cd92ee67f550e428,42,58),(0x1a6e4ef351181401675db5,42,59),(0xa94becd721f59121d1f01,43,43),(0x2456b8fc0910c11c0c9396c,43,45),(0xa68c1f3d7a08bae73e92ca,43,48),(0x31adddb14860c69a042fb8,43,52),(0x1c40952f392fc3b037cebeb,43,55),(0xfcb94265243c7e6d91987b,43,58),(0xee69f7b8c356d45f3a38da1,49,51),(0x144652290ee107c93d1f75e7,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2959

namespace W113Vega13.C04.N2960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x11f171036641b26c0fca6f0,0x110101000210,[.raw 2 0x35ddff7 20 0x13a01380130012f012d02240c01360134012806]⟩,⟨2,0x788c5f87345a52b4711ed0,0x110101000211,[.raw 2 0x35ddff5 26 0x1963c01963a062b012a0a213c1f3c1d3c1202c5110136020304]⟩,⟨2,0x9e5c1daaeef2ffcbe98430,0x1210010000111,[.raw 2 0x1df7fd5 34 0x137024b3b193902bb30462f02bb2d012b7828141e0a1d0a1914186c120a1104971b]⟩,⟨2,0x1f17f3e796a6770754dbc0,0x1210010001111,[.raw 2 0x1df7f55 30 0x134020a3719365f3519335f3201b430019b2d012a01290a1d2212028917]⟩,⟨2,0x4a788688c1f0d6cf1ede00,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x1334eea1e000b0eb95c9f0,0x100100111200,[.raw 2 0x37df57f 30 0x13002193c193b323a32394b381932012b01260a1f0a170a15140e019619]⟩,⟨2,0x9988d7b7a4a5fca8047ad0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x9d545c82540c2a3d4fbd00,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x5a6cfa91f3b5c7b5a337a0,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x13c0205341430052d0f2c012b1e23061d041c0a19081246032817]⟩,⟨2,0x2e5a6d127660f9897fe8d0,0x1110210000110,[.raw 2 0x15f7fd7 14 0x1380130012d0224020c0a012802]⟩,⟨2,0x74e95becace75afd983b70,0x110210000110,[.raw 2 0x35f7fd7 14 0x1380130012d0224080128020c04]⟩,⟨2,0xbbcd9dea481bc6e0b1fc70,0x1110010200110,[.raw 2 0x15f7fd7 32 0x4b3c03db3701e1324b3001e12d0a2b0429012706a0237810460f06a017012802]⟩,⟨2,0x58ce9f7925067e8842230,0x1010010200111,[.raw 2 0x1df7fd5 38 0x13802240223064b3b193902bb30462f02bb2d012b7828141e0a1d0a1914186c120a1104971b]⟩,⟨2,0x3c320ce11f69eb9d4dc60,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012c020304]⟩,⟨2,0xc69184519a0493e4a26d50,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0139013006012c02]⟩,⟨2,0x5b0186c099210c54ac6bb0,0x100200111100,[.raw 2 0x37ff55f 23 0x13002053a14380a2f0f2d2824021d0417021602121413]⟩,⟨2,0x204c34d71a0ca0bb2e61c0,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040136022404]⟩,⟨2,0xca082f0ca3f6f3a2b9fde0,0x110120100100,[.raw 2 0x35df7df 10 0x13c0130012c06013902]⟩,⟨2,0x30ac7b2c4b3cc6a91bcbb0,0x1001010110200,[.raw 2 0x1f775ff 25 0x136020f3a05310530052f0a24041f021d021402120a031415]⟩,⟨2,0x4c6058151e289892fb32a0,0x101021010011,[.raw 2 0x377ddf5 16 0x139013701350130012d0a013c020304]⟩,⟨2,0x85d46dbeedc9402a6362f0,0x101001010211,[.raw 2 0x377ddf5 29 0x283a193919361e30142c012b05280a1d06180812040e3217013c020304]⟩,⟨2,0xbdbfd81b785f07666163c0,0x101001210011,[.raw 2 0x377ddf5 27 0x2d302d2c022b50230e1d041c121902131012020d5a15013c020304]⟩,⟨2,0xb6c638c349d4db8463950,0x101001211011,[.raw 2 0x377dd75 27 0x5341430052d0f2c012b1e23061d041c0a19081246032817013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2960.length) := [(0x898f17bb85ca2b4121cde0,3,38),(0x3532bec5ca5c438e473440,3,42),(0xa58cbbd733666761c562a0,13,13),(0xf443c0b5b801b818cdbc0,13,18),(0x21c2ce3ab0ccf5483e90b0,13,43),(0x44bf9a131d44eba67370b20,13,52),(0x1b7ce9839ddeb5d7996ee30,15,48),(0x12c541a286b106949a53830,15,55),(0xd31948223e2fddc39397a0,16,48),(0x19fc58bdda68821a6f5d0e,17,43),(0x28597949562ece4e3ce6b0,17,48),(0x133d2c510a1cf29dc41c180,18,18),(0x31b515e4efef0f1bf791e0,18,29),(0x26b0627fe5afd6f1b14e66,18,43),(0x246ac158c033ccd956b2b80,18,50),(0x185a9c27db6ea917549ac50,18,57),(0x1a48febe26fe9a25ba60fd0,19,48),(0x615976a93339c351424b070,19,58),(0x17ecae8b74177deabfae00,20,45),(0x1057029ab90832818fd0030,20,60),(0x2c15e3183878a789577cd50,21,45),(0x93a389dc284f6eb610600,22,22),(0xcad396b1631549600bbe00,22,24),(0xbf75a2745142ce4abca220,22,26),(0xc0fe61ac4c439bce805c60,22,31),(0x22b1f297c7fa3c2187bf80,23,29),(0xc987590666d8347d586230,23,59),(0x3b4150198776ca86e60610,24,59),(0x4554a117d8ae1c709c45d00,24,60),(0x951a663f4878781e783dc0,25,25),(0x912ab67c91b54739c9a20,25,43),(0x18dd67071e996cc95c35260,25,57),(0xd1a67cd2e9f30f3a3a8ce0,26,29),(0x2460844b5113f5c157e8e00,26,34),(0x3aecaebb39d4a2493c0f6,26,43),(0x1b374941f0458dd9ec64de0,27,34),(0x286bb97104f1b436481760,28,29),(0x1972497a9d356e73eb9bba0,28,48),(0x3c43b1b1ff0f0f5a6c0b50,29,38),(0xb594797b9405847b448670,29,44),(0x174c1ff9e352d2c4c2c9a60,29,46),(0x2b89afe455795095b07540,29,48),(0x376c12d293160c7d30aa4b0,29,53),(0xc65ce2b9a6c1b651ad9460,30,36),(0x75b1614f34e9a60e00d0c0,31,36),(0xd06dc8e7c66fb8f9673d10,31,49),(0x5eaa572e057f5fe645a0250,31,58),(0x17c88b69eeb0e49abd3af0,31,59),(0x127d32bc2f238416c6c3c80,31,60),(0x12defc1758658e3ce408d0,32,48),(0x3317b8b5fe92d33b7be7480,33,45),(0x1a0dd427dbc0ee38a947c30,33,48),(0xb0a7f024606dbe2a26ec0,34,38),(0x1d8f9e65433162c032d708,35,43),(0x27cd2260080ca90b4a6a60,36,38),(0xa6e06f650b2a0db7c0700,36,42),(0x230b4e36b33ac13c31a288,38,45),(0x517820ebf8659a410c2ec,39,43),(0x22f107a7e3a0c2aa2b72d0,39,45),(0x2ed2366880d983f63cfa68,39,58),(0x268571ca82e520792de8a0,41,58),(0x103c298de5a75ec67841,43,43),(0x1d15e56e1979da76cc7ec2,43,45),(0x17d5a4613f9e7b6350ef2e,43,48),(0x4cb625f85e33c543b16505,43,52),(0x2b9e042efbfbbbe04e6269,43,54),(0x14c817ab33696e7ea02dbd,43,55),(0x408b190ae6f68eab899890,52,52),(0x3719fc8d2ab08239e75bf28,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2960

namespace W113Vega13.C04.N2963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x129c1f174d3e4a6fff12,0x1210010000111,[.raw 2 0x1df7fd5 36 0x13702323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x143d8e037534ce44e2aa,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0xd87a73da90bcd8dbb6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x34868abf75fad0dc988,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,0xdad109010c1b533470c,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x1b07b1305a2b10da90a,0x110210001111,[.raw 2 0x35f7f55 12 0x1310130012c022408013202]⟩,⟨2,0x5b106ac80a546024f24,0x1110010201110,[.raw 2 0x15f7f57 38 0x193c193906d23402f72f03902d112b02270e88230a200a1102f21001aa0f0a0d0e881b013502]⟩,⟨2,0xb19b38713289b3bddb0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12f02013702]⟩,⟨2,0x5c9ec9e5dbd3c0dc8b4,0x100100111200,[.raw 2 0x37df57f 8 0x130020138020604]⟩,⟨2,0xa6ea402837287b49942,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1380219331e30012b0c20021f02190a170a1202113c13]⟩,⟨2,0xb9a6966753ae4fa2d0a,0x1012010000111,[.raw 2 0x1df7fd5 36 0x13802323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0xd56ab334dc98bf2e290,0x100100121100,[.raw 2 0x37df75f 10 0x13002013c0132012e06]⟩,⟨2,0x77a22a19377898bc26e,0x201101111000,[.raw 2 0x3f5d57f 36 0x323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b013702]⟩,⟨2,0x7d21da0a6492f4dd03a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2963.length) := [(0x3e882bd8524fab357c18,10,23),(0x34b858ca9ad3cd06008,10,25),(0x5267f9fb9c4af67c52d0,10,31),(0xcb9936cdf9e55b1cdbcc,10,48),(0xad712a82291cd9a86318,10,53),(0x145ad0750803da855dc,13,43),(0x4b23d307f9a5ca912cac,15,36),(0x2286fd4a4764f6fba14,15,43),(0x3c6c6452e95a8c927130,15,60),(0xf530ed88f902cf65a8,16,43),(0x485d647166c50c29ab0,17,43),(0xbc42e7cb6973b39b030,18,18),(0x10e1e15f5c7938fa28c,18,43),(0x1c9748819b87b076b4e,19,43),(0x6bfb279c42efb173f8fc,21,36),(0x19784a5f7d680412b144,22,22),(0x8bdd19f20fa71de6804,22,24),(0x4a4ab15b9d3e8e331bf0,22,34),(0x2f81f06aa093e7aae42a,22,48),(0x9759ef0962e30094474e,22,51),(0x53f160dffb29408e89a2,22,53),(0x18856d24121d526d6fae,22,54),(0x260d7df20692b8ad6df4,22,60),(0x1b677258e9949d8408fa,23,50),(0x1ab37a12d58759e2b754,24,35),(0x298ddd9e518e8dbb85b4,24,36),(0x161e77fb68367230134,24,43),(0x23f75bcba2b7c0fa1736,24,51),(0x28ad861e14c08f645a08,25,36),(0x1c4249b6e5631690c636,25,50),(0x3d87e8117d1269e392e,25,56),(0x668493a8c21c6c3c5a24,26,36),(0x15dbec0477a9b39df858,26,45),(0x26a7ce047bf91c1dce3c,26,60),(0x1971a6ff180425c49074,27,45),(0x2e506132bd3dff69ce60,28,34),(0x162b79ee082cd139cb78,28,45),(0x93fb8cf6d724e6fb950,28,60),(0xd2a56adcbff619ac5a0,29,29),(0x449f3cfbeba896fbad0,29,34),(0x6062ddf02e5bcc65fb20,29,35),(0x2048c363ae91354d865e,30,60),(0xb107b210d3feb764b954,31,36),(0x26636841601cfa264094,31,60),(0x7482bc697194a6d7610c,32,36),(0x2b27aae452b6f1b11f8e,32,45),(0x6ee8ff0da62024e9f4fe,32,48),(0x5a7b20256d616d827a42,32,51),(0x2d4d71e3cf3e1785a8dc,33,34),(0x1efe114f73261c2a8c52,33,45),(0x5fba4a72ddb4ad80fa04,34,53),(0x1b8a802f22d72e70b00c,34,60),(0x2cf383f2a1a093495a68,35,53),(0x386e1755365908bd556,36,41),(0x8200db0adc61e676632,36,43),(0x15463d23b4d4bd22e2f70,36,53),(0xc5189641b008e30107,38,45),(0x3d67c2c3fb8028ccbd3c,40,45),(0x1a06b0cd711ddc5d534,41,60),(0xb2f69ba3ed97557f1,43,43),(0x5baeb40a64f104a4100,43,45),(0xc9a21847c167ace2e9,43,50),(0xd34a28cceffeb38efc,43,51),(0x6137f3b7e43de74e10d,43,55),(0x6f36d617f4e42ec2286,44,60),(0x56bfdf5172cc30734086,45,46),(0x932c88b1bfdd5f8c82cc,45,53),(0x7d8529d074be4ac36778,46,60),(0x18a4e3b635541cd203a5,49,52),(0x3d2a9b50748a7cdc922b,50,53),(0x84159fdc167c948a7e5,50,57),(0x4c7f9b1c3e834507e777,51,51),(0xec07b23fe427c985d79b,51,56),(0x2c2eac3000893ae23af6,52,52),(0x726e0f4f221825269622,53,60),(0x2e09617dfead063a8982,55,55),(0x5cbd658b1185c6991b4c,56,58),(0x25bfebb4f25a85a1e755,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2963

namespace W113Vega13.C04.N2965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x22206ebfa25d256488,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13702012b192801261907]⟩,⟨2,0x557c99954fc1c154b82a,0x1110010000121,[.raw 2 0x15f7fdd 30 0x137023c3d233a232f142d022b28280820061e1e1d061c06190196035a19]⟩,⟨2,0x6612ac91c4496175defc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x2d899958041f92e8b66a,0x1210010000111,[.raw 2 0x1df7fd5 36 0x13702323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x140fb2259640901774f4,0x1012010000111,[.raw 2 0x1df7fd5 36 0x13802323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x1474250633f432febf44,0x1012010001111,[.raw 2 0x1df7f55 25 0x131020f3c0f3628351e324630462d0129061d0c1204117d15]⟩,⟨2,0x26403533c1ace735e1e8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370130012f06012c02]⟩,⟨2,0x2a65ed16022a3484eb70,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020137012f012c06]⟩,⟨2,0x9efa17c4d2ab1b851874,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa675208cf7cd9a10bcc,0x1110010201110,[.raw 2 0x15f7f57 33 0x4bf3402932f02932d0b2b012608fe230a200a1a01fa10640f0a0d099717013502]⟩,⟨2,0x1af7ba0e204a18a62c48,0x1110210000110,[.raw 2 0x15f7fd7 16 0x13801370130012f012d02240c012802]⟩,⟨2,0x11c0230b37d8b9ad7b60,0x1010010201110,[.raw 2 0x1df7f57 38 0x13d020a020306323c323702933606eb3506b93001e12e04d82c092a0b296e1d02ca120da417]⟩,⟨2,0x55244d3e97d0575c0bc,0x110021000110,[.raw 2 0x35fdfd7 10 0x13302013a0137012806]⟩,⟨2,0x1ad4b9ca4734994a15d6,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380132013006012c020304]⟩,⟨2,0x203e02f16024c26a9c8a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380130012f06012c02]⟩,⟨2,0xe7a48e80d6ee87ea8790,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13d02012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x1adf1093e424145a6558,0x1000010101120,[.raw 2 0x1ff775f 29 0x13d020304193b012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,0x322c2c622b706723edc,0x1011011201010,[.raw 2 0x1d75f77 18 0x13d012f012c020a02030a01370135013006]⟩,⟨2,0x59998114f1a1811e47fe,0x1001011000211,[.raw 2 0x1f75ff5 12 0x13c01390138060130020a04]⟩,⟨2,0x142aaad265b9b18616a6,0x110100211100,[.raw 2 0x35dfd5f 16 0x130020a04013d0137012f012c01280a]⟩,⟨2,0x36adf75e245a2d8b6ec2,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13602012c0224020306]⟩,⟨2,0x10c306516dfcaf30ec40,0x1001020111100,[.raw 2 0x1f7f55f 10 0x136020304012c022404]⟩,⟨2,0x26a0e6a4f9912a8b297c,0x1001012011011,[.raw 2 0x1f77d75 8 0x13902013c020a04]⟩,⟨2,0x1d1fc2b364812d073f54,0x2000010100110,[.raw 2 0x3ff77d7 6 0x13d02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2965.length) := [(0xf9b6ccf56c8e9bfed6e8,10,23),(0x257253e73e5fd949603e0,10,24),(0x35232c28ef44eefc25720,10,31),(0x3947590959d4a5407ce6,13,49),(0x2dff8b9e49a5a7061b3c,13,52),(0x909848de000e826eff06,13,57),(0x513139bf575c0632ef62,14,45),(0x552d6b07deba8dee1b4c,15,15),(0x40a665a275dd847ec8cc,15,32),(0x5b4ef8b93d394a5ad936,15,48),(0x76d259e2d9a742228ae8,18,18),(0xc062fee9d466c9a34c68,18,47),(0x276c90d6c5f0002a9002,18,52),(0xa67dfe44dae8cd8d33d2,18,59),(0x79e36e9ce17ba194cad4,20,48),(0x2404707d563cd4771610,22,23),(0x12117c5cc4cf9baec61d0,22,51),(0xabef513030116bcb74e6,22,54),(0x22b8c34d132a0ee34f6c,23,23),(0x3296aa7c4bc13e7dd8a3c,23,36),(0x71db0df8b3f2d74abe2,23,45),(0x1647f2af89709ce4c5230,23,61),(0x71687e32dc21662bf3a,24,43),(0x855b34bb2553bb130510,24,49),(0x21ab7e69fa780d743a0bc,26,36),(0x14f7339d82ef4581f874e,26,49),(0x47bb23c39720c06e3c34,26,55),(0xa1c0b8fef52dfb8637fe,26,56),(0x26fd3eff8382894ac6980,26,61),(0x3449772ff80bd85ce378,28,32),(0x2df1140a1b4f83aa07f0,28,51),(0x82bb899003294a856938,29,48),(0x1df95e65e92d3102c5dd0,29,54),(0x7718ac7b5f79944892f0,30,36),(0xf675139c4c3ebef94b96,30,56),(0x38e8992106db6c470e14,31,31),(0xeba82c60dbc64f1e5754,31,36),(0x1e714b5e6bf9f2e27a98,31,45),(0x6f11a0670d8340d4401e,31,49),(0x364067fd899ec77947a0,31,51),(0x1ae31ca2daa9b1ece658e,31,56),(0x38e3b7a0472696aac53c,32,32),(0x9b5b8cf050e5cdc56e08,32,34),(0x513a93227f8b7967ffdc,32,45),(0xfd4d3a9c825e706d2db0,32,48),(0x1237abaa78321c721eaf4,33,45),(0xac8fa9998bf9d526845c,33,61),(0x38a3d3c9500ab06b3662,36,41),(0x9fa05e8988df279a3a60,36,43),(0x1092a6cb862dafc1b806,38,45),(0x1b2dab0e0a57e13cb7cb,38,49),(0x1032f67ff322f88f5dc1,38,56),(0x3e4d6b62baaa7eb5d35e,38,61),(0x53b1b4f4807b67bde13,41,53),(0x36528c310d89e59a446f,41,56),(0x16d9b5be0f3c24565e3,43,43),(0x6aedd61bf9c6259c7fc0,43,45),(0x31c7b6ff10a71bdcef51,43,48),(0xc647ef6075b7dfc840a9,43,50),(0xde041c3908878de06feb,43,52),(0x11918d60dc7721438f7c,43,55),(0x1bee30476a08b514c7d9,43,60),(0x16524554c2aec89a7722,43,61),(0x1021999f066d6942e973a,45,46),(0x354174e928c0c338b6eea,45,53),(0x1e7797591c4012d8145a0,47,57),(0x4c34a3f2d2972e768491,57,57),(0x1499a1d1aaef81ebe3b92,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2965

namespace W113Vega13.C04.N2967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1084e00fd8b4464cad5abe08,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13e02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x77cde3888b6e403f1cbff4e,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13e02012c020404]⟩,⟨2,0x10f50c489910a3f6b305a300,0x1000210101100,[.raw 2 0x1ff775f 27 0x13e02193b012a042902270226282101941d0a1c0a1b281a03a415]⟩,⟨2,0xa7b49cbf43e78c111c3551e,0x1001010200110,[.raw 2 0x1f77fd7 35 0x733e283814374b36283201872d072b7822101916160613201201e619013d0224022306]⟩,⟨2,0x435631ed1cd53fd77da5692,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0xb24161e78ad85b8af537e20,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x30f870d6c17ce864ebadff6,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x9f4eb5127b4732e9e81716a,0x1002010100110,[.raw 2 0x1ff77d7 31 0x733e283814374b36283201872d072b7822101916160613201201e619013d02]⟩,⟨2,0x97573925087b2316fe2f1f8,0x1000210100110,[.raw 2 0x1ff77d7 11 0x193e012b01291907013d02]⟩,⟨2,0x2ab4c6e09040dd8c4bdbbfc,0x1011010000211,[.raw 2 0x1d77ff5 19 0x13802053c05390a300420021f02190211140f]⟩,⟨2,0x98aaec69497145e8529b44a,0x1110010000121,[.raw 2 0x15f7fdd 30 0x13702233a412f412d052b28285a243c2208200c1d0c1c12190196037819]⟩,⟨2,0x1bcd064e1e7c707ebf267d8,0x1012010000111,[.raw 2 0x1df7fd5 36 0x13802323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x565b7871a8bb1ee6207150,0x110120100100,[.raw 2 0x35df7df 16 0x13e013701350130012d020a0c013902]⟩,⟨2,0x4ab87bb30d7e4ad42df85c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xf814bfbffa7fedba623644,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012c020304]⟩,⟨2,0x57d60e4aeb39eebdded962,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1320131012c022402230a013002]⟩,⟨2,0x6d09470dcfd7a6ef13678d8,0x1001011000211,[.raw 2 0x1f75ff5 12 0x13c01390138060130020a04]⟩,⟨2,0x32b8f3c4ba041fdb1323f80,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013e02]⟩,⟨2,0x41924f236ed504515f2622a,0x111201010011,[.raw 2 0x357ddf5 27 0x193b012a042902270226282101941d0a1c0a1b281a03a415013e02]⟩,⟨2,0xbe61cd913d0227026baa84,0x110101200100,[.raw 2 0x35ddfdf 10 0x13c020a040139022204]⟩,⟨2,0x3d925caa220c9c555786986,0x110102100100,[.raw 2 0x35df7df 8 0x13c020a04013902]⟩,⟨2,0xc91d39bcd6b1d81b0ab8c,0x100200111100,[.raw 2 0x37ff55f 12 0x1300201320131012c022408]⟩,⟨2,0x15763b3b74528db0c29350c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,0xce8972190c618845690f90,0x1011011200010,[.raw 2 0x1d75ff7 18 0x1320131012d022402230a01350134013006]⟩,⟨2,0x260491e08880386e1bc3b24,0x1011011201010,[.raw 2 0x1d75f77 18 0x131012f012d022402230a01370135013006]⟩,⟨2,0x6c1f5a63eaf375d3b1aea6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0xcac55be9fb14a4a3e9c84c,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340132013006]⟩,⟨2,0x284b52d4401188aff4a6a04,0x1001010211011,[.raw 2 0x1f77d75 10 0x139022204013c020a04]⟩,⟨2,0xaf6ed88c4a5ec278d808bc,0x1101210001,[.raw 2 0x3f5ddfd 33 0x1350204bf3402932f02932d0b2b012708fe230a200a1a01f0106e0f0a0d099717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2967.length) := [(0x4e8cd26b67eb2ae79e4444,3,38),(0xf2d7ffda783fce5c77a535c,13,13),(0x26f5d7d9da7c2dc0af904d0,13,14),(0xe28f42057a6bb05f36b6cc,13,43),(0xa381918e2d65f2e67ea695c,13,52),(0x6937c359a75e8748270627e,13,57),(0xc5ee91de8f3d8b1078928,14,57),(0x55bf8e7bd68d4938e58d168,15,22),(0x1103f9c77b028e86d2059d68,15,35),(0x1ea0b4a35c6ed7c6986a3b00,15,48),(0xa02df23ff2fc2188f83e4bc,15,52),(0x222466a08dcbfa29f1b6ad2,16,54),(0x1209cfd934e9524b5636228,17,43),(0x35ecb4247cd2583aa1d4bce,17,47),(0xe75073187ccc697cc142108,18,18),(0x142676cd2f3ff61e5ea9bf4,19,43),(0x3e24839d5d47f19dcd78390,20,62),(0x3624c840d3da9d1471aa5ac,21,46),(0x1258b271b7f8c97953b39f4,22,22),(0xcd7d9703cddd3cf7601f484,22,23),(0x58a8804922b81229c2149d0,22,26),(0xb4b454a7c3eef848b492d20,22,31),(0xdef2cc8fc7d38ac08fe1592,22,46),(0x29c92760c3d36c62b30b7fe,22,56),(0x148e0bb79d63bd898845a70,24,43),(0x15960b5a5aefbe6bd2a49810,25,49),(0x1f7b345d26096f476bb7b2f4,25,57),(0xf8bc0a2063109980a978782,26,52),(0x8d9b4293dd2ae5e2411994,28,28),(0x241010395ce0d5e3980b2428,28,29),(0x2d25d35f4f3a47a0a7a81d0,28,32),(0xa1ad50941bf99d8b02f6f94,28,53),(0x49b321ece93e1ca59eca95c,29,29),(0x215c349d154794f67d96271a,29,45),(0x38141c570844d9cfd59de,30,55),(0xe8420640c08ebfb0cb68716,30,56),(0xc746cdafbd3a85f818e904c,31,32),(0x4b855652318510dcc7da9a,31,43),(0xd3921f996da0ad4d315e21e,31,51),(0x405f86d2fd51aa270101a48,32,32),(0x1503f880de3e388525a480bc,35,38),(0xb8e004338ee5bdc93d70f08,35,41),(0x372bb127d1c83738c7ae922,35,42),(0x7b98db4eb5de6d1ff537aaa,36,38),(0x22e76b80c569d7b892590c2,38,45),(0x158089bc8909ef9e5813e98,38,47),(0x791c338561d34b050fbf864,38,62),(0x5f193461fa060b7a039cd0,39,43),(0x2588d4f9a08feb558d3fa4a,39,56),(0x2fa2bd874660e0b264c0de0,39,57),(0x3f0a9586da2b82a4ea277e5,39,61),(0xd6b4641e840431623d87b1,39,62),(0x69f3d19902b43369454313,41,43),(0x3c6caca875c038ad622770a,41,53),(0x1e425ecee35f85f4016e3b5,41,54),(0xdcf0bba99eccbbc53c7867,41,56),(0x5448343fd6520e33c21e671,41,61),(0xb12918212ace7075f452296,41,62),(0x7307c131f4adc19eab856,42,43),(0x14da317cd4cd94f8474c4fa,42,51),(0x2361452035dc5d8b0b7450,43,43),(0x2e009b833492858827bf42f,43,55),(0x2984943a1a3b439f41795379,45,59)]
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
theorem conclusion : AffineWireTree.Solves t2967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2967

namespace W113Vega13.C04.N2968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x34d94c33ff46c214,0x1210010000111,[.raw 2 0x1df7fd5 36 0x13702323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0xae5d05bfdf364a24,0x1210010001111,[.raw 2 0x1df7f55 25 0x134020f3c0f3628351e324630462d0129061d0c1204117d15]⟩,⟨2,0x7ae55cba2087c818,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x36b0df8ef9444c20,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x27056b52db4110e8,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,0xf96804bbd7c4410,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1370132013006012c020304]⟩,⟨2,0xc1b057e936226390,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x27fd6ef1c5e4eee0,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x1ac071d262d84560,0x1011010000211,[.raw 2 0x1d77ff5 19 0x13802053c05390a300420021f02190211140f]⟩,⟨2,0x7912345edb9b6a0,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x2da3dee62bdae28,0x1110010200110,[.raw 2 0x15f7fd7 37 0x193c05ee3701c83303db3202932d0c2b0229089a230390220a1601c810780f09fb19012802]⟩,⟨2,0x6c1c848dded0b3ac,0x112001010011,[.raw 2 0x35fddf5 10 0x13e02013c013a013106]⟩,⟨2,0x47630a0f9b169f4,0x112001011011,[.raw 2 0x35fdd75 12 0x13e020304013c013a013806]⟩,⟨2,0x651ec25505fe600,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2968.length) := [(0x8c1b9572dd82e064,3,38),(0xef17ed3d7a8b0cbb0,4,35),(0x17c758e15fc47c460,10,22),(0x3e24c2a66df56e620,10,31),(0xc8b05540624512370,10,34),(0x528cad84d0f753528,10,40),(0x11f7a6bb7e8b471b28,10,48),(0x310157ea1001cd2c8,10,51),(0x1d386b2c2907b7aa8,10,53),(0x1231963e3e27b9c80,15,36),(0x1949396c0da4460,15,43),(0xa103aaf0b9a1e56,16,43),(0x1e06526f13128a6a,18,43),(0x1850ee846c5a0c510,18,52),(0x2235c38065be0db28,21,36),(0x23c280d9a841cd080,22,36),(0xa7732cf0e1e67e8,22,53),(0x2347a48f84066ad64,22,56),(0x65aceeac0fb84248,23,49),(0x48f546b7554776b00,24,36),(0x4a7222aa7c33d5708,25,36),(0x32171f45864ea0dc,25,49),(0xdff70a7401866b0c,25,56),(0xc8d553bda97489a8,26,36),(0xd157a67a287d8f80,29,29),(0xa6114aa69a69ba98,29,40),(0x1b18689405113b7e0,29,52),(0x2216aeeb2fb053f90,31,36),(0x82064d889e279b40,32,34),(0x506cd463f5cd0740,32,35),(0x6b01409cd7a20438,32,36),(0x1e32cda04be87a920,32,45),(0x6fb993878f189380,32,60),(0x2aaf883d7b398aa08,33,36),(0x176be776e358c2200,33,45),(0x24ef52abe110a9520,34,35),(0xfb2d829d92ba21c78,34,40),(0x1413fbdf0e7c54f0,34,43),(0x17c7ef8ed452d4a60,34,48),(0x2d85ff4e13a331170,35,40),(0x73b429cb1c0c83a,35,43),(0x32db17f8a43aca380,35,45),(0x21f2cb148ffd2dd08,35,48),(0x53360566a417f6580,35,51),(0x613ecb61d43ca18,35,62),(0x47aad49fd32a9347c,36,46),(0x518b69d372643a944,36,51),(0x2e6f813a89d5071,39,43),(0x7d3588cc778d32c,39,49),(0x130d9f21988b4eac,39,56),(0x38c824a5f8e8e5cca,40,47),(0x50da7f9e90137,42,43),(0x9880d19d4fb3245,43,45),(0x3313f9b428db9409,43,48),(0x306278a5a7fdb8f0,43,54),(0x1720149124fbdadc,43,55),(0x30f94e38945003d0,43,60),(0x1f04c6c1a458f91d4,45,48),(0x2d9d176074743faa4,45,49),(0x3bd7c36005915c558,45,51),(0x6be6c52ff2885ae20,45,53),(0x978f5b8e8c6f2ec4,45,54),(0xcacb4acba650c83e,45,56),(0xa9521f18363a0458,45,62),(0x21d337537434aa8ca,47,53),(0x2f10f6bfeff2f0360,47,57),(0x3e14358d2b2ecbc50,47,60),(0x10cd351e6ba1b7e92,49,50),(0x8559ab4df5cb040d0,49,51),(0x123f70dd60f6591a4,49,56),(0x3e1a5e8cdffddb8d2,49,57),(0x286a77fe0a7bcb6fe,49,58),(0x3dc893f9a65501448,51,56),(0x87a3612baf6a6dc0,55,55),(0xd7ade0cb3574ffce,56,56),(0x130b9bade36306dfc,56,58),(0x62c6084e1549b170,57,57),(0x2537d78281dceffa0,60,61)]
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
theorem conclusion : AffineWireTree.Solves t2968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2968

namespace W113Vega13.C04.N2969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e83e2dab953ca991240,0x1210010000111,[.raw 2 0x1df7fd5 36 0x13702323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x31f274ab704b7fb89162,0x1110010000121,[.raw 2 0x15f7fdd 26 0x13702553b193a32396e2f032b0a1e221d1e1c0a104603018715]⟩,⟨2,0x9c72e3b01970fb632998,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x10cdd3ea288d4628a8a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x2b681d9ca98bd2be14d0,0x1012010000111,[.raw 2 0x1df7fd5 36 0x13802323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b]⟩,⟨2,0x23af25f98b01faf966c,0x1011010000211,[.raw 2 0x1d77ff5 23 0x1380219331e30012b0c20021f02190a170a1202113c13]⟩,⟨2,0x2ea05c11020c90ccadce,0x1010010201110,[.raw 2 0x1df7f57 37 0x13b0134012f020a0819371936029335193301fa3001962c042a01290a1d46121e0d03a917]⟩,⟨2,0x25175680f0eaccddf5f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1a3068581713f434cbc0,0x1011010000121,[.raw 2 0x1d77fdd 31 0x13802233b0a340530142f052d142402210420081d08120210060d2803191b]⟩,⟨2,0x14ecd3748b50f2f8177c,0x110210001110,[.raw 2 0x35f7f57 14 0x1310130012d0224080135020c04]⟩,⟨2,0xb060bf5ca4984ef918a,0x1110210000110,[.raw 2 0x15f7fd7 14 0x1380130012d0224020c0a012802]⟩,⟨2,0x1f3e77c1c3cfc470b88,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380132013006012c020304]⟩,⟨2,0x49e2a40763bd01a097a2,0x1000010100120,[.raw 2 0x1ff77df 23 0x13b020c04193a19391934012b01270a21141d141c4b11]⟩,⟨2,0x17d7795479f6aa6dcc66,0x1000010101120,[.raw 2 0x1ff775f 28 0x13b0134012f060329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1e1ef0dda462f0f9c346,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012c02]⟩,⟨2,0x50ce3355cc4723bd7176,0x1001011200011,[.raw 2 0x1f75ff5 14 0x13b012c0128040c080130020a04]⟩,⟨2,0x64383f8fe62fa61e0bb4,0x1000010200110,[.raw 2 0x1ff7fd7 29 0x13b020c04012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0xb5ca8bd89dc3ccef1e0,0x1011011200010,[.raw 2 0x1d75ff7 18 0x13b012f012c020c020a0a01370130012806]⟩,⟨2,0x12345bb7e48285ce863c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,0x2acd9d5b44a6653d96f0,0x201101111000,[.raw 2 0x3f5d57f 36 0x323a193902ed3001912f02ed2d012b01aa28141e0a1d1e1c0a194e121e1104fb1b013702]⟩,⟨2,0x2cbe1d1294ca881eb55a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,0x387649ec76f091074cac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x19739fce7817c85b5964,0x1001020111100,[.raw 2 0x1f7f55f 10 0x136020304012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2969.length) := [(0x37ffe651ef88b98b0de,3,42),(0x1934cf8acd498bdeecee0,10,23),(0x6fe334fffc0912a8ac42,10,38),(0x374c56b1a88a864737fc,13,29),(0x18265f2717efcd9933b20,13,49),(0x14616a776db4b05a12442,14,45),(0x332e36f22a36d0018126,14,52),(0x6ca15393cf5a0e645108,15,15),(0x5721a1f2e66572e68b0,15,32),(0x43c4114dd91ad48157ac,15,59),(0xfd4da512a1bbdf98450,16,32),(0x558b6a1fdffd30607304,16,52),(0x10d4fe8153f7e1aabba2,17,47),(0xbd79e64ff66a85706d40,18,18),(0xc583e258b9dd6d56e56c,18,45),(0x4156e2c60924c6f729e,18,47),(0x300bad07304d5ad2f38e6,18,50),(0xf8fbf4c6414a2fe9ab86,18,55),(0x502d0396382e32fca738,20,57),(0x56d04f4a4e1d8c1b0c2a,20,59),(0x1401fc681e647a3c3a080,21,59),(0xdd50c31f6e70d39a364,22,23),(0x3e2cfe830aae19416a78,22,24),(0x2148ec50233cd4277556,22,49),(0x2851568f8bfc2424d5fe,22,52),(0x26a512c8e68a1c582da,22,59),(0x8ecddcfc510d517daed4,23,36),(0x17a3117e7daeffc95dd3c,23,49),(0x2a7e6c584dad9a5b9844,24,29),(0xe29c6cfff230a8e0c72,24,43),(0x1261e2b07e07cdb717b80,24,59),(0x4aa32c0b262f92d1bc28,26,36),(0x1d037694481fae247430,26,49),(0xaf380ea341eba36eb3e6,26,55),(0x3c319e194b154772555c,26,56),(0x2707afb2ee6c06aa4d5c,28,32),(0x2ffb532e4b401fd85f48,28,51),(0xda7605dce1fb0434742e,28,59),(0x4b25128705d3cdc14124,29,32),(0x8bb4bb99385899c709e,29,38),(0x12574c47beff0013dbfa,29,54),(0x17efa2bed12066c43d7e,30,56),(0x386a0fbb8af756516d44,31,31),(0x8d2e94f7a6cf35e5464,31,32),(0x17d35326a561b7687ca0,31,33),(0x1b74f9e355cc0049c3fe,31,49),(0x1f8636e1323739b18aa68,31,56),(0x381489ed9a2c77480b64,32,59),(0xcf5241aeb9a8bcbe2aa4,33,36),(0x5071d3b069b66509b49e,33,45),(0x52813aa2a3ca20745330,33,59),(0x5cd0804d862cdc55f502,36,41),(0xcf3ed5b9d5176534a18,36,43),(0x3ced63050d82044fe32,38,49),(0x13d34470e0ee259812e9,38,56),(0x1662bc95f3101b1d295d,38,59),(0x2a9c4cef0ded9e94b70,39,52),(0x512fd45b5c0b2e38b3bb,41,56),(0x2f6aed35945ce4134231,41,57),(0x278460438ad20a71849d,41,59),(0xb7f9fd2dba917d8a4c,42,52),(0x1b3945397dc70fc0c90,43,43),(0x28b4084b5191194fa886,43,45),(0x8883deaddf905cd1d494,43,47),(0x1f0386fb408a4911e2a8,43,51),(0xc9c734e582021f6f0ef,43,52),(0x7effe320fbecdd50c607,43,55),(0x2d0c1efe00b4626499efe,45,53),(0x1034aeb4634ce63f6bfb7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2969

namespace W113Vega13.C04.N2970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6a55c8f,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702012f02]⟩,⟨2,0x96f5fce,0x1210010000111,[.raw 2 0x1df7fd5 33 0x1370206a03805d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e17]⟩,⟨2,0xb8d87f,0x1110020000111,[.raw 2 0x15fffd5 16 0x13702013801360131012d012802240c]⟩,⟨2,0x7598907,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020137012f012c06]⟩,⟨2,0x2569f94,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x685423f,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370130012f06012c02]⟩,⟨2,0x4bbd79b,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xce5c394,0x1011010200110,[.raw 2 0x1d77fd7 40 0x196370196367d3302933201962d062b012901fa220a2078163c1401fa0a04bf1901380137012806]⟩,⟨2,0x274f36e,0x110210001111,[.raw 2 0x35f7f55 12 0x1310130012c022408013202]⟩,⟨2,0x56d00e3,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0xd174b5,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801360131022408]⟩,⟨2,0x42c616,0x100101211001,[.raw 2 0x37ddd7d 40 0x13801370128060196370196367d3302933201962d062b012901fa220a2078163c1401fa0a04bf19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2970.length) := [(0x98657,0,0),(0x130c5c,0,1),(0x130988,0,2),(0x130a7e,0,3),(0x130a26,0,4),(0x130966,0,5),(0x130a32,0,6),(0x130860,0,7),(0x130b59,0,8),(0x130b02,0,9),(0x130927,0,10),(0x130b2c,0,11),(0x1309fa,0,12),(0x98637,1,1),(0x130912,1,2),(0x130a12,1,3),(0x1309a0,1,4),(0x13081a,1,5),(0x130aa0,1,6),(0x130840,1,7),(0x130b2c,1,8),(0x130c3b,1,9),(0x130695,1,10),(0x130bac,1,11),(0x130dc8,1,12),(0x7a1435d9,1,49),(0x9858c,2,2),(0x130a42,2,3),(0x130b15,2,4),(0x130b6a,2,5),(0x130a39,2,6),(0x130ca4,2,7),(0x1308d6,2,8),(0x1309b2,2,9),(0x130d4b,2,10),(0x1308bb,2,11),(0x1307da,2,12),(0x98543,3,3),(0x130a59,3,4),(0x130a7e,3,5),(0x130a61,3,6),(0x130a98,3,7),(0x130a90,3,8),(0x130a70,3,9),(0x130aa7,3,10),(0x130a87,3,11),(0x130aa4,3,12),(0x899c257c,3,48),(0x978671f4,3,53),(0x9837e,4,4),(0x13090d,4,5),(0x130ac9,4,6),(0x130775,4,7),(0x130c94,4,8),(0x130c60,4,9),(0x130707,4,10),(0x130d43,4,11),(0x130f13,4,12),(0xb034a149,4,34),(0x29759dc4,4,45),(0x360e081a,4,49),(0x98682,5,5),(0x130a6e,5,6),(0x130bf5,5,7),(0x1309e5,5,8),(0x130982,5,9),(0x130cf2,5,10),(0x13096f,5,11),(0x13075f,5,12),(0x9853a,6,6),(0x130a88,6,7),(0x130a62,6,8),(0x130a1e,6,9),(0x130a2d,6,10),(0x130a6c,6,11),(0x130ab2,6,12),(0x98589,7,7),(0x130a4e,7,8),(0x1309f2,7,9),(0x130af9,7,10),(0x130a79,7,11),(0x130a16,7,12),(0x1e3056a5c,7,36),(0x69aecf14,7,49),(0x9854a,8,8),(0x130a3e,8,9),(0x130a75,8,10),(0x130a80,8,11),(0x130a51,8,12),(0x984ee,9,9),(0x130a1f,9,10),(0x130a39,9,11),(0x1309ef,9,12),(0x98797,10,10),(0x130a15,10,11),(0x13058f,10,12),(0x8cdae3e9,10,35),(0x2321427c5,10,36),(0xd3ab244c,10,45),(0x4e200d37,10,49),(0xa3772c3b,10,54),(0x98521,11,11),(0x130af7,11,12),(0x98845,12,12),(0x15a64bd1,13,49),(0x7a661e,14,43),(0x16eeb0f2,14,56),(0x2714437,15,36),(0x2c2dd5,15,43),(0x23eae7a,16,43),(0x300006,17,43),(0x41f6cca,18,50),(0xa0ae7ce,18,56),(75012,20,43),(0xe27558c,20,49),(0x58e2fc,21,43),(0xd372d7,22,24),(0x1133def1,22,36),(0x6a790fd,24,34),(0x3988e46c,24,35),(0xa221a36,24,36),(0xe30eb4d,24,47),(0x421fd02,24,50),(0x26390ab,25,49),(0x164e8aa4,26,36),(0x27b4f277,27,36),(0x226d19,27,43),(0x475d351,28,36),(0xe2ef359,29,34),(0xec587,29,43),(0x18ea3cd6,29,45),(0x1184254c,29,56),(0x28b5f405,30,49),(0x26df0b98,32,34),(0x482c3714,32,36),(0x164754c,32,43),(0x157e47d6,32,52),(0x2e8f784d,32,56),(0x341c4f3,33,34),(0xaf45ffb,33,45),(0xf13756,33,55),(0x27501704,34,48),(0x42a90f69,34,53),(0x15905374,34,54),(0x2f78b5c6,35,54),(0x364b2ca,36,41),(0x39c9d948,36,53),(0x9edace41,36,54),(0x6e21aa,37,43),(0x1bff1fa8,40,50),(0x123898,41,49),(0x90dda9,42,56),(0x5134208,43,50),(0x89b3a8,43,54),(0x8a0cd5,43,55),(0x63a63bc9,45,48),(0x6a3c0839,45,49),(0x692faadc,45,51),(0x6430c41a,45,53),(0x32c4330f,45,54),(0x19e6cbd5,50,56),(0x2f784f11,52,55),(0x7189e3d,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5384a,![5,-9,7,0,-40,3,3,-20,15,15,-13,15,10]),(0x1a73e8,![8,-13,13,0,-3,-3,-5,-13,6,6,40,5,-40]),(0x32a9df4,![3,3,-2,0,3,-4,-4,-2,2,2,-2,4,0]),(0x575c2,![11,40,-34,0,35,14,-3,17,-6,-6,8,-28,-23]),(0x59282,![0,17,-11,0,26,-27,1,-10,4,4,-26,10,40]),(3811,![40,27,-24,0,-12,-12,1,-32,18,18,-27,14,6]),(0x1c5e8af,![2,3,-3,0,2,2,0,0,-1,-1,4,-2,-4])]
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
theorem conclusion : AffineWireTree.Solves t2970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2970

namespace W113Vega13.C04.N2976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2498ab343336877368e88,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13c020f3b05370f300a2d0221041f041c0619020f0c0d2315]⟩,⟨2,0x53d62f25fb12a1f0dd60c,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x311955e1cca7c73a69a94,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13c02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x20a6d1a97aea4305a9390,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x117a57902d52cb68284ac,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x11be47ce347ff45a0f7c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x35fc51cc48b50408a140,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x118f99e617cbffa9a5c28,0x1110010001211,[.raw 2 0x15f7f75 11 0x134021935012b01261907]⟩,⟨2,0x7e6c199e846e4731cb80,0x1012010000111,[.raw 2 0x1df7fd5 22 0x13a0250375030502d01260a1e0a1d0a1a2a1201b911]⟩,⟨2,0x122c40bb619312a1fa928,0x1011010000211,[.raw 2 0x1d77ff5 23 0x13a0219331e30012b0c20021f02190a170a1202113c13]⟩,⟨2,0xe8c40ede9aa1c89999b4,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0x256b2fed540f10465534,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1320131012c022402230a013002]⟩,⟨2,0xa4392887f508b1f860,0x110210000110,[.raw 2 0x35f7fd7 14 0x13a0130012d0224080128020c04]⟩,⟨2,0xb71117dde17270fa7a8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x136022404012c020304]⟩,⟨2,0x22a12a77fc4c236257ec,0x1011010001211,[.raw 2 0x1d77f75 10 0x1310201320130012e06]⟩,⟨2,0x33ffb4624313f7b369e0,0x100200111100,[.raw 2 0x37ff55f 12 0x1300201320131012c022408]⟩,⟨2,0x51a775c7c0cbabcaf0e4,0x1011011200010,[.raw 2 0x1d75ff7 16 0x1320131012d022402230a0130020004]⟩,⟨2,0x6e4b6fccb2031153629c,0x1001201110001,[.raw 2 0x1f7d5fd 35 0x135020c045f3c323b32343230642d022b6424021f281d02180210140f01c803019b1b]⟩,⟨2,0x73b4cbe8938af3afeecc,0x1001201111001,[.raw 2 0x1f7d57d 14 0x128020c04013a0130012d022408]⟩,⟨2,0x22355af3501f4a859abc,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013c02]⟩,⟨2,0x7e0b979dba4867c6c220,0x101001210011,[.raw 2 0x377ddf5 27 0x2d302d2c022b50230e1d041c121902131012020d5a15013c020a04]⟩,⟨2,0x12dec86adc001dd13b110,0x11020001111,[.raw 2 0x3d7ff55 27 0x13b0203040f3c0535053305320a30052d14240a230212080d0f15]⟩,⟨2,0x13e5e8f0a681765d373d8,0x101201010011,[.raw 2 0x377ddf5 27 0xf390a370530052d012b1e240a1d04170812060d2815013c020a04]⟩,⟨2,0x292d8f57b3a61974350,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1320131012c022408013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2976.length) := [(0x1fb1eb6f09a46671eab58,3,38),(0x13a9a18c2a48b3d634d4,3,41),(0x5c5a2e3f4a179c97ccc4,3,42),(0xba8d4e535ef4871b74d8,13,13),(0x3cb6b3c5f8632a4d97b68,13,14),(0x45a7ac38587e1d05e5b8,13,18),(0x26f6642a12876bbb74538,13,51),(0x1690692bed6c147bbc7f8,14,51),(0x1a8f388f44f43a204b4d8,15,32),(0x1238c013fe7f827e8dcc8,15,48),(0x461754fded9c7ed987964,15,52),(0xd2a69fc4cfb825f2fb1c,16,48),(0x3e242db601cc25b38056,17,43),(0x4eb829338a3fec27b5108,18,18),(0xb4b2a15fb641b8ff7a4,18,43),(0x2bf21071bf042f95adf84,18,45),(0x6f0a54ec6b8334b2b3b8,19,43),(0xd60e8fd84faf20739a58,20,32),(0x42ea9aed454938c8579f0,20,53),(0x6b289fb731b9c1896f60,20,59),(0xe90685bce6625ed9c400,22,23),(0x7b306dfc291e684f7ae8,22,26),(0x2100183b43796a6128698,22,31),(0x150876aadcf221373b7c,22,60),(0x26581fad2025591c5dba0,23,25),(0x246464368c9aaa2713d0,25,33),(0x727c494fdd810b2442fd4,25,49),(0xb836cecd6062151a25030,26,35),(0x5ebc4bb2f3b20ca4689b4,26,52),(0x7a574a0da571706b4b980,28,29),(0x48b85b84827476bec1f0,28,43),(0x1c70f12e6aebb00a22e30,29,29),(0x45bae0783f4e81be4ee4,29,43),(0xf2664cff96ee09ac1348,29,48),(0x333dcd786530a671ad840,29,53),(0x25419b7482e71458502d8,29,57),(0x1897369ae03908c6f5c58,30,33),(0x60df5c177db0c27ae14,30,43),(0x6b074fd3c1d1b3d5dcac,30,59),(0x2dd4e33d0b193a672d080,31,32),(0x239d00acd5b962e05ff0,32,41),(0x162a26fadc2a3a245f46,32,43),(0xba60ceb4237458f6e74e8,33,35),(0x20126e1228d51b179dc28,33,45),(0x16523d32f22126229a1a8,33,51),(0x2f3327230ed65be14bec8,35,38),(0x3807e36215406f036ed28,35,41),(0x2b134a0e3d7db20e9c9c,36,41),(0x1b9ad6cc1570a172efa4,36,42),(0x29ca5bfdb0d7b802b2f8,38,51),(0xe124622bc46ae32274a4,38,55),(0x158506fc83b199353c14e,38,60),(0xc1acd4df3457fe21a6a,39,43),(0x2156e2ddf7e920e2b08c,39,52),(0x3d408f8e6a3e1ca1266e,39,59),(0x47b978752fc082ab908,41,43),(0x7aa9dd4f8a43d543dd9e,41,48),(0xd2f3dcd22daf7d06907a,41,55),(0x314499dad5e023393cc6,41,59),(0x6809b6d13893930b0a82,41,60),(0x153b337b9438cdf7e30,42,43),(0x32dc990d67811927f300,42,52),(0x50fa0118e38c792fa8ca,42,59),(0x54f58ecf36f051d2d4a0,42,60),(0x195045275924bceb2746,43,45),(0x3459b1f57954a314c773,43,55),(0x4b94a3065d23b4c4ff81,43,57)]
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
theorem conclusion : AffineWireTree.Solves t2976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2976

namespace W113Vega13.C04.N2977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x12d4ce86b2dd6b88ce2,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x393fcd9d10c8e306e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xb5330564ae4a58a5c0,0x1110020001111,[.raw 2 0x15fff55 29 0x13402053b0a370a360f3505330530142d1e24021902180417020f1e19]⟩,⟨2,0x1c22b40174b1cefb16,0x1110010001121,[.raw 2 0x15f7f5d 11 0x134021937012b01291907]⟩,⟨2,0xb9ca833aedbc0a2d68,0x1210010001111,[.raw 2 0x1df7f55 27 0x13402053914350a3319322330192d05250a22021d0612020d3717]⟩,⟨2,0x5a56810b020956a764,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0xd117c72f52948ed44e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xef0f38d89deeabeb1c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x2d58f24c93e1e558e6,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04013b020604]⟩,⟨2,0x9200b11378559daa24,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1330222020c06012802]⟩,⟨2,0xd3424f53b7b216b98,0x1101110200,[.raw 2 0x3f5d5ff 11 0x1935012b01261907013402]⟩,⟨2,0x62c733cb1a514b172c,0x2101111000,[.raw 2 0x3fdd57f 25 0x137020f3a0a380534052d0a220220021d0212020f020e1915]⟩,⟨2,0x34c84aa4ed3aa9376,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,0x2956b47e1087b55a14,0x1012010000111,[.raw 2 0x1df7fd5 22 0x13a0250375030502d01260a1e0a1d0a1a2a1201b911]⟩,⟨2,0x2530d991331e41b056,0x1012010001111,[.raw 2 0x1df7f55 27 0x13102053914350a3319322330192d05250a22021d0612020d3717]⟩,⟨2,0x16e790a79a1142b0634,0x111001020011,[.raw 2 0x357dff5 10 0x13c0201360224020306]⟩,⟨2,0x20ce14bbbe92f60d8c,0x1101121000,[.raw 2 0x3f5d77f 12 0x13702013c01360134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2977.length) := [(0x25be3aec60ad77632a,3,38),(0x6431310dbc0a2e36998,10,18),(0x2058ff5b6af6474a638,10,31),(0x426a88b910fe12856,10,42),(0x63f0ed15657b540460,10,57),(0x12fbcd34480c0773fe4,12,14),(0x3c2b13b7f183464d380,13,52),(0x18447fa854809effec,14,43),(0x20a28acb9f62757dce,14,45),(0x84900c5e2b84233f3c,14,52),(0x845679e37790997d4e0,15,35),(0x4abf2e287dc685b7bcc,15,36),(0x238f55b9ca1b8741490,15,52),(0x1798f0aef30c0f11a54,15,59),(0x14a6c15534b4b7c202,17,43),(0x3b6b517d476ed7708e8,17,52),(0x3eff5ab80e088997fc,18,43),(0x31f3a3a32e8200eeb20,18,47),(0x39f0f59c2b6a6816160,20,59),(0x11985f18713fdcab5b4,22,32),(0x33213b9de9e74e1afac,22,35),(0x121182f4d682266146c,22,52),(0x252df6f6c50bf0885de,23,50),(0x12fe6e2f154f2565922,24,59),(0x71fa3877247331b4fc,25,25),(0x2bc665ad3634d9ab8c1,25,49),(0xc4dadd00c92e330be7,25,50),(0x8dfa26ea2a1eca72bd,25,55),(0x251802ca01f540c1e17,25,59),(0x888f528b41616c10004,26,36),(0x14cd23425b45e7a83c,28,35),(0x1577a7c6f23aa07dac8,28,36),(0xefece30506028a03a4,29,29),(0x9169009752ef282e8f4,29,35),(0x2f756aee1c5924bf436,29,60),(0x16c7f73234e090bff6,30,55),(0x496c505c0dbcc2231f6,31,59),(0x534d7ecc9358fd8c0c,32,32),(0x89b21f90d752cca4c,32,39),(0x25db626543e7602ba8,32,43),(0x16b220725e442b055e0,32,45),(0x10d8414c334c3489920,32,48),(0xa57beda0350b282af4,33,34),(0xe0de62c1497d0810268,33,36),(0x72f353dd38915e8cbd0,33,45),(0x7675585e27dfea5a66,33,52),(0xdf1e56ef8963435a40,34,43),(0x31c092dbe37d2b12fec,34,53),(0xa02060ba34e9579fb68,34,60),(0x49a3d86a33c2026626,35,41),(0x49303f5577e00feb8a,35,43),(0x30cfdb7b6a8fc77c92,35,60),(0x61ba0cfe2121ce0de2,36,38),(0xae8d7b3d349ab63ae6,36,41),(0x9f8df8a88a7101d3ba,36,42),(0x80ce8506ef9d344af0,38,55),(0x21bef86682c9e142c,39,43),(0x5a42611232e728b43,39,50),(0x35c27cf243d726d0ef,41,55),(0x1a136d4c2ebd5071e8,41,59),(0x1e491b843652b3562,43,43),(0x5270ad1365909173ea,43,45),(0x197297260263afaf65,43,48),(0xc904ecb7e02c6f3b03,43,50),(0x6fec7fc228f3023f5e,43,52),(0x3ef2dd9da9937e3760,43,58),(0xe64484e0bc4c456f2a,45,46),(0x1b4f80207caa6b0616f,45,50),(0x15fef82ed73744d58f2,45,51),(0x855e1899db8190af8b5,45,58),(0xb812676c0400d955b0,48,48),(0x35034578f8fc4dc2b4e,51,51),(0x5e1c1daea428b30a980,51,58),(0x1511507b16510665f59,51,59),(0x215b5f3896482b97f3b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2977

namespace W113Vega13.C04.N2979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x30b61,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,93547,0x1112010000111,[.raw 2 0x15f7fd5 25 0xf3a0a380534052d0a220220021d0212020f020e1915013702]⟩,⟨2,1214,0x1110010001121,[.raw 2 0x15f7f5d 11 0x134021937012b01291907]⟩,⟨2,69390,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3fbc6,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1e892,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x326b6,0x11010200110,[.raw 2 0x3d77fd7 14 0x13c01330132022208013b020004]⟩,⟨2,21770,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1320131012c022402230a013002]⟩,⟨2,21904,0x1100101211001,[.raw 2 0x17ddd7d 14 0x13b020004013c01330132022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2979.length) := [(3448,0,0),(6263,0,1),(3803,0,2),(5414,0,3),(6124,0,4),(5101,0,5),(4815,0,6),(5234,0,7),(6158,0,8),(6172,0,9),(4466,0,10),(6308,0,11),(5518,0,12),(4099,1,1),(4070,1,2),(5999,1,3),(6391,1,4),(4320,1,5),(4482,1,6),(4727,1,7),(6085,1,8),(6061,1,9),(4049,1,10),(5749,1,11),(5567,1,12),(3436,2,2),(6093,2,3),(4495,2,4),(6094,2,5),(6362,2,6),(5769,2,7),(4783,2,8),(4797,2,9),(6438,2,10),(4707,2,11),(5365,2,12),(2571,3,3),(5314,3,4),(5315,3,5),(5291,3,6),(5360,3,7),(5309,3,8),(5307,3,9),(5361,3,10),(5360,3,11),(5338,3,12),(3389,4,4),(5388,4,5),(4762,4,6),(5172,4,7),(5608,4,8),(5610,4,9),(5677,4,10),(5916,4,11),(5254,4,12),(0x398ea7,4,36),(3345,5,5),(5117,5,6),(5577,5,7),(4831,5,8),(4828,5,9),(6314,5,10),(6045,5,11),(4301,5,12),(3359,6,6),(5983,6,7),(5501,6,8),(5483,6,9),(5903,6,10),(4420,6,11),(6605,6,12),(0x7434a,6,45),(2846,7,7),(5459,7,8),(5471,7,9),(5839,7,10),(5142,7,11),(5864,7,12),(2998,8,8),(5987,8,9),(4769,8,10),(5503,8,11),(6025,8,12),(3004,9,9),(4773,9,10),(5468,9,11),(6049,9,12),(3487,10,10),(5076,10,11),(5205,10,12),(0x8d5d5,10,24),(0x124a15,10,34),(0x10834f,10,35),(3373,11,11),(4262,11,12),(3643,12,12),(0x131f70,12,57),(0xcc0af,13,34),(0x7a48e,13,45),(15631,13,52),(0x91c36,14,52),(0x4c3bb,15,35),(0x11a363,15,36),(0x107050,15,60),(22576,16,43),(0x37dc4,18,59),(0x8c4a2,20,60),(0x1542e7,21,36),(0x24947,21,60),(0xc123d,22,36),(0xbd925,24,35),(0xd567b,24,36),(0x2d586,24,45),(0x3037e,24,47),(0x45a6d,24,50),(0x614fc,24,59),(0x5fce0,25,58),(0x7d6fa,25,60),(0x2b760,28,36),(24387,28,55),(0x59d3f,29,36),(53772,29,45),(48591,29,48),(0x8a607,32,34),(0x5a0d9,32,36),(12277,32,43),(0x8e74b,32,45),(0x1b415,32,59),(0x75fc5,33,45),(0x5ff49,33,52),(72690,34,43),(0xc8353,34,51),(0x1bf666,34,54),(0x170e4d,34,60),(0xa0091,35,47),(0x148ccf,35,50),(0x281ed,35,55),(90400,36,38),(0x1da78,36,41),(94565,36,48),(0x1f4ae,36,54),(0x50b76,37,55),(1093,38,43),(17428,38,45),(596,39,43),(1006,42,43),(140,43,43),(2245,43,48),(32131,43,51),(35306,43,58),(0x6e689,44,60),(0x14e02c,45,50),(0x3f99c,45,51),(0x47030,45,53),(0x40fd3,45,54),(0x12a851,45,58),(0x15e89e,45,60),(0xa245a,47,54),(0x58553,47,57),(0x26716,48,59),(64116,49,54),(0x20122,49,57),(0x8e6c1,52,53),(0xb1f68,54,59),(0x24306,55,55),(0x3fbaa,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![8,-12,11,0,-40,6,6,-25,12,12,2,13,0]),(42976,![4,4,-4,0,1,-2,-2,-1,2,2,-4,2,0]),(51,![36,39,-36,0,5,-19,-20,-13,21,21,-40,21,0]),(1201,![4,-5,-2,0,6,28,-26,-5,-12,-12,4,28,-40]),(1008,![7,30,-22,0,40,-8,-15,-3,0,0,6,0,0]),(39428,![1,1,0,0,1,3,4,1,-4,-4,2,-4,0]),(797,![3,15,-12,0,-9,-24,20,21,11,11,-30,-29,40])]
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
theorem conclusion : AffineWireTree.Solves t2979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2979

namespace W113Vega13.C04.N2981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x206efc35248a489fc232e,0x1110020001111,[.raw 2 0x15fff55 27 0x13402053d05370a360a35053305300f2d1424021d021806171917]⟩,⟨2,0x319037c5cc64d1aeb667bc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2e08df6db02dfa8db1442,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x5f21d2a8f7d9faaef45ca,0x1110010001121,[.raw 2 0x15f7f5d 11 0x134021937012b01291907]⟩,⟨2,0xd146912b1d115b5d83606,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b013a012c06]⟩,⟨2,0x1cbd4a1d287266437c670,0x100100111200,[.raw 2 0x37df57f 10 0x13002013a012f012e06]⟩,⟨2,0x828609fed72ac717b6c0a,0x110210000110,[.raw 2 0x35f7fd7 16 0x13a0130012d022408013b013a012806]⟩,⟨2,0xc5af305643a554bddc2f2,0x110210001110,[.raw 2 0x35f7f57 16 0x1310130012d022408013c013a012806]⟩,⟨2,0xac621fb8feed8980adce,0x1110210000110,[.raw 2 0x15f7fd7 14 0x13b023a0130012d02240a012802]⟩,⟨2,0x1725ea7e2991825dbd7f46,0x1012010000111,[.raw 2 0x1df7fd5 22 0x13a0250375030502d01260a1e0a1d0a1a2a1201b911]⟩,⟨2,0x33845e1098cc1d773d444,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013b013a013006]⟩,⟨2,0x4968ad12378015ad8d3ce,0x211011001011,[.raw 2 0x3d75f75 12 0x12c020304013c013a013006]⟩,⟨2,0x4d5dd5b402c745a56ef02,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b013a012c06013002]⟩,⟨2,0x4eda1724a43e0a6ef9f0a,0x1011010001211,[.raw 2 0x1d77f75 17 0x13102193c19351930192e012b0126320d]⟩,⟨2,0xd3c6d9232b047fec9c8d2,0x1010010201110,[.raw 2 0x1df7f57 23 0x13d013b013106053c1e391e3501290a20021c0a123c0f]⟩,⟨2,0xd6fb617592a31b8bef264,0x1010010200110,[.raw 2 0x1df7fd7 27 0x13d013b013a060a39053705300221021e061c0219021706121e13]⟩,⟨2,0x40962b3171a27a72a547c,0x1010200110,[.raw 2 0x3f77fd7 16 0x13d0138013706013c01340128020a08]⟩,⟨2,0x261f60584b45fa795bb78,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13d023b023a012c01280a013002]⟩,⟨2,0x691b66c1ce99f43510ea2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020306012c02]⟩,⟨2,0xad8d402c24c6bf59c2640,0x1010010101120,[.raw 2 0x1df775f 34 0x13d013b0131066e3b73390530052b021f021e601d0218301702130412040d01f519]⟩,⟨2,0xe0893030918155c4f2cea,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13602012c0224020306]⟩,⟨2,0xd3b853395c8510c9bdb8,0x101101010021,[.raw 2 0x375ddfd 34 0x6e3b73390530052b021f021e601d0218301702130412040d01f519013d013b013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2981.length) := [(0x7e50859d32a339be27fdc,3,38),(0xf0287243ba7f50b26e58,3,39),(0x18bbfedb7501d4c6cc25d4,13,13),(0x1c86c1cbc3e8772e57f2d8,13,24),(0xb99fda3425f2b3ffe543c,13,29),(0x1c1f3fc7630c5fc6ad012e,13,49),(0xb3f930164f9a463fd2f24,15,33),(0x108f11d9a0dc78e62c13e,15,43),(0x160c7cec32f114f7d9593e,15,52),(0x78a25c80a30422d56ad1e0,15,61),(0x1404c708130bcde7ca7ea,16,43),(0x6b1719e202f526907871c0,18,59),(0x6b73ed3d1d3365a6ae01a8,18,60),(0x2cd264a62827d5a9c2e6c8,21,45),(0x84c13a63579104cca2056,21,61),(0x19a4f8b8eea615f0d8635e,22,52),(0x45b82cd1440449bc6b011c,23,36),(0x10052656a074868a6f1cbc,23,61),(0x70a6cbeec7d81a943fd38,24,24),(0xc5f6b610553b1f670653c,24,29),(0x1cad019d32b836e5c8a57c,24,49),(0x3be48a63234a2b4f0c846a,24,61),(0x970a8bcf5c82fceb278fc,25,29),(0x105e5de51416126f1ad990,25,36),(0x1c42df969d17377dca7af4,25,49),(0x16f0b615b15806c63c2306,25,58),(0x68b8d09837c456e8c95cc8,25,61),(0x2c9082216dd1345df7e488,26,36),(0xf25deb3e7b2f6a5a68896,26,49),(0x3e04ff3755ebc3d4181480,26,52),(0xd4376a0f3498147ef7500,26,61),(0x24239a441aa3d1f784370,29,29),(0x5a13f1c44c15dc953c8f0,29,33),(0x156b040eafa2df69c3cf2,29,43),(0x53a91bf16a31421913a78,29,48),(0xeb5f112a6f7c5e47cab8a,29,57),(0x431c51e379197ec7c33ab2,30,58),(0xa27a05b014a935659b9e4,31,31),(0x1ad282148d5a13d66d20a4,31,36),(0x2418df0977961b305782b6,31,45),(0x353a12ba92d5a0945aaec2,31,52),(0x5fd602b8df18f4a13ba950,31,58),(0x599aa13bd68609785b1e5e,31,61),(0xcc48f0c6495e128117fa4,32,32),(0x3237d1e17a81ae2c48005a,32,45),(0x9b742a5aa6d6a4019a5468,33,36),(0x21cc8b9e8453422010b650,33,45),(0x3598d728bc28ded58f2142,33,52),(0x62a9f53332ac0cb020369c,33,61),(0x5111d85c3dc3e587a29c6,34,43),(0x1292587608e9476f2dfc50,36,38),(0xb0ef41db5c9384b691ac6,36,41),(0x7049221baed334efd23b,38,43),(0xa8b2f5845681379fba435,38,52),(0x4246449c6c0b4bbda8d8d,38,61),(0x2b95c8e1d19588ab7793c,39,55),(0x18008e99d12e69bfe5fa1,39,57),(0x69b499c07852cc54a604,41,55),(0x6b13935d1531f51a6d39c,41,58),(0x19f4758d565cc63ca1349,41,61),(0x3e5fbb15d9078acd6cd75,42,52),(0x19c729e3782bafeb9a470,42,57),(0x7ec3117c76e8438ed92b,43,43),(0x839a37b67c563fd6a6721,43,45),(0x131a07966a3e21d1a732b,43,48),(0x6083ddb5907bcf4d8c6d1,43,49),(0x7b280e0875d13addc3dbb,43,52),(0x89c781391c2c3c83ba1ee,43,58),(0x1b4063207ecca8e6b0deb6,43,60),(0x5f7071480080736ee4110f,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2981

namespace W113Vega13.C04.N2982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,66304,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013202]⟩,⟨2,0x20e80,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,0x1c940,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13b013a012e06013702]⟩,⟨2,0x1f400,0x1112010000111,[.raw 2 0x15f7fd5 27 0x53c283a23381e34052d0126322202200a1d021c080e5a17013702]⟩,⟨2,34602,0x1110010001121,[.raw 2 0x15f7f5d 11 0x134021937012b01291907]⟩,⟨2,0x19ff5,0x100100111200,[.raw 2 0x37df57f 10 0x13002013a012f012e06]⟩,⟨2,0x25d7f,0x200100111100,[.raw 2 0x3fdf55f 10 0x13002013b013a012c06]⟩,⟨2,28524,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b013a013006012c02]⟩,⟨2,22642,0x100100211100,[.raw 2 0x37dfd5f 14 0x13002013a012f012c022402230a]⟩,⟨2,76205,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,1748,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13a012f012c022402230a013002]⟩,⟨2,13127,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013b013a013006]⟩,⟨2,24466,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b013a012c06013002]⟩,⟨2,88657,0x12010100110,[.raw 2 0x3df77d7 12 0x13a01370133022208013d02]⟩,⟨2,2394,0x1102101011001,[.raw 2 0x17ddd7d 12 0x13d02013a01370133022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2982.length) := [(769,0,0),(1804,0,1),(1168,0,2),(1547,0,3),(1360,0,4),(1542,0,5),(2186,0,6),(1820,0,7),(1230,0,8),(1209,0,9),(691,0,10),(1185,0,11),(2130,0,12),(0x25c38e,0,52),(0xafaa9,0,60),(861,1,1),(1268,1,2),(1503,1,3),(1518,1,4),(1292,1,5),(1846,1,6),(1508,1,7),(1454,1,8),(1515,1,9),(1333,1,10),(1445,1,11),(1684,1,12),(814,2,2),(1505,2,3),(1300,2,4),(1474,2,5),(1420,2,6),(1774,2,7),(1560,2,8),(1623,2,9),(2207,2,10),(1615,2,11),(1276,2,12),(751,3,3),(1525,3,4),(1537,3,5),(1477,3,6),(1527,3,7),(1524,3,8),(1495,3,9),(1520,3,10),(1550,3,11),(1577,3,12),(0x1f0bc4,3,35),(0x42646,3,60),(689,4,4),(1618,4,5),(1822,4,6),(1786,4,7),(1420,4,8),(1395,4,9),(1309,4,10),(1379,4,11),(1796,4,12),(731,5,5),(1527,5,6),(1481,5,7),(1655,5,8),(1603,5,9),(2003,5,10),(1605,5,11),(1359,5,12),(834,6,6),(1095,6,7),(1388,6,8),(1376,6,9),(1139,6,10),(1399,6,11),(1587,6,12),(0x17b83f,6,52),(525,7,7),(1635,7,8),(1640,7,9),(1675,7,10),(1659,7,11),(1144,7,12),(0xc4b6f,7,58),(776,8,8),(1515,8,9),(1336,8,10),(1528,8,11),(1559,8,12),(759,9,9),(1315,9,10),(1493,9,11),(1554,9,12),(767,10,10),(1372,10,11),(1329,10,12),(0x2db943,10,40),(0x4144d6,10,46),(0x6cdb28,10,48),(0xc8607,10,53),(0x706f4,10,54),(0x97b50,10,57),(766,11,11),(1555,11,12),(776,12,12),(25751,14,43),(0x30ebe,14,52),(0x165bf0,15,36),(0xbbd6d,15,49),(0x1a6ef,16,58),(36715,17,52),(0x9eb4f,21,36),(73104,21,52),(0xae031,22,36),(0x53842,22,55),(0x157f62,22,58),(0xb5256,23,36),(0x7c884,23,55),(11314,24,43),(0x6a10a,25,36),(0x3134c,25,55),(0xc39dd,25,58),(0x1bd0b,26,36),(0x1fd9b,26,58),(69044,27,52),(1406,31,43),(24020,32,43),(0x64429,32,45),(0x12071b,33,34),(0x132c5b,33,36),(0xeca99,33,45),(0x74015,33,52),(0x1a96b8,34,46),(0xb0477,34,48),(0x7986a,34,51),(0x1ca941,35,48),(0x167b66,35,54),(0xea309,35,55),(0x2649d,36,43),(0xa42ed,36,46),(0x1ea5ab,36,53),(0x1f102f,36,54),(0x1884ce,36,58),(0x3305d,37,55),(2581,38,43),(1784,39,43),(0x13c70b,40,45),(0x4d347,40,59),(6484,41,55),(22384,41,58),(28702,43,51),(69900,43,61),(0xc8b82,45,46),(0xa12f0,45,48),(96945,45,49),(0x43b72,45,54),(0x2892a7,45,58),(43356,49,54),(0x164707,51,58),(40463,54,55),(0x4a8f0,57,60),(3460,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29,![27,5,-10,0,-3,8,-30,-21,15,15,28,15,-40]),(2390,![40,17,-21,0,12,-16,14,-15,1,1,-23,1,13]),(67372,![0,3,-2,0,4,0,-1,1,-1,-1,0,-1,1]),(720,![15,1,-1,0,8,-22,-40,-22,27,27,-6,27,-14]),(27988,![1,4,-4,0,4,4,-2,2,-2,-2,3,-2,-3]),(906,![40,6,-7,0,20,-20,-15,-30,15,15,3,16,-11]),(2638,![5,-19,-37,4,-4,-22,32,24,11,11,40,7,6])]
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
theorem conclusion : AffineWireTree.Solves t2982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2982

namespace W113Vega13.C04.N2983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x63ba0b3,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x76add4f,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,0x6b5fb85,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,0x1041804,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020a04013702]⟩,⟨2,0xfad760,0x2110010001111,[.raw 2 0x35f7f55 6 0x13402013202]⟩,⟨2,0x2a04af4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x8eeea67,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0xb4d0591,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0xc974e67,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13301320131022208013a020004]⟩,⟨2,0x1025083,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020306]⟩,⟨2,0xc9873e,0x100101211001,[.raw 2 0x37ddd7d 14 0x13a020004013301320131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2983.length) := [(0x7159c,0,0),(0xe29e5,0,1),(0xe2840,0,2),(0xe2c9f,0,3),(0xe2d61,0,4),(0xe2b8c,0,5),(0xe2d5e,0,6),(0xe2cf5,0,7),(0xe2b7b,0,8),(0xe2b85,0,9),(0xe2a4b,0,10),(0xe2b83,0,11),(0xe2ea4,0,12),(0x7190e,1,1),(0xe3213,1,2),(0xe294c,1,3),(0xe27d6,1,4),(0xe2a69,1,5),(0xe2953,1,6),(0xe2934,1,7),(0xe2b7e,1,8),(0xe2aca,1,9),(0xe2b5a,1,10),(0xe2b8e,1,11),(0xe2909,1,12),(0x7192c,2,2),(0xe29a5,2,3),(0xe28da,2,4),(0xe2aa4,2,5),(0xe2b01,2,6),(0xe2ae7,2,7),(0xe29cf,2,8),(0xe291a,2,9),(0xe29ab,2,10),(0xe29b1,2,11),(0xe2b16,2,12),(0x7161e,3,3),(0xe2cb3,3,4),(0xe2c05,3,5),(0xe2bba,3,6),(0xe2bfe,3,7),(0xe2c00,3,8),(0xe2c29,3,9),(0xe2c62,3,10),(0xe2c14,3,11),(0xe2b99,3,12),(0x8e0fbdcc,3,50),(0x7145e,4,4),(0xe2bd0,4,5),(0xe2cee,4,6),(0xe2a17,4,7),(0xe2e6f,4,8),(0xe2eb6,4,9),(0xe2ac8,4,10),(0xe2e7e,4,11),(0xe2d98,4,12),(0x7161e,5,5),(0xe2c14,5,6),(0xe2c64,5,7),(0xe2b42,5,8),(0xe2b78,5,9),(0xe2bb7,5,10),(0xe2b3b,5,11),(0xe2bd9,5,12),(0x7156f,6,6),(0xe2ba7,6,7),(0xe2baf,6,8),(0xe2bce,6,9),(0xe2d67,6,10),(0xe2bab,6,11),(0xe2972,6,12),(0x71544,7,7),(0xe2caf,7,8),(0xe2cdc,7,9),(0xe2c3e,7,10),(0xe2ca2,7,11),(0xe2a45,7,12),(0x71571,8,8),(0xe2b20,8,9),(0xe2b83,8,10),(0xe2af7,8,11),(0xe2c81,8,12),(0x715ad,9,9),(0xe2bc3,9,10),(0xe2b25,9,11),(0xe2cb0,9,12),(0x714d0,10,10),(0xe2b50,10,11),(0xe2e71,10,12),(0x21472706,10,22),(0x130a3f133,10,36),(0x4d85d87,10,43),(0x8f775dff,10,48),(0xe2d4105,10,51),(0x8a69594,10,57),(0x71568,11,11),(0xe2c7b,11,12),(0x713fd,12,12),(0x3d6f4a96,12,57),(0x1522f624,13,34),(0x12f82c67,13,49),(0xc1113fa,14,45),(0x335626b5,15,36),(0xd936be,15,49),(0x11b0bdf,16,43),(0xe819390,16,49),(0x1413d311,18,52),(0x6f24eab,18,58),(0x6e12814,20,36),(0x26e69221,21,36),(0x264040d3,22,49),(0xb5b0805,23,36),(0x7f4bd4a,23,49),(0x4ded66f,23,52),(0x25602c5,24,29),(0x2fb09369,24,34),(0x11ce53ff,24,35),(0x1a5a0087,24,49),(0x7881c91,24,50),(0xaf8f0a2,24,52),(0x46603aa9,25,36),(0x2081dcb4,25,49),(0x1566ac80,25,50),(0x326f6bbc,27,36),(0x225ee04,29,34),(0x1eec4dee,29,45),(0x1540c3cb,29,55),(0x37db84f,30,36),(0x84ffff,32,43),(0x124dec3d,32,45),(0x2db59fab,33,34),(0x1a70c061,33,36),(0x19d8ef54,33,45),(0x3674fee9,33,52),(0xc81f1c,34,51),(0xe42a3e6,34,54),(0x78283b81,35,54),(0x3e1303c,36,38),(0xad965aeb,36,49),(0x36f5d459,36,51),(0xa697444d,36,54),(0xf9e9a49,37,49),(0x63aed,39,43),(0x206dc7,42,43),(0xd3961,43,43),(0x81f45a,43,45),(0x1293565,43,48),(0x406ec54,43,50),(0x5ad1bc8,43,52),(0x2145fba,43,54),(0xa6c93bbc,45,49),(0x73fd7d6,45,50),(0x2ceb42fd,45,51),(0x206c1788,45,53),(0x56fc67e3,45,54),(0x2511cf3,45,57),(0x52461047,48,55),(0x35b056af,49,51),(0x97fa477,49,56),(0x3e8f0ccb,50,55),(0x843d01e,50,58),(0x22c7eb64,52,53),(0x1ce85ef9,52,54),(0x13bf40cb,52,57),(0x152fbe2b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b2245e,![1,-1,1,0,-4,0,1,-2,1,1,-1,1,0]),(0x3f403,![5,-12,10,1,-40,1,8,-16,14,14,-11,14,5]),(0x44017,![21,-9,9,-5,2,5,-20,-11,6,6,28,6,-40]),(0x7616ebf,![4,2,-2,-4,1,-2,-1,-1,1,1,-2,1,1]),(0xb2652,![1,31,-23,-1,40,-13,-21,-4,6,6,8,6,0]),(0x1b6d98,![3,-5,7,2,4,-27,8,-17,9,9,-35,10,40])]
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
theorem conclusion : AffineWireTree.Solves t2983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2983

namespace W113Vega13.C04.N2984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c0cc,0x1210010001111,[.raw 2 0x1df7f55 27 0x13402053819350a33193228301e2d05250a22021d0612020d3c17]⟩,⟨2,96229,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13402013702]⟩,⟨2,0x2bf6a,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020a04013702]⟩,⟨2,23541,0x1110010001112,[.raw 2 0x15f7f57 6 0x13402013502]⟩,⟨2,44189,0x110012001111,[.raw 2 0x35f7f55 10 0x1340133012806013202]⟩,⟨2,15893,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x36082,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,98520,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201340132012c06]⟩,⟨2,16003,0x1012010001111,[.raw 2 0x1df7f55 27 0x13102053819350a33193228301e2d05250a22021d0612020d3c17]⟩,⟨2,97093,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701360134022408012c02]⟩,⟨2,26716,0x1201010000111,[.raw 2 0x1f77fd5 10 0x1380201390130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2984.length) := [(29935,0,0),(59292,0,1),(58989,0,2),(58193,0,3),(58744,0,4),(60533,0,5),(59045,0,6),(59401,0,7),(58436,0,8),(58476,0,9),(59085,0,10),(58475,0,11),(59469,0,12),(29793,1,1),(59217,1,2),(58359,1,3),(58864,1,4),(59673,1,5),(58959,1,6),(59405,1,7),(58854,1,8),(58788,1,9),(59195,1,10),(58909,1,11),(59185,1,12),(29808,2,2),(59088,2,3),(58533,2,4),(58596,2,5),(59446,2,6),(58770,2,7),(59519,2,8),(59409,2,9),(59342,2,10),(59520,2,11),(58806,2,12),(30004,3,3),(59561,3,4),(58608,3,5),(58754,3,6),(59332,3,7),(59536,3,8),(59524,3,9),(59070,3,10),(59504,3,11),(59110,3,12),(29960,4,4),(58846,4,5),(58802,4,6),(59495,4,7),(59174,4,8),(59188,4,9),(58993,4,10),(59161,4,11),(59293,4,12),(0x1b9e3b,4,34),(29519,5,5),(60029,5,6),(58472,5,7),(58949,5,8),(58977,5,9),(59442,5,10),(58954,5,11),(58810,5,12),(29393,6,6),(59380,6,7),(58756,6,8),(58802,6,9),(58854,6,10),(58754,6,11),(59496,6,12),(29388,7,7),(59175,7,8),(59187,7,9),(59136,7,10),(59154,7,11),(58884,7,12),(0x20e327,7,57),(29620,8,8),(59232,8,9),(58989,8,10),(59196,8,11),(59068,8,12),(29634,9,9),(59039,9,10),(59244,9,11),(59072,9,12),(29851,10,10),(58976,10,11),(58356,10,12),(0x3103e2,10,45),(0x11b16a,10,48),(0x3c56bb,10,52),(29594,11,11),(59042,11,12),(29939,12,12),(0x1ef69,12,43),(0xb1317,12,48),(0x1db3c9,12,53),(0x3e8f3,13,34),(0x1f4b4,14,52),(0x152eca,15,36),(17848,15,43),(0x5447e,16,49),(8743,19,43),(0xc1e35,21,36),(63411,22,51),(0xa82c9,23,49),(0x19f8b,23,57),(6262,24,49),(15333,25,54),(0x10a8a8,26,36),(69140,29,29),(0x6879d,29,34),(61,29,43),(0x48a02,29,48),(0x6c13f,29,52),(0x19cf5,29,53),(0x66eac,30,49),(0x93b81,31,36),(77085,31,57),(2110,32,43),(0x82ffb,33,34),(0x24490,33,36),(58566,34,43),(0xa8407,34,49),(0x31174e,34,52),(0x688acf,34,53),(0x1a2d5b,34,54),(0x896cc,34,57),(48783,35,49),(0xc4c1f,35,54),(0xf774a,35,57),(0x15cb9e,36,40),(31442,36,41),(0x61222,36,46),(0x1f3d7b,36,53),(0x1053f5,36,54),(0x1053ba,36,57),(45787,37,43),(40485,39,49),(31714,39,51),(0x3f023,40,57),(1285,42,43),(1181,43,43),(16774,43,48),(4463,43,50),(38731,43,51),(11175,43,54),(0x15a08d,45,46),(0x30059d,45,48),(0x1473f5,45,49),(0x294d72,45,53),(8321,45,54),(0x678a5,45,57),(24916,46,52),(0x260f2a,48,48),(0xba592,48,49),(0x18f7e3,48,57),(0x6c0e9,49,51),(0x17519a,49,54),(0x34a79,50,55),(0x148a49,52,52),(0x1b5065,52,54),(0x7c3df,53,57),(0x1ee5fc,54,55),(0xa3ca8,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(826,![2,-24,26,1,-40,5,20,-17,10,10,-11,10,18]),(1899,![1,-7,8,0,-15,13,-2,-2,4,4,39,4,-40]),(68,![40,13,-13,-31,-12,31,14,-2,-16,-16,3,-16,7]),(1567,![26,18,-13,5,3,-40,30,-27,9,9,5,9,-12])]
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
theorem conclusion : AffineWireTree.Solves t2984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2984

namespace W113Vega13.C04.N2985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x14949582cd0ffb65cfe50,0x1210010001111,[.raw 2 0x1df7f55 15 0x13402013501320130012d020b020b]⟩,⟨2,0x1543a4f322ec280eb61e4,0x1110010001112,[.raw 2 0x15f7f57 6 0x13402013502]⟩,⟨2,0x91cd158e1e801dc810a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0xf99e4190471edd60de4,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1b85bcdafe41918c96258,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x17d52e4e7f8bac5a70c8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xae3f276a54f72d873310,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701360134022408]⟩,⟨2,0x1369904a704703101460,0x1012010001111,[.raw 2 0x1df7f55 15 0x13102013501320130012d020b020b]⟩,⟨2,0x4c7952452f12cf417bd4,0x110012001111,[.raw 2 0x35f7f55 10 0x1370134012e06013202]⟩,⟨2,0xc3ef04c48eb5bb3a6e8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x3608014a0b78d3027dcc,0x1101210001,[.raw 2 0x3f5ddfd 33 0x1350204bf3402932f02932d0b2b012608fe230a200a1a01fa10640f0a0d099717]⟩,⟨2,0xd432caddb2e285c0d3dc,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2985.length) := [(0x4e7cf6603c8f2954a6cf0,10,31),(0x41842d2c1bc757971002c,10,44),(0x462428dc80305f9df1dd4,10,53),(0x1b4bebd07d1cd53b9c89c,12,43),(0x4ac904deaa0c0744b650,13,29),(0x479a90d5d05a7936244,13,43),(0x18f6cd3b93c327d768dd0,13,52),(0x62edd74209ba2cae7e00,14,18),(0x842a0af904c7bb4513e,14,43),(0x1a26280cad0e46330bb04,15,52),(0x6307e7915a133a52c73c,16,56),(0x213be818e7bf375439810,18,50),(0x98d58ddd16d3df7c85a,19,43),(0x307bf080496ac03dd0b64,20,56),(0x27d9077330a766a864cf0,22,36),(0x1326748fb3e66247133e0,24,24),(0x252e804b167d0c68d0f8,24,34),(0x48a180e564c2617623f60,24,36),(0x18989b7589cd260999aa,24,43),(0xa8c5b7ef1673d8e1bd72c,24,52),(0x169d6acd0c5569a5d5a00,24,56),(0x1db943ca12a0ce7f92f78,25,29),(0xf1e6c39a9a99fe85f484,25,34),(0x3a64631d3b95ccf0e84ec,25,36),(0x6f889bfa1f22b9993106,25,49),(0x2d0541a3c697419ea39d0,25,54),(0x45836f37f0e9d1b9dcfd4,26,34),(0xbbdbe3f58c867a5dbe6c,26,36),(0x1599accb78dfeae1bfb70,26,52),(0x268167242a28b4f6817a0,26,56),(0x17b9bb53955add010261c,27,45),(0x1c61fc480b15f0f5ee614,28,45),(0x8bdfb9b0e8326ef60fb8,29,29),(0x4215c4603f8559c577fdc,29,34),(0xaae0571eda4c915a5758,29,35),(0x1e7dfc4405901edae18,29,43),(0x3163c1d4405195f6a95bc,29,44),(0x935bd40c1a73ed91b3ace,29,48),(0x3642bde37852c87d6ec0,29,52),(0x38b9cc971b5db509746ca,30,49),(0x2c8482d343a60847b0,30,56),(0x1f7343bc592fd0553cdc0,31,56),(0x3484bcd3100ddaf7a1598,32,45),(0x247b4446f05fac3a6c6e0,32,48),(0x5fa769ea33ea0e75b82c,34,34),(0x145ce209f223e8c2bbdffa,34,53),(0x18326a7889113cad240d2c,34,54),(0x2ca3d1ef97abd03660366,34,56),(0x13755c0d5d04ac8b573b0,36,41),(0xa11d4c7988196d95a1d0,36,43),(0x117195a51750730b2439a4,36,46),(0x1188b4652717bce3e323c0,36,53),(0x46fd5d296311fef278b3c,36,54),(0x27b017936613ff86b045,39,48),(0x5dd932d8f282175164cf6,40,50),(0x311158ee818a7891fe25,41,49),(0x4a189ed0e97d2ec65978,41,56),(0x4588e9dafee3aa3784,42,42),(0x6c1c11961647a057ec1,42,43),(0x33bb3e69e3214a0d9c8e,42,49),(0x15b20ed3f80db6a81d88,42,53),(0x2f8bf6a58905c17647,43,43),(0xa1533a0b4a27c65d2b2d,43,45),(0x85d91bfee7c1604e2d8d,43,48),(0x15e908dba90335142f2f,43,52),(0x535df4b087f6756405c9,43,54),(0x57422e20b7e42474a2c7,44,49),(0x3b70a076c87694a562886,45,46),(0x41020e87b0bd975b12fa4,45,49),(0x92281e4e51695785e9714,45,53),(0x54ff98f90702fd3259446,45,54),(0x6fb4ca34525e235ea0172,46,49),(0x99bfc11f7e8333f58e84,47,54),(0x5d406d5b3a191a130c3af,48,48),(0x9f426463d86d428d30592,48,52),(0xfafde147170719cc46f39,48,56),(0x422b0a0105746cbf16daf,49,54),(0x2fe045426b8350a85838e,50,53),(0xfdcee14a12457d1f99376,54,55),(0x33b213654d1a998340dc0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2985

namespace W113Vega13.C04.N2988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a9c1,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,13757,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x370f4,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,84085,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,5671,0x1010010201110,[.raw 2 0x1df7f57 31 0x136022402230605350f340a30052e0a2c0a240a22021d0612020e14001917]⟩,⟨2,55428,0x1110010201110,[.raw 2 0x15f7f57 14 0x13602240223020b080134020004]⟩,⟨2,56820,0x110210001111,[.raw 2 0x35f7f55 12 0x1310130012c022408013202]⟩,⟨2,21472,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013402]⟩,⟨2,58490,0x2101110000,[.raw 2 0x3fdd5ff 8 0x134020131020b04]⟩,⟨2,44579,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013102240223020b08]⟩,⟨2,0x1e963,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020134020b04]⟩,⟨2,77404,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,10206,0x1011010001210,[.raw 2 0x1d77f77 12 0x1360201320130012e020008]⟩,⟨2,46752,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2988.length) := [(2903,0,0),(6550,0,1),(7119,0,2),(7296,0,3),(7332,0,4),(6470,0,5),(6406,0,6),(5763,0,7),(6765,0,8),(6760,0,9),(5574,0,10),(7009,0,11),(0x2cc7b3,0,12),(0x1bea9e,0,35),(0x367ca2,0,36),(0x104b24,0,44),(0x3d506d,0,45),(3060,1,1),(7713,1,2),(6474,1,3),(5826,1,4),(6862,1,5),(6998,1,6),(5877,1,7),(7210,1,8),(7241,1,9),(6126,1,10),(6239,1,11),(6965,1,12),(2936,2,2),(6556,2,3),(7011,2,4),(5569,2,5),(6897,2,6),(7630,2,7),(5921,2,8),(5926,2,9),(7767,2,10),(8502,2,11),(6462,2,12),(0x5fbd16,2,36),(0x47df1,3,3),(0x1712b3,3,4),(5387,3,5),(7383,3,6),(6597,3,7),(6618,3,8),(6604,3,9),(0x9f5e95,3,10),(7812,3,11),(6977,3,12),(0x1028f5,3,32),(92210,3,48),(0x1840ef,3,49),(0x50c0e2,3,53),(2811,4,4),(6230,4,5),(7568,4,6),(6551,4,7),(7214,4,8),(7233,4,9),(6804,4,10),(6419,4,11),(6447,4,12),(3842,5,5),(6816,5,6),(8043,5,7),(6467,5,8),(6448,5,9),(8094,5,10),(5511,5,11),(5459,5,12),(2978,6,6),(6043,6,7),(6460,6,8),(6439,6,9),(5932,6,10),(6887,6,11),(7339,6,12),(2633,7,7),(7508,7,8),(7497,7,9),(5257,7,10),(4800,7,11),(7250,7,12),(3084,8,8),(6206,8,9),(7252,8,10),(7103,8,11),(6247,8,12),(3098,9,9),(7221,9,10),(7070,9,11),(6234,9,12),(2507,10,10),(4835,10,11),(7457,10,12),(7026,10,43),(0x16d885,10,45),(3781,11,11),(8118,11,12),(3072,12,12),(76522,12,43),(0xe9c8e,12,49),(10902,14,43),(0xb276f,14,54),(0x13c3aa,15,36),(0xadba4,22,36),(0x201be,24,35),(0x52ba0,24,54),(0x157119,26,36),(0x4e7f5,28,36),(0x68f95,29,48),(60834,29,53),(0x97ee7,31,36),(0xa33fb,31,54),(2905,32,43),(41608,32,45),(56629,32,54),(0x1711ba,33,34),(0xdad6f,33,36),(0x4b1a7,33,45),(0x157ea4,34,36),(3484,34,43),(0x478e9,34,48),(0x1eb2c6,34,49),(0x13a5d5,34,52),(0x360326,34,53),(0x37d868,35,48),(0x4cb28f,35,49),(0x5915e,35,53),(0x135e32,36,40),(0xb701a,36,46),(0x8bc3e,36,48),(0xaadeb,36,49),(13101,37,43),(1628,38,54),(1236,42,43),(22479,43,45),(17132,43,48),(1716,43,51),(0xb5bd1,44,49),(0x64ad3,45,46),(0x3b287,45,53),(0x8f2f9,46,54),(0x1579f2,48,54),(0xe45ee,49,49),(0x50905,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29967,![0,2,-1,0,2,-2,-1,-2,0,0,-3,2,4]),(381,![0,3,-8,-39,-3,19,-1,7,4,4,-16,-40,28]),(15357,![0,3,-3,1,4,-1,-2,2,-2,-2,1,3,0]),(281,![4,-27,26,-5,-40,6,21,-24,24,24,-9,-28,3]),(15943,![0,0,1,1,1,-3,1,-2,0,0,-2,2,4]),(15207,![4,-1,3,-1,-2,-2,0,2,-1,-1,2,4,-2]),(609,![40,-7,31,-14,-23,-24,-3,16,-8,-8,17,36,-17]),(54483,![1,1,1,0,0,-3,0,0,-1,-1,-1,4,1]),(13,![10,10,11,-3,0,-29,-3,-4,-6,-6,-7,40,11]),(90424,![0,2,1,-4,-1,2,-1,1,-2,-2,2,0,-2]),(58,![1,-10,35,-2,-37,-1,40,-17,-10,-10,-3,13,13]),(2637,![40,1,5,13,-4,-3,-6,4,-1,-1,7,0,-2]),(819,![1,-19,40,-6,-35,-1,38,0,-6,-6,-10,-6,-9]),(1628,![15,0,10,40,11,-34,8,-14,-2,-2,-11,35,11]),(19948,![2,1,-2,-1,-1,-2,2,3,-1,-1,4,2,-2]),(45,![19,12,-23,-13,-13,-23,20,35,-11,-11,40,23,-24])]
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
theorem conclusion : AffineWireTree.Solves t2988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2988

namespace W113Vega13.C04.N2991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,46248,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x3c5b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,62464,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013402]⟩,⟨2,24616,0x110210001111,[.raw 2 0x35f7f55 12 0x13701360131020308013202]⟩,⟨2,0x1b938,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,5256,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,2990,0x110210001110,[.raw 2 0x35f7f57 12 0x13702030401360132013106]⟩,⟨2,19698,0x1110010201111,[.raw 2 0x15f7f55 12 0x13102240223020b08013402]⟩,⟨2,0x26ca9,0x1011010200110,[.raw 2 0x1d77fd7 40 0x3c23702ac3503f43202932d0c2b012a012903c22302b616141003c20c04d80a08b3190136020304]⟩,⟨2,5690,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,0x1a6bd,0x101001020011,[.raw 2 0x377dff5 12 0x1380201350224020a020308]⟩,⟨2,82269,0x101001010021,[.raw 2 0x377ddfd 29 0x138020533192f142d012b6e2402191416041402100a0f0a0a0a034119]⟩,⟨2,3225,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,16458,0x1000110121100,[.raw 2 0x1fd775f 12 0x13502240203060138020a04]⟩,⟨2,16030,0x2101110000,[.raw 2 0x3fdd5ff 8 0x134020131020b04]⟩,⟨2,87778,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013102240223020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2991.length) := [(972,0,0),(1406,0,1),(1660,0,2),(0x2cef0b,0,3),(2049,0,4),(1950,0,5),(1876,0,6),(1957,0,7),(1830,0,8),(1781,0,9),(1924,0,10),(2247,0,11),(2039,0,12),(0x440f8,0,13),(0x4ebecb,0,35),(1796,1,1),(2382,1,2),(1279,1,3),(1729,1,4),(1325,1,5),(1628,1,6),(1461,1,7),(1502,1,8),(1628,1,9),(1250,1,10),(1043,1,11),(2025,1,12),(1963,2,2),(1492,2,3),(1117,2,4),(1493,2,5),(1378,2,6),(1713,2,7),(1446,2,8),(1552,2,9),(1958,2,10),(1919,2,11),(397,2,12),(1020,3,3),(1907,3,4),(2038,3,5),(1978,3,6),(1924,3,7),(1998,3,8),(1993,3,9),(0x36b500,3,10),(2012,3,11),(0x16e48b,3,12),(42299,3,15),(0xe1a15,3,18),(0x3e65d,3,23),(0x17725b,3,34),(0x4e882,3,37),(72971,3,38),(0x9e988,3,53),(0x1d067b,3,54),(1142,4,4),(1776,4,5),(1987,4,6),(1984,4,7),(1707,4,8),(1711,4,9),(1729,4,10),(2288,4,11),(2796,4,12),(1024,5,5),(2109,5,6),(1920,5,7),(2107,5,8),(2093,5,9),(1905,5,10),(1796,5,11),(1844,5,12),(870,6,6),(1879,6,7),(2135,6,8),(2065,6,9),(2136,6,10),(1633,6,11),(1629,6,12),(974,7,7),(1821,7,8),(1785,7,9),(1981,7,10),(2222,7,11),(1968,7,12),(0x469aa8,7,49),(1128,8,8),(2216,8,9),(1853,8,10),(1387,8,11),(1720,8,12),(1082,9,9),(1837,9,10),(1357,9,11),(1674,9,12),(884,10,10),(2193,10,11),(2023,10,12),(0xd3bfe,10,34),(0x57ab0,10,35),(0x47477,10,45),(1670,11,11),(2216,11,12),(0x7842ed,11,36),(0x95550,11,49),(0xd44b5,12,12),(73965,12,43),(78577,12,48),(0x2c34a3,12,49),(0x1eebaf,12,56),(0x44260,13,34),(98096,13,36),(0x2506a,13,44),(48160,13,54),(92544,15,36),(1724,16,43),(17982,18,43),(26279,22,43),(69082,25,34),(67926,25,54),(0x5ca1a,26,36),(0xd199f,27,36),(0x9d67d,28,36),(7929,32,43),(0x83bbd,32,45),(32256,33,34),(26017,33,45),(0x704a7,34,56),(0x35185d,35,48),(0x40b004,35,49),(0x153b15,35,52),(0x1251f8,35,53),(0x262b61,35,55),(0x268632,36,46),(0x1b5041,36,49),(0x1c60a9,36,53),(0x29ca33,36,55),(0x16b6bd,36,56),(1199,39,43),(290,43,43),(15880,43,45),(7869,43,48),(29821,43,55),(0x1e08bb,45,49),(0x6ecec,45,51),(0x4ff2f,45,52),(0xefeeb,45,53),(0x1ca619,45,56),(0x47f4f,46,49),(0x15c7e1,49,49),(0x1730e7,49,55),(0x16c7e9,49,56),(0x41d0a,51,51),(0xc5a06,53,54),(0xe734a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35578,![0,0,2,0,-4,0,2,-2,0,0,-2,1,2]),(836,![1,18,-30,-4,19,-7,1,0,-7,-7,-10,3,40]),(923,![9,-13,14,1,8,-6,-9,8,-16,-16,7,40,5]),(678,![2,-2,-4,0,9,11,-28,0,6,6,33,-3,-40]),(0x1f928,![2,1,1,0,1,-2,-1,-1,-1,-1,-1,4,-1]),(158,![18,-12,-10,0,-18,27,40,37,-36,-36,36,16,-4])]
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
theorem conclusion : AffineWireTree.Solves t2991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2991

namespace W113Vega13.C04.N2993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x2d3399275cd29f4b773d6a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0x62c0b1519d3dd546c938cc,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x25a523696c14dc4fb8e4a4,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x33c92b36af7d1d54518950,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x7fc32a0f9b963f141e814,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x9cba73a2c799f2977acac,0x1110010201110,[.raw 2 0x15f7f57 16 0x1330222020c02030801360134013106]⟩,⟨2,0x4254c12f2c6e407ee2ad84,0x1001010201110,[.raw 2 0x1f77f57 31 0x32391e310a30192f3c2d022b1e231e220e1a02160a12140c55190136020a04]⟩,⟨2,0xdddaa6556222ab030c2c8,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1320131012c022402230a013002]⟩,⟨2,0x38eeaa32ab9585248612,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0xcb5ecdc7a2605f93563e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3d2eea7807e081b8bb922,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0xda3db7fd3e8889f75292,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x2526c802d01d9054b2da2,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13701360131020c080134020304]⟩,⟨2,0xb6c169b6bbdf5fed9ef1c,0x1011010001211,[.raw 2 0x1d77f75 11 0x131021936012b01261907]⟩,⟨2,0x1b0c4fa414ff427457f9a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x135022404012c020304]⟩,⟨2,0xc1daa0e399b3384b6eac2,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013902]⟩,⟨2,0xf8ced460f68073bac8ca6,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013902]⟩,⟨2,0x8503e6299749b1df094ec,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,0x2277a73154c20ccaa5914,0x1011011200010,[.raw 2 0x1d75ff7 18 0x1320131012d022402230a01360131013006]⟩,⟨2,0x8cba97f230a4f35929772,0x1011012000110,[.raw 2 0x1d77fd7 12 0x13301320131060136020304]⟩,⟨2,0x893f14588e42eada09c42,0x1000120110101,[.raw 2 0x1fdf5dd 14 0x13601350131022408012d020304]⟩,⟨2,0x3ecc6e1fed3166427f1b0,0x1000120111101,[.raw 2 0x1fdf55d 12 0x13901360131020408012d02]⟩,⟨2,0x68762eff6616d44dc8f54,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13601340131060137020c020306]⟩,⟨2,0x874b75c66fe650dfe73d4,0x1201111001,[.raw 2 0x3f7d57d 8 0x128020137020c04]⟩,⟨2,0x2434c21b50329ca29f6b2,0x100101210001,[.raw 2 0x37dddfd 31 0x1360202932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩,⟨2,0x71b687f9037fb9e64a35e,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1320131012c022408013002]⟩,⟨2,0x295bef0806a08fe5e0176,0x1001102110001,[.raw 2 0x1f5f5fd 12 0x13601320131060133020304]⟩,⟨2,0x31d725449023435efc004,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121902131012020d5a15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2993.length) := [(0x348b8f157cc128304ed982,3,38),(0x3fba4830d031cc57785b0c,13,13),(0x18922410de13eab38b83a4,13,14),(0x3847dd24e0ccce515bf35c,13,18),(0x28fcdaab62de8568f160a,13,43),(0x48f6291c1e5dee9dadf304,13,45),(0x36eaf99037b876e6d9500,14,33),(0x66e7a78c1856caddb08bb6,14,51),(0x24e2a3f8c2e188c94def5a,15,48),(0x7732786fdc3fc17a5e576,16,43),(0x43726ca5c02961bda3202,16,48),(0xfb68ad2df224f82269cb4,16,53),(0x2b26f25aaf58ca72b14584,18,18),(0x4819deaddc1bbb8fd5846,18,43),(0x82b4924e80a9912fd53ec,19,43),(0x44a2399dcc2a0e4630058,21,33),(0xeb4fbb60315cb63139004,22,22),(0x279e69fbf38f6ac079b010,22,31),(0x32d209fe973a14d363b4f8,22,33),(0x2449a8331cccc90a58f6a,22,56),(0xb13cbe12572281531a358,23,25),(0x36f0df8860ebf78ee0e8d8,23,35),(0x26854820694f6efa2dc22,23,43),(0x1fbad39212a9176ff5b928,24,35),(0x1ad516fad003e94aec80c,24,43),(0xc8d621f27d074f66bf64c,25,25),(0x667cc3203ce3671d2ff88,25,26),(0xc6f39ffad4a8bb67fa0604,25,49),(0x98a911e10e1b283052aed4,26,35),(0x1b2f5c80dd174b7aee2e56,26,57),(0x86f982bd60d01ef1703314,28,29),(0x36273cdf74db5e2b431db0,28,54),(0x656beaf899f34fd97aace,29,43),(0x64eef8c9b1212e2410e236,29,45),(0xa9f868d97a5672db67b958,29,52),(0x2020241a2cc1b3d26d53ba,29,54),(0x41c4279caee7a764de6c2,30,49),(0xfb5c41beca7acdc1c353c,31,32),(0xb46de5e2b1343e68f53f8,31,46),(0x2e71062a2fc7f99687f24c,31,56),(0x159f2719969166ba525f9c,32,33),(0x21d0e9a16dbe0a5b3ebe12,32,54),(0x44ac340060b83f0fc026,32,56),(0x5fd2170d076481f1a1e1ce,33,46),(0x1b9fb1c459b0dab1d5905e,33,54),(0x498a9ca7588490692f96f0,35,38),(0x346d1d32f8b0c68e5849aa,35,41),(0x268db86638117c205949e0,36,38),(0x136d505e63798de879b21,38,45),(0x171dda73272759662bcc13,38,57),(0x427a651238e6a9d40a31,39,43),(0x369e14c7ae20481d5821b,39,49),(0xf9aae2b08fecec1272cd2,41,48),(0x102bb514d007ec3c746ee9,41,49),(0x613e7882684dd6ce41e24,41,52),(0x1993a3921a96309af152fd,41,57),(0x9184a56830e735b0fd47c,42,49),(0xc3e7ea722c0f259e124d7,42,52),(0x61a10309f05e24c657da,43,43),(0xc115ad13415fe7678093f,43,45),(0x2ca3b4d188bc5a19a280a,43,47),(0x220886e3b7d3a6eeb2b41,43,55),(0xac12955aec45b3a1454bf7,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2993

namespace W113Vega13.C04.N2994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x312ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1f87f,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,4478,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,33227,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013902]⟩,⟨2,36177,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,62500,0x1110010201110,[.raw 2 0x15f7f57 16 0x1330222020c02030801360134013106]⟩,⟨2,15771,0x1010010201111,[.raw 2 0x1df7f55 35 0x13102240223064b364b3501c834193201e13001e12d032a02261e1d14133c1203f417]⟩,⟨2,30938,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,18276,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,15888,0x110210001111,[.raw 2 0x35f7f55 12 0x1310130012c022408013202]⟩,⟨2,19504,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x1fac4,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013402]⟩,⟨2,0x19f30,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013802]⟩,⟨2,37103,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13402012e020c020306]⟩,⟨2,5810,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402012e0222020c020308]⟩,⟨2,59374,0x1012010001111,[.raw 2 0x1df7f55 31 0x131024b364b3501c834193201e13001e12d032a02261e1d14133c1203f417]⟩,⟨2,15346,0x1011010200110,[.raw 2 0x1d77fd7 33 0x32397d3832356432642d062b012a01962232160a0f0a0e140d01fa190136020304]⟩,⟨2,43864,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13202012e020304]⟩,⟨2,18141,0x1001010121100,[.raw 2 0x1f7775f 10 0x1350203040139022404]⟩,⟨2,16980,0x110101020011,[.raw 2 0x35ddff5 10 0x1390224040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2994.length) := [(2170,0,0),(4864,0,1),(3343,0,2),(0x63e8f2,0,3),(4207,0,4),(4148,0,5),(3909,0,6),(3480,0,7),(3607,0,8),(3599,0,9),(3056,0,10),(3046,0,11),(0x27000,0,12),(0x6776d2,0,36),(1890,1,1),(2207,1,2),(4162,1,3),(4345,1,4),(4697,1,5),(4343,1,6),(3572,1,7),(3906,1,8),(3963,1,9),(2964,1,10),(3138,1,11),(5206,1,12),(1852,2,2),(4055,2,3),(3842,2,4),(3563,2,5),(3648,2,6),(4567,2,7),(4147,2,8),(4063,2,9),(4845,2,10),(4869,2,11),(3263,2,12),(1835,3,3),(3745,3,4),(3718,3,5),(3757,3,6),(3677,3,7),(3741,3,8),(3743,3,9),(3706,3,10),(3724,3,11),(0x6c1693,3,12),(74802,3,15),(0xff7dc,3,32),(0x10411d,3,33),(0x23bf1a,3,48),(0x2d51a3,3,49),(0x350513,3,53),(0x631cdb,3,56),(0x7dd2e,3,57),(1789,4,4),(4016,4,5),(4172,4,6),(3229,4,7),(3687,4,8),(3762,4,9),(3071,4,10),(3513,4,11),(4553,4,12),(2021,5,5),(3838,5,6),(3492,5,7),(3667,5,8),(3671,5,9),(3365,5,10),(3077,5,11),(4026,5,12),(1838,6,6),(3836,6,7),(3666,6,8),(3651,6,9),(3677,6,10),(3529,6,11),(3770,6,12),(1895,7,7),(3828,7,8),(3849,7,9),(4008,7,10),(4258,7,11),(3620,7,12),(1922,8,8),(3817,8,9),(4047,8,10),(3763,8,11),(3325,8,12),(1923,9,9),(4084,9,10),(3740,9,11),(3308,9,12),(2284,10,10),(4450,10,11),(2886,10,12),(0x3a08b9,10,54),(2504,11,11),(3226,11,12),(0x13a11a,11,36),(2361,12,12),(0x55999b,12,36),(41058,12,43),(0x404c40,12,49),(0x12ebf1,13,36),(0x87747,13,49),(29037,14,43),(22524,18,43),(91229,23,35),(24367,24,35),(14064,25,35),(0x27800,26,35),(0x714f5,26,36),(8881,29,43),(2511,32,43),(0x4c358,32,45),(0x8b1ab,33,34),(0x9d2e9,33,45),(2042,34,35),(0x9af59,34,36),(49268,34,43),(31407,34,48),(0x23a1bf,34,49),(0x154c07,34,53),(0x31a76,34,56),(0xeb85a,35,49),(0x1015c9,35,53),(0x13d744,35,54),(0x1ee479,35,55),(0x2fcd9e,36,46),(0x31ab2e,36,48),(0x1bd977,36,49),(0x23ea5a,36,55),(2760,43,43),(28273,43,45),(40528,43,48),(22161,43,50),(39275,43,54),(0x29592,43,56),(0x1e31ba,45,49),(0xb061a,45,51),(0x29645,45,53),(0x28ee40,46,49),(0x2660b,47,54),(0x18a517,48,57),(0x119d1a,49,49),(0x873ef,49,55),(0x29ec9,49,57),(0xf3d99,52,56),(76463,54,54),(0x14f8c3,54,56),(0x1ed9dc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65,![0,22,-22,0,40,-1,-20,19,-8,-12,8,-10,-15]),(1134,![0,5,5,0,14,-14,0,9,-18,-18,-18,40,38]),(46447,![0,3,-3,0,3,1,-4,0,0,0,4,0,-4]),(2461,![1,0,1,0,3,-3,-1,-3,-1,-1,1,4,4]),(347,![30,40,-36,0,23,21,7,-14,-8,-8,-34,-37,33]),(13626,![3,2,-1,0,-1,-3,4,1,-1,-1,1,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2994

namespace W113Vega13.C04.N2996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,65951,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x3305d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,71497,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,5139,0x100100211100,[.raw 2 0x37dfd5f 15 0x1300219381937192c012b0129190b]⟩,⟨2,0x2402d,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,74796,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138022d362d2d022b50230e1d041c121a02131012020d5a15]⟩,⟨2,16383,0x1110010201111,[.raw 2 0x15f7f55 12 0x13102240223020b08013402]⟩,⟨2,39083,0x110210001111,[.raw 2 0x35f7f55 12 0x1310130012c022408013202]⟩,⟨2,76260,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013402]⟩,⟨2,43387,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,80942,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013102240223020b08]⟩,⟨2,0x1ebd0,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013402]⟩,⟨2,44169,0x101001210011,[.raw 2 0x377ddf5 25 0x2d362d2d022b50230e1d041c121a02131012020d5a15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2996.length) := [(3599,0,0),(6515,0,1),(5896,0,2),(6529,0,3),(6859,0,4),(6120,0,5),(6193,0,6),(6347,0,7),(6233,0,8),(6307,0,9),(6208,0,10),(6967,0,11),(6188,0,12),(3894,1,1),(7961,1,2),(5394,1,3),(5148,1,4),(6223,1,5),(6198,1,6),(5930,1,7),(6345,1,8),(6291,1,9),(6101,1,10),(5972,1,11),(5539,1,12),(3912,2,2),(5353,2,3),(5633,2,4),(6041,2,5),(6146,2,6),(6093,2,7),(5982,2,8),(5850,2,9),(6042,2,10),(6449,2,11),(6628,2,12),(3365,3,3),(6766,3,4),(6574,3,5),(6569,3,6),(6590,3,7),(6602,3,8),(6554,3,9),(6573,3,10),(6546,3,11),(6571,3,12),(0x19542,3,31),(0xba472,3,32),(0x141bce,3,33),(0xaf6f5,3,51),(0x41c88c,3,53),(3111,4,4),(6695,4,5),(6740,4,6),(6412,4,7),(6865,4,8),(6903,4,9),(6685,4,10),(6156,4,11),(5881,4,12),(0x5a6af2,4,34),(0x7150bd,4,36),(3199,5,5),(6201,5,6),(6491,5,7),(6364,5,8),(6395,5,9),(6363,5,10),(6134,5,11),(6320,5,12),(3183,6,6),(6356,6,7),(6087,6,8),(6156,6,9),(6304,6,10),(6727,6,11),(6881,6,12),(3217,7,7),(6532,7,8),(6558,7,9),(6465,7,10),(5960,7,11),(6037,7,12),(3162,8,8),(6316,8,9),(6296,8,10),(6191,8,11),(6283,8,12),(3192,9,9),(6342,9,10),(6243,9,11),(6305,9,12),(3186,10,10),(6323,10,11),(6520,10,12),(0x7520c,10,49),(3604,11,11),(6635,11,12),(3420,12,12),(0x1b7d3,12,43),(0x238426,12,48),(0xce684,12,55),(0x7d580,13,55),(18516,14,43),(14414,14,49),(0x5027a,15,49),(0xd3613,16,48),(0x13e7b0,16,49),(37232,17,55),(4659,18,43),(0x9cdc1,18,51),(0x77fd6,18,55),(79539,19,55),(0x262d4,20,36),(0x687e9,20,55),(0x6b1a8,21,36),(0x1acf7,21,49),(0x2b271,23,36),(18238,24,43),(0x5d06c,24,45),(0x94405,24,55),(53273,25,34),(0x1b356,27,36),(0xd536c,28,36),(0x7553f,28,48),(0x45537,28,49),(0xa54cf,29,44),(0x3b687,29,45),(0x96c8c,29,48),(60025,29,53),(0x228a7,29,55),(0x6abf0,30,36),(81708,30,48),(31593,30,49),(50572,31,49),(0x78e5e,33,45),(0x18d9a4,34,35),(0x51521,34,46),(0x336f7,34,51),(0x1e9d5e,34,52),(0x1fc63,36,41),(0x46905,36,56),(11730,38,48),(11408,38,49),(7053,39,48),(0x33e80,40,52),(0x5e251,40,56),(25882,41,48),(7527,41,49),(1532,42,43),(2370,43,43),(21309,43,50),(56111,43,54),(35596,43,56),(0x2d34cf,44,49),(0xf4c90,45,46),(0x14ab82,45,51),(0x15a000,45,52),(0x791bc,45,53),(0x39b47,45,55),(0x483bc,50,55),(0xcf261,51,56),(0xbd601,52,52),(0xe695f,52,56),(0x90553,53,56),(0x86b71,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(859,![13,-25,20,0,-40,7,20,-16,15,15,8,-13,-26]),(408,![3,-11,19,0,-16,-11,19,-16,-14,-14,0,40,37]),(1080,![40,12,-5,0,6,-7,-5,-6,1,1,-7,22,-18])]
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
theorem conclusion : AffineWireTree.Solves t2996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2996

namespace W113Vega13.C04.N2997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1e1c99820cb53fb5642,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,0x1751fc702bf6b162a58,0x100100121100,[.raw 2 0x37df75f 18 0x130020138013701350131012d0424020a0e]⟩,⟨2,0x37c4d5d6514377c716e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x16c0c8ca6d62cf08390,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x300f9b581aaee0b27a0,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x13a0b231236edba5bc2,0x111001020011,[.raw 2 0x357dff5 12 0x138020a0401350224020306]⟩,⟨2,0x8229e990df7aebd72aa,0x101001020011,[.raw 2 0x377dff5 12 0x1380201350224020a020308]⟩,⟨2,0x6c0d1a521a2aa2b0a1e,0x101001010021,[.raw 2 0x377ddfd 29 0x138020533192f142d012b6e2402191416041402100a0f0a0a0a034119]⟩,⟨2,0x2d896c1f1e1b664f3bc,0x1112010001111,[.raw 2 0x15f7f55 8 0x131020b04013402]⟩,⟨2,0x25afe4ddfb7b92863fc,0x1011010200110,[.raw 2 0x1d77fd7 14 0x133013201310222080136020304]⟩,⟨2,0x13478731920355dfd10,0x1011010201110,[.raw 2 0x1d77f57 31 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817013602]⟩,⟨2,0x76e54b6e74fb3e5d38,0x1110010201111,[.raw 2 0x15f7f55 12 0x13102240223020b08013402]⟩,⟨2,0x3eb6a05318e6fe7efe,0x110210001110,[.raw 2 0x35f7f57 16 0x1310130012d02240801360132013106]⟩,⟨2,0x74625043240cf55dee0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x2027f370295608d6c6c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x6ece8313c70a31cf9a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013202]⟩,⟨2,0x33077c10f8a68e8b8e0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020304]⟩,⟨2,0x1444048e43b1a575280,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,0x10dd08cfd10c15f0e2,0x1102111000,[.raw 2 0x3f5f57f 10 0x134020304012e020c04]⟩,⟨2,0x37cd0bcfd0cea8db934,0x1101210000,[.raw 2 0x3f5ddff 12 0x13402013102240223020b08]⟩,⟨2,0x25a495f6d1d52c3fdfc,0x1201110000,[.raw 2 0x3f7d5ff 10 0x1340201310224020b06]⟩,⟨2,0x1a943b7a2e5d651488e,0x1001102111001,[.raw 2 0x1f5f57d 23 0x5370a32053105280a2402210217021604121913013302]⟩,⟨2,0x336e70644a089d8f2a8,0x1101210001,[.raw 2 0x3f5ddfd 16 0x136013401310601330222020c020308]⟩,⟨2,0x2b81f96dcc90e941ae,0x1100100111200,[.raw 2 0x17df57f 12 0x130020c0401340131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2997.length) := [(0x41ae6730a5869295518c,3,29),(0x6d0afa6653128b5fdc4,10,28),(0x213038db7c95d22e65b8,12,56),(0x1a266fd1133230887fe2,13,56),(0x6aa5041ecbdb25714cc,14,49),(0xc939cbeceb8fbc37138,14,51),(0x28a0448754fb8cd54f0,15,15),(0xcdb217e3190b4f20cbc,15,48),(0x6c10c8afda0529fb7fe,15,54),(0x9d3cdd8e3d5ea32da52,15,55),(0xda27bd2e160f5a74410,16,48),(0x34b065ba09deac96a98,16,55),(0x18b7de4312f1b36e0a88,18,35),(0x129ccb57a28e7fdeddfc,18,36),(0x223d523b21094b36a94,18,43),(0x242264691fb19c5cf4,18,48),(0xb624c6352a8244e5c00,18,51),(0x2dd4ea195631d967ab76,18,55),(0x292436c2459564587700,19,36),(0x4d3e7c40943d23ab30a,21,45),(0x7107959c7a32f9b0350,22,22),(0x1fbd6fb8a230ce462c0,22,34),(0x2ae8d0bda8aed81cd96,22,52),(0x9e15253ca4aacd9880,23,34),(0x39b827489099aaf2590,23,54),(0x1574cfc609b80b807568,24,34),(0xb37a2164ae72b1c9dd4,24,36),(0x276c4ea2ad9a18f9301e,24,55),(0x12af43505deb69a0016a,25,49),(0xf4db4eb49c387dc0be0,26,36),(0x39d96a16374ae2c9f4d0,27,36),(0xe4b783766fef1b5aefe,28,44),(0x2d86323474539da4810,28,46),(0xe0fb472cc0316d697f8,28,51),(0x1878401c01302b559bc,28,54),(0x23b4443810bf07ba0970,29,34),(0x81886682f260b3e43dc,29,36),(0x15a84f7e911844f31be,29,45),(0x2041367c1c6261faca0,29,54),(0x1cd8f667e69abcf7973e,29,55),(0x6d0afa6653128b5fdc4,29,56),(0x12d8b71c9b2a3a026b6a,30,49),(0x10d3754721f5a4b228,32,45),(0xfb6d0a497326ba992e4,32,48),(0x22b33d549286e6b0204,34,41),(0x201236b6bc90ef628fc,34,43),(0x8a6953cc9ae8b5cedfe,36,38),(0x15afae5c32e3027994a,36,41),(0x9500e0477c0c87be89d,37,51),(0x1506e3df72963286df66,37,55),(0x1c7ac9ca69e8680e354,38,45),(0x422e14625cac1ba132d,38,49),(0x2d0c0ddf93780873a2,39,45),(0x5eb7c4350d492bf0,39,49),(0x265150da56e5b27d96,41,54),(0x177e64babde9879d61,42,43),(0xdce7f30813f2d9162b,42,49),(0x9c3386b8cb4e773a0c,42,51),(0x77c9f90b19d234542c,42,55),(0x1fa9b09880fc7202fc,43,43),(0x3ed9baceb3a96fe18b6,43,45),(0x349bce63caa363524d,43,49),(0x1c3989960d51d8d07fad,44,52),(0xe38272119001a65f85d,45,52),(0xdfbe88748ef9e452d7e,45,55),(0xacdab6aa2a39c937ddc,47,48),(0x576fbbfcd63874856413,52,52),(0x6d0afa6653128b5fdc4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2997

namespace W113Vega13.C04.N2998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,43511,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020130020c04]⟩,⟨2,46635,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x30fff,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,87829,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x2b803,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x204cf,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x1c998,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,43778,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,43068,0x1110210001111,[.raw 2 0x15f7f55 10 0x1310224020b06013402]⟩,⟨2,0x18a53,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013402]⟩,⟨2,2466,0x11011000211,[.raw 2 0x3d75ff5 12 0x1340131012e060130020c04]⟩,⟨2,988,0x1110210001110,[.raw 2 0x15f7f57 16 0x1310130012d0224020c0a0134020004]⟩,⟨2,2451,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2998.length) := [(18039,0,0),(35337,0,1),(33763,0,2),(0x40fce4,0,3),(34494,0,4),(34494,0,5),(34694,0,6),(34456,0,7),(34884,0,8),(34541,0,9),(33708,0,10),(33564,0,11),(0x5af8da,0,12),(0x46ad3c,0,45),(0x1dc660,0,53),(16389,1,1),(33701,1,2),(33736,1,3),(34929,1,4),(34624,1,5),(34977,1,6),(34766,1,7),(35161,1,8),(35166,1,9),(34403,1,10),(34869,1,11),(35258,1,12),(17396,2,2),(34946,2,3),(35367,2,4),(34766,2,5),(34417,2,6),(34718,2,7),(34145,2,8),(34274,2,9),(35036,2,10),(34574,2,11),(34230,2,12),(18139,3,3),(34068,3,4),(35073,3,5),(34629,3,6),(34354,3,7),(33976,3,8),(34199,3,9),(0x55e3fd,3,10),(34871,3,11),(34244,3,12),(0x22d6eb,3,34),(16656,4,4),(34136,4,5),(34496,4,6),(33958,4,7),(34683,4,8),(34712,4,9),(33904,4,10),(34728,4,11),(34674,4,12),(0x742342,4,34),(0x297bcd,4,36),(18001,5,5),(35179,5,6),(34015,5,7),(33872,5,8),(33632,5,9),(34511,5,10),(32851,5,11),(34887,5,12),(17387,6,6),(34323,6,7),(34112,6,8),(33934,6,9),(34470,6,10),(33442,6,11),(34605,6,12),(17215,7,7),(34665,7,8),(34720,7,9),(34323,7,10),(34901,7,11),(34432,7,12),(0x31c9c3,7,36),(17362,8,8),(34673,8,9),(34273,8,10),(34709,8,11),(34262,8,12),(17355,9,9),(34410,9,10),(35016,9,11),(34045,9,12),(17365,10,10),(34840,10,11),(34305,10,12),(0xa4816,10,23),(0xeffc6,10,48),(0x3c9f2,10,51),(18165,11,11),(33499,11,12),(17302,12,12),(0x114eec,12,24),(0xe2cca,12,48),(0x20ed75,12,53),(46097,13,13),(56822,13,29),(93959,13,53),(30217,14,43),(0xb5dc5,14,49),(0x4ca61,14,53),(12839,18,49),(236,18,50),(0x35c5f,18,52),(87055,22,49),(0x22acf,23,29),(0x4ed80,23,34),(0xc334b,23,49),(0xd5c23,24,49),(0x7f6e2,24,53),(0x4c6c9,26,36),(73457,29,51),(0x28e2e,29,53),(0x7acda,32,34),(0x673b7,32,53),(0x58cdb,33,34),(0x66817,33,45),(0x809f8,33,53),(0x4e025d,34,36),(0x20719,34,43),(5931,34,51),(0x1b5a2f,35,36),(0x183a63,35,48),(0x506fd1,35,49),(0x2f0cad,35,52),(0x185063,36,36),(0x9a0e0,36,40),(0x14dc95,36,46),(0x16f48c,36,48),(0x7093d3,36,49),(0x15d155,36,51),(0x233cb7,36,52),(8572,37,43),(1758,38,43),(326,39,43),(214,42,43),(8707,42,49),(17622,43,45),(77390,43,48),(0x19095,43,49),(64894,43,50),(793,43,52),(48381,43,53),(0x21f6be,44,49),(0x1a1ef8,45,49),(0x1d9205,45,52),(0x6d003,46,49),(0x27d0f,48,51),(0x39290,50,52),(0x11f431,50,53),(0xfe13b,51,51),(90891,51,52),(0xde890,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75061,![0,2,-2,1,4,0,-1,2,-1,-1,1,-1,-2]),(269,![2,-21,20,-6,-40,1,13,-15,12,14,-13,13,18]),(0x2bc81,![1,-1,1,-3,-2,2,-1,2,1,0,3,-1,-4]),(808,![18,12,-13,-32,7,-40,-18,10,21,22,-12,30,-6]),(1900,![40,13,-14,-32,1,18,15,-5,4,-6,-18,-39,19])]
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
theorem conclusion : AffineWireTree.Solves t2998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2998

namespace W113Vega13.C04.N3000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xee50747b5acd1434621bba,0x110201000110,[.raw 2 0x35fdfd7 13 0x1934012b012a19070133020704]⟩,⟨2,0x6b7f31a1e287d476f09f6,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,0x7cdf7bfbed888b6456e71e,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x1480f1c552738d0e1f10f0,0x102100111000,[.raw 2 0x37df57f 14 0x1330130012d0601320131012e06]⟩,⟨2,0x4eb1af4a4160128fdf12b2,0x110101021000,[.raw 2 0x35ddf7f 31 0x1340232331930322e022b3222041d041a0e1914180a15040f040e100d551b]⟩,⟨2,0x86fe0e2f81554f5acb4b0,0x120101011000,[.raw 2 0x37ddd7f 12 0x1340201320131012e022208]⟩,⟨2,0x142695f67bc1949cefd5fa,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021933012b01261907]⟩,⟨2,0x54571df43ce18e2685e1e4,0x1002100111001,[.raw 2 0x1fdf57d 11 0x13302192c012b01261907]⟩,⟨2,0x44ffc5c25d32e5b24a66,0x1001210111001,[.raw 2 0x1f7757d 13 0x1330207041934012b012a1907]⟩,⟨2,0x315515c2acd6677b3d2196,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021933012b01261907]⟩,⟨2,0xaaade80ba0fba15975ea2,0x100200111100,[.raw 2 0x37ff55f 12 0x1300201320131012c022408]⟩,⟨2,0x20d8f9314db6489c184180,0x110210001110,[.raw 2 0x35f7f57 16 0x1310130012d02240801330132012e06]⟩,⟨2,0x315f6120e4229e39af42e,0x102101110000,[.raw 2 0x37dd5ff 10 0x1320130012c06013102]⟩,⟨2,0x290c2b772fd589c3a4339e,0x1001201110001,[.raw 2 0x1f7d5fd 16 0x1330132012e0601310130012d022408]⟩,⟨2,0x52f66c1b85212e620c01e,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x1320201310130012c06]⟩,⟨2,0x7e663f7b7cb0aa858a618,0x110201011000,[.raw 2 0x35fdd7f 25 0x134023233192c022b022a322432220a1f0a1914180a0e4b15]⟩,⟨2,0x12d5b51b14027899412608,0x110201011001,[.raw 2 0x35fdd7d 25 0x1340133012e063233322d032b032a32240a191e180a106411]⟩,⟨2,0x19e7837eade2fa035a8688,0x101200111000,[.raw 2 0x377f57f 16 0x1330130012d0601320131012e022408]⟩,⟨2,0x2dfe556631758358fa7304,0x1001011200111,[.raw 2 0x1f75fd5 35 0x322e222b122a012706a023141a0a1902d41714150a120a1101a00e079d190134022204]⟩,⟨2,0x125067a334e332ea3542e0,0x110110001120,[.raw 2 0x35d7f5f 37 0x1310130012d02240801af3401af33082b032a01c8230a1d50190a150a121e0e320c01e117]⟩,⟨2,0x167e47b503b6ac03992bcc,0x110100121000,[.raw 2 0x35df77f 23 0x13402220419341933192e012b02210c190c180c0e1e11]⟩,⟨2,0x10c59220fd2f935226c384,0x1001001110021,[.raw 2 0x1f7d5fd 37 0x1af3401af33082b032a01c8230a1d50190a150a121e0e320c01e11701310130012d022408]⟩,⟨2,0x1065babcc7e4390794a1c2,0x1101011020,[.raw 2 0x3f5dd7f 27 0x196347d337d2d0b2b01270a1d0a1a3c17019611012e0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3000.length) := [(0x3d86e2df9ebf45eeb7a9d0,13,13),(0x29fb8ec3efec286b50a1e4,13,14),(0xc21c496c94f7815980eda4,13,18),(0x24ee13c3e4df18501372e,13,43),(0x923c86544c65a86ea58288,14,14),(0x3fdef24dec941c84b62e4,14,39),(0x40f2018919d92c5654f514,15,16),(0x1985c302d572a24e59b760,15,18),(0x22edcd83f6b858591acb84,15,26),(0x2273f3c72a80ea0493ab30,15,31),(0x13a0fada2f480f684a37c4,16,22),(0xd22fa8bbe13384f9fe804,16,29),(0x1171e2c26ca61a9b73a974,16,33),(0x164d67e15262696dd1bcac,16,43),(0x81859179656ee210c4a0a8,16,49),(0x4cd240a3bf89bb667b63d0,17,34),(0x75f28734e38c92b8a21996,17,48),(0x13c4aa0ab1081c5b30fde42,17,51),(0xc57d8483908a78e6bd0b8,18,29),(0x2ca2237eca2f29334a9e,18,38),(0x199f08ec1711e028e39412,19,43),(0x172de6ec176fcafab1637c,20,25),(0x1756dd1c0f4ee7f707086a,20,46),(0x3646be87bbcff8ce746b0,21,25),(0x91a539c8549a15b5ab6b6e,21,45),(0x66240f625e068b9559250,23,24),(0x7d2d630c0e439e7347e118,23,34),(0x294d32440e82fcbd0d290,23,42),(0x3fb763880c3dc6cc89d3ec,24,24),(0x1cf041a437e7b7d3ae7174,24,25),(0x17510bafeee8bd6d2fc80,24,42),(0x2afbd3dcc9563d9db0f438,25,29),(0xe03b03c3a4b7b3850ceee6,25,50),(0x6a5e2d3ec672ac573cd6a8,27,36),(0x352f169f6339562b9e6b54,27,45),(0x9247b6993967e322495d6,31,41),(0x7c7162bb6d6f372d41f26,32,43),(0xcf8a1159b3db82bc6f561a,32,51),(0x7fdf60c5a5e79b6c3ec914,33,34),(0x60973921795a0c7728516e,33,45),(0x16f25a42b138c8f082c73c8,33,52),(0x839816659143d1f87b3162,34,38),(0x1dc5a9ff2c6eed3989a622,34,39),(0xe38a7cb1486827637c5f6,34,42),(0x4245b95e7a77ab76becb8,35,38),(0x324b45ba5cea7d26d365cc,35,39),(0x4ea8d2c2b14c7b5fbc1aa0,35,41),(0x3e6513e7ecc8bfb1ce233e,35,43),(0x5131b79a56c77318d0957a,36,38),(0x293364114983f726dc23b6,36,42),(0x3f2fa29332d2c073ab6aa7,38,45),(0x1bf38eb105794062394836,38,51),(0x15f5afe29d7e56c079d5a,39,43),(0xb03147d857957370bc1c9,39,46),(0x10ee918a2778e1113d7725,39,50),(0x54e01c7e6205ceeca54199,39,52),(0x102816514bba7fe3e6def,41,43),(0x1091b87f735d00597d67f8,41,44),(0x1291e7ea0b053567b68f32,41,46),(0x44fb2c1f9e7c1a7486f530,41,52),(0x49912376ef7b57ae0676,42,42),(0x4cdbbc49b1b1ae4ddb96,42,43),(0x11b5d0ef1c91d710c4c4d1,42,45),(0xa5cb708d645992025c2f3,42,50),(0x384e1ebc114bf39dca2ef3,42,51),(0x182306d8d22989c5fbc74,43,43),(0x163842b6af57576e2fcc4f,43,44),(0x25e005ca2aeff2a4e4e3d7,43,45),(0x226a95b033f55e42d52c84,43,46)]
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
theorem conclusion : AffineWireTree.Solves t3000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3000

namespace W113Vega13.C04.N3002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x44697,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,0x227e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x396f1,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,63564,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,8272,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,51996,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,5816,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1933012b01261907012e02]⟩,⟨2,0x2081c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,80452,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201320130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3002.length) := [(2890,0,0),(6472,0,1),(6559,0,2),(6680,0,3),(6599,0,4),(6724,0,5),(6332,0,6),(6415,0,7),(6253,0,8),(6403,0,9),(6455,0,10),(6357,0,11),(6529,0,12),(0x28d516,0,45),(0x704a5,0,48),(3478,1,1),(6463,1,2),(6390,1,3),(6755,1,4),(6180,1,5),(6400,1,6),(6023,1,7),(6059,1,8),(6381,1,9),(6668,1,10),(6965,1,11),(6945,1,12),(3395,2,2),(5990,2,3),(5822,2,4),(6623,2,5),(6545,2,6),(6672,2,7),(6641,2,8),(6729,2,9),(6365,2,10),(6214,2,11),(6334,2,12),(3326,3,3),(6948,3,4),(6275,3,5),(6521,3,6),(6305,3,7),(6359,3,8),(6402,3,9),(0x256be2,3,10),(6822,3,11),(0x1eacef,3,12),(0x58c1f,3,32),(0x134f54,3,33),(0x6e789,3,49),(0x308037,3,50),(3838,4,4),(5928,4,5),(6407,4,6),(5818,4,7),(5900,4,8),(6169,4,9),(6814,4,10),(7348,4,11),(7150,4,12),(0x491609,4,35),(0xfc7f38,4,36),(0x3ab95c,4,45),(0x2f9bcd,4,51),(0x3ab54,4,53),(3296,5,5),(6559,5,6),(6846,5,7),(6863,5,8),(6606,5,9),(6268,5,10),(6052,5,11),(6040,5,12),(0x493ac5,5,36),(3219,6,6),(6553,6,7),(6519,6,8),(6438,6,9),(6413,6,10),(6315,6,11),(6341,6,12),(3464,7,7),(6921,7,8),(6644,7,9),(6222,7,10),(5894,7,11),(5980,7,12),(0x36c339,7,49),(3391,8,8),(6660,8,9),(6292,8,10),(5924,8,11),(6079,8,12),(3241,9,9),(6309,9,10),(6129,9,11),(6152,9,12),(3241,10,10),(6673,10,11),(6582,10,12),(0xd1991,10,23),(20666,10,53),(3528,11,11),(6908,11,12),(0x20590,11,49),(3364,12,12),(0x4f298,12,32),(0x3cce0,12,33),(0xb4f27,12,49),(11627,16,43),(34963,16,49),(6620,17,43),(35128,17,51),(0x69889,19,51),(0x3cbf6,21,36),(2925,21,43),(4074,23,43),(2352,24,24),(0xeae75,24,35),(0x15b048,24,36),(4250,24,43),(0xee408,24,45),(0x1bafd,24,51),(0x5f6ed,24,53),(7553,25,43),(0x3dddf,25,51),(0x236dc,26,36),(0x29bc1,26,51),(0x45ade,29,44),(0x3e412,29,45),(4909,30,43),(68239,31,49),(0x104955,32,35),(0x7a75d,32,36),(35999,32,43),(0x7d2c0,32,45),(0x86810,32,51),(0xa7f16,32,53),(0x71206,33,45),(0xc3e4d,34,46),(0x311f1,34,51),(0x135c6f,35,35),(0x11332e,35,40),(3701,35,43),(0xec61a,35,48),(0xf26d6,35,49),(0x3d66a,36,36),(0x199eee,36,40),(0x15e125,36,46),(0x3221ed,36,53),(0xb0c60,40,45),(0x5680b,40,51),(0x583f2,40,53),(3256,42,43),(22272,43,47),(35183,43,48),(0x121fe6,45,46),(0x5a461,45,50),(0x4a02a,46,49),(0x46fb5,46,53),(0x2e575,47,50),(0xf2310,47,51),(0xc352a,48,49),(0xcef46,48,51),(0x13242b,49,49),(0xb5a85,49,52),(0x78b41,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82388,![1,2,-1,0,4,1,-2,3,0,-1,2,-3,-4]),(785,![1,22,-14,13,40,-21,-5,-27,-24,-13,11,31,24]),(1503,![40,5,-1,-9,-4,-19,5,-1,11,-2,-3,5,-8])]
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
theorem conclusion : AffineWireTree.Solves t3002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3002

namespace W113Vega13.C04.N3003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,62656,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04012c02]⟩,⟨2,0x3ff09,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012c020c04]⟩,⟨2,2701,0x100100211100,[.raw 2 0x37dfd5f 14 0x1300201320131012c022402230a]⟩,⟨2,0x1db95,0x100100111200,[.raw 2 0x37df57f 10 0x1300201320131012e06]⟩,⟨2,28899,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1320131012e06013002]⟩,⟨2,77839,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907012c02]⟩,⟨2,37945,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04013002]⟩,⟨2,0x262b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,62009,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1350200040130020a04]⟩,⟨2,38818,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1933012b01261907012e02]⟩,⟨2,26633,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x1de8e,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310201320130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3003.length) := [(3341,0,0),(6371,0,1),(5718,0,2),(4607,0,3),(5712,0,4),(5977,0,5),(5420,0,6),(5148,0,7),(5174,0,8),(5168,0,9),(5608,0,10),(5829,0,11),(4633,0,12),(39121,0,23),(69170,0,40),(0x8afc5c,0,45),(2296,1,1),(5647,1,2),(5537,1,3),(5794,1,4),(5053,1,5),(6076,1,6),(4526,1,7),(5550,1,8),(5860,1,9),(5211,1,10),(5494,1,11),(5361,1,12),(1959,2,2),(5827,2,3),(7379,2,4),(5662,2,5),(4638,2,6),(6021,2,7),(4980,2,8),(4827,2,9),(5316,2,10),(5397,2,11),(5144,2,12),(2406,3,3),(5100,3,4),(6055,3,5),(5665,3,6),(5133,3,7),(5809,3,8),(5827,3,9),(0x44f10b,3,10),(5608,3,11),(0x373a96,3,12),(0x14cc0d,3,32),(52198,3,49),(0x17c775,3,50),(0xd2798,3,53),(2070,4,4),(4877,4,5),(5957,4,6),(4810,4,7),(5700,4,8),(5985,4,9),(5349,4,10),(5594,4,11),(5745,4,12),(0xd0888,4,45),(2966,5,5),(5894,5,6),(5447,5,7),(5871,5,8),(5842,5,9),(6623,5,10),(5081,5,11),(5232,5,12),(1928,6,6),(6641,6,7),(5619,6,8),(5373,6,9),(6645,6,10),(5824,6,11),(5578,6,12),(34889,6,43),(0xff0db,6,51),(2837,7,7),(5915,7,8),(6124,7,9),(4345,7,10),(5704,7,11),(6185,7,12),(2767,8,8),(5397,8,9),(5767,8,10),(5517,8,11),(5618,8,12),(2592,9,9),(5640,9,10),(5537,9,11),(5623,9,12),(3109,10,10),(5215,10,11),(4346,10,12),(0x4e01e1,10,35),(0x87730,10,36),(0x53bed,10,45),(3071,11,11),(6257,11,12),(3300,12,12),(0x1afee,13,51),(0x114203,15,36),(0x6aba8,15,49),(0x7473c,15,51),(20911,16,43),(10223,17,43),(0x196b7,19,51),(16661,21,43),(0x314de,22,49),(4659,23,43),(0x4cda3,23,49),(45754,23,51),(0x84069,24,34),(0x1414ab,24,35),(0x1e4b4b,24,36),(3167,24,43),(0xd9b18,24,45),(0x364b3,24,49),(0x2d492,24,51),(0x12388c,25,36),(4632,25,43),(0xcbb4f,25,51),(0x4c0ab,26,36),(7228,26,49),(0x6dd95,26,51),(0x10f96b,29,36),(0xa11f4,29,45),(0x508be,29,51),(4569,30,43),(0x8fe84,31,49),(0x428f2,32,34),(0xca948,32,35),(0x19b079,32,36),(2093,32,43),(0xcde4c,32,45),(0x36bb1,32,48),(0x4d062,32,51),(0x24ed9,33,36),(0x6d924,33,51),(0x5fba2,34,40),(0x17b5ad,35,40),(0x255a58,35,46),(0x18bb58,35,53),(0x364a3d,36,40),(33374,36,41),(0x56e38e,36,46),(922,37,43),(306,39,43),(235,42,43),(0x71b9c,44,53),(0xf794a,45,46),(0x23dc2c,45,53),(0x1229f3,46,49),(0xd10c8,47,51),(42692,48,49),(76130,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(724,![0,1,-8,-12,-5,25,-14,23,10,5,13,-30,-40]),(642,![0,35,-33,9,40,-2,-31,21,-19,-28,2,11,5]),(9558,![0,1,-1,2,1,0,1,-4,0,-1,4,-1,-1]),(197,![1,-12,8,-22,-6,-5,-13,40,2,6,-37,5,15]),(365,![14,1,17,32,-24,-25,-33,24,9,11,40,-8,23]),(388,![2,-21,17,-2,-30,30,11,-9,16,16,29,-35,-40]),(1221,![40,12,-7,-12,13,7,-2,-9,-10,-10,8,8,-19]),(29,![10,3,4,30,1,-14,40,-18,-9,-9,-1,-12,6])]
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
theorem conclusion : AffineWireTree.Solves t3003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3003

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3003 : AffineWireTree.Solves t3003 goal := N3003.conclusion
theorem solve3002 : AffineWireTree.Solves t3002 goal := N3002.conclusion
theorem solve3001 : AffineWireTree.Solves t3001 goal := AffineWireTree.combine t3001 l3001 goal solve3002 solve3003
theorem solve3000 : AffineWireTree.Solves t3000 goal := N3000.conclusion
theorem solve2999 : AffineWireTree.Solves t2999 goal := AffineWireTree.combine t2999 l2999 goal solve3000 solve3001
theorem solve2998 : AffineWireTree.Solves t2998 goal := N2998.conclusion
theorem solve2997 : AffineWireTree.Solves t2997 goal := N2997.conclusion
theorem solve2996 : AffineWireTree.Solves t2996 goal := N2996.conclusion
theorem solve2995 : AffineWireTree.Solves t2995 goal := AffineWireTree.combine t2995 l2995 goal solve2996 solve2997
theorem solve2994 : AffineWireTree.Solves t2994 goal := N2994.conclusion
theorem solve2993 : AffineWireTree.Solves t2993 goal := N2993.conclusion
theorem solve2992 : AffineWireTree.Solves t2992 goal := AffineWireTree.combine t2992 l2992 goal solve2993 solve2994
theorem solve2991 : AffineWireTree.Solves t2991 goal := N2991.conclusion
theorem solve2990 : AffineWireTree.Solves t2990 goal := AffineWireTree.combine t2990 l2990 goal solve2991 solve2992
theorem solve2989 : AffineWireTree.Solves t2989 goal := AffineWireTree.combine t2989 l2989 goal solve2990 solve2995
theorem solve2988 : AffineWireTree.Solves t2988 goal := N2988.conclusion
theorem solve2987 : AffineWireTree.Solves t2987 goal := AffineWireTree.combine t2987 l2987 goal solve2988 solve2989
theorem solve2986 : AffineWireTree.Solves t2986 goal := AffineWireTree.combine t2986 l2986 goal solve2987 solve2998
theorem solve2985 : AffineWireTree.Solves t2985 goal := N2985.conclusion
theorem solve2984 : AffineWireTree.Solves t2984 goal := N2984.conclusion
theorem solve2983 : AffineWireTree.Solves t2983 goal := N2983.conclusion
theorem solve2982 : AffineWireTree.Solves t2982 goal := N2982.conclusion
theorem solve2981 : AffineWireTree.Solves t2981 goal := N2981.conclusion
theorem solve2980 : AffineWireTree.Solves t2980 goal := AffineWireTree.combine t2980 l2980 goal solve2981 solve2982
theorem solve2979 : AffineWireTree.Solves t2979 goal := N2979.conclusion
theorem solve2978 : AffineWireTree.Solves t2978 goal := AffineWireTree.combine t2978 l2978 goal solve2979 solve2980
theorem solve2977 : AffineWireTree.Solves t2977 goal := N2977.conclusion
theorem solve2976 : AffineWireTree.Solves t2976 goal := N2976.conclusion
theorem solve2975 : AffineWireTree.Solves t2975 goal := AffineWireTree.combine t2975 l2975 goal solve2976 solve2977
theorem solve2974 : AffineWireTree.Solves t2974 goal := AffineWireTree.combine t2974 l2974 goal solve2975 solve2978
theorem solve2973 : AffineWireTree.Solves t2973 goal := AffineWireTree.combine t2973 l2973 goal solve2974 solve2983
theorem solve2972 : AffineWireTree.Solves t2972 goal := AffineWireTree.combine t2972 l2972 goal solve2973 solve2984
theorem solve2971 : AffineWireTree.Solves t2971 goal := AffineWireTree.combine t2971 l2971 goal solve2972 solve2985
theorem solve2970 : AffineWireTree.Solves t2970 goal := N2970.conclusion
theorem solve2969 : AffineWireTree.Solves t2969 goal := N2969.conclusion
theorem solve2968 : AffineWireTree.Solves t2968 goal := N2968.conclusion
theorem solve2967 : AffineWireTree.Solves t2967 goal := N2967.conclusion
theorem solve2966 : AffineWireTree.Solves t2966 goal := AffineWireTree.combine t2966 l2966 goal solve2967 solve2968
theorem solve2965 : AffineWireTree.Solves t2965 goal := N2965.conclusion
theorem solve2964 : AffineWireTree.Solves t2964 goal := AffineWireTree.combine t2964 l2964 goal solve2965 solve2966
theorem solve2963 : AffineWireTree.Solves t2963 goal := N2963.conclusion
theorem solve2962 : AffineWireTree.Solves t2962 goal := AffineWireTree.combine t2962 l2962 goal solve2963 solve2964
theorem solve2961 : AffineWireTree.Solves t2961 goal := AffineWireTree.combine t2961 l2961 goal solve2962 solve2969
theorem solve2960 : AffineWireTree.Solves t2960 goal := N2960.conclusion
theorem solve2959 : AffineWireTree.Solves t2959 goal := N2959.conclusion
theorem solve2958 : AffineWireTree.Solves t2958 goal := AffineWireTree.combine t2958 l2958 goal solve2959 solve2960
theorem solve2957 : AffineWireTree.Solves t2957 goal := N2957.conclusion
theorem solve2956 : AffineWireTree.Solves t2956 goal := N2956.conclusion
theorem solve2955 : AffineWireTree.Solves t2955 goal := AffineWireTree.combine t2955 l2955 goal solve2956 solve2957
theorem solve2954 : AffineWireTree.Solves t2954 goal := AffineWireTree.combine t2954 l2954 goal solve2955 solve2958
theorem solve2953 : AffineWireTree.Solves t2953 goal := AffineWireTree.combine t2953 l2953 goal solve2954 solve2961
theorem solve2952 : AffineWireTree.Solves t2952 goal := N2952.conclusion
theorem solve2951 : AffineWireTree.Solves t2951 goal := AffineWireTree.combine t2951 l2951 goal solve2952 solve2953
theorem solve2950 : AffineWireTree.Solves t2950 goal := AffineWireTree.combine t2950 l2950 goal solve2951 solve2970
theorem solve2949 : AffineWireTree.Solves t2949 goal := AffineWireTree.combine t2949 l2949 goal solve2950 solve2971
theorem solve2948 : AffineWireTree.Solves t2948 goal := N2948.conclusion
theorem solve2947 : AffineWireTree.Solves t2947 goal := AffineWireTree.combine t2947 l2947 goal solve2948 solve2949
theorem solve2946 : AffineWireTree.Solves t2946 goal := N2946.conclusion
theorem solve2945 : AffineWireTree.Solves t2945 goal := N2945.conclusion
theorem solve2944 : AffineWireTree.Solves t2944 goal := AffineWireTree.combine t2944 l2944 goal solve2945 solve2946
theorem solve2943 : AffineWireTree.Solves t2943 goal := N2943.conclusion
theorem solve2942 : AffineWireTree.Solves t2942 goal := AffineWireTree.combine t2942 l2942 goal solve2943 solve2944
theorem solve2941 : AffineWireTree.Solves t2941 goal := N2941.conclusion
theorem solve2940 : AffineWireTree.Solves t2940 goal := AffineWireTree.combine t2940 l2940 goal solve2941 solve2942
theorem solve2939 : AffineWireTree.Solves t2939 goal := AffineWireTree.combine t2939 l2939 goal solve2940 solve2947
theorem solve2938 : AffineWireTree.Solves t2938 goal := AffineWireTree.combine t2938 l2938 goal solve2939 solve2986
theorem solve2937 : AffineWireTree.Solves t2937 goal := AffineWireTree.combine t2937 l2937 goal solve2938 solve2999
theorem solve2936 : AffineWireTree.Solves t2936 goal := N2936.conclusion
theorem solve2935 : AffineWireTree.Solves t2935 goal := N2935.conclusion
theorem solve2934 : AffineWireTree.Solves t2934 goal := AffineWireTree.combine t2934 l2934 goal solve2935 solve2936
theorem solve2933 : AffineWireTree.Solves t2933 goal := N2933.conclusion
theorem solve2932 : AffineWireTree.Solves t2932 goal := N2932.conclusion
theorem solve2931 : AffineWireTree.Solves t2931 goal := AffineWireTree.combine t2931 l2931 goal solve2932 solve2933
theorem solve2930 : AffineWireTree.Solves t2930 goal := N2930.conclusion
theorem solve2929 : AffineWireTree.Solves t2929 goal := AffineWireTree.combine t2929 l2929 goal solve2930 solve2931
theorem solve2928 : AffineWireTree.Solves t2928 goal := AffineWireTree.combine t2928 l2928 goal solve2929 solve2934
theorem solve2927 : AffineWireTree.Solves t2927 goal := N2927.conclusion
theorem solve2926 : AffineWireTree.Solves t2926 goal := AffineWireTree.combine t2926 l2926 goal solve2927 solve2928
theorem solve2925 : AffineWireTree.Solves t2925 goal := N2925.conclusion
theorem solve2924 : AffineWireTree.Solves t2924 goal := N2924.conclusion
theorem solve2923 : AffineWireTree.Solves t2923 goal := N2923.conclusion
theorem solve2922 : AffineWireTree.Solves t2922 goal := N2922.conclusion
theorem solve2921 : AffineWireTree.Solves t2921 goal := AffineWireTree.combine t2921 l2921 goal solve2922 solve2923
theorem solve2920 : AffineWireTree.Solves t2920 goal := AffineWireTree.combine t2920 l2920 goal solve2921 solve2924
theorem solve2919 : AffineWireTree.Solves t2919 goal := AffineWireTree.combine t2919 l2919 goal solve2920 solve2925
theorem solve2918 : AffineWireTree.Solves t2918 goal := AffineWireTree.combine t2918 l2918 goal solve2919 solve2926
theorem solve2917 : AffineWireTree.Solves t2917 goal := N2917.conclusion
theorem solve2916 : AffineWireTree.Solves t2916 goal := N2916.conclusion
theorem solve2915 : AffineWireTree.Solves t2915 goal := N2915.conclusion
theorem solve2914 : AffineWireTree.Solves t2914 goal := N2914.conclusion
theorem solve2913 : AffineWireTree.Solves t2913 goal := AffineWireTree.combine t2913 l2913 goal solve2914 solve2915
theorem solve2912 : AffineWireTree.Solves t2912 goal := N2912.conclusion
theorem solve2911 : AffineWireTree.Solves t2911 goal := N2911.conclusion
theorem solve2910 : AffineWireTree.Solves t2910 goal := AffineWireTree.combine t2910 l2910 goal solve2911 solve2912
theorem solve2909 : AffineWireTree.Solves t2909 goal := N2909.conclusion
theorem solve2908 : AffineWireTree.Solves t2908 goal := N2908.conclusion
theorem solve2907 : AffineWireTree.Solves t2907 goal := AffineWireTree.combine t2907 l2907 goal solve2908 solve2909
theorem solve2906 : AffineWireTree.Solves t2906 goal := AffineWireTree.combine t2906 l2906 goal solve2907 solve2910
theorem solve2905 : AffineWireTree.Solves t2905 goal := N2905.conclusion
theorem solve2904 : AffineWireTree.Solves t2904 goal := AffineWireTree.combine t2904 l2904 goal solve2905 solve2906
theorem solve2903 : AffineWireTree.Solves t2903 goal := N2903.conclusion
theorem solve2902 : AffineWireTree.Solves t2902 goal := AffineWireTree.combine t2902 l2902 goal solve2903 solve2904
theorem solve2901 : AffineWireTree.Solves t2901 goal := N2901.conclusion
theorem solve2900 : AffineWireTree.Solves t2900 goal := AffineWireTree.combine t2900 l2900 goal solve2901 solve2902
theorem solve2899 : AffineWireTree.Solves t2899 goal := AffineWireTree.combine t2899 l2899 goal solve2900 solve2913
theorem solve2898 : AffineWireTree.Solves t2898 goal := N2898.conclusion
theorem solve2897 : AffineWireTree.Solves t2897 goal := AffineWireTree.combine t2897 l2897 goal solve2898 solve2899
theorem solve2896 : AffineWireTree.Solves t2896 goal := N2896.conclusion
theorem solve2895 : AffineWireTree.Solves t2895 goal := AffineWireTree.combine t2895 l2895 goal solve2896 solve2897
theorem solve2894 : AffineWireTree.Solves t2894 goal := AffineWireTree.combine t2894 l2894 goal solve2895 solve2916
theorem solve2893 : AffineWireTree.Solves t2893 goal := AffineWireTree.combine t2893 l2893 goal solve2894 solve2917
theorem solve2892 : AffineWireTree.Solves t2892 goal := N2892.conclusion
theorem solve2891 : AffineWireTree.Solves t2891 goal := AffineWireTree.combine t2891 l2891 goal solve2892 solve2893
theorem solve2890 : AffineWireTree.Solves t2890 goal := AffineWireTree.combine t2890 l2890 goal solve2891 solve2918
theorem solve2889 : AffineWireTree.Solves t2889 goal := AffineWireTree.combine t2889 l2889 goal solve2890 solve2937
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
    have v2889 : Valid t2889 x := by
      refine push_valid 38 t2888 ⟨l2888, false⟩ x v2888 ?_
      change 0 ≤ evalLinear l2888 x
      rw [e2888]
      exact hpos 5775 (by decide)
    exact solve2889 x (fun j => hw.nonneg _) (weights_mass w hw) v2889
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
