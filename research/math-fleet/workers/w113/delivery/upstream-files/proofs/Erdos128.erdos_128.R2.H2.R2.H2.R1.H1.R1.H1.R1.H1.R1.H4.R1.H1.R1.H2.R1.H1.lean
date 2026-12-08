import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t1583 := AffineClosure.negative t3 l3
def l1583 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1584 := AffineClosure.positive t1583 l1583
def l1584 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t1585 := AffineClosure.positive t1584 l1584
def l1585 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1586 := AffineClosure.positive t1585 l1585
def l1586 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1587 := AffineClosure.positive t1586 l1586
def l1587 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1588 := AffineClosure.positive t1587 l1587
def l1588 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1589 := AffineClosure.positive t1588 l1588
def l1589 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1590 := AffineClosure.positive t1589 l1589
def l1590 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1591 := AffineClosure.positive t1590 l1590
def l1591 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1592 := AffineClosure.positive t1591 l1591
def l1592 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1593 := AffineClosure.positive t1592 l1592
def l1593 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,-1,-1,1]
def t1594 := AffineClosure.positive t1593 l1593
def l1594 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1595 := AffineClosure.positive t1594 l1594
def l1595 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1596 := AffineClosure.positive t1595 l1595
def t1597 := AffineClosure.negative t1595 l1595
def t1598 := AffineClosure.negative t1594 l1594
def l1598 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1599 := AffineClosure.positive t1598 l1598
def l1599 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1600 := AffineClosure.positive t1599 l1599
def t1601 := AffineClosure.negative t1599 l1599
def t1602 := AffineClosure.negative t1598 l1598
def t1603 := AffineClosure.negative t1593 l1593
def t1604 := AffineClosure.negative t1592 l1592
def t1605 := AffineClosure.negative t1591 l1591
def l1605 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1606 := AffineClosure.positive t1605 l1605
def l1606 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1607 := AffineClosure.positive t1606 l1606
def l1607 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1608 := AffineClosure.positive t1607 l1607
def t1609 := AffineClosure.negative t1607 l1607
def l1609 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1610 := AffineClosure.positive t1609 l1609
def t1611 := AffineClosure.negative t1609 l1609
def t1612 := AffineClosure.negative t1606 l1606
def t1613 := AffineClosure.negative t1605 l1605
def l1613 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1614 := AffineClosure.positive t1613 l1613
def t1615 := AffineClosure.negative t1613 l1613
def t1616 := AffineClosure.negative t1590 l1590
def l1616 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1617 := AffineClosure.positive t1616 l1616
def l1617 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1618 := AffineClosure.positive t1617 l1617
def t1619 := AffineClosure.negative t1617 l1617
def t1620 := AffineClosure.negative t1616 l1616
def t1621 := AffineClosure.negative t1589 l1589
def t1622 := AffineClosure.negative t1588 l1588
def t1623 := AffineClosure.negative t1587 l1587
def t1624 := AffineClosure.negative t1586 l1586
def l1624 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1625 := AffineClosure.positive t1624 l1624
def l1625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1626 := AffineClosure.positive t1625 l1625
def l1626 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1627 := AffineClosure.positive t1626 l1626
def l1627 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1628 := AffineClosure.positive t1627 l1627
def t1629 := AffineClosure.negative t1627 l1627
def l1629 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1630 := AffineClosure.positive t1629 l1629
def t1631 := AffineClosure.negative t1629 l1629
def t1632 := AffineClosure.negative t1626 l1626
def t1633 := AffineClosure.negative t1625 l1625
def t1634 := AffineClosure.negative t1624 l1624
def t1635 := AffineClosure.negative t1585 l1585
def l1635 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1636 := AffineClosure.positive t1635 l1635
def l1636 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1637 := AffineClosure.positive t1636 l1636
def l1637 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1638 := AffineClosure.positive t1637 l1637
def l1638 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1639 := AffineClosure.positive t1638 l1638
def t1640 := AffineClosure.negative t1638 l1638
def t1641 := AffineClosure.negative t1637 l1637
def t1642 := AffineClosure.negative t1636 l1636
def l1642 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1643 := AffineClosure.positive t1642 l1642
def l1643 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1644 := AffineClosure.positive t1643 l1643
def t1645 := AffineClosure.negative t1643 l1643
def t1646 := AffineClosure.negative t1642 l1642
def t1647 := AffineClosure.negative t1635 l1635
def l1647 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1648 := AffineClosure.positive t1647 l1647
def l1648 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1649 := AffineClosure.positive t1648 l1648
def t1650 := AffineClosure.negative t1648 l1648
def t1651 := AffineClosure.negative t1647 l1647
def l1651 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1652 := AffineClosure.positive t1651 l1651
def l1652 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1653 := AffineClosure.positive t1652 l1652
def l1653 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1654 := AffineClosure.positive t1653 l1653
def t1655 := AffineClosure.negative t1653 l1653
def t1656 := AffineClosure.negative t1652 l1652
def t1657 := AffineClosure.negative t1651 l1651
def l1657 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1658 := AffineClosure.positive t1657 l1657
def t1659 := AffineClosure.negative t1657 l1657
def t1660 := AffineClosure.negative t1584 l1584
def l1660 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1661 := AffineClosure.positive t1660 l1660
def l1661 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1662 := AffineClosure.positive t1661 l1661
def l1662 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1663 := AffineClosure.positive t1662 l1662
def l1663 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1664 := AffineClosure.positive t1663 l1663
def t1665 := AffineClosure.negative t1663 l1663
def t1666 := AffineClosure.negative t1662 l1662
def t1667 := AffineClosure.negative t1661 l1661
def t1668 := AffineClosure.negative t1660 l1660
def l1668 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1669 := AffineClosure.positive t1668 l1668
def l1669 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1670 := AffineClosure.positive t1669 l1669
def t1671 := AffineClosure.negative t1669 l1669
def t1672 := AffineClosure.negative t1668 l1668
def l1672 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1673 := AffineClosure.positive t1672 l1672
def l1673 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1674 := AffineClosure.positive t1673 l1673
def l1674 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1675 := AffineClosure.positive t1674 l1674
def t1676 := AffineClosure.negative t1674 l1674
def l1676 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1677 := AffineClosure.positive t1676 l1676
def t1678 := AffineClosure.negative t1676 l1676
def t1679 := AffineClosure.negative t1673 l1673
def l1679 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1680 := AffineClosure.positive t1679 l1679
def t1681 := AffineClosure.negative t1679 l1679
def l1681 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1682 := AffineClosure.positive t1681 l1681
def t1683 := AffineClosure.negative t1681 l1681
def t1684 := AffineClosure.negative t1672 l1672
def l1684 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1685 := AffineClosure.positive t1684 l1684
def l1685 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1686 := AffineClosure.positive t1685 l1685
def t1687 := AffineClosure.negative t1685 l1685
def t1688 := AffineClosure.negative t1684 l1684
def l1688 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1689 := AffineClosure.positive t1688 l1688
def t1690 := AffineClosure.negative t1688 l1688
end W113Vega13.C00

namespace W113Vega13.C00.N1596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x94523457e831f52a684,0x1000020101110,[.raw 2 0x1fff757 19 0x13b02053a052d0220021d021b0217020d0a0f]⟩,⟨2,0x41e66dca9dfb740f104,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x1417425070a3692dc4,0x1000200110100,[.raw 2 0x1fff5df 17 0x136020537052e041f021d021c02140a0d]⟩,⟨2,0xc0216f7c82b7f5c050,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x51a5a3ac08f330a2d14,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x13812d1cb144eb4904c,0x1000100210100,[.raw 2 0x1fdfddf 21 0x136020537052e0a23021f021e021d021c02160a11]⟩,⟨2,0x1ac2bb69d9d820e3e70,0x1001020110001,[.raw 2 0x1f7f5fd 23 0x13a020004053b053705320220021f041d020e0a030511]⟩,⟨2,0x9208ab1608f8908ac8,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x13a02060200060a3b05370532052d0220061d020e0a030511]⟩,⟨2,0x1f59f04a8a7b8011c80,0x1000010201111,[.raw 2 0x1ff7f55 27 0x13b02000402de3a4b330a2a0727032601aa2001aa1d641c05a311]⟩,⟨2,0x6464c5108004eb7d1a4,0x1000010101121,[.raw 2 0x1ff775d 21 0x13b020004053b053705320220061d020e0a03050f]⟩,⟨2,0x2d3a428a5d8366d554,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x61160b46a04c89e65fc,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x5bf40f472e9744b1c0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x6383e92f501dc0ce08,0x110101200111,[.raw 2 0x35ddfd5 25 0xf3b0a361432282306200a1f121d06160612040e1915013702]⟩,⟨2,0x5ed9cbf7868c032f8c,0x100100111020,[.raw 2 0x37df57f 17 0xf3b053a052d0220061d0212050d013802]⟩,⟨2,0x564f2fa0f7b41705a6c,0x1001010210000,[.raw 2 0x1f77dff 25 0x13a02143b05360a32142308200a1f0e1d08160812020e1915]⟩,⟨2,0x96f28c5f7d907228,0x1101021000011,[.raw 2 0x177dff5 19 0x12e02053a053705360220041f021d0216050f]⟩,⟨2,0x79acfbf78404da3868,0x111101210001,[.raw 2 0x355ddfd 38 0x2de3603db3502de2d212a0c2902de233221018c2002981d05941c018c19460d0fd019013b02]⟩,⟨2,0x636c5628ba992a1118,0x111011200011,[.raw 2 0x3575ff5 30 0x1fa3a19327d2e042a012704a6236e1f281e6e1d321c321602f717012c02]⟩,⟨2,0x5dabe6dec790e24b3c,0x10120111100,[.raw 2 0x3ddf55f 19 0x53a053705360220041f021d0216050f012e02]⟩,⟨2,0x5ae336f008ec1f9b18,0x1000020101111,[.raw 2 0x1fff755 19 0x13b0200040a3705320220021f041d020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1596.length) := [(0x2279cd551f1778fae98,3,42),(0x914188979e4858fd48,6,40),(0x162b04d716775d2c30a,6,42),(0x9ca56685abca4add10,13,13),(0x8d8ef7720ac371f8e88,13,14),(0x616850a2ebb5effea0,14,39),(0x27518f011ae3c1690dc,15,44),(0x4f87ed9f424917f5a8,15,59),(0x158ad1707b7674219d8,16,33),(0x27518f011ae3c1690dc,16,45),(0xaa3aa64eeedd138e8,17,17),(0x30699fad8e55de89338,18,26),(0x27702f527817adc0728,18,33),(0x43896df59477d7623c,18,38),(0xbb754bef465b769590,20,32),(0x17a66d3e77deb8d37c,20,43),(0x975c54c2ff2b05498,21,23),(0x2c05757344cacb052b8,22,26),(0x169797615f4853b13e0,22,31),(0x212727b115f0e8ae4c,22,38),(0x1ef7fda59c4cce20a0,23,23),(0x18042def9056feb80a0,23,28),(0x2b9f3d2f8e6f82f2c8,24,24),(0x22333baa67eab7130a,24,42),(0x38c12e789e08abae0c,25,40),(0x113820678d7d53ff58,26,44),(0x8d386bb1a04ceb4598c,26,50),(0x407dcae5dd06ca55740,26,54),(0xe74a56265414698a40,27,27),(0xf1ee008b43023ac328,27,28),(0x6a55f99d89d72d6b18,27,39),(0x234bb4e5830ab39b128,28,32),(0x14b27ce5b9809ca7b5c,28,38),(0x26c6eefc4f2158d86c0,28,50),(0xa4e706acb546190da30,29,29),(0xacec767e007fd0495c,29,38),(0x41fff632d713501ce6c,30,50),(0x1f85eb5c9f454850310,30,54),(0x18928123da1ea0d538,31,39),(0x2257c275567add63b2,31,42),(0xa4fb79a86f294e98d8,32,39),(0x30dc1297cf8f9b3b0,32,40),(0x22a9ec52e6b17d3a34,32,42),(0x61b5f5ab02a382a90e,33,40),(0x29bdafaadd6ec7424e,33,42),(0x303cce7a6e9aaa9b30c,35,40),(0x1e4edaa38888076bff0,38,44),(0x318aa7e5a9e33fb3392,38,59),(0x114dbac7819266723d4,39,45),(0xf10f6c0640e134cca0,39,46),(0x55686dfe5d52b7c74c,39,50),(0x2714aac589706852338,39,53),(0x9880b568dd953cfcf8,39,54),(0x10b9d7bb8cd277e3c54,39,56),(0x1359a17bbf0ec884ce,39,57),(0x1939dafa3ddb4ada508,40,45),(0x17e05556e09653e74af,40,55),(0x15d32d0c744cf14568,40,56),(0x7e2af904d89d67aa08,40,57),(0x27236eb92b6a1a62ee,40,58),(0xee3b0cc34122da0202,41,45),(0xcc837192cc4c64f5b0,41,46),(0x2e86fcec0a5ec98947e,41,54),(0xa22b37bdc658e918da,41,56),(0xe133b1ebe24ccc4728,41,58),(0xa8e0d76f62d3d82aeb,42,44),(0x109646befcc92a76358,42,45),(0x91519f596527d5c399,42,55),(0x479d845b438f9ef254,42,56),(0x548a97b7c971272ce3,42,57)]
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
theorem conclusion : AffineWireTree.Solves t1596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1596

namespace W113Vega13.C00.N1597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x46e6719c68b4c8d00544ba,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013b02240223020308]⟩,⟨2,0x32e294bf441189243965ae,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x808fe52e1b9aa8de3cf9f4,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13002013b020304]⟩,⟨2,0x45492e3a4da87b0820a4e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x43629267b1dcb7133a6080,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x6a7437d2c0dae0f9329556,0x1020010100110,[.raw 2 0x1ff77d7 8 0x13102013b020304]⟩,⟨2,0x1d6cecf6217c1343bd5e8c,0x1001010120000,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0x6ee3c97afeed9fa1f936ba,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x47e4f45540e07505a791c8,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x8170b53bb008a4e3b1d18,0x1001021110000,[.raw 2 0x1f7d5ff 10 0x13a020604012d020104]⟩,⟨2,0x298b92bf0fdb85606536dc,0x112101010001,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x33654e4831641fb72ff42c,0x121101010001,[.raw 2 0x375ddfd 8 0x13b020131020304]⟩,⟨2,0x8fe39f8f3dcebfe5da49a,0x110121000111,[.raw 2 0x35ddfd5 31 0x193605320f310f2d0f2b012a0620221f081d0a1b0c19020e0a0d641b013702]⟩,⟨2,0xbe494c6c64f4462666522,0x2101101010001,[.raw 2 0x375ddfd 12 0x13b012e012c060131020304]⟩,⟨2,0x5ec9ccf357946ab6f224ca,0x1001010210000,[.raw 2 0x1f77dff 23 0x13a020532052e052c0a230220021f041d02160a030513]⟩,⟨2,0x4703894280500e9626f4e,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x1e69bd29bcbc3f4e64468,0x10120111100,[.raw 2 0x3ddf55f 19 0x53a053705360220041f021d0216050f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1597.length) := [(0x3ca6d8f69776babf02b846,3,38),(0x15a6de723844a6728a33888,13,46),(0xafeab7710a09c78efc1598,14,16),(0x46119f1b2348e8c1ef4548,14,22),(0x2c09675085540413aaa810,14,57),(0xf12b4d4dffceb225dad5a,15,49),(0x1f7018b216c2bd0fc3334,16,33),(0x18bc1634a13c46ed1cb8dec,16,44),(0xbe5492f506d88f849e906,17,57),(0xe5c7c82fc0081d596c4,18,21),(0x638fc552f0f5c48d978d50,18,25),(0x30cca28a9d625f6a9cb67c,18,26),(0x1352fd3c7f838c3dfcfb54,18,27),(0x64beffa7befac12e07da68,18,33),(0x309846e481960e57dcb6a,18,56),(0x19f6bae2a1dc93baae978,19,53),(0xa1c0ce42a1194d7b4db54c,19,54),(0x3a96a48e1a7bf00fed8336,20,58),(0x190e87cfc60b166f3b18cc,21,21),(0x46621dec681a559d645e9c,22,25),(0x7de07e6eeec70f8d419f8,22,26),(0x2520a3e2721cf1ba8064dc,22,32),(0x5a7fc215987726f73cd5e,22,40),(0x9049934c44395d020fc2ce,23,55),(0x10a5205bc8b0ede312ac6,24,39),(0x37819efd7d3ca6bf05a67a,24,48),(0x5593c788fd1146c58bda4,25,26),(0x6f918f2d55b15fbcccc78,26,26),(0x484b8d69cf4a0ea5a37066,26,44),(0x26c238158e7d0c1fa5c82e,26,54),(0xd695a1921d26fe87036a0,26,57),(0x4d69131f8fc3e88ef9442c,27,28),(0x172b834258065bda383168,27,29),(0x5812cea10aa80827555020,27,46),(0x98d3a67e60ba8cf39923c,28,45),(0x26c7f68d572be0b3df06e,28,59),(0xc19b5514fac637031fe2b8,29,29),(0x2fc3133ba4c24fcb073abc,29,38),(0x17b4c1df1be51319a1f04a,29,39),(0x9a3baf013764f20d5ba66,29,40),(0xe04d6497080b7f0b67a080,30,44),(0x83c74125d961184d72ff4a,30,45),(0x49b0692700fce74dac528,30,50),(0x14eb31ba33a60822609fc4,30,54),(0x22cbad71038b0c9e0adebc,31,39),(0x142abdc89871d7fb3c52c2,32,40),(0x4994ad8a89658127bf6fa,32,54),(0x101ff1d86d80e0effe5c78,33,46),(0x9e5cf7d81b932249128c26,35,38),(0x1db49bf120561b177b609e,35,40),(0x3357ce47db1ababf20a4ac,35,42),(0x46a12e42851daff4ef2767,38,44),(0x2ba59602289f3d7a0482e0,38,46),(0x41d2c57bea48255a468c70,38,50),(0x132862ce78e3b40bb66c77,38,57),(0x26cb3990af96bdb0720a,39,39),(0xd7e3b7e7bfeb2e54c4f16,39,44),(0x1d1d0d14bcda627bcd81d,39,46),(0x1905d794f6d8342609317,39,50),(0x4530b85f1ac7cc5e4ccdf5,39,55),(0x1531d420112b7d7e5018fb,39,56),(0x13594eabdb10055bd82a22,39,59),(0x244c01695c13c8c1a84466,40,45),(0x1d6020bf0fab939b66ca8c,40,55),(0x1ab1a1607b9460a1108b2f,40,59),(0x2259edb28904ae5975182,41,44),(0xc8333540cb4061629b3ac,41,45),(0x741f9625a92b8f3bd3079,41,46),(0x212a8fba4bd823b933ea2d,41,54),(0xfe41d0c97a8a81de4afd9,41,55),(0x2c3448d6913f1bac2b7452,42,45),(0xb7150b1768f9a6fca5c3b,42,50),(0x110fc25eaefcc86eab6a3e,42,54),(0xa35b68d726d0faa4ab5c9,42,56),(0x3c6fea9438945801ba5062,42,57)]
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
theorem conclusion : AffineWireTree.Solves t1597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1597

namespace W113Vega13.C00.N1600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1bd2cdbe54d1e0432750,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x435121993443b5a95980,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x8aa15cb6d61f5b23d990,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x446d2682936018128070,0x1000200110100,[.raw 2 0x1fff5df 17 0x136020537052e041f021d021c02140a0d]⟩,⟨2,0xc85629a05281c5e55380,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x3f0967a8bd740eec0e62,0x2001010111000,[.raw 2 0x3f7757f 12 0x13702013a0136012e020a08]⟩,⟨2,0x946f0cad4d914fd5df86,0x1001010121000,[.raw 2 0x1f7777f 32 0x13702463614352331232d232b032a5e210e201c1d0e1b1c19060e160d01fa1b]⟩,⟨2,0x65cdf10bfd2cae4c5ff0,0x1001010110020,[.raw 2 0x1f775ff 6 0x13302013a02]⟩,⟨2,0x349149f9b751ee395930,0x1001010201101,[.raw 2 0x1f77f5d 32 0x13c0219391e3728331e31192e052b012701be24018c232420441d0810018c19]⟩,⟨2,0x9c82f7dd456a8f9e5118,0x1010010101120,[.raw 2 0x1df775f 23 0x131020304053c053905370532052e052b0221081d0a11]⟩,⟨2,0x54bd005bd00ae66b0ce0,0x1010010201110,[.raw 2 0x1df7f57 23 0x131020304053c0532052e052b0220041d021c02190a11]⟩,⟨2,0x5eda69b34ebb998a3ac8,0x1010010100120,[.raw 2 0x1df77df 23 0x13102053c05390537052e052c052b021f081d0a030a13]⟩,⟨2,0xea230c1b045d550c800,0x101101210001,[.raw 2 0x375ddfd 23 0x53c0532052e052b0220041d021c02190a110131020304]⟩,⟨2,0x588d66a1c4f541abfe98,0x1001020101101,[.raw 2 0x1f7f75d 21 0x13c020a3705320531052e02210220021f041d0511]⟩,⟨2,0x1660cf173be64b42e7b0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1600.length) := [(0x82f2a17d817a7ff0df56,3,38),(0x1c079b37230d2049d45f0,14,46),(0x691bd04eb2652c0ce850,15,46),(0x2ed108f77a2e7cf1e260,16,33),(0x4ff32eedea7776d58620,16,43),(0xb90eff3c9cdca2e26e70,16,54),(0x4ff32eedea7776d58620,16,57),(0x954a7e910e142c42ad68,17,46),(0x38efec94b7cc5756db48,17,50),(0xe7ebddcda1ad6bf4e3b0,17,54),(0x50eb46499cb243a3f850,18,31),(0x704e2acc12b03a11f960,18,33),(0x92f36fff580e41357620,18,43),(0x17ae4f9c83a96aa694fa8,18,53),(0xaa85c0504877b80856d8,18,57),(0xc89e07031b713d3304d8,19,46),(0x1b45b7adb8f8080335138,19,54),(0xa17caeebac732c0f8db8,19,57),(0x5c453273b73967982020,20,32),(0x2d9dfee4ad32e019e1e0,20,55),(0xf2fdd52043fcb70990,21,32),(0x5d0e1a4f7320153bce0,22,27),(0xac79ca2d08d77e17c060,22,31),(0x330c9a51fdcb5f051870,22,32),(0x1dd0e455baba4fec16178,22,48),(0x411119513862ed26ba70,22,53),(0x4ff32eedea7776d58620,23,50),(0xa4b9ed3213534c4073c0,24,50),(0x5d2d0a32b3561fbd1ab0,25,60),(0x68b0d65596dee0530c50,26,35),(0xdd1640365993582f648,26,46),(0x15cf7d1b3914526d09a80,26,49),(0xd258499d0321c7003d10,26,54),(0x26b6c36cf446fae0086,26,55),(0x8d993082dc6800b7a10,26,57),(0x48291a7db318fd494580,27,28),(0x849fb214b390d31aa60,27,29),(0xfb75574576e50f579800,27,50),(0x273ae66d33ad98d6bd00,28,29),(0x19c6d1b112ccae1443c60,29,29),(0x800078e1b531babd3770,29,32),(0x1f966a96fef03016e0e0,29,38),(0x40f72a93c5c63cbed18,29,39),(0x181a88f3a62923a48738,29,42),(0x17fd62900755919ea5890,30,49),(0x293a17423055291ae7b0,30,54),(0x219f26bab5ea60ab0c00,31,39),(0xb55dbe701e7d42b3518,31,40),(0x49403e11fed4330bec96,31,44),(0x95f131019666e8af1aa,31,54),(0x353d9d1bb279a7065582,31,58),(0x8c9ceecdecc4227c720,32,39),(0x7fdf7dab25a23edc988,32,40),(0x6f95e8c20f81b44eca78,32,57),(0x1601cfab94abab2c8aa0,33,39),(0x250856e6aa4d1ea4e450,33,49),(0x2b5a3cc0e5f294caca20,33,58),(0xa053e19fd79136cf98a0,35,38),(0x71ecabca8975ed072f8,38,49),(0x3cc0721cf859cf7bbc38,38,50),(0x223068bfbb63b48cf89,38,58),(0x1a27639639a8e2f3e79c,39,48),(0x12ee0f816b6ded7910,39,49),(0x3eb3fc93f8a6b8ef51d4,39,53),(0x262178b496810702a81c,39,55),(0x6cd3dae978a710d5f40,39,57),(0x27b5a30909211ab5fb44,40,43),(0x9f24aa76df7d5a4ff14,40,48),(0xc6d941fc1179d24a628,40,55),(0x1ad76c92ac0c70d2cd90,40,57),(0x3266d647fa7ac3d7afc4,40,60),(0x36e24d4cd2415818f14,41,43),(0xd6083cd2410a59f73cc,41,48),(0x7b7fe410253cbecba5fb,41,55),(0x247c4f9eb2a82d6f74c8,41,60),(0x1c81a0b5a2afb8b37a78,42,46),(0x244c1218c4aa933696e0,42,50)]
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
theorem conclusion : AffineWireTree.Solves t1600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1600

namespace W113Vega13.C00.N1601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x238da65db537fdca733c4,0x1001010100120,[.raw 2 0x1f777df 10 0x13002013c0203020006]⟩,⟨2,0x15370476d972b3c28dac,0x1001010100121,[.raw 2 0x1f777dd 10 0x130020004013c020304]⟩,⟨2,0x514ac06e4c013516a286,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x15c1324a5159827dca320,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013c01380137020008]⟩,⟨2,0x16e72fd3b788566335d5e,0x1001010120101,[.raw 2 0x1f777dd 10 0x135020004013c020304]⟩,⟨2,0x20e6b5e644e7a1d8970dc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x980afef3a3a4021704,0x1000200110100,[.raw 2 0x1fff5df 17 0x136020537052e041f021d021c02140a0d]⟩,⟨2,0x2cbc49c90d847b3515b6,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053705350a23041f041d020d0a0d]⟩,⟨2,0x12ee71f006a97032b4a18,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402013c020004]⟩,⟨2,0x2b014631e64c3e237200,0x1000100210100,[.raw 2 0x1fdfddf 21 0x136020537052e0a23021f021e021d021c02160a11]⟩,⟨2,0x275b66177c3f3374debb2,0x1001020100110,[.raw 2 0x1f7f7d7 14 0x13002013c0137012d020602000a]⟩,⟨2,0x31ca79a097d92a64d406,0x110101001121,[.raw 2 0x35ddf5d 6 0x13a02013302]⟩,⟨2,0x7650d22095fc5f28deac,0x1001021111001,[.raw 2 0x1f7d57d 14 0x1370206020006013c0130012d06]⟩,⟨2,0x7053d073b8b3d049027e,0x1001010121000,[.raw 2 0x1f7777f 32 0x13702463614352331232d232b032a5e210e201c1d0e1b1c19060e160d01fa1b]⟩,⟨2,0x16bd77214cd55ae5ed70,0x2001010111000,[.raw 2 0x3f7757f 12 0x13702013a0136012e020a08]⟩,⟨2,0xb3af8af4506528bc3ac0,0x1001020111000,[.raw 2 0x1f7f57f 32 0x13702283c32361931412d192b032a0a210a203c1f1e1b2419060e0e0d01f01b]⟩,⟨2,0x6309cf8aed6286e778c,0x1001010110020,[.raw 2 0x1f775ff 6 0x13302013a02]⟩,⟨2,0x2966c031f40d163d391f8,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x7d6a6e3369138859662,0x110101010021,[.raw 2 0x35dddfd 8 0x13c020004012f02]⟩,⟨2,0xfebbd85c686ad998c6ea,0x110101011021,[.raw 2 0x35ddd7d 10 0x13c0203020006013002]⟩,⟨2,0xbf386d134cf7d415e14a,0x110120000110,[.raw 2 0x35dffd7 14 0x13c0130012d0601370206020006]⟩,⟨2,0x91786fee3d571ee12916,0x100121110000,[.raw 2 0x37dd5ff 27 0x53c0f370f320a2e052d052b0a230620041f061d04190f17013b02]⟩,⟨2,0x13d515ddd5ed4dc4cdd28,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1601.length) := [(0x6214305fdfbb44b3e80b4,3,38),(0x1e4ee1d0fe8bff0390338,13,14),(0x1660f0982e290a4aaa20c,14,16),(0xbe5684c71a020141f9c,14,40),(0x4917395ab7d8b01fdfd0a,14,46),(0x4ab17c63e2874651605c6,15,44),(0x995dd1e3be16d4756998,15,58),(0xbc286f3d1ba480e0053e,16,44),(0x38c1d0455b954a49ea044,16,45),(0x1f7788a6219f093b1de5a,16,58),(0x36cc78dc0d93d4c12515e,16,59),(0x6d8a947d2d17d71d1e80,17,18),(0xcf36a45e1a0420b8dd7c,17,36),(0x33e90c0fd144a7b8946f2,17,50),(0x67be52e143e8cab51a980,17,60),(0xc32c7b6e7b817698c04,18,24),(0xbe0e13a89de81a22f780,18,25),(0x36fa52bb039627c08500,18,26),(0x2b85b0eedcf2376452704,18,33),(0xccc88f3618f23b906950,19,54),(0x395034d1044860280618,20,32),(0xb5664b5f4d9666a533ac,21,21),(0x4a6d647fc7c9bdff3f58,21,25),(0x17d1c563704f92417ae7c,22,25),(0xf908910fc31ba20d844,22,30),(0x1062d14a161017b63cda2,22,57),(0x94180f8d264208befdac,23,28),(0x1e81a9db40daf4a4b75e6,23,50),(0x28b30b383861ae63d1f40,24,35),(0x57cfb5affa55e1f5c8f0,24,50),(0x1de7863304787a8cb08,25,28),(0x20aa7d7f55ae34009b910,26,35),(0x282300bd3d4474680078c,26,46),(0x25916ef5fc689e6257da6,26,50),(0x46c7c9a1df922ff69e11c,27,50),(0xc4dd548a7fc9cf6c208,28,39),(0x4c9b9de1717bae6a67468,29,29),(0x2f23046a6436bdf68e980,29,32),(0x45922a01161e75a40f28,29,38),(0xbead7a948a6d72d2501c,29,39),(0xddefb691d45fed8f4860,29,40),(0x156518f90b1eb6f16e150,30,54),(0x31b30090069428d0c334e,30,59),(0x1c830b96b2559acdf0314,31,32),(0x85593be395903237e12c,31,54),(0x1337cbee7319462d195a0,32,33),(0x326d17dfb4eb6546fca,32,40),(0x188fa1476cef6b88c1f6,33,40),(0x192a7e061bc130b54f7c4,33,54),(0x39b77b3024d5bd527c82,33,60),(0x51246fb2b3f3418f8e84a,35,38),(0x1ae9a42ad747532674714,35,42),(0x9a03c1b3231516c5aa33,38,46),(0x3131d6a3375309056e8f0,38,50),(0x4a018d07b1885466eaea,38,58),(0xe3599b73135e735fbff,38,60),(0x545de20c6608893cf5fd,39,55),(0x229f21254146cdf70f5,39,57),(0x526252e23274a9cff7ee,40,45),(0xf0a20350f22b9266fbdd,40,52),(0x12dea9d45a535df52051,40,53),(0x74fa350f667b0f4def14,40,55),(0x9a4fbda83ae6c5ac18d1,40,56),(0x38a55310e51fa43702ea,41,54),(0x12f0a5ebe415ec45c2b12,41,55),(0x661d4ad2de2cd8059572,42,45),(0xcf0f23970f80217dfec,42,46),(0xf9b95865b9f909a92dc3,42,50),(0x3029cd36ab9765db6de2,42,57)]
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
theorem conclusion : AffineWireTree.Solves t1601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1601

namespace W113Vega13.C00.N1602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x6f482868c676b4c6482,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013b020a0203020008]⟩,⟨2,0x68e9f433a1ae09db7f8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x47cf9e89040f6c852e6,0x100102110000,[.raw 2 0x37df5ff 8 0x13b020138020304]⟩,⟨2,0x5912447105b81382d74,0x100102111000,[.raw 2 0x37df57f 8 0x13b020304013802]⟩,⟨2,0x2d7626aac0264392b78,0x110101210001,[.raw 2 0x35dddfd 10 0x13b020a020006012f02]⟩,⟨2,0x1c9cc921e50d5114ffe,0x1000100210100,[.raw 2 0x1fdfddf 21 0x136020537052e0a23021f021e021d021c02160a11]⟩,⟨2,0xb9081effa4123e473e,0x100201110000,[.raw 2 0x37fd5ff 23 0x13b0205380537052e052d0a2c021f041d021602140a13]⟩,⟨2,0x1df20dc3844db3efaf4,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310203020006013b020904]⟩,⟨2,0x68559bf3beecee35c4,0x1010010200111,[.raw 2 0x1df7fd5 12 0x131020004013b0209020306]⟩,⟨2,0x601e1372d043577881a,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x3670fd78e6edfa8e67e,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13102013b02090203020008]⟩,⟨2,0x312e7c1771065eaf82,0x1211010000111,[.raw 2 0x1d77fd5 25 0x5370531052e052d052c052b041d0216040e0a13013b020304]⟩,⟨2,0x44072717fc235959594,0x1001020111000,[.raw 2 0x1f7f57f 36 0x1370201af3b01af36643501af3101af2d0b2a04296e2102a21f018c1b4619460d08b319]⟩,⟨2,0x1f92ac04d78f329a280,0x1001010121000,[.raw 2 0x1f7777f 35 0x1370201af3b01af3603903501af3101af2d172a022904ec21018c1d4619460d0aad17]⟩,⟨2,0x45d549f7b876d17b630,0x2001010111000,[.raw 2 0x3f7757f 12 0x13702013a0136012e020a08]⟩,⟨2,0x1e32904ea325f2a58d0,0x101101210000,[.raw 2 0x375ddff 12 0x13b02090401310203020006]⟩,⟨2,0xd35de56d11a022b704,0x101101210001,[.raw 2 0x375ddfd 12 0x13b02090200060131020304]⟩,⟨2,0x2614564f277a2dfad80,0x110121000111,[.raw 2 0x35ddfd5 36 0x1af3b01af36643501af3101af2d0b2a04296e2102a21f018c1b4619460d08b319013702]⟩,⟨2,0x2694ac7b5645eec30b0,0x110101001121,[.raw 2 0x35ddf5d 6 0x13a02013302]⟩,⟨2,0x1c2ca6b1b099b801e02,0x111021010011,[.raw 2 0x357ddf5 19 0x53705350a23041f041d020d0a0d0132020304]⟩,⟨2,0x35ccdd935977c6b51c,0x111100010021,[.raw 2 0x355fdfd 21 0x5370531052e052d052c052b081d02160a11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1602.length) := [(0xaea4126e78602b6c6d8,13,14),(0x8cec4bb983b59eb0c88,13,46),(0x57ea8caceac0be1303e,14,46),(0x553acfc37926b165486,15,44),(0xbe8d14709dae2a6d58c,16,33),(0x65a74327c5fd9bda724,16,47),(0x29e9ef522d6a570b6c8,17,29),(0xd473b253ba0ae180c6a,17,46),(0x2d2a49be3d9ad1010,18,18),(0x1beeac2771c0ec741d8,18,23),(0x628da26beb4f41acc4,18,25),(0x5cee6ff1a21b9baafb8,18,33),(0xf013620b178fcb48326,18,59),(0x25bd2ab72c6930110d2,20,48),(0x9a8163b10674d265d28,21,29),(0x553acfc37926b165486,21,49),(0x446aca856d31434cafa,21,50),(0x23678c62dd4bdbcc03c,22,24),(0x2686dcabca7af4ec3b4,22,26),(0x35f2c4843af319ffc4,22,31),(0x9fcc7e29800ca75990,22,33),(0x8561544ae2b8d9c36f4,22,49),(0xb39d6f97d3f91ed928,23,28),(0x3637f00a77c018f87ba,24,55),(0xaa7a1b206a4d77ceaf6,24,59),(0x16c04d4b73b467ced20,25,29),(0x14368f63bfbd8d28b584,26,54),(0xd966b2be07a0af33938,26,55),(0x811a92d6521c19024e,27,49),(0x460ecdfe4752ec263c,28,28),(0x4923ad1998741d69a5c,28,29),(0x3604da74982896a15c,28,40),(0x1c10996fb91eecd1ee4,28,45),(0x8f649eff2dabbf861d4,28,59),(0x53da4a49b53502d61ec,29,29),(0x3528578984bab56abe8,29,32),(0xb9d7a847938abe1e94,29,38),(0xeb9f82e61fbcdb9da2,29,39),(0x70e9b85b9a030a828,30,54),(0x80b0ce16b951ab7e02,31,39),(0x124f09725174b48018e,31,42),(0x6f3a56c34045766588,32,39),(0x472ca14512446acd96,32,40),(0x8ec3211019bea15590e,33,58),(0x5b9f4761296bf3dede2,35,40),(0x1859c690db06f06bb7a,35,41),(0x28156e35025c370f7ff,38,44),(0x7aa51c67a75fe63e08,38,57),(0x20a04614fff526aec95,38,58),(0x117f01991fe21c0ac50,38,59),(0x12d72c305d50776d455,39,45),(0x1878409367dfe1f9f00,39,48),(0x7e124335e4c4505142,39,49),(0x256e497fc5ee6a5893c,39,50),(0xdad32fc5cb084a473d,39,53),(0x64fa428e4a850c7209,39,54),(0x32eb9337b9442c72ba1,39,55),(0xb2cda69e2da790964d,39,56),(0x143aa13d75fb43cbaca,40,44),(0x3e930d04e2b6422b0cf,40,45),(0x4ae32c389eaf76fa49,40,54),(0x1646039ba45bea514f6,40,55),(0x2cbe67ba6e0d4dcaedd,40,56),(0x1649aff62e6be3565cb,40,59),(0x7b4d60b60e17b34692,41,48),(0xf4c8dcf847af8c224e,41,54),(0x25b81ac4b31d0a35984,41,55),(0x72308b67b65686665c,42,50),(0x1d025a8a10ed4083fda,42,54),(0xd2d71f89244475cef,42,57)]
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
theorem conclusion : AffineWireTree.Solves t1602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1602

namespace W113Vega13.C00.N1603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f2489e0691cbe9e760900,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13002013902240223020602030a]⟩,⟨2,0x9968b5133c7b6b6d1a36d6,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1300201390206020306]⟩,⟨2,0x6f002c86cdd2cf0fc20492,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x5b2c2661f3e029752fd50a,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x648d1a5ebc5e95c8a1085e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x4cfc391ee238c9c6934e36,0x1020010101110,[.raw 2 0x1ff7757 10 0x1310203040139020604]⟩,⟨2,0xa4d47716ea6a5b4b6fc090,0x1001020111000,[.raw 2 0x1f7f57f 31 0x137020f391e320f310f2b012a0a2106201e1f021d0a1b0c19020e0a0d641b]⟩,⟨2,0x7c8dbb57b366fb4060f22a,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1310201390206020306]⟩,⟨2,0x9e4bb097a72b1a6a0711e,0x110101020111,[.raw 2 0x35ddfd5 31 0xf39193605320f310f2b012a28210620021d0a1b0c19020e0a0d641b013702]⟩,⟨2,0x725f3d47d1a956507509d6,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0xde2e46a646181d71b25fc,0x2010010100110,[.raw 2 0x3df77d7 14 0x131020139012e012c020602030a]⟩,⟨2,0x7c198c63b4efebbfb618c4,0x112101010001,[.raw 2 0x35dddfd 8 0x139020604012f02]⟩,⟨2,0x339102ec8ce5d08dea5f2c,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0xbd7993ccbec771a3cf4f8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x8913667ca9040814d0b5e4,0x1001010211000,[.raw 2 0x1f77d7f 21 0x137020532052e052c0a230220021f041d02160511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1603.length) := [(0x15a88c4cb36051ca8245936,3,38),(0x1cb9c3c8120b3a1807c700,6,39),(0x1bb69dd76bd76a33d0a8dec,13,46),(0xd1dfbae690f9ab747f3458,14,16),(0x4fbc30941f1f626d442210,14,22),(0x1ee948d7683316a36d15a0,14,31),(0x6f97012b47a76811bf88ee,14,46),(0x23ee01b6d7c98790e588090,15,44),(0x8a26b6d4757607563c6484,16,33),(0x62ddedfe98ac189aa52b64,17,49),(0x2a49f2ab0997c9df70d6c,18,21),(0xd638765681816205e42cbc,18,25),(0x253e036560b9992644ccd0,18,31),(0x3d1bb835e99f476aaa998,18,32),(0x8d1b554e1b7a4308a5657c,18,33),(0x6688cbfbe2cc7eaf0b94a8,19,53),(0x9ef720a027d0fa2aeeb078,19,54),(0x2c962c240cf58b09038ce4,19,56),(0x12602e53210711d0ffe454,20,32),(0xa4f485c57eeb5c53a13822,20,55),(0x57cc0c0d5536c1c0d73cb4,21,21),(0x3cc611b0d319da0ab90834,21,31),(0xa23cae8140419a419c8440,22,25),(0x7ee669ccdca8fffafa5174,22,31),(0x1f8b316aa8ebac6798c29c,22,32),(0x18966891f1efd3625622274,22,35),(0xf55f9cbc494df5afd81a4,23,25),(0x1c7f20f7246d354546a540,23,32),(0x4bd897975e1a59ca6b0a4,24,25),(0x1047ceb6482c62b9d7be60,24,48),(0x89e92e743502e4893620c,26,26),(0x1f0bb53136cb85d6f970bca,26,44),(0x18b2503b27f37b7f2e5f1c8,26,46),(0x340252081d25eef3f69522,26,49),(0x10e5f244211a9268157cbfa,26,50),(0x178bf830d7dfdcfc1a761c,27,28),(0x6d1fdae8eba5d93ed9d13c,27,29),(0x361cd6450088e2d29697c,28,28),(0x1fd227b2c76b16992f0a40,28,31),(0x3230c82d12284c6b1a7db4,28,50),(0x11de508182a0a46d235af40,29,29),(0x416a39da950fb75ae3edfe,29,38),(0x1dee2f0f3de201b612d544,29,39),(0x529ad94f9fca77196f372,29,40),(0x542cb089c047340bdb5f2c,30,33),(0xec3e56baac50b2c37f6688,30,44),(0x8d8e43d3a5dc90d7db22ac,30,45),(0x17dde1323bc2e515babe2,30,56),(0xb87fde8202e0f735a3af8,31,31),(0x2a703e0a211e8a8521cbc,31,39),(0x52f3473f80abd195e39e0,31,42),(0x235a3ba6439f76d548c34,32,39),(0x164b5e58bf7f5dfc692b40,32,40),(0x1a44bfeeda1c5bd06e190,32,42),(0xb0a9617348e60b05ec5e0,33,35),(0x24c3cc4250b0af7b6ea476,33,39),(0x717811b1523801a2c92f5e,33,46),(0x10968019c9d9ba8014b3eb0,35,38),(0x12e39fe55a488fb6566346,35,40),(0x3e9613810d879a5f5d9614,35,42),(0x3182d18cd8cfbb23fda0b3,38,46),(0x2140e97175784aeffcf0f,38,49),(0x7e9eb67dcb8fc81aeb1ac9,38,50),(0x29853e5700f683a04d9fd1,39,46),(0x7e5c66c908b355337d9d54,39,50),(0xa2f23456795bd63c5be39,39,53),(0x435a438b8e8fa7fdd316f9,39,55),(0x21142544f1591fa6eb2021,39,56),(0x32bca76e7f7bd709935fbd,40,45),(0xa24fdbdcb400ccff33442,40,57),(0x201728d92b4b541445749c,41,44),(0x1b72d92437c95a5829397c,41,45),(0x44fd74447a75f256e06cd3,41,55),(0xb529ed1655e6b83afbbf,41,56),(0x10bcbe46584211d93cad50,42,45),(0x34e4e03e9b476389fa5971,42,50),(0x1187681b879bcea8d03e71,42,56)]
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
theorem conclusion : AffineWireTree.Solves t1603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1603

namespace W113Vega13.C00.N1604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9c675b73ff3d1aaca02e,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020138020a0206020008]⟩,⟨2,0x16c8e256551915b37815a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x4d1269108922da823a98,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1300200040138020a020606]⟩,⟨2,0x186b12b61c3dc3b0fb378,0x200100111000,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0xccdf600c8c599c3f4c6,0x100100211000,[.raw 2 0x37dfd7f 22 0x13802012a01290128012701261421141a461501af11]⟩,⟨2,0x389440514d68ff2afb2,0x100101211000,[.raw 2 0x37ddd7f 44 0x13802060404bf3604bf3504bf3104bf2d332a0e2903c223322003cc1d02981a07ca1601e615018c0d1bf71b]⟩,⟨2,0x15814643c0c401d34b08,0x1000200110100,[.raw 2 0x1fff5df 33 0x136021938643701962f322e192d0628042701821f01821d0a1c14171e1602de19]⟩,⟨2,0x319469a7b83486f83e10,0x1001010121000,[.raw 2 0x1f7777f 32 0x13702463614352331232d232b032a5e210e201c1d0e1b1c19060e160d01fa1b]⟩,⟨2,0xfcb500b628a7da215520,0x1001020111000,[.raw 2 0x1f7f57f 31 0x137020f381e360f310f2d012a042106201e1f021d101b0c19020e0a0d641b]⟩,⟨2,0x150dc7143a0e4a648166,0x110100211001,[.raw 2 0x35dfd7d 12 0x138020a0200060130020604]⟩,⟨2,0x7aa56a3ff8845e7cdd3c,0x110101211001,[.raw 2 0x35ddd7d 12 0x138020a0206020008013002]⟩,⟨2,0x34a59f4e0af96665acc,0x1000100210100,[.raw 2 0x1fdfddf 21 0x136020537052e0a23021f021e021d021c02160a11]⟩,⟨2,0x6aacd9333806b788df00,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102000401380209020606]⟩,⟨2,0x137765e34c24e82ee866,0x1001011121000,[.raw 2 0x1f7577f 23 0x137020604053805360531052d0221041d021a020e0a11]⟩,⟨2,0x90cb2cff4583b7721c9a,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13102013802090206020008]⟩,⟨2,0x86d2162702ae43df3c4,0x110100211000,[.raw 2 0x35dfd7f 12 0x138020a0401300206020006]⟩,⟨2,0x311742f952cfe5899a9a,0x110101020111,[.raw 2 0x35ddfd5 32 0x463614352331232d232b032a5e210e201c1d0e1b1c19060e160d01fa1b013702]⟩,⟨2,0x71f351209373fdd55b5c,0x110121000111,[.raw 2 0x35ddfd5 31 0xf381e360f310f2d012a042106201e1f021d101b0c19020e0a0d641b013702]⟩,⟨2,0x2c412cc92f6138bffeb0,0x110120000111,[.raw 2 0x35dffd5 25 0x53805360a31052e0a2d021f041d021b021a0f130137020604]⟩,⟨2,0xeb732f5a8f0adac39274,0x1000210100100,[.raw 2 0x1ff77df 27 0x1320202de3704280b2701b421461f01fa1d281a4616461204f113]⟩,⟨2,0x8a5371aea6c77570ff8,0x110101200111,[.raw 2 0x35ddfd5 17 0xa38052c021f021d0415020e050d013702]⟩,⟨2,0x2292586856b8f12958b2,0x111021010011,[.raw 2 0x357ddf5 19 0x53705350a23041f041d020d0a0d0132020304]⟩,⟨2,0x248c38c50b84e45ceacc,0x1001010211000,[.raw 2 0x1f77d7f 17 0x137020a38052c021f021d0415020e050d]⟩,⟨2,0x7239da58a009a05c9116,0x100200111000,[.raw 2 0x37ff57f 21 0x1380205370532052c021f041d0216020e0a060511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1604.length) := [(0x174c260216835a1fd8b32,3,38),(0x2197ab50907112cae4a0,3,41),(0xa0e1d51d5c594d8bd652,6,40),(0x1ff8e58d261e966d2a6b0,13,14),(0x56d1e79b09ec8105a488,13,22),(0x289878565fa68f880110,14,31),(0x419a99e73edae784b9e0,14,33),(0x82cdcf8e2f9fff9793c,14,39),(0x1cfe451736f9e1c1e0f7e,14,46),(0x227bf01ba78049797cf58,16,33),(0x1630a99be34daedc696a2,17,46),(0xac89b1ea8b5659bbe5dc,17,56),(0xbcb0907a8410e4695edc,18,33),(0x6b865f52c3d409207728,18,54),(0x46b650d14a1cb4ab0e20,20,21),(0x2c0b3db7e1355fb63ef90,20,48),(0x7d0842f7329c368cda38,21,29),(0x205a17dcd6eaa3911b34,21,31),(0x38b6b8963ff1e1ae79cc,21,32),(0x7097b6ea27450934631c,21,33),(0x1b4b392f5b19cec1c890,22,22),(0x3b69a13acadf2794d96c,22,26),(0xe325f1dff321a54dfe28,22,31),(0x236741c6f6a876b658b24,22,49),(0x314f97164f6eedf54ae0,23,23),(0x1e093585ef012c16f5b8,23,25),(0x2d7a667a897c733bb4b8,23,28),(0x7e4295a076a4ebcef3a8,23,32),(0x81934bcb1e788dd256d6,23,54),(0x1a093b6bf7b73fb81c522,24,56),(0x5dbb49e5064fe84090a8,25,25),(0xf8b08a02dcc513140,25,26),(0x317b2359b90f7b571323a,26,44),(0xd15796abb50761e2f138,26,46),(0x18da0d990bbbeda9f6390,26,55),(0x9310f0af84c4da7a56c6,26,56),(0x2b028c87818803a69610,27,29),(0x14a686c8cc7b3fb29e0,27,39),(0x1a82a457096fdbe9c90a,27,56),(0x3b8ab176ca1d8382650,28,28),(0x1709e0184e7559c8fd15c,28,29),(0x20550d612a2f5dbcd906,28,50),(0x6f7e843fa7cacca450d8,29,29),(0x8c2dbd8cec1dd34ed694,29,32),(0x32b1ec7f8d25fff6462a,29,38),(0x4b19187e0cc22754100,29,39),(0x1d8c2d6a41e9687434c6,29,42),(0x3b0a701eef68f76709fc,29,53),(0x1bc0c363d09082874b88,31,39),(0x1b3f694cfbb44e0a8e20,31,42),(0x508ccbdebfbac56efa24,32,32),(0x18f11871b90a82e64c20,32,39),(0x748409c56aa927f2314c,33,33),(0x1277088aa8660d90160bc,35,40),(0x554229e2083409ccea00,38,44),(0x6afeacdfd25d9633fb0f,38,50),(0x27f2aed1cbc741454146,39,50),(0x634b24198a861bdf8c26,39,53),(0x7f59cff9db8aa2cef913,40,45),(0x1f081e212859a50a255c,40,54),(0xa14f737f458e0cb612a,40,55),(0x3c81bda416802622b3a7,41,44),(0x17638cb2c774bb7317d7,41,47),(0x800408bbf37e2ceafaab,41,55),(0x43a6ecc361210bb857fe,42,44),(0x4c779112b9f8cc209d1,42,45),(0x495e74c10c6880668e88,42,50),(0x16e833a30afeb61454e8,42,56)]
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
theorem conclusion : AffineWireTree.Solves t1604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1604

namespace W113Vega13.C00.N1608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22834487b830bb4d6,0x1001010100210,[.raw 2 0x1f777f7 8 0x13002013a020004]⟩,⟨2,0x3e024742e4e5cae56,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0138013706]⟩,⟨2,0x1d41f52364868793a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x3ef7da69a11b3387e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x3baa837bbd845b32,0x110101010201,[.raw 2 0x35dddfd 10 0x13a0138013706012f02]⟩,⟨2,0xa4f950223288889c,0x110101021100,[.raw 2 0x35ddf5f 25 0x13a020a380a33052e0a240a220221021d021a021902161915]⟩,⟨2,0xca2bad2ac60c7fd0,0x1001010120001,[.raw 2 0x1f777fd 8 0x13802013a020104]⟩,⟨2,0x37e79475224a31a2,0x1001010121001,[.raw 2 0x1f7777d 25 0x1380203040a3a0533053205310530052e04210220041d0f13]⟩,⟨2,0x3c7184d48ffaeab00,0x1000210100100,[.raw 2 0x1ff77df 15 0x13202192f01280a210c1d0a031e0b]⟩,⟨2,0x918ab03ef5d74c8,0x1000110200100,[.raw 2 0x1fd7fdf 23 0x1320205390a2f28230421061d061c0210020d0a031913]⟩,⟨2,0xfd4bf4851065792,0x110101020110,[.raw 2 0x35ddfd7 25 0xa3a0533053205310530052e04210220041d0f130138020304]⟩,⟨2,0x102e91e5c78a02b90,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0xf08dde7b585e2bea,0x1001010120011,[.raw 2 0x1f777f5 25 0xa380a33052e0a240a220221021d021a021902161915013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1608.length) := [(0x7cf030041a7d647e2,3,38),(0x29f365bc81245b8c6,3,42),(0x4b1c37c414c0b0f8,9,29),(0x2e0afeb2f2d024736,9,39),(0xaa56228a8eabf851a,14,46),(0xdb423f373909bf654,14,49),(0xd2c5ac595132ec1e,15,46),(0x6be90c9a0485c1838,15,50),(0x4896c9ca6ae745496,16,56),(0x835f041cb4cd9e0ae,16,58),(0xa5ed62407da54c00,18,35),(0x34a7f6b003f3916fc,18,45),(0x26fa2c9be49766c46,18,53),(0xbd3ac1f68c133322,18,54),(0x105f80cbd647b5d18,20,56),(0x90e86be3c985c54,21,29),(0x1a6a4bf2b74c30612,21,50),(0x45d11acfece7a3c2,21,55),(0xfd4720562740517c,22,22),(0x1e2f5a9036742bc4,22,31),(0x3add7ed2de3c284f4,22,43),(0x241ce46a12b037670,22,45),(0x225bfc3d2ae895810,22,47),(0x13b961eebcc6ba69e,22,56),(0x3455bd64fc657cc0,23,35),(0x9dbb001efcb83f0c,23,49),(0x4b26142798db6c57c,23,50),(0x31d0ad080233feb18,24,29),(0x30f6c44041d7f34a4,24,34),(0xaa113c01c3a822a8c,24,35),(0x9c06594a07b7da386,24,50),(0xd6b29500c8a04a0,25,28),(0x19b0f4529d4d19e78,26,46),(0xa5ed62407da54c00,27,35),(0x28517e67752767f24,28,29),(0x24772beb3589b7694,29,29),(0xc6715666c7c7a80c,29,38),(0x3c3b677f487f4690,29,39),(0x5943580567b14e8d2,29,48),(0x12ccd15e093e5f5cc,29,52),(0x243228eaa70606f4c,30,45),(0xbd3ac1f68c133322,31,44),(0x1075cdc55ced8a7b0,31,45),(0xc9c6adff74f116ea,31,55),(0x243228eaa70606f4c,32,44),(0x4c1f7142ff136dba,32,46),(0xc91f47f48f7f50fc6,32,55),(0x15e79765827511a8,33,40),(0xab36c899b918f66b0,33,44),(0x45da7651e7abddf88,33,46),(0x56dc44edc3a1be0b2,33,55),(0x1f4d2f4a8a1e3f7ee,34,53),(0x380ab6c24cc441592,35,38),(0x4000ec74120a7d574,35,40),(0x714d7eca6260f7c4,35,42),(0x506a7b9fd2bd888e,38,46),(0x1de0317e316d13ac3,38,50),(0xa077557ede1a2c58,39,48),(0x4fe1aff22652e69,39,53),(0xb7fce58ca809d7e5,39,54),(0x5ebec3f8fdb7f28c,39,56),(0x67cdbdfa46f7da17,40,45),(0x12723c74ab4ab16e,40,50),(0xa62ad226e7ea181e,40,54),(0x6da3818523595a98,40,55),(0x12088a7e6e1fe72dd,40,57),(0x1cad929a10f7f42af,40,58),(0xe04dc2e39c08b22e,41,56),(0x241eaf124fe21a64,42,45),(0xd5382d8e4338b1ea,42,50),(0x3039f46d844144f1b,43,46),(0x14de295ee9896bbff,46,52),(0x233aa6755905dd0e0,46,53),(0x13a2a417096399f457,49,58),(0x813d60abe00c4e65d,55,55),(0x2044ba69792df83d4,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1608

namespace W113Vega13.C00.N1610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x564e4,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602012e020a020306]⟩,⟨2,0x1f039,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,5873,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013a020a020606]⟩,⟨2,7900,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04013a020604]⟩,⟨2,6782,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020137020304]⟩,⟨2,63581,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x257bf,0x1001010201011,[.raw 2 0x1f77f75 35 0x13a020304193801fa3701fa3532321931192b022a08290284201e1d0a19140d04f119]⟩,⟨2,46554,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110132020304]⟩,⟨2,0x24a06,0x1000210101100,[.raw 2 0x1ff775f 24 0x132020304012a01290128012701261421461d141a01af11]⟩,⟨2,66686,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,18527,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1610.length) := [(741,0,0),(1580,0,1),(1995,0,2),(1483,0,3),(977,0,4),(2027,0,5),(1502,0,6),(693,0,7),(2094,0,8),(2454,0,9),(1988,0,10),(1078,0,11),(1126,0,12),(706,1,1),(1184,1,2),(1490,1,3),(1751,1,4),(1015,1,5),(1522,1,6),(1842,1,7),(1089,1,8),(802,1,9),(1188,1,10),(2018,1,11),(1699,1,12),(880,2,2),(1493,2,3),(1064,2,4),(1318,2,5),(1542,2,6),(1489,2,7),(1376,2,8),(1448,2,9),(1750,2,10),(1800,2,11),(1692,2,12),(2586,2,39),(742,3,3),(0x4a4efc,3,4),(1495,3,5),(1469,3,6),(1515,3,7),(1444,3,8),(1489,3,9),(1443,3,10),(1435,3,11),(1532,3,12),(68730,3,15),(22553,3,24),(0x161b8a,3,26),(0x2d33bd,3,32),(0xc43fe,3,49),(0x99606,3,51),(0x114bc7,3,53),(0x22c71,3,54),(1014,4,4),(1522,4,5),(1385,4,6),(1520,4,7),(1521,4,8),(1199,4,9),(1023,4,10),(1471,4,11),(1371,4,12),(387,5,5),(1496,5,6),(2403,5,7),(693,5,8),(424,5,9),(1319,5,10),(2207,5,11),(2050,5,12),(774,6,6),(1654,6,7),(1490,6,8),(0x2f0212,6,9),(1688,6,10),(1328,6,11),(1409,6,12),(657,7,7),(2324,7,8),(2692,7,9),(2228,7,10),(106,7,11),(549,7,12),(345,8,8),(376,8,9),(1325,8,10),(2181,8,11),(1979,8,12),(68,9,9),(1494,9,10),(2550,9,11),(2247,9,12),(21582,9,39),(0x255a9,9,46),(0x18bbb4,9,55),(1182,10,10),(1162,10,11),(1283,10,12),(522,11,11),(1309,11,12),(736,12,12),(8538,14,39),(17085,14,46),(31024,15,58),(87713,16,35),(0x266bc,22,35),(630,22,39),(84821,22,45),(0x288ce,22,46),(0x37ea2,22,50),(0x4325d,24,29),(5644,24,32),(0xf2518,24,50),(0x218d4,24,58),(0xb9009,25,58),(0x73b05,26,58),(25056,27,58),(86626,28,28),(0x626ff,28,29),(36410,28,31),(75191,28,43),(3931,28,45),(332,28,46),(65446,28,50),(0x61ae3,29,29),(0x88309,29,32),(0x1107ce,29,50),(0x9a808,29,58),(0xe7f17,29,59),(53748,30,58),(0x684c2,31,50),(0x1a9d9,31,54),(0x33155,32,32),(0x40e3f,32,47),(0x1c0a5c,32,50),(62075,32,58),(0x569c2,32,59),(0x5a736,33,58),(84927,35,38),(52915,35,39),(0x51dde,35,44),(20075,39,45),(10880,39,53),(7473,39,55),(30612,39,56),(20887,39,57),(8899,40,48),(5706,40,53),(3070,40,54),(6165,40,57),(0x21b72,40,59),(0x43114,43,50),(0x16612f,44,50),(45625,45,54),(0x412e1,45,55),(0x169691,45,58),(0x1cd33,46,54),(0x1bca1,47,49),(0xb99e7,48,50),(0x2f3ad,49,58),(0x3a852,50,50),(0x63778,53,58),(0x187e92,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17,![27,-10,26,0,-28,-2,-7,-40,-2,8,-12,33,28]),(650,![25,-19,14,0,-27,-7,9,29,-7,1,40,-6,-4]),(36365,![3,-2,4,0,-4,0,3,-2,0,3,-1,1,1]),(547,![26,-19,-3,0,-5,-30,2,36,-30,-40,1,28,19])]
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
theorem conclusion : AffineWireTree.Solves t1610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1610

namespace W113Vega13.C00.N1611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa4ca3a5e64904d01078,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602012e020a020306]⟩,⟨2,0x44f3ad8aed9e07f99968,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x1c118d2a13cd374036e6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x17c366474122e2c9e7d4,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c02013b020704]⟩,⟨2,0x1ba01ecb5222e5230960,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020137020304]⟩,⟨2,0x11bcabb4967720410cd8,0x1000210100100,[.raw 2 0x1ff77df 17 0x13202012801270a21181d0a1a46033c0d]⟩,⟨2,0x2c0fb9f084970ed52108,0x1010010100120,[.raw 2 0x1df77df 10 0x13102013b0139012b06]⟩,⟨2,0x4b6e1589a951c14102c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x17451e1846168eb35556,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020137020304]⟩,⟨2,0x138928e4a87fb2ec7f82,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0xb1a7642493e59be45a6,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13602013b02230207020308]⟩,⟨2,0xd9e786292b4479b220,0x110101210100,[.raw 2 0x35ddddf 35 0x193801fa3701fa3532321931192b022a08290284201e1d0a19140d04f119013a020304]⟩,⟨2,0xe01302f50b6b5c7bd5e,0x1010010201110,[.raw 2 0x1df7f57 14 0x131020304013b0138012b020608]⟩,⟨2,0x139ef17d191990aa7e70,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0x607f328de844f5d0314,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0xbe73720aa830591afa0,0x111201011011,[.raw 2 0x357dd75 17 0x12801270a21181d0a1a46033c0d013202]⟩,⟨2,0x12df099f58e30c04b194,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1611.length) := [(0x1782d13991425e6b782c,3,41),(0x177ea298203cfa3e7eca,3,42),(0xc7f75bd3ca36fa66914,14,14),(0xa088da3b99f02b28beb0,14,46),(0x130b4236775234677b6a,14,47),(0x7ced7946059c9857cd8,15,35),(0xc59b43946aa20392c54,16,43),(0x1df23076dd84a5e34ea0,17,54),(0x300d2885c30963e5b724,18,43),(0xa8e5d432aaa8525966,18,53),(0xd2bcd578875ae417f9e,19,44),(0x268e3faf3844178b64b0,20,32),(0xc59b43946aa20392c54,21,45),(0x8f58f6d81af5981231c,21,47),(0x13bba2738c1fb1c1ad80,21,59),(0x873a1f0b915299b33bc,22,31),(0x404e488939e068e1a1e4,22,45),(0x1eb147ae19795585456e,22,47),(0xa12e180a76453227a9e,22,48),(0x762d0f2ddf06664e454,24,32),(0x3fbede3a0c8a165ba7e8,24,50),(0x54be2258706b09cdbb4,24,54),(0x528b0b3db5b47185d3c2,24,58),(0x5725cf3c2479755327f8,24,59),(0x4e0856bb07f6337e5a4c,25,58),(0x1c82e39a46959c014286,25,59),(0x34df3806663fe2f03a54,26,35),(0x6c7c66bb636b9e0dc5e6,26,44),(0x151bc55f00dec1851fd8,26,47),(0x25a41d7a593fa36264c8,26,58),(0x90eab7eeb9665fb632c,27,50),(0x7fa678cdb5f6bd306c50,27,59),(0x3a476b83c6a4332f8a14,28,32),(0x967d882b9fe9d18978f8,28,53),(0xd501bef028bb45c8582,28,56),(0x274521a58226d767ebd0,29,29),(0x66a08b75efa97535ae,29,40),(0x52c869674804a5f7163c,30,35),(0x2a707284b604e819e454,30,50),(0x10e63995b148920be80,31,35),(0x28ef91a75e6c685ade4,31,39),(0x3c66dcbf09b3841ee378,31,45),(0x57c45c826505ed47705e,31,59),(0x7a160fddd00bf5311e,32,40),(0xca43c35b1bc1cdde9932,32,50),(0x399a98bfde97ce6a8d4,33,39),(0x5da862eb74d48e344640,33,44),(0x4473e147cb7cc909f34c,33,46),(0x62f42c04ce782b17ad64,33,47),(0x2bfdcb56957a5756b0a,35,40),(0xaf3317a8f3052a3c210,35,41),(0x37696a582edc867112,38,49),(0x2309342b2fed4b368d2,39,43),(0x555e6d9a7c0c2e0204,39,45),(0x1c972e9ee872e0cc8a5,39,48),(0x1102994a7bfbf5906dac,39,52),(0xadfa73941393b719d75,39,53),(0x52185216927ab90681c,39,57),(0xf513ea163def79bafd0,40,43),(0x43bea06acee5461ce5,40,45),(0x2b8e22f29156c3e761f,40,51),(0x1a337b0b563838da13e,40,53),(0x2f29838abb4ee9bc403,40,56),(0x156bb23fc97e4da93d57,40,57),(0x119a38bb3edf4ec0233d,42,50),(0x28a2d008a9198c75cae0,43,46),(0x32655d822189c85ca6ee,43,50),(0x1385ee38849ec11bc51c9,44,46),(0xa9f4421d87f79fb1b85,44,51),(0xe4b24f8603ada0caa5d,46,46),(0x5761223bdc05d9255775,50,50),(0x5d302fbd85b02fa29df8,51,51),(0x18af72f3009a05db2c9df,53,58),(0x263e5c19170176329593,54,54),(0x5d642b7feb54944efa7,57,59)]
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
theorem conclusion : AffineWireTree.Solves t1611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1611

namespace W113Vega13.C00.N1612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x205b72d94aa8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x365a0c5b446,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020137020304]⟩,⟨2,0x10ad05ad552a,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020138020304]⟩,⟨2,0x10ec823437e,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013802]⟩,⟨2,0x361c29cab22,0x110101200110,[.raw 2 0x35ddfd7 27 0xa3905370531052f052e0a2c0a23041e061d140614150138020304]⟩,⟨2,0xcdf2821cc76,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020304013702]⟩,⟨2,0x167a653cc04,0x110101200100,[.raw 2 0x35ddfdf 29 0x1390206040a380a33052e0a240a220221021d021a0219021632031917]⟩,⟨2,0xed893bbad12,0x1000210100100,[.raw 2 0x1ff77df 15 0x13202192f01280a210c1d0a031e0b]⟩,⟨2,0x10b78966d94,0x1000210101100,[.raw 2 0x1ff775f 24 0x132020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x255a7480bbc,0x110101001121,[.raw 2 0x35ddf5d 8 0x137020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1612.length) := [(0x90962d917d9c,3,26),(0x33b682a9e68,3,27),(0x59d698bf548c,3,30),(0x1748d9fa661c,3,38),(0x96c6451f87e,3,42),(0x165a88e98844,6,24),(0x1e4af81456c0,6,29),(0x48ddfbee5288,6,31),(0x2291caf1166,6,40),(0x5b787508cca,6,41),(0x2bc35b800760,13,35),(0x17289074ac8,14,22),(0x39ddee326576,14,46),(0x363f97a02a82,14,49),(0x1a5828154f42,14,57),(0x12112f885a0c,15,44),(0x18ba4bcc7888,16,35),(0xd1e80edcd2,16,54),(0x78e096faf8c,17,29),(0x653909f660c,18,32),(0x7f4dfa6aa5a,18,53),(0x78e096faf8c,21,29),(0x466b2507d04,22,32),(0x6c514b1f058,22,33),(0x1403418188de,22,52),(0x1923dd14a91e,22,53),(0x1aed96e6beec,24,29),(0x3107a5680b0e,24,50),(0x1eff7ad918ca,24,57),(0xf5c4224f9c,25,29),(0x1ddcd645c754,25,47),(0x199fd71682e,25,52),(0x7dc9170d260,26,35),(0x180656177eaa,26,44),(0x2935a9f3ed7a,26,57),(0x3752158e6022,27,57),(0xb061072ebb8,29,29),(0x1e480f4f1084,29,32),(0xaeb7ce1465c,29,33),(0x8102708bc1a,29,48),(0x28319ff0992c,29,53),(0x5212954492c,31,47),(0x183ca9147a6,32,39),(0x27812bffe104,32,44),(0x179f1a8c2582,32,46),(0x1c6f46516c16,32,49),(0x1983fda22552,32,50),(0xdfb022f12fe,32,57),(0x14c4689e7dc,33,39),(0x7f6f4d2a8fa,33,44),(0x10ecb3bcd8dc,33,46),(0x3405086928e6,33,57),(0xf679e224f38,35,40),(0x10577837ed3c0,35,51),(0x1532ec4925,38,44),(0x3393d2f094e,38,50),(0xd1234aa437,38,57),(0x4b195ed84b,39,45),(0x5649f813a8a,39,53),(0xb96cb29654,39,54),(0x19cd41d6624,39,57),(0x11a8329db3a,40,53),(0xcbe5484419,41,54),(0x15388b793b,42,44),(0x1670b98b5d6,42,57),(0x320823c3d62b,46,52),(0x40fa25660ebc,46,53),(0x319b7ae97a7c,47,47),(0x63f722899aef,47,55),(0x1604abd311d2,49,53),(0x5284f83a02b2,50,50),(0x3b4607e9a7db,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1612

namespace W113Vega13.C00.N1614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x611eff1a2dc3a84,0x2000100110100,[.raw 2 0x3fdf5df 25 0x136020a3914380531192e01280a23021d0416060d46032d15]⟩,⟨2,0x7e564b795a4adc58,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c020a390f380a31192e01280a23041d0216020e040d2d15]⟩,⟨2,0x439493925a34e3b2,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020133020004]⟩,⟨2,0x241f6ce7f0f38fc6,0x110201001110,[.raw 2 0x35fdf57 25 0x13802053905360a3305320a2d021d021c0219021702120f15]⟩,⟨2,0x489a1dd37a4de916,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020004013802]⟩,⟨2,0xf612c042f83b10,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020004013802]⟩,⟨2,0x274a7a716d977618,0x1000210100100,[.raw 2 0x1ff77df 15 0x13202192f01280a210c1d0a031e0b]⟩,⟨2,0x43f00fe93cfd4ff8,0x1000210101100,[.raw 2 0x1ff775f 24 0x132020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x61471f3d3435d066,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13902012b020604]⟩,⟨2,0x29d23d55291adda,0x1000110200100,[.raw 2 0x1fd7fdf 27 0x132020a380a33052e1e230421021d081c021a0216020d0a031917]⟩,⟨2,0x1771bafd15c713e2,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1614.length) := [(0x110cb73ad28be2bcc,3,17),(0x877bded55ef72e6e,3,38),(0xffce29a9b9e4b00,3,42),(0x139ccaacca1f5792,6,40),(0x54f35761e2c8e2994,6,49),(0x32d95d42c71175bdc,6,51),(0x12cc1d04fdd0ed0d4,9,29),(0x2bcc2da701bae9100,13,35),(0x16eaf2a4424f9d7e,13,46),(0xee3952436a41ece0,14,46),(0xdfbeb21f288a0aa,15,44),(0x17d3b280a04dae0e,15,54),(0x556fe775ce5b94e2,16,43),(0x1e357cedc852359c,16,45),(0x558309e373161866,18,44),(0xf8ec2a070d68636,18,51),(0x473bc07fe1a1452e,18,56),(0xd3671733c23d2,18,57),(0x12450f670431188a0,20,35),(0x277c383060deba04,21,29),(0x14c8a599065655fa,21,50),(0x2d95825a39b98efc,22,22),(0x15a13ef38a3c533b8,22,45),(0x6f0d6d3af8742b7a,22,47),(0xc057a139c0161576,22,48),(0x19d7190106d36f38,22,57),(0x263f4ce7c297b678,23,50),(0x473956803e11a0b8,24,29),(0x35e1ad4a7e02c47e,24,44),(0x5e70b55e36b0c746,24,50),(0x1076ffcb835d53060,25,34),(0x88103695e7e9b744,25,35),(0xa66170bef3a492,25,39),(0xcb0f76346b01a42,25,40),(0x475ad9a8fbd2a030,25,50),(0x923d778244ae8e0,26,34),(0xa2c00d598d5232b0,26,44),(0x26467cba2c482b1c,26,46),(0x527a46f4f1d2fe84,26,57),(0x78d4ad11828b694,27,29),(0xa68c1c702ad13dc,27,50),(0x2e4b7a3902f5684a,27,56),(0x87cb15160a53c770,28,29),(0xe25ab95413d6b92,29,47),(0xd61b95a786204e4,29,48),(0xa08a79256e71b7bc,29,52),(0x6ae2a41410636e0e,29,56),(0x3c0db6bd2eb308d0,29,57),(0x3269834d20705f6c,31,44),(0x332c208ed6e286ac,31,54),(0xf3449a65b6bbd9f8,31,56),(0x3cea66893c2b964a,32,51),(0x1082915fd14c4f32,32,56),(0x1f5e2fff1dec3e1dc,33,34),(0x8df9ef3bf0f2046,33,40),(0x12c8a4d2b1e4a4fe,33,46),(0x5759125c8910146,33,50),(0x2e33e51ad3c782b16,34,52),(0x325faae571d1bf044,34,53),(0x12f5b64995284a40,35,38),(0x22eca3a77e58106e,35,40),(0x1a00285246e530d2,35,41),(0x6be6e7f75a27a416,35,49),(0x13eb09bf9d02a2118,35,51),(0x328b3e2d40871ec3,38,50),(0x12526320e1b51ba1,39,43),(0x4057d024ac525ba,40,43),(0x1ca27d3ca9040426,40,45),(0x13831489cfe7b694,40,52),(0x402a2e178caf0a5,40,53),(0x35a65559b968bfc,41,54),(0xcb6fd614b155497,42,50),(0x3d5bb0169ae5c5b4,43,44),(0x139c925232208b50b,43,49),(0x447fcbdb69be3758,44,46),(0x282e80ed4a98023d,45,45),(0x74523e06eeecb31,45,57),(0x5dc172689dba8b1d,46,46),(0x28c03b7fa69921d11,46,52),(0x815772605573d038,46,57),(0x282e80ed4a98023d,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1614

namespace W113Vega13.C00.N1615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17dd8001765731cf5438,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x19d1689f8a4017ab7184,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020139020a020006]⟩,⟨2,0x92cc8028697f7b010d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x7c6fc4d3aac2e35db5a,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1300200040139020a04]⟩,⟨2,0x8e0028b4d1f2ec77a20,0x1000210100100,[.raw 2 0x1ff77df 15 0x13202192f01280a210c1d0a031e0b]⟩,⟨2,0x1117b557fdebfd0eb2a2,0x1000210101100,[.raw 2 0x1ff775f 24 0x132020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xde04b112d047bf4aafe,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020133020004]⟩,⟨2,0x7f92e0c6f49dc7b2c02,0x110101001210,[.raw 2 0x35ddf77 8 0x138020135020004]⟩,⟨2,0x61bdc9d76f98d543702,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020004013802]⟩,⟨2,0x3623f7170bded2a3e84,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020138020004]⟩,⟨2,0x65fa9278c28752c2ebc,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020004013802]⟩,⟨2,0x1cb02b31ad295540c5a,0x1010010200110,[.raw 2 0x1df7fd7 10 0x1310201390209020006]⟩,⟨2,0x8c81aff89cb9bd1bbb4,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310200040139020904]⟩,⟨2,0xa739790670046c4a058,0x100101211000,[.raw 2 0x37ddd7f 42 0x1390204bf3604bf3504bf3104bf2d332a0e2903c223322003cc1d02981a07ca1601e615018c0d1bf71b]⟩,⟨2,0x72276efd258f6705ec,0x110101211000,[.raw 2 0x35ddd7f 10 0x139020a040130020004]⟩,⟨2,0xc959cd551198b86280,0x101101211000,[.raw 2 0x375dd7f 10 0x1390209040131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1615.length) := [(0x357ef3db4f0eb42da9a,3,38),(0xa73165defd986d7402,3,40),(0x1776aafe431735eda64a,3,42),(0x106138d2646486593de8,6,40),(0x132f748bb94b6f430e08,13,22),(0x25c4b1e41489c78ed1fa,13,46),(0xf38d4bc126d06e2cc60,14,36),(0x2bba53df44ee89728eec,14,46),(0x3d12b70a78278c8093cc,14,49),(0x239f1db6b8807a910cd6,14,57),(0x1cea274905cb249506c,15,22),(0x2a12ba832fd85b5bbade,15,44),(0xba7b8ba9494ad582bc0,16,33),(0x36382341a8d7eaa91e4,16,45),(0x25c14b45c87a4eb095ba,16,52),(0x1770893cdb1af4602632,16,53),(0xb029a599e53335646ce,17,46),(0x43b778384e5a917a45a,17,50),(0x1317636be8e7dc407daa,17,57),(0x4ad4b06c4e16e4b5a1a,18,45),(0x4ad4b06c4e16e4b5a1a,19,44),(0x628fbf636987f93e198,19,52),(0x13beaa63bfb0d5505a44,21,29),(0x214614c2545e080274e,21,45),(0x2d73410c00d5c838978a,21,49),(0xb8ec20a13d47c025198,22,22),(0x1b3354ae3e387b059eb4,22,24),(0x91a7c0922c2a1d0e038,22,26),(0x36519c8474a8925a2e8,22,29),(0xd74e294993d54e76ad4,22,33),(0x24cb40659855f80aa240,22,45),(0x49e276729cc4558ce80,22,49),(0x1b1395a0c69d4808eaec,22,53),(0x2d70e4a1ff722b7caa62,23,54),(0x20f0936da5231f684ee,23,57),(0x13ef3489b4026903f8d2,24,57),(0x14f20e7f5479e2a6a96,25,43),(0x35e2a1ecf99d020ef84,25,46),(0x1b37a0e739a603e7aa,25,48),(0x6ec7ad03b68ddeea0f6,26,43),(0x25faae350109deae0a,26,44),(0x1ea2ec612cfadd9e082c,26,46),(0x27d39965e5a3a080a1a,26,47),(0x287ea1b962c1bb2c06a,26,54),(0xee5bcba04947b4c7ec4,27,50),(0x4b32b081f84b7bd7d10,27,56),(0xc2c2e61c7b1b841484a,27,57),(0x1bd61c9fda27cc44bf00,28,29),(0xd3a873caaa031c7e8e0,29,29),(0x122a92fff2741ed91dc,29,32),(0xbdf2aca72058042f74,29,38),(0x1772a6e1711d90822ca2,30,50),(0x417654f7d1d0f57116e,31,46),(0x2988b7370ed533b3f8,31,49),(0x9160e86b2511311c810,31,50),(0x13eb855d2a29bb05f244,31,56),(0xc1444f2f57b26f690,32,40),(0x2e4f8463dcc75e89888a,33,45),(0x244940c60ac2695676b0,33,46),(0x1ddf5600d4f18df6b574,33,49),(0x240ea0196eaf5a68704a,33,54),(0x8a3cfb5c5355e9d711a,35,40),(0x688ec140aba2f230c9e,35,41),(0x6eb99edbbd531a91500,38,57),(0x12c7552966182242993,39,45),(0x4a97f466526785c4659,39,56),(0x155323f83d64859e5d,40,40),(0x888ebb7a5dacd8d9988,40,45),(0x6294ea03ac4c3860ccb,40,52),(0x1252e9041e33c4377e,41,44),(0x75151d24c88647425ad,41,53),(0x35287952fb442dad84,41,54),(0x21714c68f495390d998,42,44),(0x150082a459e6ca6bb1f,42,45),(0x64c5cf47807a088b6e8,42,50),(0x41a2149b434a797df1be,48,51)]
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
theorem conclusion : AffineWireTree.Solves t1615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1615

namespace W113Vega13.C00.N1618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x214e40747e658862bd4b4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x7d02fb88e147d535c110,0x1000200111100,[.raw 2 0x1fff55f 32 0x12c0201eb36193301a032322d05290227141f5e1d321b14170a140a1303b319]⟩,⟨2,0xc26fee5ae3349ba1eb2a,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c020191364632012a032902d42332220a1e1c1d0a1c1e1b0a1901f517]⟩,⟨2,0x4020f38b26665602a11fc,0x1000010101120,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x26481236454ac9d0197e0,0x1000010201110,[.raw 2 0x1ff7f57 27 0x138027d351932052a0429012832233220461d641c01fa00039015]⟩,⟨2,0x2df5c50935472cca2a084,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x3911a1f6716d302c1fa18,0x1000020101110,[.raw 2 0x1fff757 21 0x13802053605350532052d0220041d0217020d0a11]⟩,⟨2,0xc201a7f90b623b7d5074,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x13b879e099f1f902bdc24,0x1000210101100,[.raw 2 0x1ff775f 26 0x1360132012c06012a01290128012701261421461d141a01af11]⟩,⟨2,0x21b872a44479a60578fa0,0x1000210100100,[.raw 2 0x1ff77df 24 0x132025036193419331e2c012828212a1d14141412019b13]⟩,⟨2,0x302b86b31e3876982691c,0x1001020110100,[.raw 2 0x1f7f5df 8 0x135020136022404]⟩,⟨2,0x13fe6a4a7261dd934d56,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x77a130a07c2348edca2a,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013702]⟩,⟨2,0x3404e5a8a8d900fbee1c,0x2010100111100,[.raw 2 0x3ddf55f 8 0x12c020a04012e02]⟩,⟨2,0x4c8aef2fa0394edfa8c2,0x111121010001,[.raw 2 0x355ddfd 21 0x53605350532052d0220041d0217020d0a11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1618.length) := [(0xe238698f24b0c93fa5e,3,38),(0x397810efdd8a38b9fe0e,3,40),(0x148b9b7960154c15b2544,6,39),(0x1d5339e810cc1bfbe7456,6,42),(0x29e89b140203c7784ae50,13,13),(0x2cef5c7d51c10bb177838,13,46),(0x384f6afb4afec5c9bb938,14,18),(0x39d7ae3f0b4d0d6eb638c,14,22),(0x1c05ee859ed54512a5094,14,31),(0x128c2af57f7a798bb5dc0,14,33),(0x139624303b97538dbd2de,14,54),(0x20ac6ca4e3f932d8f8d74,15,44),(0x174bf8351bbb0afc01f18,16,44),(0x1e45d8ab9744cc3f0e5e,16,45),(0x15060041a2211b485b6b6,16,53),(0x3a13b052183e12eb9f0c,18,23),(0x5f435d96b1ecb8542048,18,26),(0x1a2a052c600c396f8fedc,18,32),(0x18cad2f4e5aade83b2ac8,18,33),(0x4b9ec063042f6744b7bb4,18,52),(0x1c7ad70091388831114bc,19,44),(0x83a42be604441c0331be,19,50),(0x6809cb5151b201f7dc38,21,21),(0xb9857011dfd2bae66c10,21,23),(0x477f309ca9b3b0784848,21,31),(0x347df98fabcbcb101b74,22,23),(0x1947a07a057b0f0d9cf3c,22,26),(0xae3b93e6b06ab3a21e34,22,31),(0x30ed4b513097935af14bc,22,32),(0x5658244a425768698614,23,23),(0x368701690db800ceed618,23,28),(0xe9b1bac890d9cdf8f2,23,40),(0x12c42d18911788299eec,25,40),(0x3789c35b920c961a586a4,26,44),(0x17cc042d36e7e4842b61e,26,45),(0x7e17921649ca0f179a484,26,50),(0x795ebdfecda9a30ffca62,26,56),(0xa916a9ddaf6dd6a0adc,28,38),(0x2ac250f98e86a98bfdf26,28,45),(0x56c251e6aa265379ec1a,28,53),(0x641edcf072b81ffb8e170,29,29),(0x8125b2bd9fa2e4a7338a,29,38),(0x99820e937b1394091b46,29,53),(0x2d96bbc0b7cc673f494b0,30,44),(0x382cd35aecfa51af04544,30,45),(0x9d2d91181aa180d6a47e,30,50),(0x2289641596232f87763b4,32,32),(0x196a54c42628bc97e22,32,39),(0x3a16cf4e0e83b172ab00,32,40),(0x11097d476de5938e1bc2,32,42),(0x37a339a05f7b1df6414,33,40),(0x3858a30b3f410387dd0,33,42),(0x15c84da4198b67d9b661a,33,45),(0x6a3d7bb444beb896df190,33,50),(0x388f4cb031b95cb371966,33,56),(0x67e432dea76355798e80,35,38),(0x117762302590ef0d22a88,35,40),(0x1cc79b4964aa93c1c77e,35,42),(0xd8828f0e8279b8f5aca,38,44),(0x1857a9086af7a035fcc70,38,56),(0xa01645ba2f6abc62e0cd,39,45),(0x475f729bed064243aed7,39,46),(0x83c26de61d6bf28c1c41,39,50),(0x7d3c2fe6d3587ca02364,39,53),(0x39a0048b1449e8b7951c,39,55),(0x40a292880b23a230e,40,40),(0xeaf048fba0c8b29509f2,40,44),(0xe9f0d55c7bb34213deda,40,45),(0x14dc17912da39ab612122,40,52),(0x5cca62ad6da62d5ffcc1,41,44),(0x1d36c9da72c4b8769656,41,45),(0x2ac9567bb21dbb3e1295,41,46),(0x7b127f2c23fc49d2ecf2,41,50),(0xf4ba4fa39323a6635358,41,53),(0x740f3d5e562c1ada9dcb,42,44),(0xe656c0e41a1c3bde7bfb,42,45),(0x4097777e88f7541f93f5,42,56)]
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
theorem conclusion : AffineWireTree.Solves t1618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1618

namespace W113Vega13.C00.N1619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3dfc94421b402e96a20a4,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f0201380224022306]⟩,⟨2,0x5818ec6283bf4243fa388,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x106a51dc6988c108d4288,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1380130012c06013602]⟩,⟨2,0x6738f0dbf528bbdd10a1c,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1300201380136012c06]⟩,⟨2,0x2ba72e921f124ae5700b8,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1310201380136012c06]⟩,⟨2,0x46429896998a413237cb8,0x1000210100100,[.raw 2 0x1ff77df 24 0x132025036193419331e2c012828212a1d14141412019b13]⟩,⟨2,0x1af632cb174cbea7b3a00,0x1001020110100,[.raw 2 0x1f7f5df 8 0x135020136022404]⟩,⟨2,0x71c57ea8e20468941f44,0x110101210001,[.raw 2 0x35dddfd 10 0x1380224022306012f02]⟩,⟨2,0xbda8d74640236b76c480,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1619.length) := [(0x5e80ed25177829ce2fc,3,41),(0x1d8505323efceca4dcb8,3,42),(0x2f63836621194021c1f80,13,46),(0x99b5621af89972deb3d8,14,31),(0x3093c43a327ff10b8c4148,14,35),(0xe72555fee0f20039adbd8,14,36),(0xd3cba51548426203e2ca8,14,46),(0xcd022624c1ef67769aac0,14,49),(0x95365a0612d6f69e65b6c,15,44),(0x2d1c8f3fe4b1dd7d16f94,16,45),(0xb2b3ab47b33f0c6888e6c,16,53),(0x16b2a52237303fa73558c,17,49),(0x2d8392d7df722ea740400,17,50),(0x3c708441442b2e8f4548,18,25),(0x139d8db9f1b31c3565b28,18,32),(0x5b56519ca2900add37c5c,19,52),(0x99a890c4c01dba258dd10,21,35),(0xfddc71b324fa7d674b38,21,44),(0x344d11c865c52934885e8,21,50),(0x94249bc2b0427c771bc8,22,25),(0x383e18240487d122e56f0,22,31),(0xfe61d4853203097bf748,22,33),(0x16b2a52237303fa73558c,22,55),(0x5d968d13f46030190e28,23,23),(0x501622957e5f2747064b8,23,35),(0xfc1232cb686723a70e68,23,50),(0x37f35752b833d7bd328,25,38),(0x453dd858018abe886d24,25,40),(0x661fbb7d5bfbb33209898,25,44),(0x17554c7c92cd012d9252c,25,45),(0x1005f8ad69171d56d2488,25,50),(0x84db4dcf1084694eb736c,25,52),(0x16ddfa7783f72dc1ae8b4,25,55),(0x7e4b512547fbed016cfe4,25,56),(0x15615fe26a2054d0237b8,26,35),(0xbd5925f288ced337512c,26,44),(0x5ccf7bf9716978b69803e,26,46),(0x8912d1744712c50b3abcc,26,50),(0x1f8ec9db7d0ed7aaa2740,28,32),(0x3b3c67d3b93dfe7609f50,28,45),(0x520b52bb891129b3d004c,28,56),(0x3b928da52360ffcd37148,29,29),(0x11883204fbaf5ec3b9a8,29,38),(0x9b9d53f1690afeba9aed8,29,54),(0x3b39642f757d7451a4e14,29,55),(0x21c380fbbda91de86cd6c,29,56),(0x7054aaef01dc455b32158,31,33),(0x2ba5ce8c4b321e9049ec8,31,35),(0x2ac60cd6adc891c476214,31,46),(0xa8e5d5aacbb50e2538ff4,31,50),(0x65140162e3fd96184e4b8,32,35),(0x34fd771dd41d1205b568,32,40),(0x824380a9f2f903ba393ec,32,50),(0xa2fe869d7de5d947eebe8,33,35),(0x5da546bd4ecc715b0110,33,39),(0xc25a70a668305417ee3a8,33,44),(0x8a18a35eb05edee9e2988,33,46),(0x62016afaef0fd6427e3e8,33,49),(0x2cf580d270a226ed6dd34,33,50),(0x37e3073dfc349a6f7e8c0,35,40),(0xadd8d4e96a2e5678d7c60,35,45),(0x9b5434043b459cc92490,36,38),(0x1e247f3f26ecd9cd4b182c,36,53),(0x4ef89396e4f4ad95ef54,38,46),(0xb4281d1412ee19b139ce,38,50),(0x1736752a0401e2dd8162,38,51),(0x11c7f46df980a39dba468,38,54),(0x14d420f404a8c7138bad,39,46),(0x1dc3beb0615abdf484f8,39,55),(0x2ccf0b73db435b9189e,40,40),(0xff0a303969bacbe3d768,40,45),(0x1fe17dec2e56ac4afd84,40,52),(0x2344e19aaf43bd7a9ba0,40,54),(0x286bc00d39bf995daa5e,41,44),(0xe11556d50a6358dc670,41,45),(0x3517b17321172722a6de,41,52),(0x10d9961c35fa1c20efcbe,42,44),(0x1c8b1a396acfebdd29776,42,50),(0x6963b1cfa8f91e9249ab5,46,47),(0x4ed7667c803399729eb60,47,47),(0x1e1f819cb565434e02affa,49,52)]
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
theorem conclusion : AffineWireTree.Solves t1619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1619

namespace W113Vega13.C00.N1620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30cc8ab3e6cb71e8,0x1000120110100,[.raw 2 0x1fdf5df 29 0x537053514320531052d052c04210220021d04190418040d1919013602]⟩,⟨2,0x46943c4c2dad4ac8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xecd2bfefd738098,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c027d377d361931012a0329012801fa230a1d321b0a19281501fa17]⟩,⟨2,0x9203bab4ff7cf168,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020137020a0206020008]⟩,⟨2,0x730704cc94d9418,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x16f645945a6d5310,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013702]⟩,⟨2,0x1fd60371f6093098,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1300200040137020a020606]⟩,⟨2,0x731796f1885700a0,0x1000210101100,[.raw 2 0x1ff775f 26 0x1360132012c06012a01290128012701261421461d141a01af11]⟩,⟨2,0x1f157bb78df54bd8,0x1000210100100,[.raw 2 0x1ff77df 24 0x132025036193419331e2c012828212a1d14141412019b13]⟩,⟨2,0xb45b18127969388,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13102013702090206020008]⟩,⟨2,0x65312d61f7e14e88,0x1001020110100,[.raw 2 0x1f7f5df 8 0x135020136022404]⟩,⟨2,0x1d7e040818518830,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13102000401370209020606]⟩,⟨2,0x1e424a27bba2918,0x1001011200110,[.raw 2 0x1f75fd7 12 0x1300206040137020a020006]⟩,⟨2,0xaae663c593cc7b0,0x1010011200110,[.raw 2 0x1df5fd7 12 0x13102060401370209020006]⟩,⟨2,0x5b493dc2943b49c0,0x200100111000,[.raw 2 0x3fdf57f 22 0x13702022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xd6bc5eaf6784c18,0x110100211000,[.raw 2 0x35dfd7f 12 0x137020a0401300206020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1620.length) := [(0x921e1cf93ddfd40a,3,38),(0x8be383b9bb17deca,3,42),(0x78ecda0bf1d2fe0,6,38),(0x2b7102f8ad65be0,6,42),(0x920826aeb108a0,13,14),(0x6fffc0d30db40d0,14,25),(0x4f4422b4c26a05f0,14,31),(0xb3e07537567fc40,14,33),(0x18f73c0972d84c1a8,14,46),(0x14d9b4318117d6350,14,49),(0x104d98a84e5e0aa28,15,44),(0x35defc086a36a270,17,25),(0x4076ada0051c7078,17,55),(0x298543f8f3549e88,18,45),(0x4fba4b1c60cae28,20,49),(0x3616ae1ede75ce90,21,29),(0xc3065be08f1be80,21,31),(0x3270541f045e7da0,22,22),(0x79df9d33f4f4f40,22,24),(0x35a6479695d1c270,22,25),(0x9b259f9f27dad600,22,31),(0x4ae1682e208c4f20,22,33),(0x3cfe7e4d1c2da168,22,49),(0x6b0de1bd6ca5f3f0,22,51),(0x7cfa016a37b40658,22,54),(0x33b5de66f8af7d60,23,23),(0x78d82666d393990,23,28),(0x42bc620716659ec8,23,50),(0x224880f608cef740,24,25),(0x33a319b01efaa510,24,29),(0x64a58cdd8ed3e6d8,24,49),(0x418a9e34577a3320,24,55),(0xf7895779ee41e90,25,29),(0x5f4239c9757138,25,39),(0x114428fd1a206e90,25,48),(0x22b7e740dbb4f1468,26,44),(0x584ba4810e532870,26,46),(0x52d11d569d107068,26,49),(0x430a5fcff5056eba,26,54),(0x8e8adb6f5bbbaa70,26,55),(0x446872ab69854420,27,49),(0x695f4bab31587cd0,27,50),(0x37563cfcb44ebb8e,27,54),(0x106a10463eb257f50,27,55),(0x8d3aeeec94d0d350,28,29),(0x5466d9f7549a23a0,29,29),(0x1777230f32d40d70,29,32),(0xcf5e3bdd3cf139d8,29,48),(0xbaa024f0632cd818,29,53),(0x1864dde8a8a0703a,29,54),(0x8a4b7bf0b88d5ea0,30,50),(0x60c3c8002c005630,31,33),(0xdd0f903c0fa1d06,31,44),(0x3fdf3b1a1a6a36da,31,47),(0x8bd543a83d8f0bee,31,48),(0x4606af1be2b954e8,31,50),(0x523f3551440a75c0,32,32),(0x8acc9b3347b43788,32,50),(0xed97dd72f23850,33,39),(0xc8373b378e4849b8,33,46),(0xc2d610791ab69648,33,49),(0xb638fc5cb440e168,33,50),(0x635c8edcf52191e0,35,40),(0x3a78b5b6bdd242158,36,53),(0x80232d7bce624b3,38,44),(0x64babab1378a0d0,39,54),(0x2181c3cfa6d214b4,40,45),(0x30ac70f9f2745538,40,53),(0x1194ecee81da3e4f,42,44),(0x26de2d17a0fcd2a0,42,50),(0x1ba43d6dca5a958,43,55),(0x368db9059dd859878,46,52),(0x26cb50400170cf00,46,53),(0x1bb1d9c7946144e94,47,51),(0x163cc72173188b440,48,51),(0x524a5079672246fd8,49,53)]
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
theorem conclusion : AffineWireTree.Solves t1620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1620

namespace W113Vega13.C00.N1621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3ee33b1991524f1d4cfe2,0x1001010100120,[.raw 2 0x1f777df 8 0x130020135020404]⟩,⟨2,0x4a15acf2e30c7b1313f74,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xe4a285dbc118ed898f54,0x1001010200110,[.raw 2 0x1f77fd7 31 0x130022335143214310f2d0f2c142b0328462318210620061d101c0e196e1b]⟩,⟨2,0x26e7fc1261c4dd3128c92,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0xcf2170cca71b46ed48d8,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013002]⟩,⟨2,0xbef9122ac4a155c8ab8a,0x1001210110100,[.raw 2 0x1f775df 15 0x5341e3201260c1d0a1a1e0b013502]⟩,⟨2,0xe6bf6b5a19c6f0a63488,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1649b55df8b6b55b17a06,0x1000210100100,[.raw 2 0x1ff77df 17 0x13202012801270a21181d0a1a46033c0d]⟩,⟨2,0x24000ce74379dabec8b68,0x110101200011,[.raw 2 0x35ddff5 30 0x1aa355f323231322b032a012901be230a21261d141c141901c317013402]⟩,⟨2,0x44cda524e410586c2b8,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x5e77ea35caaea6e3aec,0x2101011000011,[.raw 2 0x3775ff5 8 0x12e02012c020a04]⟩,⟨2,0x2c2ddd39035e5abbd646,0x1001010110020,[.raw 2 0x1f775ff 8 0x133020135020204]⟩,⟨2,0x5ac7db27d830f2d7fc1e,0x110101001121,[.raw 2 0x35ddf5d 8 0x135020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1621.length) := [(0x2ae719adb3832fe75448,3,42),(0xff4dd413d4266651180,6,41),(0xbcce95b93ddd2e9802e6,6,42),(0xfbea708f71d1bd09d20,10,40),(0x22a579469c7bd3144b870,13,13),(0xf43afa1561b9cd9b9fc4,13,14),(0x5606edb03e58d708ba0,13,40),(0x1e914b265a1d2184a05bc,14,14),(0x7eab43f2745e15d089d0,14,31),(0x2ac94abd2054dc0ddc190,14,46),(0x25404403f974a04684dbc,14,49),(0x5b38e8ad593299032edb8,14,53),(0x14bb0627e221da86a0e8,15,32),(0xbf0f95b29dc1dd79ece,15,44),(0x92c8d4e12bf256ffb2e4,16,33),(0x179dfa8d72aba9b8ebb0,17,25),(0x3b0af2619ead284e4d38,17,43),(0x294e9c7b8c5a4b7a7274,18,26),(0x670b3db380938e2f20f0,18,33),(0xa749aebf419547888574,19,44),(0xa749aebf419547888574,20,50),(0x75cb7c8e0cab5aa59494,22,26),(0xb556067dc3d65c039e8c,22,31),(0x1d857930cf569427269c,22,46),(0x4eb9432cd3918b1311a0,22,47),(0x14e9c19c212e2f9de3c4c,23,29),(0xbf0f95b29dc1dd79ece,23,44),(0x73b727eecadfe7e08624,24,24),(0x1b0740989fa11744232c0,24,32),(0x7591de3030192777040,24,39),(0x630102b1a5b17664443dc,24,50),(0x8bc0918179ea3f3feba4,25,28),(0x78add5bfc9888183c68,25,29),(0x2139c1483b8daa6e74b6,25,38),(0x1e02de40dca07212427e8,26,35),(0x49224b6b0370554f3ae0,26,43),(0x1d7e0228e9eddc86b68e,26,48),(0x254bbfaf24a5a82271060,26,50),(0x55ea7b8c2f4c19a62818,27,32),(0x1489d23394cc75460f756,27,50),(0x106a040c71c091866a6f6,27,53),(0x999bbb3908102e2f2914,28,32),(0xe1428b1dd1c20072b1c,28,50),(0x34d8399924a0cce0328b4,29,29),(0x13c4bd3b5572e3b29ccdc,29,30),(0x8dde2f47a53d75026b8a,29,39),(0x80ebb2727ed739fd25f6,29,40),(0x88a0f4feb01add16f952,30,44),(0x1ea8b9c0917a6a718c22,31,44),(0x1da11676737085d5f279e,31,49),(0x63925bae252187830d10,32,33),(0x164c654eccc5517c9070,32,38),(0x20651f823486a5c5bb96,32,42),(0x1298ddc5ffb74fbcf3ad6,32,45),(0x15129f57c9b684551810,33,40),(0x2318da1033c4740b82968,33,43),(0x6c75ba079741c0c18d24e,33,50),(0x114c6ec56d12cf3087f256,33,53),(0x9731c39295531be594e4,35,38),(0x36c32c2b8a61cba439a78,35,42),(0x3a00eeb1890974f28de8,38,44),(0xbcefd46b955d4dc75d8,38,49),(0x1582a1cf332e7d83c5e66,38,50),(0x21edc974539665343000e,38,53),(0x377079921d2609327b8e,39,45),(0x28ba75c4d36a0a26b01e,39,47),(0x249de067bcf18363d571,39,48),(0x19e4d35bc21cc7c620bee,39,52),(0x14d4d0ad822c895f02,40,40),(0x5a609df27ba099027677,40,45),(0x1cab1169338e1f9a1241d,40,52),(0x3fb5b91ccc3726c73883,41,44),(0x92fa870c9f9c472ab9fe,41,52),(0x2ac45f64988e2efe6d40,42,44),(0x2e470c086886fd07d895,42,45),(0x168a1f32b70d79a4c80cb,42,50),(0x116c1e139a679e6630830,42,53)]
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
theorem conclusion : AffineWireTree.Solves t1621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1621

namespace W113Vega13.C00.N1622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6ecff6bb,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020a340533052d052c02210220021d0219020d0f13]⟩,⟨2,0x187e32b04,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x938d93af,0x1001010100120,[.raw 2 0x1f777df 25 0x130020a340533052d052c02210220021d0219020d1e030f15]⟩,⟨2,0xa9f15870,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0xd0fc000,0x1001210110100,[.raw 2 0x1f775df 19 0x532052b021d04180215020d0a0d0134020304]⟩,⟨2,0x1c7038c2,0x110101010021,[.raw 2 0x35dddfd 23 0xa340533052d052c02210220021d0219020d0f13012f02]⟩,⟨2,0x309267e4,0x110201010011,[.raw 2 0x35fddf5 27 0xa340533052d052c02210220021d0219020d0f1301320209020306]⟩,⟨2,0x1f49b690,0x1001010110120,[.raw 2 0x1f775df 10 0x1300204040134020304]⟩,⟨2,0x4349e0e2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x9edff419,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x1fc0059d,0x110101001021,[.raw 2 0x35ddf7d 10 0x1340203040130020404]⟩,⟨2,0x29db3d7c,0x110101001121,[.raw 2 0x35ddf5d 10 0x1340203020206013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1622.length) := [(0x7535893a,2,39),(0x3c0f5a32,2,40),(0x14c02dc056,2,50),(0x4f64a39ae,2,52),(0x60bd107b6,3,14),(0x8161fb8a,3,15),(0x5f37bdd80,3,26),(0x3a1631df8,3,33),(0xdabaeb38,3,38),(0xbf28cb56,3,44),(0x17e5196ac,3,49),(0x2e6cbd8e,4,40),(0xbc1e3c98,6,14),(0xc26efb50,6,22),(0x37b5f1d0,10,25),(0xe439e1dc,13,13),(0x633de74,13,25),(0xf4af18c,13,29),(0x17c4cef0,13,33),(0x4c76b7bc,13,45),(0x53807a5c,14,14),(0x1b4659d60,14,35),(0x263b5bde,14,44),(0x309bbed4,14,46),(0x263b5bde,14,50),(0xc3802e60,14,52),(0x8801d794,15,35),(0xbfaf1db4,20,32),(0x61377da8,21,35),(0x548c5f24,22,31),(0x7d127690,22,45),(0x7d127690,22,48),(0x259fa5b8,23,24),(0xc2668420,23,32),(0x13bcaaeb8,24,24),(0xf4af18c,24,30),(0x7e43d8e,24,39),(0x1eafa034,24,40),(0x72b2139a,24,50),(0x1d8c2f52c,24,51),(0x6101c2df0,24,52),(0x8693c1c4,25,29),(0x19073514,25,32),(0xa0b47120,25,35),(0xb246390,26,32),(0x41d43069a,26,35),(0x12a36088c,26,44),(0x7d127690,26,46),(0xf4af18c,27,32),(0x57244d8c,29,32),(0x2406d47ea,32,43),(0x6ca800e,32,48),(0xd9dac1de,32,50),(0x30963a6d,32,52),(0x5974d6a6,33,43),(0x72b2139a,33,44),(0x98ed6f78,33,45),(0x79ea1734,33,46),(0x412319d93,33,52),(0x2967b4f1,35,38),(0xf4af18c,35,40),(0x74bb5822,35,42),(0x2a4cfbba,35,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1622

namespace W113Vega13.C00.N1623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4ab8e2074,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x11f1e73e4,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020533052d052c012832243c2306210220061d061c021914033219]⟩,⟨2,0x8011b888,0x1001010201110,[.raw 2 0x1f77f57 31 0x12f021433143205310f2d0f2c052b012828245a230620181d0819040d371b]⟩,⟨2,0x27504b0a6,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020133020404]⟩,⟨2,0x9352f7d6,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020404013002]⟩,⟨2,0x19de8618,0x110101211001,[.raw 2 0x35ddd7d 29 0x533052d052c012832243c2306210220061d061c021914033219013002]⟩,⟨2,0x20d8a6ba,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x41b14d74,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x5c49baae,0x1001010110210,[.raw 2 0x1f775f7 8 0x130020404013302]⟩,⟨2,0x17e26a6e,0x110101001201,[.raw 2 0x35ddf7d 8 0x133020130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1623.length) := [(0x113ffef308,2,46),(0x14279e6d4,2,50),(0x16a7acd178,3,13),(0xb225a71e8,3,14),(0x5c06fe5738,3,24),(0xc42c68da8,3,32),(0x12f23e8834,3,33),(0x9374a6f7e,3,45),(0x3290da080,4,25),(0x5098934afc,4,36),(0x232039ca4,4,40),(0x168f0b53ce,4,50),(0x3ee399ecc,6,29),(0x3c48d74cc,7,29),(0xa424d408,13,13),(0xd8f9369c,13,29),(0xa6b0a80,13,45),(0x4223a4b54,13,46),(0xa1fdca2fc,14,35),(0x7c8d57da,14,46),(0x548c16766,14,49),(0x2b215de48,15,35),(0x16f0fc7f4,18,51),(0x14d61500,21,35),(0xa6b0a80,22,45),(0x2b215de48,23,35),(0xd3e5ddaf4,24,29),(0x42ad100,24,30),(0x1579f5d2a8,24,35),(0x2acfc2a84,24,36),(0x691baf2,24,39),(0x38120a84,24,40),(0x60ff6b688,24,46),(0x6c45b8540,24,49),(0x1d846e56e4,24,50),(0xa9f9c438,25,49),(0x20187d9e6,25,51),(0xa6b0a80,26,43),(0x1274dab84,26,50),(0x17551bbb8,29,32),(0x42ad100,30,32),(0x152e18dc4,30,51),(0x142b800ae,31,49),(0x1f409ea16,31,51),(0x29ac2a00,32,34),(0x148768344,32,36),(0x9f8eb9b8,32,49),(0x432c9c9ae,32,50),(0x21ff81828,33,35),(0x1f71ccf66,33,43),(0x1d7dbafe6,33,44),(0x168c99d70,33,49),(0x3d867c74,35,38),(0x28a1743be,35,40),(0x3d59bb44,35,42),(0x18d8ca1d2c,35,51),(0x24828c2fc0,36,51),(0x1fcdf27a,39,48),(0x61f3d363,40,51),(0x36f77cd2,41,51),(0x3725345d3,43,48),(0x1a0b9a40,44,48),(0x18ee4d04c,45,49),(0x35abce4a1,46,51),(0x5e123d19c,47,47),(0x33006d212,47,48),(0x13d09879,48,49),(0x1e8f1409d,49,51),(0xdad14478a,50,51),(0xb45cdf479,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1623

namespace W113Vega13.C00.N1628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8be3c,0x1001010100120,[.raw 2 0x1f777df 8 0x130020132022404]⟩,⟨2,71315,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020604]⟩,⟨2,50099,0x110101011021,[.raw 2 0x35ddd7d 8 0x132022404013002]⟩,⟨2,0x4199b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,2390,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012b020604]⟩,⟨2,34509,0x1011011000211,[.raw 2 0x1d75ff5 8 0x134020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1628.length) := [(31139,0,0),(63046,0,1),(62469,0,2),(63301,0,3),(62507,0,4),(62537,0,5),(63410,0,6),(63019,0,7),(63168,0,8),(62565,0,9),(62469,0,10),(62425,0,11),(62442,0,12),(76441,0,49),(78272,0,54),(30363,1,1),(61391,1,2),(62689,1,3),(62843,1,4),(63529,1,5),(62386,1,6),(62955,1,7),(62788,1,8),(63421,1,9),(63473,1,10),(63509,1,11),(63576,1,12),(30852,2,2),(63088,2,3),(62460,2,4),(63322,2,5),(62985,2,6),(63172,2,7),(63034,2,8),(63189,2,9),(63260,2,10),(63292,2,11),(63357,2,12),(0xab57a,3,3),(63044,3,4),(62608,3,5),(61893,3,6),(62180,3,7),(62094,3,8),(62657,3,9),(62692,3,10),(62726,3,11),(0x1a7143,3,12),(0xcd524,3,14),(0x70870a,3,29),(27633,3,39),(0xcc28e0,3,44),(0xd16362,3,45),(0x414d4f,3,46),(0x327a4e,3,49),(0x1370c2,3,52),(0xcbd387,3,54),(31334,4,4),(62600,4,5),(63245,4,6),(62888,4,7),(62961,4,8),(62578,4,9),(62540,4,10),(62522,4,11),(62521,4,12),(31169,5,5),(62655,5,6),(62526,5,7),(62592,5,8),(62401,5,9),(62374,5,10),(62340,5,11),(62351,5,12),(30927,6,6),(62139,6,7),(61978,6,8),(62531,6,9),(62745,6,10),(62887,6,11),(62726,6,12),(0x62a7dc,6,35),(0xcc408,6,44),(0x111d57,6,45),(0x4a24db,6,49),(31148,7,7),(62264,7,8),(62545,7,9),(62580,7,10),(62594,7,11),(62555,7,12),(31134,8,8),(62693,8,9),(62641,8,10),(62639,8,11),(62611,8,12),(31268,9,9),(62410,9,10),(62348,9,11),(62374,9,12),(53409,9,40),(31202,10,10),(62378,10,11),(62353,10,12),(31190,11,11),(62325,11,12),(31171,12,12),(91506,13,46),(4746,14,40),(0x39706,14,46),(54516,18,49),(66662,22,46),(1454,22,54),(0x83752,24,36),(17752,25,45),(63063,25,46),(0x16c666,27,36),(4615,28,40),(0x3e260,28,45),(0x6a4f3,28,54),(0x39a5c,29,29),(0xbdf49,29,36),(15629,29,40),(0x55396,29,44),(0x775f8,29,45),(0x200c4,29,49),(0xcece3,29,54),(0x37f7c,30,44),(0x22510,31,44),(0x350a8,31,45),(0x24b8b,31,46),(1847,33,44),(0x121afe,33,46),(1515,34,39),(0x39398,34,48),(0x16dc47,35,37),(1813,35,39),(0x44ac0d,35,44),(0x4d3b59,35,45),(0x1af39,35,46),(0x589b70,35,48),(0x1d6792,35,52),(59530,35,53),(0x2c1d7f,35,54),(0x1c40d,36,38),(0x6812b3,36,44),(0x2717b2,36,45),(0x2b7ef1,36,52),(0x4437b2,36,53),(0x18cbbe,36,54),(232,39,40),(10016,39,45),(314,40,40),(58367,40,46),(0x24724,40,48),(97143,40,53),(11828,43,52),(0x32a17,44,44),(0x3d00a,44,46),(0x2c6f7,44,47),(0xb55b6,44,49),(0x1aa84,45,46),(0x18e04f,45,49),(74537,45,54),(0x27935,46,49),(0xc8b34,46,54),(0x3590bf,48,48),(0x1d8bbf,49,50),(0x583dd,49,52),(32738,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92831,![2,-2,1,-1,-4,3,3,-1,1,1,0,-2,0]),(623,![37,-40,-12,-31,25,11,-37,-17,-23,10,14,17,14]),(186,![4,13,-17,5,-14,3,-37,4,28,40,-1,-21,-1]),(10403,![0,1,4,3,-4,0,-3,1,-4,0,1,2,1])]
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
theorem conclusion : AffineWireTree.Solves t1628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1628

namespace W113Vega13.C00.N1630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a9d1cba81059755ed42,0x1001010100120,[.raw 2 0x1f777df 8 0x130020132022404]⟩,⟨2,0xff64763f0dfe6289f52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x786d4f853332dcc0b0a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012b020604]⟩,⟨2,0x929563a213bff67484a,0x1001010111002,[.raw 2 0x1f7757f 10 0x1370203040136020604]⟩,⟨2,0xb48b200b84779bec394,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360206040137020304]⟩,⟨2,0x16962aa448923d54cc0,0x110101001112,[.raw 2 0x35ddf57 10 0x1360206020306013702]⟩,⟨2,0x15d27ac1e1e59f548d6,0x1000110120100,[.raw 2 0x1fd77df 8 0x135022404013202]⟩,⟨2,0x19323bbe8bb5e2ae66e,0x110101011021,[.raw 2 0x35ddd7d 8 0x132022404013002]⟩,⟨2,0x4d77355b16b12ce0044,0x1001010120100,[.raw 2 0x1f777df 8 0x135020132022404]⟩,⟨2,0x4cc4df892fad9ee5704,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1c6b01247315d2ac960,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1630.length) := [(0x6e285d9ed2f58b816050,3,13),(0x19451aa368283ef5ec3c,3,16),(0xd8032b30d310e0eddb8,3,20),(0x91da68bbf5194d7863d2,3,50),(0x84955a75ee7aba2ee6a,6,39),(0x28043ba131293216aea,6,40),(0x43eb293f773ab3b7118,9,40),(0xf96a9be23b9e46120ea,13,46),(0x129973f1627595908d90,13,50),(0x7b451f25c44419e5548,13,54),(0x12a9b688b1b849273400,14,36),(0x21219bf750a8e9068ad4,14,46),(0x28f26a7126c3f73008d0,14,49),(0x12d72846e60175a97cc4,14,54),(0x7801f73ee08c0c4e4ac,15,46),(0xfaff4a01b40f4f3d10e,16,44),(0x22d38d6718313dbfac04,17,36),(0xb31f15d93bc485ae55a,17,46),(0xf08f6870b45e0e4dbc8,21,36),(0x2453a7dae8e042d38be,21,49),(0x1e60bb64c6da58416ac,22,45),(0x597dd9ff2212d1a175a,22,46),(0x10e2f21a75cf6ebe2018,22,55),(0x43cd684395c1a132bc,23,39),(0x2e8ff7783577e594e6,23,40),(0x13ffbf7e934e9d30de2,23,44),(0x209f36a35ceb55bf98c,24,29),(0x3f37031b0fe7ef4d85c,24,36),(0x6eb2bed66418d4a6f74,24,44),(0x4a8da19885fd3f7f10a,25,44),(0x2325b438fcc286e19030,26,46),(0x3317b9136b9ec78212be,26,49),(0x9ca810c1b9505f4224,26,54),(0x143e79c745f17ef01b28,27,36),(0x5300b0ee571e144748,27,40),(0xc2b96f13ea84a33410e,27,49),(0x9253e4d7a061ffa4656,27,54),(0x5b0106e633a6d824f0,28,39),(0x682e94278fd31ab8b4e,28,45),(0x19bb1724b25260074ed0,28,48),(0xde0ef624f5860f8a47e,28,49),(0xa1f66dee2741511e2e0,29,29),(0x1b9ed889d260855fca6,29,38),(0xd0e106999dbada98352,29,44),(0xee47fad6cde93add1f4,29,46),(0x329025d3f501910d14e,30,52),(0xc7fa8a44ff0741f5602,31,44),(0xc7fa8a44ff0741f5602,31,45),(0x15554fef0079789011ae,31,54),(0xbc3583f71c095df9d6,32,39),(0x12a7400f535a748b3c8a,32,45),(0x1591bd7d562c72af275c,32,46),(0x1dcc27b58c179e915ff6,32,49),(0x256e14c5bbd5c1defcea,33,44),(0x9e1d23763006a6ce7e8,35,38),(0x476fae827473ebf6d572,35,48),(0x502a23840ff3173ffa2a,35,53),(0x4847d7259a798bf43c98,35,55),(0xfc11f3c4d8f42154bcc,36,38),(0x835edc032f13d4a4e380,36,52),(0x9dbbaccf0a546c3c41,38,46),(0x40b76d6acff15b5653,39,43),(0x2f033b08048557855bf,39,45),(0x2f8983fe231951a2733,39,48),(0x3fe3ff22d6b6eb81718,39,53),(0x43047c74acab1eb67b6,40,47),(0x249020ceb24416ad817,40,50),(0x415b3fc846470f59c81,40,51),(0x35898fe3531130d4762,40,55),(0x1c815d215720bfe7565,42,55),(0x52ffbccd51e995c225ba,43,44),(0x13ae43944866ce9310db,43,49),(0x38954d8333c9a6a5789,45,50),(0x89db5def47503d41df2,46,50),(0x3427f52f093e858f9885,47,47),(0x362f19836e2098f6f1a2,48,48),(0x152018ace1d9cf529fb,49,53),(0x14946a90af9cd4b05382,50,50),(0x2e2ac958fab28f18ea1d,53,54),(0x180d3a54452a50c33b10,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1630

namespace W113Vega13.C00.N1631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4f89f1627b3b48eac82,0x1001010100120,[.raw 2 0x1f777df 8 0x130020132022404]⟩,⟨2,0x2af5d83d92b31659a96,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c020a37053405320f31192e0128041d0216040e020d2d15]⟩,⟨2,0x27faaec7c2355602878,0x110101001210,[.raw 2 0x35ddf77 8 0x137020135020004]⟩,⟨2,0x8192646b2507d5db84,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020004013702]⟩,⟨2,0x9cbbe9d591e0cf1248,0x110101011021,[.raw 2 0x35ddd7d 8 0x132022404013002]⟩,⟨2,0x1a1890147309caa7da,0x2111011000011,[.raw 2 0x3575ff5 25 0xa37053405320f31192e0128041d0216040e020d2d15012c02]⟩,⟨2,0xa2a41852d2eb3252ec,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1631.length) := [(0xf6a6638dc6fdd0857e,0,40),(0x97ae49c0f72f4ff0df4,0,49),(0x917e023f420d643d0f4,3,13),(0x6a68674b5ece44eb4,3,40),(0x50de188190a242de06,3,52),(0x1cd8a2c2709a91cc49d4,3,53),(0x2ca8eedcf58a470f42,6,40),(0x2f49e956b02e5db61b2,9,40),(0xb179979c10592f0094,13,13),(0x720eb508bc3917cbc50,13,50),(0x30571c5d63893a664a4,14,35),(0x517c541f3c13ba7cc90,14,36),(0x40180c5092428f84364,14,46),(0x8e15276a7c1023c73aa,14,49),(0x2013708e648db35a064,15,46),(0x1e1334d60138738242c,16,44),(0x2f8f9c468eb6c0b55ca,16,45),(0x117aa71f029bf6ce2d4,17,46),(0x3c835302d8b75e3bde,18,45),(0xe7750cdeccd78fda76,21,49),(0x1c245202b6244222b4e,22,45),(0x290e5f4f39c9a760e38,23,36),(0x211c737273a69ebac2,23,40),(0x6b9d6e6d9b0ce70f0e,23,48),(0x41bb9659aa64c2d8978,23,49),(0x15acc95c0a0f2d86c4e,23,54),(0x25486513794a898f4d4,25,29),(0x3034267d956192673d6,25,44),(0x41b8a1f7ce5c9d27dc4,25,45),(0x48da80c9c91f09cd4ec,25,46),(0x34c762d2e09935a6c4e,25,49),(0x3e3ecc078bbc8f86164,25,53),(0x1eb469710fd855b8926,25,54),(0x42c54ae4558be2814fc,26,44),(0x1574b429394316cfdc4,26,45),(0x23acafad2ccf9c670e6,26,46),(0x3297013a841a08bc790,27,36),(0x3283a9d97c482347178,28,48),(0x97285f99f4f9da0442,28,49),(0x6a071311031dbbc0d2,29,49),(0x8994c38435f785bab8,31,44),(0xc61816870eaee3f696,31,45),(0x24c2b7d050b0b36f9a4,32,32),(0x666b3e5c00c83d5446c,32,36),(0x1bb2b966110a6bc314,32,39),(0x527d5164a760ce536b8,32,46),(0x1fbd4272d176df5aa0a,32,48),(0x3cc15586683842105ce,32,49),(0x233d11daaa99bfbd7f4,33,44),(0x2805021594fda0ae156,33,45),(0x37431fbddcb95ec0eee,33,46),(0x173161ec18916f2f7b0,33,49),(0x1a78e99b1592608230,34,44),(0x3f974986a9fb46f63c8,34,51),(0xb379b8fe08175afaae2,34,52),(0x2f08d41a92a3dc8e115e,34,53),(0x921a8fdcc979d0f9b3c,35,35),(0x4c52350a1662aa1774,35,39),(0xeeabe6583b9f62f37c,35,40),(0x5b5befc5685601eca,35,42),(0x3fecbf96b77c73b0d9a,35,44),(0x3fe3fdff0110c3b83a8,35,45),(0x33ccf4912549692af180,35,48),(0xbe9ad09667cd9823ecc,35,54),(0x1b8c885df22a1d0ecfa,36,38),(0x100cf245d71fd9dceaea,36,44),(0x1f1239060c2561ff5e58,36,53),(0xe4dcba30e9d8b562,38,46),(0x368a13f2779a10d72b,39,48),(0x6755e596bb3ce7a9a6,40,43),(0x29789586d75b710818,40,44),(0x31a39f2d6b7a6f5acc,40,45),(0x2b455619348a1c2b06,40,47),(0x8f4b956e387ce6648f,40,51),(0x42109042451dd35cb1,42,46),(0x2ada79b4d2a37e03101,43,44),(0x1dcba3c7eaa3a089af2,43,46),(0x6da88f98412b380742b,43,52),(0x642b6ad1e027b55a9bd,44,50),(0x9a1658aeb0483138d7e,44,54),(0x6436db525673df43c93,45,50),(0xb0598d3bdfe16f3c993,45,54),(0x281d77573c0b42e99fb,46,53),(0xc85cdba4eab1ec558cd,48,48),(0xeb6916960e89ee1e90,49,53)]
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
theorem conclusion : AffineWireTree.Solves t1631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1631

namespace W113Vega13.C00.N1632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x211c8d16af6f463d982,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b0264354b344b3201af3102932e0b280427281d0a16500e320d05a317]⟩,⟨2,0x43436321f09c3a9ca27a,0x2000100111100,[.raw 2 0x3fdf55f 30 0x12c0264354b344b3201af3102932e0b280427281d0a16500e320d05a317]⟩,⟨2,0x128e9214f7f0a16a8e8a,0x1001010100120,[.raw 2 0x1f777df 8 0x130020135020404]⟩,⟨2,0x1ec896e2aca4468f3192,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130024b354b2d4b2c0229032801962314211e200a1d141c1e1901c817]⟩,⟨2,0xa180990889aca60bf9a,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404013002]⟩,⟨2,0xda81593c23f73a18cf8,0x2111011000011,[.raw 2 0x3575ff5 30 0x64354b344b3201af3102932e0b280427281d0a16500e320d05a317012c02]⟩,⟨2,0xaba138a4ba11f7789f4,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x8954a4c60434095f368,0x1211011000011,[.raw 2 0x1d75ff5 30 0x64354b344b3201af3102932e0b280427281d0a16500e320d05a317012b02]⟩,⟨2,0xf85aad02a05acf2ef86,0x1011011000211,[.raw 2 0x1d75ff5 8 0x134020604012b02]⟩,⟨2,0x67576560c60c844d090,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012b020604]⟩,⟨2,0x597f6c0f915f91d4950,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020604]⟩,⟨2,0x6850733b2374f738166,0x110101001021,[.raw 2 0x35ddf7d 23 0x13502053305310a30052b0221021d02190218020d0f13]⟩,⟨2,0x37867ada0fc3ad60796,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1632.length) := [(0xbbbe6921b2e8b40e4584,7,29),(0x206b632707126b2a8650,7,33),(0x14f3fdf1ca0249d64bde,7,52),(0x7cd2793dd92d118b88a,13,46),(0x2959f7d59801da980dea,13,51),(0x83bd5990457b3b841ecc,14,35),(0x35ee44f252a9d4d16c54,14,46),(0xc11263303b07c7f37c,14,49),(0x1e4993d10d4c9df95876,15,45),(0x311b0ac88a721f90b60,17,25),(0x2d90469f5a67ac23b678,17,53),(0xf870d27464c7b8e345a,18,49),(0x12daca769ab665aae288,20,51),(0xb44ae0e17f474a3a480,21,35),(0xbe804f563d327fd905c,21,45),(0x36da8260770c8daf2788,21,49),(0x304af899a83cb4a2e648,22,25),(0x49136b58482c00fe6764,22,45),(0x444cc07f210c418308da,22,51),(0x16119baee57603ddb0a0,23,29),(0xc73ef4e34af25e59554,23,33),(0x34cc6980d0318627cae,23,43),(0x23c2d080bb77b1225e18,24,24),(0x5641f05694fb38c9dcc,24,25),(0x16b92c8b7f3a3b2ade0c,24,31),(0x6d05f010e9bc01e7e4a4,24,44),(0x2319956a87c0f1e17a3c,24,53),(0xc91abd19226939c3e04,25,26),(0x12cc72e1cc691883b1bc,25,28),(0x178b816140e3828909f0,25,29),(0x3441623d0db07c80a3c,25,38),(0x30b1f56d0fd2fc614f4,25,40),(0xb8f29e528b0795a970,25,42),(0x406e0e966cb9f50ae064,25,44),(0x6440075363cafcb5aac,25,52),(0xbae2a18b220651988de,26,44),(0x7093e05bff4aae55d618,26,46),(0x481c988803216857d2c8,26,49),(0x3ffbfc3462280e641798,26,53),(0x505e3f47535da3202086,28,53),(0x9b3dd001197791bae60,29,32),(0x1b0d11dc9b461aee67a6,29,44),(0x53f99a21cd4cd23f15b0,29,51),(0x25f3294d3b951ff3ba18,29,53),(0x3b1572cea2c55c78310,30,32),(0x186794763680fd8a56bc,31,35),(0x271bd9ee2870922f4438,31,44),(0x1c7f61d9a3d6c112d4f6,31,45),(0x502ae7d1d5c3da098f00,31,48),(0x38cd934682806e261410,32,45),(0xfc9373ab9ce45189512,32,48),(0x1e31f3e79632e1090e5e,33,45),(0x2fb34c158ca8f0f7c2f8,33,49),(0x9515b04e7709165884ec,33,53),(0x551e33ba1cb213939692,34,44),(0xfebf77c38ab496f0cce,35,38),(0x11174f3e9169b43c1b52,38,53),(0x3bc9f0191a2d2a9cd67,39,48),(0xc939b5cfffbcd1a845,39,51),(0x2a78b12b371a6c233ce,40,43),(0x88f906f9d673992d83c,40,45),(0xde40e9a61b17d9c9d4a,40,51),(0x9685e6bb4484e38da7,41,51),(0x1845ec53a9eee7d46c,42,43),(0x1209ac07574b427a5af8b,43,44),(0x4d3ad4445bc5bcac4fbc,43,49),(0x2dc78e94e0c281d68200,44,45),(0x6dda1a93ae54ac3bedf4,44,48),(0x48a60a829c374447f2d2,45,49),(0x112d93464e48e6bdbc6d,46,46),(0x4c1a29d8d532e7a19bb5,46,50),(0x4b8c74c649d370562106,46,52),(0x2cb15fe9812c7da27b03,47,48),(0x247317311ab51ee58521,48,48),(0xe9b7a4840ae2611b7bbe,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf669205764c11145740,![2,-3,3,-2,-4,2,4,-2,1,1,0,-2,0]),(0x513f1a1ba1e16347a34,![1,-2,0,-1,1,-2,1,-1,-3,-3,0,4,4]),(0x64ae0a3faaebc305148,![1,1,1,3,-3,-4,0,0,0,3,-1,-2,4])]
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
theorem conclusion : AffineWireTree.Solves t1632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1632

namespace W113Vega13.C00.N1633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x18d5f92f1b39f53a,0x1001010100120,[.raw 2 0x1f777df 8 0x130020132022404]⟩,⟨2,0xdad76fb169e1ad6,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020134020a020006]⟩,⟨2,0x343b25604874c75e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x1813a29893235d76,0x110101011021,[.raw 2 0x35ddd7d 8 0x132022404013002]⟩,⟨2,0x4827833f05327bc,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1300200040134020a04]⟩,⟨2,0x37f599070f1c5fc,0x100101211000,[.raw 2 0x37ddd7f 25 0x134020531052d052c1422041d0219021804160415040e1915]⟩,⟨2,0x106511931d702876,0x1011010200111,[.raw 2 0x1d77fd5 25 0x531052d052c1422041d0219021804160415040e1915013402]⟩,⟨2,0x236ee7857bf774,0x1010010200110,[.raw 2 0x1df7fd7 10 0x1310201340209020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1633.length) := [(0x13bb8713ccb839ba4,3,13),(0x23b005cdcf638c08,3,14),(0x1347cf7cf442b238,3,20),(0x13b25a56d09590088,3,24),(0x87cbe0690a70eca0,3,29),(0x2935376af1031410,3,33),(0x1cf6695e2e6796440,3,50),(0x2600838d6f00bd50,6,32),(0x3f9c73a4d5a1698,7,29),(0xaff94dc1cc1c07c,13,25),(0x2e3729952af54f80,13,29),(0x10cd662cb29763f0,13,36),(0x2451622c380b4974,13,45),(0x191d3fb93678ee42,13,46),(0x1317a82241f218a,14,40),(0x49de304c8a4fe190,14,46),(0x4f3e97a546e69612,14,49),(0x13a39c6b50a717e6,14,52),(0x56a63070c7f084c,16,44),(0x1f90f5534b1a399a,18,44),(0xd97c8fb6c3bc9c0,21,21),(0x66b8739c8086678,21,32),(0xdc5218051b0d0,21,39),(0x162946c9c88368,21,40),(0x17ae1ceaa7ccf0b4,21,45),(0x32ae03f79014e9c2,21,49),(0x5d98eb014b58060,22,24),(0xc6390788c0a0f0,22,38),(0x5016b7612478c46,22,44),(0x3135a60aeda01ea0,22,45),(0x381d5acc29ce9e42,22,48),(0x2a1faa59afca4610,23,29),(0x24ae56c6d298432,23,49),(0x18f0996fcc1ea44,24,25),(0x10e0f19f273e2b38,24,29),(0xb7e2da5badfa5644,24,36),(0x37bdeb4fd472d8c8,24,52),(0x9bd59466eaa4590,25,25),(0x742283fc703ef8,25,29),(0x182e6e36cb1ec7e,25,40),(0x1b3e7bf83a5969bc,25,44),(0x22a6b8b9fb723594,25,45),(0x2bdf81dd1bbc4712,25,46),(0x186f1d8face2cd14,26,44),(0x1a97aa1b339eac6e,26,49),(0xb8ac570ae56e6c,27,49),(0x4869a764f4288cca,27,52),(0x86cc4f2ecd84abe,28,49),(0x820463d70f421a0,29,29),(0x1a7dac62e6e351c4,29,45),(0x24a7110f734d1714,29,49),(0xcdaff6778752814,29,50),(0x389ced701054d88,31,31),(0x53f060cb0f3e2496,31,44),(0x2480bcb37564c4d8,31,45),(0x1f9695c7873d43c6,32,46),(0x5e37f339142fabd0,33,36),(0x175863810ea13c38,33,44),(0x2bdc65352bebeef2,33,45),(0x54bb79387c0a09b8,33,46),(0x520d021bee97e0ee,33,49),(0x103e74937ca8ce06,35,40),(0x13c3b1c16e3cdcd8a,35,46),(0xaad7bb3843eb172,36,38),(0xb3cd0cf2bca28432,36,51),(0xa0b06505150ed41,38,52),(0x2ba36d9e631a926,39,45),(0x55bf96aa92ff3dc,40,44),(0x78a7f02625133ba,40,45),(0x3a42053c07fa2f2,40,48),(0xc0a4b6e7189c501,40,51),(0xfcb31c3df8f98,41,45),(0x118f682afe7cbac8,44,44),(0x124c30686d53630d,44,46),(0x6c88dd76439c8b64,44,52),(0xa6f6bb2072014c3,45,49),(0x1750774f4e978151,45,50),(0x26ba737c2babc466,46,46),(0xb854917a9f80f18e,46,51),(0x8d32aeda48ac710,47,47),(0xabcac07d104218d6,48,48),(0x2a06282c7a65ff2d,48,52),(0xa44469e9b820b841,49,51),(0x78b0a03ec602bb,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1633

namespace W113Vega13.C00.N1634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5735337840,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x25d17aae1c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020133020404]⟩,⟨2,0x912e06382,0x111211000011,[.raw 2 0x3575ff5 10 0x1330209020706012c02]⟩,⟨2,0xf04cb9afe,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0xffb90e1dc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1300219330532052d052c052b01280a20061a041902161e15]⟩,⟨2,0x69f2472f0,0x110101011021,[.raw 2 0x35ddd7d 8 0x132022404013002]⟩,⟨2,0xe9aaf0020,0x110101010021,[.raw 2 0x35dddfd 8 0x133020404012f02]⟩,⟨2,0x1dfd590130,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1634.length) := [(0x4107fe19cc0,2,51),(0x7bbce7f148,3,13),(0x1d8daaa820,3,14),(0xd01a0583c8,3,21),(0xb1ea0500b8,3,22),(0x8328212a90,3,26),(0x8c3517720,3,29),(0xbb16b65a68,3,32),(0x1a09b0cbd44,3,44),(0x10041909e34,6,48),(0x5a72f5ea70,7,22),(0xc0ac8e98f2,7,44),(0x31a636c27dc,7,50),(0x14acca374c,13,44),(0x33deff7a28,13,46),(0x4fc74508c8,13,49),(0x7177f11d8,14,25),(0x9d683bd0c0,14,35),(0x16efc359a0,14,46),(0x382071d128,14,49),(0x2155bbf6d6,15,44),(0x4840b8fd20,15,45),(0x2edd330cf0,17,35),(0x117952a820,21,25),(0x3fb5ca96b8,21,35),(0x185e08261a,21,45),(0x16dab39ac0,22,32),(0x3f46974138,22,35),(0x3461914638,23,24),(0x3f97b1338,23,32),(0xc8bcc0a28,23,33),(0x53651e9246,23,45),(0xc3f045261c,23,48),(0x495bc3f754,23,50),(0x153fae58e0,24,31),(0x2697a0d508,24,32),(0x3f1c76d198,24,44),(0x77548a5e0,24,49),(0xa56b636454,24,51),(0x1b95baa738,25,25),(0x5e8696930,25,27),(0x3c8cba3a60,25,29),(0x5053d8a04,25,38),(0x576de7d28,25,40),(0x12fc37d94,25,41),(0x86c70d8c,25,42),(0xbdf1c3c530,25,44),(0x60c86e0ef0,25,45),(0x5138a2f22c,25,51),(0x1c6040e530,26,49),(0x19e49741b0,28,32),(0xdf3aaac2,30,45),(0x3ecea04a8,31,32),(0x2655bef6b0,31,35),(0xfa5ffd3e0,31,44),(0x2f92a9f3be,31,45),(0x699bfef4e8,31,48),(0x41b6c8210,31,49),(0x1db4caaf68,32,32),(0x1fffbf2880,32,47),(0xa9a9d86eec,32,51),(0x75ded1d1bc,33,51),(0x1bf5c6d9dc8,35,35),(0x43812a9dc8,35,45),(0x12daffe7508,35,46),(0xc89ce49214,35,47),(0x1ab9c1b53c,36,50),(0x22c03d457,38,45),(0x564c12d7c,42,45),(0x12dcbb8fe21,43,44),(0x61eaaa733b,44,46),(0x9f078a7310,44,47),(0x5aa927c32,45,45),(0x59db94d8cb,45,46),(0x48cffae9b2,45,49),(0x18a0d3a8e8,46,49),(0x1e901d76aa4,46,50),(0x1f69c0fab92,48,48),(0x461815f578,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cb1a460,![3,-4,-1,0,3,1,4,-3,1,-1,-1,2,-3]),(0x3899de40,![18,-11,28,0,-40,-6,30,-16,-6,3,-19,2,31])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1634

namespace W113Vega13.C00.N1639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,46519,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,66,0x112101011001,[.raw 2 0x35ddd7d 8 0x131020a04013002]⟩,⟨2,0x19cdc,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201330224020a06]⟩,⟨2,0x39a43,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,58005,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020a06013002]⟩,⟨2,95842,0x110101011201,[.raw 2 0x35ddd7d 19 0x5350a2d052c0420021d0219020e0a0f013002]⟩,⟨2,0x3ce77,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x27155,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13402012b020a04]⟩,⟨2,7419,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,27831,0x1011010000211,[.raw 2 0x1d77ff5 21 0x1320205310530052e052c052b0620021f02190f11]⟩,⟨2,12980,0x100101111200,[.raw 2 0x37dd57f 21 0x5310530052e052c052b0620021f02190f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1639.length) := [(10665,0,0),(23704,0,1),(24066,0,2),(23627,0,3),(21789,0,4),(23365,0,5),(24037,0,6),(23406,0,7),(23414,0,8),(23471,0,9),(23347,0,10),(23962,0,11),(23270,0,12),(11157,1,1),(22020,1,2),(23329,1,3),(23597,1,4),(23483,1,5),(23201,1,6),(23438,1,7),(23550,1,8),(23647,1,9),(23563,1,10),(23250,1,11),(23546,1,12),(10996,2,2),(23239,2,3),(24023,2,4),(23475,2,5),(23021,2,6),(23422,2,7),(23388,2,8),(23453,2,9),(23439,2,10),(23044,2,11),(23530,2,12),(0x283b84,2,36),(11495,3,3),(23536,3,4),(23033,3,5),(22808,3,6),(23037,3,7),(23094,3,8),(23000,3,9),(23134,3,10),(22917,3,11),(23073,3,12),(0xd9855,3,49),(11124,4,4),(23285,4,5),(23772,4,6),(23357,4,7),(23280,4,8),(23238,4,9),(23174,4,10),(23675,4,11),(23219,4,12),(43527,4,40),(0x54d52,4,46),(11509,5,5),(23064,5,6),(23013,5,7),(23003,5,8),(22959,5,9),(22992,5,10),(23064,5,11),(22985,5,12),(11306,6,6),(23011,6,7),(23091,6,8),(23038,6,9),(23202,6,10),(22707,6,11),(23163,6,12),(0x168934,6,35),(11514,7,7),(22987,7,8),(22990,7,9),(23015,7,10),(23042,7,11),(23024,7,12),(42588,7,40),(0x153af9,7,46),(0x74324,7,49),(11512,8,8),(22932,8,9),(22993,8,10),(23081,8,11),(22955,8,12),(11479,9,9),(22928,9,10),(23015,9,11),(22972,9,12),(11475,10,10),(23183,10,11),(22917,10,12),(45216,10,40),(0x8fdf4,10,45),(11387,11,11),(23114,11,12),(11477,12,12),(0x887b0,12,45),(0x4e9ef,13,45),(0x47888,13,46),(0xb8971,13,53),(0x1158fc,14,35),(0x267b6,15,46),(0x4b215,16,45),(0x3e3be,16,53),(0x2895f,20,53),(0x1cd37,21,35),(0x36160,24,36),(7570,24,39),(17648,24,40),(0x5c8c1,24,53),(0xb806a,27,36),(589,29,38),(8449,29,39),(24167,29,40),(87496,29,52),(0x390ac,29,53),(5790,32,39),(0x42fe2,32,46),(0x6c6c5,33,36),(0x21e86,33,46),(97566,34,38),(38220,34,40),(0x18b2b4,34,44),(0xd8386,34,45),(0x15c5ce,34,52),(0x2017b,35,40),(44882,35,42),(0x1fc6bf,35,44),(0x7241f,35,45),(90824,35,46),(0x1969bf,35,50),(0x1df12,36,38),(0x7068a,36,43),(0x2246a5,36,44),(0x5e2f1,36,45),(0xb9dbc,36,49),(0x1ce319,36,50),(0x20acb3,36,52),(0x41518,36,53),(1315,38,39),(7886,38,49),(422,39,39),(25207,39,44),(49807,39,50),(334,40,40),(16414,40,43),(13994,40,45),(5787,40,51),(0x88a99,43,44),(50173,44,44),(0xcbfe9,45,48),(0xc3da0,45,50),(0x854b6,45,53),(95504,46,47),(0xb85ad,46,48),(0x7f8ee,46,50),(0x57539,46,51),(0x19e60,46,52),(0x14655e,48,48),(0xb46e4,48,50),(23103,48,53),(48141,50,50),(0x445e4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39541,![3,-4,4,-3,-3,2,3,-3,-1,-1,0,-1,0]),(271,![8,1,-7,3,0,10,25,37,5,5,-13,-35,-40]),(153,![40,-24,-27,-14,32,6,-35,4,7,7,17,-27,15])]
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
theorem conclusion : AffineWireTree.Solves t1639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1639

namespace W113Vega13.C00.N1640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,91982,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x2362a,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013102240223020a08]⟩,⟨2,0x28ba7,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,29620,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201330224020a06]⟩,⟨2,0x1cb86,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x240a4,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013501340133020a08]⟩,⟨2,21146,0x110120101100,[.raw 2 0x35df75f 8 0x135020304013402]⟩,⟨2,77241,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020a06013002]⟩,⟨2,71183,0x1201001011011,[.raw 2 0x1f7dd75 8 0x133020c04013502]⟩,⟨2,52698,0x110101211001,[.raw 2 0x35ddd7d 12 0x13102240223020a08013002]⟩,⟨2,29947,0x100101111200,[.raw 2 0x37dd57f 21 0x5310530052e052c052b0620021f02190f11013202]⟩,⟨2,49164,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x134020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1640.length) := [(2224,0,0),(2629,0,1),(2008,0,2),(1512,0,3),(3252,0,4),(1868,0,5),(2098,0,6),(1724,0,7),(1769,0,8),(1833,0,9),(2042,0,10),(1782,0,11),(2001,0,12),(1376,1,1),(2561,1,2),(2665,1,3),(2659,1,4),(1861,1,5),(1593,1,6),(2545,1,7),(2400,1,8),(1902,1,9),(2137,1,10),(2285,1,11),(2360,1,12),(1739,2,2),(2059,2,3),(1356,2,4),(2632,2,5),(2389,2,6),(2596,2,7),(2531,2,8),(2049,2,9),(2592,2,10),(2056,2,11),(2737,2,12),(1585,3,3),(2398,3,4),(2131,3,5),(1997,3,6),(2701,3,7),(2591,3,8),(2705,3,9),(2388,3,10),(2804,3,11),(2454,3,12),(0x84fae,3,13),(0xd849f,3,29),(0x29b7a,3,38),(0x68f09,3,44),(0x137825,3,45),(0x592ce,3,46),(0xeaf91,3,50),(1459,4,4),(2070,4,5),(2086,4,6),(2198,4,7),(2197,4,8),(2557,4,9),(2208,4,10),(2350,4,11),(1951,4,12),(67588,4,40),(0x2b7f2,4,46),(1479,5,5),(3096,5,6),(2272,5,7),(2429,5,8),(2559,5,9),(2484,5,10),(2466,5,11),(2385,5,12),(1366,6,6),(2745,6,7),(2525,6,8),(2737,6,9),(2728,6,10),(2156,6,11),(2564,6,12),(0x1f341,6,29),(0x10f7a3,6,34),(0x3df3ca,6,35),(0xddbc0,6,48),(1088,7,7),(2443,7,8),(2347,7,9),(2282,7,10),(2822,7,11),(2411,7,12),(0x4ca0f,7,46),(1238,8,8),(2510,8,9),(2411,8,10),(2577,8,11),(2446,8,12),(1380,9,9),(2481,9,10),(2737,9,11),(2380,9,12),(1273,10,10),(2508,10,11),(2587,10,12),(76133,10,40),(1273,11,11),(2499,11,12),(1425,12,12),(5501,13,40),(0x4084f,13,46),(0x1a0ab,13,49),(0x3450b,15,44),(31828,16,44),(24083,17,44),(0x557f2,24,36),(2216,24,39),(80161,24,46),(10089,25,40),(0x42f48,25,44),(0x53a7f,26,44),(0x24b93,26,46),(0x28482,27,36),(4360,28,40),(0x20c61,28,44),(53786,29,36),(2942,29,39),(7745,29,40),(0x3e6b5,29,52),(0x2327ae,32,36),(0x2893a,32,44),(0x882e3,32,46),(1224,33,40),(20046,34,40),(0xda220,34,45),(0x76a17,34,52),(58137,35,38),(45823,35,40),(0x152725,35,44),(0x24b6ba,35,45),(0x91455,35,46),(0x1bdca5,35,50),(0xad26f,35,52),(0x1c52e,36,38),(0x2392a6,36,45),(0x39f168,36,49),(0x24fdc6,36,50),(0x2ea7e5,36,52),(0x784c1,36,53),(211,38,39),(18683,38,49),(5135,38,51),(312,39,39),(7928,39,45),(31537,39,50),(5492,39,53),(27471,40,45),(20394,40,50),(27654,40,51),(0x97755,44,47),(4658,44,51),(0x3ae2c,46,47),(0x99d6c,46,50),(0x2dc31,46,51),(0xd59b7,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34594,![2,-1,3,-3,0,0,1,-2,-4,-4,0,3,2]),(638,![22,-28,29,-40,-17,21,31,-15,-7,-7,15,-19,14]),(15061,![3,-2,3,3,-3,-3,-4,0,-1,-1,2,3,2]),(46,![1,-1,-6,-9,-16,18,-29,40,7,7,7,-23,7]),(99571,![1,1,-1,3,1,-4,-1,-2,0,0,1,2,2]),(246,![8,11,-6,29,14,-40,-12,-18,-2,-1,11,19,23]),(47,![20,-14,7,-30,11,10,8,-22,-22,-16,40,-14,26]),(2868,![4,40,36,-10,-36,-11,-23,18,-1,-24,-3,-15,19])]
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
theorem conclusion : AffineWireTree.Solves t1640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1640

namespace W113Vega13.C00.N1641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5b52c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x23d45,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,1308,0x110101211001,[.raw 2 0x35ddd7d 12 0x13102240223020a08013002]⟩,⟨2,42262,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201330224020a06]⟩,⟨2,0x2e40c,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0x27099,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020a06013002]⟩,⟨2,47178,0x1201011010011,[.raw 2 0x1f75df5 17 0xa2e052b022102190218040d0f0d013402]⟩,⟨2,39086,0x1011010000211,[.raw 2 0x1d77ff5 21 0x1320205310530052e052c052b0620021f02190f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1641.length) := [(2551,0,0),(4360,0,1),(4418,0,2),(4964,0,3),(4722,0,4),(5115,0,5),(4171,0,6),(5174,0,7),(4677,0,8),(4925,0,9),(5329,0,10),(4571,0,11),(4732,0,12),(2769,1,1),(5189,1,2),(4429,1,3),(4770,1,4),(4270,1,5),(5601,1,6),(4347,1,7),(4912,1,8),(4677,1,9),(3630,1,10),(4989,1,11),(4952,1,12),(2468,2,2),(4237,2,3),(5082,2,4),(4588,2,5),(5709,2,6),(4195,2,7),(4830,2,8),(4731,2,9),(3481,2,10),(5046,2,11),(4690,2,12),(0x289def,3,3),(5294,3,4),(4650,3,5),(4695,3,6),(4620,3,7),(4422,3,8),(4745,3,9),(4576,3,10),(5238,3,11),(5211,3,12),(0x2259a0,3,13),(0xb87f1,3,24),(0x143aeb,3,29),(0x614c3,3,31),(0xe5ace,3,32),(60345,3,39),(0xa7bb1,3,45),(0x19400b,3,51),(0x45dc1,3,52),(2224,4,4),(4533,4,5),(4269,4,6),(5006,4,7),(4779,4,8),(4639,4,9),(5873,4,10),(4649,4,11),(4998,4,12),(2915,5,5),(4398,5,6),(5255,5,7),(4876,5,8),(5114,5,9),(4899,5,10),(4051,5,11),(3817,5,12),(2797,6,6),(4401,6,7),(5307,6,8),(4625,6,9),(0x73b538,6,10),(4560,6,11),(4349,6,12),(0x205ea6,6,25),(0x3d0cc,6,35),(0x3f921c,6,48),(0xc1125,6,50),(0x29e97d,6,52),(2518,7,7),(4541,7,8),(4987,7,9),(4464,7,10),(4694,7,11),(4694,7,12),(0x6382b,7,23),(0x95583,7,52),(2440,8,8),(4820,8,9),(4242,8,10),(4772,8,11),(4473,8,12),(2451,9,9),(4755,9,10),(4471,9,11),(4463,9,12),(2429,10,10),(5563,10,11),(5271,10,12),(8995,10,23),(2542,11,11),(5387,11,12),(2957,12,12),(46561,13,23),(0xb951b,13,36),(4552,13,40),(0x48969,13,46),(43165,14,46),(3043,19,44),(0x54929,20,44),(0x1e652,22,44),(0x5f51a,22,45),(10338,23,24),(0x18f70,23,25),(0x703c0,23,44),(27791,23,48),(0x24824,24,25),(0xae889,24,36),(10647,24,40),(0xa78ae,24,52),(0x4f26b,25,44),(0x45b01,25,45),(0x5e22f,29,36),(14,29,38),(12213,29,40),(41703,29,45),(0x19e66,30,44),(0x2dac4,31,36),(83620,31,44),(0x1d4c05,32,36),(20377,32,40),(0xbca08,32,46),(0x10fcb4,32,52),(0x40d9a,34,44),(0x34a18a,35,46),(0x204d38,35,50),(0x239dbc,35,52),(0x2857b2,36,44),(0x2d800d,36,45),(0x218f7e,36,49),(0x923c6,36,50),(0x144a18,36,51),(4368,38,46),(16713,38,49),(2732,38,51),(56158,39,45),(2730,40,50),(54016,40,51),(0xc2c7f,44,46),(0x88b45,44,47),(0x34c1c,44,51),(0xb6f13,44,52),(0xf8308,45,46),(0x3100a,45,50),(0x17fff3,46,48),(0x109c36,46,50),(0x39e1a,46,51),(0x33bbb,47,50),(0x5d663,47,52),(0x63fcb,48,50),(0x5efd7,49,51),(0x17365b,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(425,![32,-25,40,-14,-26,18,24,5,-40,-35,-3,1,20]),(608,![6,-7,1,-12,-11,37,3,11,9,13,-15,-27,-40]),(1037,![25,-40,-33,12,13,19,-40,19,-16,5,35,1,8]),(157,![9,-15,-30,-22,30,6,17,-15,-11,4,-40,19,5]),(11,![10,26,-3,4,-14,-4,-32,30,-14,8,-40,-9,23])]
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
end W113Vega13.C00.N1641

namespace W113Vega13.C00.N1644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbdba1f559cdd1c5e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135022404]⟩,⟨2,0x139c5eefad8f740e6,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013102240223020a08]⟩,⟨2,0x3187015cc2778c62,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201350130012d020608]⟩,⟨2,0x36c56f2ec69ff83c4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x4c9ac5a1dcc7ae22,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020304013502]⟩,⟨2,0x71ed0e7a8b8a566,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201350134013306]⟩,⟨2,0x320fd22db49ce7094,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0xf6f0a7e6e7d81a54,0x110101011201,[.raw 2 0x35ddd7d 12 0x135012d012c020608013002]⟩,⟨2,0x2123aa2d46a880ec,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020306013002]⟩,⟨2,0x4b750bfdee0a98a4,0x2101001010011,[.raw 2 0x377ddf5 12 0x135012e012c060133020304]⟩,⟨2,0xabef5ac9421fed96,0x1001011021011,[.raw 2 0x1f75f75 10 0x1340201350133012b06]⟩,⟨2,0xdb3ff590b0f08e4c,0x1011010000211,[.raw 2 0x1d77ff5 21 0x1320205310530052e052c052b0620021f02190f11]⟩,⟨2,0x118140219fe9942a0,0x121001010011,[.raw 2 0x377ddf5 8 0x135020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1644.length) := [(0xaad647999249f33ac,3,24),(0x68d0a7c894de3940,3,38),(0x6105537eaff2febc,3,50),(0x14e30d4e51be847f7a,3,52),(0x458eb26a6affb8dfc,6,31),(0x790fc4ceabac6a954,13,46),(0x26a4ee3d75839570a,13,52),(0x1bcc5d6eee1215c4bc,14,35),(0xf13c6a0efd4213588,14,36),(0xd6acdc60e5ad9750,14,46),(0x1da2c1f53d2e66980,16,44),(0x1d0420e7989bfe99a,16,45),(0x37a9af0465d10f55c,16,52),(0x2d057ba0bd3545b14,21,35),(0x3b03fb0b6b11fccda,21,51),(0x307ead9a6c86936d6,22,45),(0x36d8cf241c01a8cd0,22,51),(0x18e0f0da13e1bf78e,22,52),(0x3625adb813bf832b8,23,35),(0x12a49037060031e7bc,24,36),(0x163118a58e70e31f8,25,25),(0x33681d70ff20779cc,25,36),(0x8ec926db98abdc2,25,40),(0x18c6a6cba7116deb6,25,44),(0x9ff61b40a0360b86,25,45),(0x740b13acd34141790,25,49),(0x2c3524605786fbf5e,25,51),(0x4be03c0f1287ad14,29,45),(0x395672b1d604219ce,29,49),(0x2344184bc7aebd268,29,51),(0x31d2aa1fde6098f78,29,52),(0x2e8ddf6a413d65e8,31,31),(0x307b1d8ab41e756d6,31,44),(0x7f5f10ba8b9714c7c,31,46),(0x792c47a214bc0798,31,50),(0x723dd92abe04458,32,32),(0x2584344611d7ed26c,32,35),(0x1d328d4bec3af851c0,32,36),(0x12853e33282d390e,32,39),(0x32c9eeaa893f017e4,32,46),(0x304abbbb3e17afbbc,33,46),(0x676263df0251c3cc,33,51),(0x6ab9ef66ca96e3d9c,34,52),(0x1747a8e359d08e9ad0,35,35),(0xa6f8f593b1598d7a,35,38),(0x801d5dd0180e962c,35,40),(0x1db2a6aa96523d0a90,35,44),(0x1a142b3e29e3c791f2,35,45),(0x13809f63be726197c6,36,44),(0x1e4cd021f9caa7d5ca,36,45),(0x145fcbb3cfd99debe8,36,50),(0x15b1a738b3a66c1a,36,52),(0x221027cbc083f258,39,45),(0x66098e60703782a4,39,48),(0x1c0da38349fb9f7,39,49),(0x76bc0c3d40e42fc,40,40),(0xaffb96e6e6775b04,40,43),(0x29778492d3e8344d,40,49),(0x2c81d09d503bb9ad,40,52),(0x6f2bcf750d6a6a48,40,53),(0x224c64d5e3cc65d7,42,44),(0x6467532c517020b4,43,43),(0x52c63a01231e67891,43,44),(0x78eb3860c7d4e8a37,43,46),(0x94b4153eb28203df,43,51),(0x67045e9540d029c2d,44,44),(0x13ac3ab7afb2036d3f,44,46),(0x33acab8c416026ad9,44,48),(0x2ffde1041996ccff7,44,51),(0xb94c083b5da743b13,46,48),(0xd61b854781c245d8c,46,50),(0x2115a6eedf9a04d30,46,52),(0x6d7f300aab5a31ec0,47,48),(0x597c7ad08f70bccca,48,48),(0x9286e70f5579dc242,48,49),(0x6662990e1e99a6eb9,48,51),(0x9da37590c75fc30cd,49,51),(0x1c24068037a567b26,50,50),(0x3444e462237e325b2,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1644

namespace W113Vega13.C00.N1645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xe543ea1fa91dbfac,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0xa16e014b5fca8484,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x29d2c5f6b2e57ffa,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13502012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xa622acb00cbf52e2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x1dcd2a3276b1870c,0x110101211001,[.raw 2 0x35ddd7d 12 0x13102240223020a08013002]⟩,⟨2,0x1902a0530c17b070,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x36f36ce9adca3bd4,0x1011010000211,[.raw 2 0x1d77ff5 21 0x13202053505310530052e052b0221062002190f11]⟩,⟨2,0x29833cd489f61d3c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1645.length) := [(0x4aae3b90cf13aaa8,3,24),(0x1ba36702c0db918c,3,38),(0x215c2a6c693c6e40,3,40),(0xd8648e4a87bef4e0,13,46),(0x14331dc938a9a130,13,47),(0x760233da17878b2c,13,52),(0x35c2c1f0c7cab8500,14,35),(0x50ca497ef0afd74a,14,44),(0xd04a47fcbb8d41fc,14,46),(0x669d79bcf6532394,14,48),(0xc6b9680fe8beffec,14,53),(0x34d1a99ad7cace4e,15,44),(0x36408f29f0c62990,16,32),(0x3f30ad2499c8645c,16,44),(0xe06e07159009fa64,16,45),(0xa5a48faa0f07a498,16,50),(0x174a077ed948271c4,16,52),(0x8cae33aba454b172,17,53),(0x2776a0a5418a8b9c,18,45),(0x6e233bd7322c70,18,52),(0x431b4b540beea382,19,44),(0xf3ecfdc6d2215228,20,49),(0xc6ccc346c32f2e0,21,35),(0x900eeb2f43f98c2c,21,50),(0xbcdf8ef895df22b0,22,29),(0x7f7b11edfdf8750,22,32),(0x2e8fddab6774e344,22,45),(0x37a5d7ad175d95a0,23,25),(0x15bc8b85155c30c88,24,36),(0x22fe5173cb8c96d0,24,52),(0x3a0076118bdfee2a,24,53),(0xa7090a20eb59900,25,25),(0x3d8e20b6ea4114e8,25,32),(0x11c15fd3b1765806,25,44),(0x572492c06594c094,25,45),(0xbfdf5e11d981660c,25,49),(0x1044c4f7b66430404,25,50),(0x5363cca3a4c95380,25,53),(0x254122dfe3236c740,26,35),(0x72f56cc8520547e6,26,44),(0xc80c20750535a506,26,53),(0x3547860ec871d908,27,35),(0x2442efbfabca0b4,27,53),(0x1a99cfa341944588,28,29),(0x92546e81d8937988,29,29),(0xc8f3ff9a032b5218,29,32),(0x2261fb7f79e0d8a64,29,49),(0x6ccde193eefbd2c0,30,32),(0x364529de91ffdcf4,30,49),(0x383d0a8c0d0cdbb8,30,50),(0x68a6750e1bee0eb0,31,33),(0x1ba4aaaeca6417e6,31,44),(0x8e5c4f3081a6fd10,31,48),(0x143a1d927f483a366,31,50),(0x4e858db36c6bef938,32,36),(0x52cfd97cfffc270,32,39),(0xad946e9ca525bde8,32,46),(0x4385b10affa18ac20,33,35),(0xafe2a8fc16e935ba,33,44),(0x13bc470bae77c1078,33,46),(0x8f40197aff76ee64,33,47),(0x8731409a696cc468,33,48),(0x636ac1f92bb25ab6,33,50),(0x37829dba6d0ec52,33,53),(0x5cd00e8670abdacc,35,38),(0x9ca61e7fdc55ca68,35,40),(0x2f0819ed148083ec,35,42),(0x26aa29a52d95a77e4,36,45),(0x121c3998477ad6f1c,36,49),(0xc7b083979568d48,36,50),(0x24daf7fc27504747,38,53),(0x6e55baccac9180a,39,43),(0x9b497f3e4522898,39,50),(0xa8e802ff3bea50e,39,52),(0x18eed986b097456a,40,45),(0x272ee16e2c773fe,40,49),(0xe073bd8383603b6,40,52),(0x9e179e2ab3a4510,42,44),(0x18c9d236510df66b,42,53),(0xf9ab2e7ae3636ef6,43,46),(0x1bebc655bf3b35d4,43,53),(0x37fdff449a5fc87a8,48,48),(0x15bf2fe2acedcf298,49,52),(0xaf4d7d0e5b29287a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1645

namespace W113Vega13.C00.N1646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2782d2111630474726daa56,0x110100201100,[.raw 2 0x35dff5f 24 0x134020304012a01290128012701261421141a461901af11]⟩,⟨2,0x158401d8d5a91e1ecb8a34,0x210100101100,[.raw 2 0x3ddf75f 19 0x1340203040a2e052b022102190218040d0f0d]⟩,⟨2,0x446aec02095f6a97143a554,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x22b1d6af54ad0d904113cbe,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0x241a632313b0367b66ef894,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13002013102240223020a08]⟩,⟨2,0x2cc291f3bb213a481eb602,0x110101211001,[.raw 2 0x35ddd7d 12 0x13102240223020a08013002]⟩,⟨2,0x734f334cbc54910c9c2926,0x1201011010011,[.raw 2 0x1f75df5 19 0xa2e052b022102190218040d0f0d0134020304]⟩,⟨2,0x12a5f9b11f121cbf4d7158,0x1011010000211,[.raw 2 0x1d77ff5 21 0x1320205310530052e052c052b0620021f02190f11]⟩,⟨2,0x31ad9563a1e6f25e5112ea,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1646.length) := [(0x1dd168df0df720b7c677e608,3,26),(0x28c40c5b51e62b9810f6eb8,3,27),(0x378175fe3efa161346df7c,3,28),(0xc416e352608a6d27859b7d8,3,29),(0x1a18f3cfce5e26048fc0dba4,3,32),(0x50d4f8d66d54394f3647214,3,33),(0x4f8d3d6e3f2e1a7d58dd906,3,38),(0x2e2ac56dd09a4e27dde6b78,3,45),(0xd8dcf81e7ea2fdd99397410,4,51),(0x1184242b2359aeea9fe9d230,6,25),(0xb21777b55d29a6c93b7cc8,6,29),(0x2c64e3157d4b74b6b8b3ac,6,30),(0x1948e405cb7c2b6cad64bd78,6,52),(0x1e33db3011a9f285bd53f68,12,45),(0x1c7db3394fdb4c6bdebeb66,13,46),(0x1369b08ee11cc6561def404,13,51),(0x11474cf3cd89b993fd652c6,14,46),(0x24620239f5f12a992dc4488,19,44),(0xc4777f24199557816db278,20,44),(0x2ef6e08bbbe7d2a3bbfa480,20,49),(0x1a7b1a41cf5f0b9484b1f78,22,44),(0x3d391ae8e9a2c8971d7e8dc,22,45),(0x6e0de288303d011c2f7d3c,23,25),(0x25f56b5e576634159a6dce6,23,44),(0x52b5e2620570744d947f918,24,25),(0x16d12434cfcf7e5d7d96b84,24,29),(0x145caee8242b73ece5d6d9fc,24,36),(0xdc00b2f0783d1d7d5c53c,24,39),(0xbc379038d7b6f3db65ed96,24,51),(0x850f040188575f9fa32943e,24,52),(0x472994ce8db5a480aba2fc,25,31),(0x102f0aef9196eb9d6b031a,25,39),(0xe851c735133c2a8427f314,25,47),(0x4d9f09453ccbe502a8cf188,25,49),(0x258f455a7c5072511763212,26,46),(0x3090846570053697a9b9702,26,51),(0x34f9e0868ceb4297025e526,29,45),(0xc8bd5225403e8551083f88,30,49),(0x21b3f0525445ab5cdf33740,31,31),(0x7d2c57619ffa241b4f423c,31,35),(0x75c171a7df61e1b22f74a72,31,44),(0x30cb1fa84431452b11bfbac,31,46),(0x661453e5ecc31eb8621f2fa,31,48),(0xb801cc90c34facbe1a332fc,32,36),(0x9c856f018965d7e759fe8,32,39),(0xff76d309ac0026a594d32,32,40),(0xaa0e030765cce771f546a7a,32,46),(0x786283f70f9a6012f4714d2,32,51),(0xce3e68172c4b45bf8fcf902,32,52),(0x8dad6db167a7c46f540ff4,33,46),(0x1a34391604849aede0280b24,35,46),(0x1100c7ce3ed9f59f918b6884,35,49),(0x186156f277eec4aaedf68584,35,50),(0x1cc6076fecc892e92ee2b738,35,51),(0x10462e22a9cf940037b37db0,36,44),(0x9676493b793ebe26a80926e,36,45),(0xff99029b4ef678069aaaace,36,49),(0x1e600206d3b49f160b17ad7a,36,50),(0xdae1293fb4ba9647a2c0c,39,45),(0x7a7ee217fbb35b5103afc1,39,50),(0x620640a2386a6d20ff0755,40,45),(0x7c5f71a0ea5b447673190c,40,49),(0xd91adb20dea4773eddc74,40,50),(0x3c54eff17c37337b264c9c3,44,45),(0x183811fd91ec57de3c676e2,44,46),(0x28b0f5e5e96be5fe669c18f,44,47),(0x10fd88848d629fd2594ea693,44,48),(0x68383a5ff27fa08fefc2dcc,44,49),(0x18901cb64b3f04eab5f0bbd,44,52),(0x7045b9d926b05d719a6c43d,45,46),(0x7639e9401f2de43669243bf,45,52),(0x4971de8bcfde80a1e478e26,46,48),(0x808e868af63d1ba5da45ccd,46,50),(0x7521824aa1e043c854981fc,47,50),(0x7f9913fb19597882741d71d,48,48),(0x16efd65e1ac0f08250925b1,49,51),(0x98002678878ba5096d3fae1,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa041d81f14f4fca01e66dc,![4,-1,2,0,-2,3,2,-1,-3,-4,0,0,1]),(0xcc9fa84b0ffac1d5f8b11c,![1,-4,-2,0,1,3,-1,1,-2,2,0,0,-1]),(0x1ac231d5d486031415a94,![19,16,19,0,-22,11,23,5,20,-5,-21,-40,-31]),(0x1488d38f12f5384cf42068,![0,1,2,0,-3,0,4,-3,-2,-4,1,3,3]),(0x10fd6c3df7a80ff03ad2c20,![2,-1,-2,0,4,2,3,-2,-1,-2,3,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1646

namespace W113Vega13.C00.N1649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x761c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2b209,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013002]⟩,⟨2,0x457ad,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,25862,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020132020a020006]⟩,⟨2,3795,0x1010210100110,[.raw 2 0x1df77d7 10 0x1300224020a06013102]⟩,⟨2,25326,0x100101211001,[.raw 2 0x37ddd7d 10 0x1320200040130020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1649.length) := [(6985,0,0),(9088,0,1),(10681,0,2),(9435,0,3),(9323,0,4),(9888,0,5),(12078,0,6),(8739,0,7),(7122,0,8),(8431,0,9),(11733,0,10),(12793,0,11),(11521,0,12),(6230,1,1),(8653,1,2),(11715,1,3),(11795,1,4),(9652,1,5),(9056,1,6),(11645,1,7),(11402,1,8),(11453,1,9),(9875,1,10),(9303,1,11),(9761,1,12),(5825,2,2),(8426,2,3),(9118,2,4),(10728,2,5),(11803,2,6),(8984,2,7),(10596,2,8),(9886,2,9),(11675,2,10),(10081,2,11),(10831,2,12),(6645,3,3),(11634,3,4),(9904,3,5),(9393,3,6),(11752,3,7),(10132,3,8),(11334,3,9),(0x1ddad5,3,10),(10401,3,11),(10111,3,12),(0x57592,3,16),(0x22a22c,3,29),(54801,3,39),(8805,3,40),(0x3e7910,3,48),(5877,4,4),(10227,4,5),(8369,4,6),(11884,4,7),(10864,4,8),(10832,4,9),(8873,4,10),(9708,4,11),(9776,4,12),(5594,5,5),(10143,5,6),(10252,5,7),(10938,5,8),(10190,5,9),(10150,5,10),(9482,5,11),(10211,5,12),(6570,6,6),(8117,6,7),(8307,6,8),(8933,6,9),(12008,6,10),(12305,6,11),(10885,6,12),(0xb4aea,6,22),(0x169729,6,34),(0x500e0c,6,35),(14096,6,39),(0x61baf,6,45),(6145,7,7),(11897,7,8),(11511,7,9),(8441,7,10),(8679,7,11),(9813,7,12),(29743,7,29),(0x5fb02,7,46),(6832,8,8),(11694,8,9),(8930,8,10),(7416,8,11),(9143,8,12),(5838,9,9),(8774,9,10),(9320,9,11),(9285,9,12),(6050,10,10),(11867,10,11),(10327,10,12),(3808,10,44),(0x190f8b,10,45),(0x1954c1,10,46),(0x49a765,10,50),(6645,11,11),(11163,11,12),(5492,12,12),(0x778b0,12,45),(0x28585,13,22),(77166,13,36),(13540,13,40),(0x2b882,13,46),(23303,13,50),(0x7a0b3,20,44),(0x53329,20,51),(32809,21,45),(43780,21,51),(65975,22,32),(435,22,38),(0x109aaa,22,45),(0x631ca,22,51),(0xa3c4e,22,52),(0x1f682,23,50),(56017,25,29),(13812,25,39),(17323,25,40),(73545,25,45),(0x228f1,25,46),(38762,25,50),(0x28b74,25,51),(0x290d0,29,36),(3289,29,40),(33219,29,44),(39682,29,45),(0x71d2a,29,50),(0x39476,31,36),(59502,31,51),(0x2a091a,32,36),(2933,32,39),(8066,32,40),(0x1063ba,32,46),(0x81f8b,33,36),(30737,33,40),(17483,35,40),(0xd1c5d,35,49),(0x8373b,36,45),(0x2b5309,36,49),(0x2bf75,36,51),(0x333478,36,52),(42146,39,45),(25587,39,52),(2343,40,45),(4710,40,49),(24492,40,50),(0x3316f,44,45),(0xa1e29,44,48),(0x122da1,44,50),(0x1e6e49,45,50),(0x10d701,46,52),(0x122650,49,50),(0x1026f9,50,51),(0x24a185,50,52),(43767,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(355,![20,-25,31,-2,-34,9,40,-20,-23,-21,3,8,21]),(19225,![1,1,-2,-4,1,-1,2,0,2,-3,1,1,0]),(8978,![3,-1,0,0,0,0,1,-2,-4,-3,2,4,2]),(44,![30,-14,4,-5,1,-3,10,-18,-40,-32,15,35,22]),(1468,![17,-16,-40,9,33,2,-3,6,3,15,20,-13,15]),(0x2f0f2,![1,4,-1,1,0,-2,1,1,-1,0,-1,-1,2]),(95,![16,4,13,-40,-2,-10,-10,6,21,-18,19,-23,14]),(1582,![40,-11,-14,-9,7,6,12,-13,-23,-17,25,11,7]),(1532,![19,-40,-15,-3,14,11,-30,22,-1,13,-31,-8,17]),(286,![20,-27,32,-40,-35,-4,33,-36,-16,-12,27,28,-2]),(1603,![31,11,-30,32,7,-29,13,2,-37,5,3,40,9]),(2852,![20,25,6,-30,-8,-22,-1,15,6,-23,-40,-1,12])]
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
theorem conclusion : AffineWireTree.Solves t1649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1649

namespace W113Vega13.C00.N1650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7108636e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x189812ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x7c80dfa,0x110101011021,[.raw 2 0x35ddd7d 10 0x1340204020306013002]⟩,⟨2,0x3fbfea02,0x110101010021,[.raw 2 0x35dddfd 8 0x134020404012f02]⟩,⟨2,0x750a36e,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013402]⟩,⟨2,0x17c49480,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0xdd4123e,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201340204020306]⟩,⟨2,0x18b7a33c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020134020404]⟩,⟨2,0x253876ae,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x5bb27fe,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x125bb028,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x14da5bce,0x110101211000,[.raw 2 0x35ddd7f 30 0x132020a043c343c333c3178303c2d012a3c23161a181918160c0e01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1650.length) := [(0x23a25ea2c,3,13),(0xba0fd72c,3,26),(0x12221f66,3,38),(0x62e802da,3,44),(0xe0f535e4,3,47),(0x2c894370,4,40),(0x4f432052,4,50),(0x49e5856fe,4,52),(0x1a8a0d83c,6,14),(0xe74f4fec,6,22),(0x4d015b88,7,26),(0x33119648,10,24),(0x47ea4f4c,13,13),(0x12977b30,13,26),(0x1d0b4740,13,43),(0x2fac010,13,44),(0x2a8ac134,13,45),(0x2f70edf4,13,49),(0x272b72c2,13,50),(0x4258ed4,14,14),(0x1d5592bb8,14,35),(0x58ec5bc8,14,44),(0x45245b36,14,45),(0x5597d1fa,14,47),(0x1c8a60d0,14,48),(0x1a863b38,20,24),(0x1291f570,20,32),(0x27a42d5c,22,31),(0xa277f36,22,32),(0x19f000e4c,22,35),(0x73a7a7f6,22,45),(0x73a7a7f6,22,47),(0x16c28830,23,32),(0x3c0c53f0,24,24),(0x441e5e30,24,25),(0x800fc26c,24,32),(0x58ec5bc8,24,36),(0x46e4f70,24,40),(0x13c80092,24,45),(0xf16603fe,24,52),(0x75bdc48,25,26),(0x55e73d58,25,29),(0x9ddbc4e4,25,35),(0x2377022c,26,35),(0x103384740,26,44),(0x19bd80b2,26,45),(0x14327af1c,26,50),(0xabc66be,32,32),(0x2c7b3ef,32,39),(0xd22dab,32,40),(0x28c31f9a,32,44),(0x403e2e76,32,45),(0x18af752bb,32,50),(0x3b30e4a,32,51),(0x1ba184c85,32,52),(0x956be14,33,44),(0x403e2e76,33,45),(0x7421236,33,50),(0x231f6fd0,33,51),(0xeb98f562,33,52),(0xdd753e,35,38),(0x3d9aafa,35,40)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1650

namespace W113Vega13.C00.N1654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6a7d9e004ef91ace3e,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020132020a020006]⟩,⟨2,0xf78fae8c98b32e554a,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0x4b41ec94c32528fcf2,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c020f350f330a30052e142d0a255023041e121d061902152d17]⟩,⟨2,0xfa9c996166af19d018,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x307da0f83b8f3c693e,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053505330530052d0525021f061d02190f11]⟩,⟨2,0xc92abe0ae80dc30066,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x9cf00b571bb7112ade,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1300200040132020a04]⟩,⟨2,0x38fd8ad78580cb7700,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13502012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x9f0257820ca3a910e8,0x1010010101120,[.raw 2 0x1df775f 21 0x13402053505310530052e052b0221061d02190f11]⟩,⟨2,0x265ba80da8722295dc,0x1010010102110,[.raw 2 0x1df77d7 6 0x13402013102]⟩,⟨2,0xa50e68b5641536f8d0,0x1001020110100,[.raw 2 0x1f7f5df 8 0x136020133022404]⟩,⟨2,0x345ae97409f29a401e,0x100101211000,[.raw 2 0x37ddd7f 21 0x132020530052d052c0a22021d02160415020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1654.length) := [(0xc8939d7b7e99130528,3,40),(0x47e47e2ca248c54f56,13,52),(0x42edb77e98a5a2ab490,14,35),(0x3f142a8e02eb6ff0636,14,46),(0x23262d99aa932181f64,14,50),(0x283e2de2feca9c31254,14,52),(0x43fa1615a1bc6c8a14,15,52),(0x755c17723ba074284,16,33),(0x7893dc778a0372ee60,16,44),(0x6e41c431a799fa52b2,16,49),(0x2f97182886695778e8,17,53),(0xb4ac547a5d8fcc8c34,18,44),(0x17d702cefd7f05e0820,18,54),(0xe8449e1a1dea9f4438,19,44),(0xd9902ffa3305c0acc,20,49),(0xf08a6594fc28df1d9a,20,51),(0x12162ddebb1a1e0a28,21,21),(0x43bbdf9ac95cbab43c,21,32),(0xf127b8ef1406e5dcc0,21,36),(0x441b440835b9dcb1e,21,42),(0x3dc5c7221474988904,22,25),(0x482138dbc621ac86e4,22,26),(0xe83f89c62bcd954324,22,29),(0x4e7431c76677db5cc4,22,31),(0xd0fd752290e7e0040,22,33),(0xf4dd572edaa6138952,22,45),(0x63d7eccbe1296969c4,24,29),(0x33170058f64fb4326c,24,51),(0x12162ddebb1a1e0a28,25,26),(0x5fd8b013837d1ed3c,25,40),(0x2d3772acd3c14b1964,25,45),(0x277f09dca71ea8492,25,49),(0xeb00a7d91a197cca4,26,26),(0x1b4e2de6de3d38605c8,26,44),(0x2a1f6dd356ddb24c57e,26,46),(0x1cb5edd758849b5900,26,47),(0x488be08155093e1afe,26,51),(0x446c6d1e96a935c8b84,26,52),(0x2babdfceb0c7905a9e0,26,53),(0x1107a1d33b7dd53efdc,29,29),(0x1e8cc63b2e241c612cc,29,51),(0x6adf952366dfc7e5e0,29,54),(0x4a5675a4520f5095da,30,44),(0x125663a9d95112264a,30,45),(0x3c02b7aa031906e688,31,33),(0xe6b1876d09eb5484e,31,42),(0x9374eb7a8473abe17a,31,43),(0x727cbbc0d8efff52a6,31,44),(0x8faf3a13ed976ecc12,31,48),(0x1645d1251b425ad0188,31,53),(0x159c2da65788a79aa8,32,32),(0x450ef51ec9a516e1a4,32,35),(0x19699f2698eda304b10,32,36),(0x96ff4b591e16c09c4c,32,45),(0xd70de79503c3841c9a,32,53),(0x40f152c39b2a5692,33,39),(0x5d313d8da23283ea8,33,42),(0x299a4eb8606b4a19894,33,46),(0x6ca98b19264a616612,33,52),(0x37243296401f7da8b0,33,53),(0xa098f1548c78bc4e5c,35,40),(0x2df60664700c2204f6,35,42),(0x45fc8d5476aed43fac,38,50),(0x704b7e497ab94387f5,38,52),(0x1265becb5700a6e164,38,53),(0x10fbf6cc3c8fe57ae,40,40),(0x1554d7588440962441,40,45),(0x2ac1647eaf2e7ff830,40,49),(0x13a5e5680c69e94784,40,51),(0x75c1f217b915a3db2,40,54),(0x12e41f200eb2ddbbb,41,45),(0x507a402beaeaaefae0,41,49),(0x6ce5c40d56bbf00d8f,41,54),(0xaa442a148650a7bcb,42,45),(0x578da907f39d1781c7,42,53),(0x638759bb948d182a1e,45,52),(0x6d7b3d82dac6fa6249,46,47),(0x597bed1425e1e70bf7,46,54),(0x23f644ef982ee327cfb,49,50),(0x2f248f86db7862c8d5,50,54)]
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
theorem conclusion : AffineWireTree.Solves t1654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1654

namespace W113Vega13.C00.N1655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x39083339f0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x28f47b57dc,0x1001010100120,[.raw 2 0x1f777df 25 0x1300205360a3405320531052d052c0221041d0219020d0f15]⟩,⟨2,0x6568af834,0x110101011021,[.raw 2 0x35ddd7d 25 0x5360a3405320531052d052c0221041d0219020d0f15013002]⟩,⟨2,0x57724a23a,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1300200040132020a04]⟩,⟨2,0x22d9de8d8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x94ec0a68,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x181740454,0x1001010110120,[.raw 2 0x1f775df 8 0x130020404013602]⟩,⟨2,0x61a0ab88c,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x30ea2d46e,0x110101001021,[.raw 2 0x35ddf7d 8 0x136020130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1655.length) := [(0x5df3c9fe54,2,25),(0x2ba8a89a0,2,39),(0x27a55cb86,2,41),(0x8848238c8,2,42),(0x51c2009bf0,2,50),(0x3fe2f6da1f6,2,53),(0xf17733bd8c,2,54),(0x7b78c448ea,3,52),(0xaabf690b8,4,25),(0x1b157b194,4,40),(0x1921dca5d4,4,53),(0x3844c7c08c,6,29),(0x1236df8e58,10,31),(0x177649dd64,10,53),(0x181f9ca1cc,13,13),(0xd717e2dec,13,26),(0x5c67c8ac0,13,33),(0x6307c449a,13,44),(0x2aafda42e,13,45),(0x81a2b5abe8,13,49),(0x73ab94f650,13,52),(0x909f7fd88,14,14),(0x89aabf2500,14,35),(0x2937dec3c,14,51),(0xd73c9b7bc,14,52),(0xc6a72bf70,22,35),(0xabcb1c080,22,44),(0xdcc768188,22,51),(0x3698d6550,22,52),(0x196c50f774,24,25),(0x6abee98f0,24,28),(0x48af1720f0,24,29),(0x62f86cdda0,24,34),(0x323ffc690,24,40),(0xf200b430,24,44),(0x37da0bbc12,24,50),(0x3d8bee1dee,24,52),(0x8aff46d914,24,53),(0x4e72f7b5e6,24,54),(0x67834977c,25,29),(0x217b234000,25,35),(0xd70f47450,26,34),(0x10b1da7f3e,26,44),(0xcb0150a06,26,45),(0xa221dc2e4,26,46),(0x248fbf251c,26,48),(0x23a87b1b2,26,53),(0x43689b350,29,32),(0x9de0c87d0,29,33),(0x3698d6550,29,49),(0x1a17d380c,29,51),(0x32adcc2c8,32,32),(0x13688f442e,32,43),(0xf200b430,32,44),(0xe993899cc,32,47),(0xcaffee69a,32,52),(0x20cfd14b66,33,44),(0x1e3c535f2a,33,45),(0x3036a456bc,33,54),(0xefed356b2,35,40),(0xe1d191ea4,35,42),(0xde8ce6cb32,35,48),(0xb9246ac6,38,49),(0xb9246ac6,38,52),(0x2d3e5b6a65,44,47),(0x7416acf451,44,49),(0xa8473dab4,44,51),(0x292aa25e47,47,51),(0x887e17d48,47,52),(0x7002f3e833,49,51),(0x887e17d48,49,52),(0xa8473dab4,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1655

namespace W113Vega13.C00.N1656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa6dca900487d52a8,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201350224020306]⟩,⟨2,0x178f22ec06fee8476,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135022404]⟩,⟨2,0x173c74146b8a04e94,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020132020a020006]⟩,⟨2,0x85c8531014f98e96,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013502]⟩,⟨2,0xbdcf9924efe01190,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013502]⟩,⟨2,0x8b767c1e159f1ae56,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x1dcbf0715264a2dde,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,0x16cb35477f52ed3fc,0x110101011201,[.raw 2 0x35ddd7d 12 0x135012d012c020608013002]⟩,⟨2,0x1b4fa2d173d5218f6,0x1201001010011,[.raw 2 0x1f7ddf5 16 0x135012e012c0601320130012d020a08]⟩,⟨2,0x9971e15465c51956,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1300200040132020a04]⟩,⟨2,0x38e853ebe3b6b3c5a,0x110101010021,[.raw 2 0x35dddfd 8 0x135022404012f02]⟩,⟨2,0x6301ec0d8400bd20,0x200101111000,[.raw 2 0x3fdd57f 12 0x1320201350130012d020c08]⟩,⟨2,0x3f9924b10597d60f2,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1350130012d020c08013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1656.length) := [(0x3daa94d35419ba492,2,50),(0xa5d193d1d6db8746c,6,21),(0x33aa4a3a62310e74,6,40),(0x1affa5857d3ff5698,13,25),(0x2c09b251407baae02,13,45),(0x24121e4806bc12304,13,46),(0x262896ca7357b8810,13,49),(0x1e9c1c79b1a9d8ef4,13,51),(0x6615bd8892857cc34,13,53),(0x4d57ce9d89e589b90,14,35),(0x14cdec78bd39851e,14,40),(0x50373a6985096b152,14,45),(0x132feb3e27659ba700,14,46),(0x17496d1af827c91b04,14,52),(0x65e49d13f83eb5f4,15,45),(0x35c56606eeefc18a4,18,44),(0x25453ea2e3ef11c54,21,32),(0x8a69923d0ba492180,21,35),(0xd7730ea677d85adc,21,48),(0x19625e0d910cbda68,21,50),(0x2d11369292bc0f91c,22,24),(0x2f7f71219c8ed5798,22,50),(0x355c73f6656498470,22,52),(0x608033f29b67366e6,23,48),(0x1152b499c4671c738,24,29),(0x339ed05d11bff61460,24,36),(0x66b11f90c57ac550,24,40),(0x54b05b7679ed25ba,24,46),(0xa6baa7882d3e71dc,24,49),(0x6fa27d94d6b6c948,24,50),(0x38c578fb1bb8d2a64,25,29),(0xca8b7fc9108617850,25,36),(0xdad584e4a3861f6c,25,40),(0x76ac4c6d7ece7236,25,44),(0x594713ba2af1af02a,25,45),(0x8a08ebd0646afed6c,25,46),(0x5dd3b198745b5366a,26,44),(0xa3aac25aaa4fe93da,26,46),(0xc4cda50710acc7a6e,26,52),(0x2e4800b0767662098,28,52),(0x4c11f0df139aa25b8,31,45),(0x28ed9ac7ab218b7b2c,32,36),(0x3b749f7eaa2685efa,32,46),(0xd6028230c73ed7780,32,50),(0x1c1fb6bcf9a7f0ef38,33,36),(0x1b29e791f1a26aac3c,35,35),(0x13c361bc0b28b58b0,35,40),(0x7f94caac863b24d90,35,45),(0x549ec3c1bd56bde20,35,46),(0x561ad42b89902da20,35,52),(0x67a8b6cfb2ae506de,36,45),(0x24b36f26544f23b5ca,36,53),(0x61845b58d7477d,38,51),(0xb59f3b98b50145cb,39,48),(0x21213c45ed62bfa94,40,44),(0x1d44c40c56e144b9c,40,45),(0x616388358647b6f8,40,49),(0xf030b72d5bcef2c4,40,51),(0x23b04e6d16b0dd080,40,53),(0x521b804b044df468,41,44),(0xaf36daebb3f6e5d0,42,45),(0x171cd5880406ea4c,43,44),(0x3252869a00c50cf187,44,46),(0x43850c04be41543c,44,53),(0x5df836c2509e5fd5a,45,46),(0x12866b29bfb3609311,45,50),(0xbd18a979b2bb7ae60,45,52),(0x1ddc8801c2314a8969,46,53),(0x4282da7ecc14b2783,47,47),(0x119940cd07372b0ede,47,49),(0xb24da65b31cc0d917,47,50),(0x5a323dba58a3d0ccf,47,51),(0xa28d3d4ca82c8ee2f,48,48),(0x6456fec9dbef9908,49,49),(0x2a87f42156ca798e0,49,50),(0x1bdb21643d45244fe7,49,53),(0x10c919fb218e29c1d,51,51),(0x3738d47f7d1a4046f,51,52)]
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
theorem conclusion : AffineWireTree.Solves t1656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1656

namespace W113Vega13.C00.N1658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,56408,0x1001010200110,[.raw 2 0x1f77fd7 10 0x130020132020a020006]⟩,⟨2,91381,0x1002010100110,[.raw 2 0x1ff77d7 8 0x130020131020a04]⟩,⟨2,30073,0x1000200111100,[.raw 2 0x1fff55f 14 0x12c020134013301300224020a0a]⟩,⟨2,0x7108e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2998f,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f020134020a04]⟩,⟨2,0x2756d,0x110101211001,[.raw 2 0x35ddd7d 10 0x132020a020006013002]⟩,⟨2,27632,0x112101010001,[.raw 2 0x35dddfd 8 0x134020a04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1658.length) := [(6142,0,0),(8483,0,1),(9028,0,2),(8105,0,3),(10291,0,4),(9545,0,5),(7877,0,6),(10136,0,7),(9229,0,8),(8500,0,9),(8728,0,10),(8742,0,11),(10015,0,12),(6223,1,1),(8242,1,2),(9089,1,3),(10730,1,4),(8670,1,5),(11686,1,6),(8121,1,7),(9287,1,8),(8761,1,9),(9464,1,10),(8582,1,11),(11438,1,12),(5365,2,2),(10407,2,3),(8020,2,4),(9533,2,5),(9052,2,6),(9135,2,7),(8817,2,8),(10070,2,9),(9622,2,10),(10973,2,11),(7234,2,12),(6103,3,3),(8563,3,4),(8600,3,5),(9171,3,6),(8794,3,7),(8294,3,8),(11117,3,9),(7893,3,10),(11526,3,11),(7595,3,12),(0xd8c0a,3,48),(5568,4,4),(8933,4,5),(9688,4,6),(9199,4,7),(9705,4,8),(8526,4,9),(9068,4,10),(8255,4,11),(11390,4,12),(12233,4,40),(5389,5,5),(9684,5,6),(9326,5,7),(9442,5,8),(8898,5,9),(11165,5,10),(8687,5,11),(9639,5,12),(5874,6,6),(8089,6,7),(9515,6,8),(9025,6,9),(10084,6,10),(8495,6,11),(9960,6,12),(0x21bf8,6,22),(0x29d32e,6,34),(0x299947,6,35),(0x10364b,6,36),(5624,7,7),(10089,7,8),(9724,7,9),(8709,7,10),(8955,7,11),(9839,7,12),(0x14e3bb,7,44),(5216,8,8),(8699,8,9),(10137,8,10),(8581,8,11),(10596,8,12),(5340,9,9),(8334,9,10),(10576,9,11),(8925,9,12),(6287,10,10),(8105,10,11),(9262,10,12),(0x31d0d,10,35),(6675,10,40),(0x1e7c8d,10,44),(0x292638,10,46),(0x29fb31,10,50),(0x1d4ff1,10,51),(5870,11,11),(6618,11,12),(5723,12,12),(0x487dd,12,51),(56908,13,22),(92606,13,35),(0x337d0,13,36),(14415,13,40),(18955,13,44),(0x1c7a5,13,46),(0x5cec1,13,50),(0x7e58d,13,51),(0x22ad0,14,51),(2889,16,25),(0xd4d5b,20,44),(42755,20,53),(0x2e02d,22,32),(8377,22,38),(0xc24b6,22,45),(0xb2122,22,53),(0x657c4,24,50),(0x39871,25,36),(18430,25,39),(6382,25,40),(75883,25,44),(0x377f3,25,46),(21400,25,48),(66703,29,35),(8786,29,40),(10058,29,50),(0x1806bd,32,36),(15793,32,39),(25064,32,40),(0x52597,32,46),(51643,32,50),(0x14a48c,33,36),(1864,33,39),(22174,33,40),(29066,33,46),(0x1f912e,35,36),(51755,35,40),(0x1178bf,35,51),(0x15b512,35,52),(35462,36,44),(0x159312,36,45),(0x2c81ad,36,52),(0x2dc1f1,36,53),(3396,39,44),(60213,39,45),(3130,39,52),(24332,40,44),(0x12af52,44,48),(0x153373,44,50),(0x39d45,44,51),(0x430fe,45,46),(0x16c31e,45,50),(55495,45,52),(0x1be649,46,53),(0x90a67,49,50),(0x21e88,50,50),(0xfa49c,50,52),(0x13a768,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59749,![2,-2,3,0,-3,1,4,-2,-2,-2,1,1,2]),(16686,![1,1,-2,2,4,-1,-2,-2,-4,-2,2,3,4]),(403,![18,1,-10,-40,12,-1,3,8,22,-32,14,-14,15]),(79467,![3,1,1,0,-1,-1,-2,3,-1,-1,-4,-1,2]),(507,![25,-18,14,7,-2,-10,12,-19,-39,-34,9,34,40]),(2706,![23,-40,-35,-5,28,9,-8,-1,5,14,15,0,0]),(268,![17,30,-27,-9,25,-14,17,10,-3,1,-40,-25,39]),(926,![40,0,8,-1,11,4,5,-31,-36,-28,6,15,10]),(524,![7,24,-29,11,40,-34,-19,1,8,2,-29,4,25]),(2915,![2,-4,2,2,-2,-2,-3,2,-1,1,-4,4,-3]),(46,![20,-38,21,23,-17,-19,-34,19,-13,15,-40,39,-30]),(404,![40,-30,-13,-31,7,20,-37,33,10,-4,10,-32,18])]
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
theorem conclusion : AffineWireTree.Solves t1658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1658

namespace W113Vega13.C00.N1659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x560709c6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x11863542,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x2ea0545,0x1001010111120,[.raw 2 0x1f7755f 8 0x12f020404013502]⟩,⟨2,0x14e4a5b1,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x2aa1db1c,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404012f02]⟩,⟨2,0x6a63bae,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0xf4acfd6,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306013002]⟩,⟨2,0xb5c9710,0x1001010100120,[.raw 2 0x1f777df 10 0x1300201350204020306]⟩,⟨2,0x172a2986,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020404]⟩,⟨2,0xa14f03c,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1832d6c0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x6ec42ca,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0xb5c9710,0x110101211000,[.raw 2 0x35ddd7f 30 0x132020a043c353c3478303c2d3c2c012a3c23161a181918160c0e01af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1659.length) := [(0x19c51df04,3,13),(0x5003e9a4,3,22),(0x4a3ff6de,3,26),(0x90496b1,3,38),(0x869a084,4,25),(0x22ab0abe,4,40),(0xd065df62,4,50),(0x1ad2a607b,4,53),(0x111c636b4,6,14),(0xbe0fa550,6,22),(0x85ab9d7c,7,26),(0x2c55a308,10,24),(0x23c9c610,10,25),(0x3000a2b4,13,13),(0x19477494,13,26),(0x187e8070,13,45),(0x234bf76c,13,49),(0x215e0ff8,13,50),(0xab584e8,13,51),(0x2cd6c154,13,53),(0x94ee1e4,14,14),(0xff125958,14,35),(0x38cef350,14,44),(0x38cef350,14,45),(0xd2ee5a2,14,46),(0x3c1bc204,14,47),(0x63d1afc,18,35),(0x1cef795c,20,24),(0x4a627268,21,35),(0x3530da74,21,48),(0x25cd66c4,22,31),(0x17fb34dd8,22,35),(0x3bbbdb3c,22,45),(0x68b00c8,22,47),(0x251c59ec,23,24),(0x1b01c9b0,23,32),(0xac1523c,24,30),(0x21410e8,24,31),(0x47a3a434,24,32),(0x159aedf8,24,36),(0x1f933a4,24,40),(0xb9a865ba,24,53),(0x3643eca8,25,29),(0x3530da74,25,52),(0x22cfe294,26,35),(0xe4fe2588,26,44),(0x10e78906,26,45),(0xdee7638a,26,50),(0xf9dd94c,32,32),(0x1ffdf8e,32,39),(0x233a7e,32,40),(0xacd76fc,32,44),(0x312009d2,32,45),(0x102335af6,32,50),(0x16bed5532,32,53),(0x2e017c54,33,44),(0x2ae2eed6,33,45),(0xf14e565f,33,53),(0x3a29006,35,39),(0x4a4e76,35,40),(0xf7d9777a,35,46),(0x38533bc,38,44),(0x96334a,39,51),(0x8d3a26e4,44,47),(0x7e8f24aa,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1659

namespace W113Vega13.C00.N1664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3851d35d76990dec4,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x11c1af92407218c00,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x1ef1db601db8c518,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020133020904]⟩,⟨2,0x3e5c1ab6c8c7f608,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013202]⟩,⟨2,0x1e824df9b188b97cc,0x2000100111100,[.raw 2 0x3fdf55f 26 0x12c02323419304b2e022803273223141d0a160a0e140d01af15]⟩,⟨2,0x11405902ce8526ee8,0x2111011000011,[.raw 2 0x3575ff5 26 0x323419304b2e022803273223141d0a160a0e140d01af15012c02]⟩,⟨2,0xff719137e7915a88,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩,⟨2,0x11e8a7830b7a54808,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012b0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1664.length) := [(0x6db84f4009fe9ac78,2,36),(0x15c8988f1c6f57300,6,30),(0x135230a0ea836a9d8,7,22),(0x6d241211e21a9a2e8,7,29),(0x1559744edc4879b48,9,39),(0x3d9662fc7e50afd0,13,29),(0x71e990c6f68f15e44,13,46),(0x7eee7a3002450486c,13,47),(0xd5396fb0ccdbac8c8,14,35),(0x75d373f841a587220,14,36),(0x6d500242ddb26828,15,35),(0x1388790b57bacb368,16,43),(0x7314452b9d325178,16,47),(0x13438693713cc6da4,16,52),(0x791ebe3645ab29220,17,36),(0x3988bb043b2c0904,17,46),(0x1ffcf7aff0828e6d4,20,50),(0xb1d88598313e0588,21,35),(0x1f06a0197acf14978,21,36),(0x127ecf38dde4d62f8,22,43),(0x1a62f99fd72f6daac,22,52),(0x5af09c9cdca5aa30,23,32),(0x1e5c9a2849705a590,24,25),(0x187322c75098060f0,24,29),(0x914f5198be5c1e268,24,34),(0xdbcf6e8ff6087f578,24,36),(0x156055510fcf220,24,39),(0x1f7736efce2da214,24,40),(0x833727952a47ea8d8,24,47),(0x15d4486879e94328,25,28),(0xd1ba4c203c2210e8,25,29),(0x591468bae7abdc4,25,40),(0x145354df8e6d32194,25,45),(0x3c31b5cec81400838,25,48),(0x2543b867c4ca24398,25,50),(0x1c6ba019ccf0c9adc,26,46),(0x19f71d10e28321cc4,26,52),(0x1e40e8a63bb138bf0,27,36),(0x25feb06ae143cd3c,27,39),(0x3eeb28d23464edf18,28,35),(0xdbed89b797a9004,28,40),(0x19d84f5b462382acc,28,52),(0x8aee53dfab2f0140,29,29),(0x1ce2fdb30c05b9fc,29,39),(0x63d3ae0de58b21c,29,40),(0xaa5a4d757c901188,29,46),(0x213d15c9fb469d650,29,47),(0x18c28425a56299f5c,29,50),(0xee50ecfbc0497864,30,47),(0x5772456a79f73b20,31,32),(0x2595e1522755de178,31,36),(0x2ff61fdfca851cc08,31,52),(0x182410ffd9d462c28,32,35),(0x4283631e7d873ccfc,32,48),(0x1b6a70e1d1ad24a70,33,36),(0x3aa43a85af77f66ec,33,46),(0x2b1df590a50aade02,33,52),(0xb65c4ee1c676b2b1c,34,50),(0xeb203165e0fd4e80,35,40),(0x11098dd5b924ef910,35,42),(0xc6d33e428296bc,35,51),(0x8195e98f11d17d758,36,49),(0x153c6a5f4abe2e44,38,48),(0x33c7df805472a52e,39,43),(0xb1e6781d70149a8,39,45),(0x3be5a7b93927874a,39,47),(0x57500e74b4e214f2,40,45),(0x100454a3b5ad328ba,40,48),(0x1b7af2a8287276bd,40,52),(0xa16a802e4947e06,41,45),(0x33368a76e84b7064,41,52),(0x64555db8fd42dce,42,48),(0x7985a691e54d647f2,43,44),(0x15e821780e2c2d826,43,47),(0x7ee62b8f149c9cb28,43,48),(0x51cfbe11bb5aa4266,44,46),(0xd591a6430e4e41016,44,48),(0x531fb8343ba18fb74,45,52),(0x1cb7c73a18795c1cc,46,49),(0xcbf9e7d5550258a54,47,47),(0x19a8872442ada85d6,47,50),(0x1182b9790699b57dfc,48,51),(0x3898f2d9a78e32897,48,52)]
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
theorem conclusion : AffineWireTree.Solves t1664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1664

namespace W113Vega13.C00.N1665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa83b439,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x33494ae,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,0x10ad11ba,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x7c9a4ab,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xcaa9b5b,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x1126fbc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x37cfc68,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x431c336,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1665.length) := [(41287,0,0),(83104,0,1),(83067,0,2),(82744,0,3),(82576,0,4),(82701,0,5),(83211,0,6),(82928,0,7),(83145,0,8),(82882,0,9),(82887,0,10),(82937,0,11),(82867,0,12),(0x95a7eb,0,39),(41309,1,1),(82687,1,2),(83204,1,3),(83264,1,4),(82992,1,5),(82459,1,6),(82924,1,7),(82648,1,8),(82946,1,9),(82703,1,10),(82827,1,11),(83053,1,12),(0x86f68d7,1,44),(41458,2,2),(82999,2,3),(83049,2,4),(83477,2,5),(82458,2,6),(82927,2,7),(82398,2,8),(82886,2,9),(82738,2,10),(82702,2,11),(82890,2,12),(0x64611ee8,2,36),(41513,3,3),(82884,3,4),(82733,3,5),(82579,3,6),(82876,3,7),(82831,3,8),(82982,3,9),(82753,3,10),(82843,3,11),(82953,3,12),(0x18b3e3a1,3,44),(0xdbb080,3,49),(41373,4,4),(82718,4,5),(82737,4,6),(82954,4,7),(83016,4,8),(83038,4,9),(82879,4,10),(82781,4,11),(82939,4,12),(0x29290e48,4,46),(42188,5,5),(82128,5,6),(83163,5,7),(81739,5,8),(83036,5,9),(82861,5,10),(82040,5,11),(82970,5,12),(42010,6,6),(82661,6,7),(83699,6,8),(82548,6,9),(83254,6,10),(83464,6,11),(82658,6,12),(41430,7,7),(82597,7,8),(82950,7,9),(82853,7,10),(82681,7,11),(82867,7,12),(41905,8,8),(82672,8,9),(83042,8,10),(83507,8,11),(82734,8,12),(41503,9,9),(82846,9,10),(82682,9,11),(82953,9,12),(41517,10,10),(82972,10,11),(82796,10,12),(0x3f166f65,10,45),(0xd84691b,10,46),(41740,11,11),(82788,11,12),(41422,12,12),(0x5b0e755,13,44),(0x2244d18a,13,46),(0x24600d8f,13,47),(0x35492c35,14,36),(0x4d6074,15,46),(0x1ba1bd39,21,35),(0x205939b,23,35),(0x110c88,23,40),(0x2326c3c0,24,34),(0x626d93f4,24,36),(0x4c9f258,24,46),(0x12696d96,24,47),(0x36fe2f,25,39),(0xc993bd6,25,48),(0x5cae7b5,27,35),(0x4bdfae,28,38),(0x22be1350,29,35),(0x1b0e2c7c,29,36),(0x2c0f25,29,38),(0xaeb8e7,29,39),(0x6b4dda,29,40),(0xacf0f6d,30,44),(0x1aff985,31,35),(0x1c958d0b,32,36),(0x23b0d5fd,32,46),(0x86202ef,33,46),(0x3596eab,34,38),(0x5882bd4f,34,47),(0x9e86eb24,34,50),(0x616dd8cf,35,44),(0x8d63b907,35,45),(0x318a3fe6,35,49),(0x57d92760,36,43),(0x1d1ffce4,36,44),(0x8051919a,36,48),(0x9310070a,36,49),(0x64dc3bf6,36,50),(0xa322c96,36,51),(0x23898865,37,48),(0x213b2ba,38,47),(0x1065f53,38,52),(0x74500d,39,43),(0x6fe478,39,44),(0x1f3a1d4,39,45),(0x168b51e,39,47),(0x458bc51,40,48),(0x78c76c,41,47),(0x369deaee,43,44),(0x1a1466e,43,47),(0x9c06bcb6,44,48),(0x72bd491,44,50),(0x6d69d89,44,52),(0x42bfb81,45,48),(0xca1bfed,45,49),(0x4bfcf84,45,51),(0x18dbbbda,46,47),(0x4670429e,46,49),(0x27286dc9,46,50),(0x10fe5a0b,46,51),(0x21c56e05,47,49),(0xc2f5431c,48,51),(0x3829db63,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaeb3c7,![3,-4,-3,1,3,0,0,0,-1,-1,2,0,0]),(0x3effc,![22,-26,28,-17,-21,6,16,-20,-15,-14,40,-9,20]),(0x1d4bece,![0,1,3,1,-1,-1,-2,-1,-1,-3,-2,4,-1]),(0x4298f,![4,10,31,5,-14,-14,-16,-10,-12,-27,-20,40,-11]),(0x2abc9c,![30,-40,-26,9,40,-8,6,-21,0,-11,-2,21,-18]),(0x408f6ab,![1,-2,1,-3,-2,3,4,0,0,-2,2,0,-1]),(0x47401,![12,-24,7,-30,-18,29,40,0,-5,-17,16,-3,-12]),(73061,![40,-34,-22,9,15,-4,-21,5,-3,-15,17,10,12]),(0x678cb,![26,24,10,-13,-14,-40,9,9,10,-25,-6,19,-15]),(0xedf9b,![12,-22,1,-3,-25,22,16,-13,-11,-14,40,6,10]),(0x266b254,![2,-1,-4,-2,4,3,2,0,0,-1,-1,-2,-2]),(0x1429c23,![4,0,1,0,1,-2,-2,0,-2,-3,0,0,1]),(91624,![10,-7,-17,-2,1,-40,31,-9,33,-9,5,24,-6])]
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
end W113Vega13.C00.N1665

namespace W113Vega13.C00.N1666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4c423,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,39185,0x100100121100,[.raw 2 0x37df75f 8 0x12b020132020a04]⟩,⟨2,86719,0x100100111200,[.raw 2 0x37df57f 8 0x12b020131020604]⟩,⟨2,0x3224c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x33fdc,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x23026,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13202012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1666.length) := [(30545,0,0),(61078,0,1),(61017,0,2),(61131,0,3),(61129,0,4),(61058,0,5),(61161,0,6),(61070,0,7),(61107,0,8),(61048,0,9),(61095,0,10),(61066,0,11),(60952,0,12),(0x5b25e,0,45),(30588,1,1),(61138,1,2),(61146,1,3),(61165,1,4),(60879,1,5),(60925,1,6),(60831,1,7),(61001,1,8),(60952,1,9),(61137,1,10),(61240,1,11),(61257,1,12),(30599,2,2),(61103,2,3),(61115,2,4),(60949,2,5),(60902,2,6),(60801,2,7),(60967,2,8),(60977,2,9),(61145,2,10),(61284,2,11),(61432,2,12),(0x773ade,2,36),(0x1bb39,2,45),(30497,3,3),(61039,3,4),(61014,3,5),(61020,3,6),(61080,3,7),(60999,3,8),(61113,3,9),(61093,3,10),(61134,3,11),(61255,3,12),(30496,4,4),(61013,4,5),(61007,4,6),(61070,4,7),(60988,4,8),(61042,4,9),(61082,4,10),(61163,4,11),(61256,4,12),(0x100352,4,46),(30699,5,5),(61388,5,6),(61488,5,7),(61325,5,8),(61312,5,9),(60997,5,10),(60759,5,11),(60609,5,12),(30693,6,6),(61508,6,7),(61329,6,8),(61280,6,9),(60953,6,10),(60716,6,11),(60474,6,12),(0xb1c8d,6,29),(0x622ed,6,32),(0x2aaac9,6,36),(0xa33d7,6,48),(30835,7,7),(61404,7,8),(61382,7,9),(60899,7,10),(60578,7,11),(60288,7,12),(0x2a893,7,25),(0xd6374,7,43),(0x28dcf3,7,51),(30634,8,8),(61263,8,9),(60997,8,10),(60833,8,11),(60666,8,12),(30601,9,9),(60991,9,10),(60840,9,11),(60652,9,12),(30555,10,10),(61201,10,11),(61282,10,12),(30715,11,11),(61701,11,12),(31046,12,12),(62746,13,45),(0x91598,13,46),(0x38dd8,13,47),(0x194996,14,35),(0x75274,14,45),(0x42e67,15,51),(0x44333,16,47),(0x850ab,21,35),(16495,21,45),(37493,23,29),(29825,24,29),(0x2657a,24,31),(0x5625e,24,35),(0x1ae8b,24,36),(0x3a6e2,24,51),(82244,25,25),(31966,25,29),(91071,25,45),(0x436cf,25,51),(0x8c155,27,35),(0x18744,27,45),(33683,27,51),(2749,29,38),(395,29,39),(0x502b3,29,44),(0x30e76,29,45),(0x345ee,29,46),(0x21558,29,47),(0x52622,30,50),(0x1b787,30,51),(21113,31,38),(2772,32,32),(0x145bc5,32,35),(810,32,39),(26679,32,42),(0x6cfa7,32,45),(0x970f4,32,46),(0xf06af,34,47),(0x206eb7,34,50),(2583,35,38),(52416,35,40),(0x1087a8,35,44),(0x199ecb,35,45),(0x2810c7,35,48),(0x14f784,35,49),(0x245dc1,35,51),(91647,36,43),(66834,36,44),(0x2a00f8,36,45),(0x292f3,36,48),(0x76fce,36,50),(71232,38,51),(13323,39,43),(55828,39,49),(10252,39,51),(13219,40,48),(15982,42,51),(0x9f6b6,43,46),(0x2285c9,43,51),(0x6488c,44,44),(0x136b71,44,48),(0xf1cd6,45,49),(0x110044,46,47),(0xbbcd2,46,48),(0x1c5a3e,46,49),(0x1483e1,46,50),(0x81d9d,47,47),(0x6576b,47,49),(0x113deb,48,48),(0x141de2,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32415,![2,-3,3,-1,-3,1,3,-4,1,1,0,-1,1]),(214,![2,-10,-13,-4,-5,20,23,31,17,16,-8,-24,-40]),(0x2aaec,![4,-3,-2,0,2,0,0,1,-2,-2,1,1,0]),(0x20197,![1,1,-3,-2,2,-1,0,-2,1,3,2,-4,2])]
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
theorem conclusion : AffineWireTree.Solves t1666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1666

namespace W113Vega13.C00.N1667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x189ff49a54b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xd07f384ad44,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0xec0d609bea4,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x4460661ea62,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x454f1af3a2a,0x210100101100,[.raw 2 0x3ddf75f 17 0x132020a2e052b022102190218040d0f0d]⟩,⟨2,0x2d9d59ee042,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0x2243e56932e,0x1201011010011,[.raw 2 0x1f75df5 17 0xa2e052b022102190218040d0f0d013202]⟩,⟨2,0x1ce77672abc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x449d9904c74,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1667.length) := [(0x1404334680fe8,2,36),(0x55feccad42d0,3,13),(0xc9092b9e5b58,6,6),(0x184854d79768,6,21),(0x11fe51720400,6,36),(0x3303a9ad2fde,6,49),(0x5c219239c0,7,29),(0x6059a9d857d0,7,50),(0x274a3d88dd0,13,29),(0x2e2684cc5104,13,46),(0x1912624ae7a4,13,47),(0x3980dd9c2c4,14,46),(0x2bb1b8991bba,14,48),(0xd761c615af4,16,47),(0xf37003bec0,17,25),(0x396ff4ffd88,20,24),(0x10cd61484e34,21,49),(0x38052b94e38,23,25),(0xbe27c099240,23,35),(0xfd10e7b6760,23,43),(0x37cd4ce960a,23,49),(0x131128a5a40,24,24),(0x3c4fda771a8,24,25),(0xd8d913ec2c8,24,29),(0x6e4f5ed82ae0,24,36),(0x10228c1e9d4,24,40),(0x583310a12c0,24,44),(0x37f5c723f010,24,47),(0x7f22d252890,25,25),(0x437b609d6c8,25,28),(0x170f094aa30,25,29),(0x1dddfd397290,25,32),(0x96c93f53ad0,25,43),(0xc85a6661290,25,46),(0x3889b62c0024,25,48),(0x5020478c016,26,50),(0x131f1161d80,29,32),(0x21ed67541cc8,29,47),(0x126d1d3ec0,31,31),(0x21f24fc0c0,31,39),(0x181addbd582,31,46),(0x46fbdcc8c8e,31,49),(0x298fc5dd288,32,36),(0x2bb2a2be03b8,32,46),(0x2d7e02ebab42,32,48),(0x75db06381be6,32,50),(0x3591eab28278,33,36),(0x677b611ce4,33,39),(0x8688ff8c1ea,33,46),(0x3aac2b03c1b0,35,35),(0x2c325ae78fc,35,40),(0x665476bdc924,35,44),(0x673acaab5984,35,45),(0xd5f358d63c0c,35,46),(0x475a6bd45f00,35,48),(0xfead679b6b12,35,49),(0x11de0da9f00e,35,50),(0x22a2d171874,39,43),(0x1e6d061cc32,39,47),(0x366076b856,40,43),(0x96550fa140,40,45),(0xb26a1f472c,40,48),(0x35ab270ccbe8,43,44),(0x45274c5c6855,43,46),(0x3a26c8a9f492,43,47),(0x7329f6c830,44,45),(0x1f252a09b4d8,44,46),(0x6f45fea4c910,44,48),(0x1f35318ac516,44,49),(0xd98fccaf033,45,46),(0x6954828d60e0,45,48),(0x1cdaa97abcc3,45,49),(0x6f28bf912bd7,46,49),(0x462677915788,47,47),(0x25c9c1475d0f,47,49),(0x14e493924032,47,50),(0x3a869140859c,48,48),(0x7203448311c,48,50),(0x3c21b399bf81,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1667

namespace W113Vega13.C00.N1670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x108b3e3aa6cf4680504,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x73536b49538e7bc87c,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x4620fe634e921c0ea4,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205321422021d02180415020e0f0d]⟩,⟨2,0x2569b843f0c733974c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0xc56aae01cf97b4acc,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5321422021d02180415020e0f0d013102]⟩,⟨2,0x519c06261a5b437f8,0x100101011002,[.raw 2 0x37ddd7f 17 0x1330205321422021d02180415020e0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1670.length) := [(0xcae8c3ca1d176a1b4,4,40),(0x42d4d41513ec28b878,13,29),(0x6f0eb00f611b3fb68,13,40),(0x13616ff832c422a46c8,13,46),(0x10ef1b8ef77e1543384,13,47),(0x1c72b9854b67239227c,13,49),(0x5d4a3c5f0953d1442c,13,50),(0x10218f6f732da645f34,13,51),(0x2c9af27cc24f2e0de50,14,35),(0x126c277c6b4312368,14,40),(0xac83ba47d30f8f9e8,14,45),(0x7d15b1271a2fac5e4,14,51),(0x471dde7e9aa222e6c,15,29),(0x64d4cf57ff72f48486,15,50),(0x5cd6f6bb4097507c34,16,29),(0xd8675580915cd9c124,16,47),(0xbd1f9396bf6b22ad76,16,50),(0xbf30b5adef0f0bc960,20,24),(0x2bf32f97b8a65b488,20,29),(0x1d6180ae115cf1554a8,20,43),(0x97f10700ba5133c24,20,44),(0xf2bb68adb70c0f7d18,21,36),(0x2225acb931150fc90,21,42),(0x2d3da89ecf4e2937c0,21,44),(0x4c1653cf17bddd72be,21,45),(0x80e2f732331c0313e4,22,29),(0x1c22d2e9cba6abe858,24,25),(0x15a2ee456f2d3db3a40,24,34),(0xec828c58144642d548,24,36),(0x7320dfa1b7521f358,24,40),(0x6749423ffdf9f6864,24,41),(0x46570f487d20adc4dc,24,46),(0x16356a4f48461de3e6c,24,49),(0x67d9406ac117e98940,25,29),(0xa3a6e7b3ca24adf410,25,34),(0x13416a9d876b32489f0,25,36),(0x3bbd3443057857288,25,40),(0x2b49cbb8c341e8898,25,41),(0x1522be377f335009e4,25,44),(0x1174013c3b698bb320c,25,49),(0x63c2d5b4441f95a04c,25,51),(0x203718069d67ece01c,26,29),(0x26c959f897103b5c60,26,34),(0x303cdfdd80aaf3cdca,26,50),(0x1a31d5c3952501c8f0,27,36),(0x231aa18f61ac3bb9ac,28,50),(0x103909aa0711a35e70,29,30),(0x4197237abdee59c324,29,32),(0x85f925a51991544f2,29,40),(0x3bdfee289970206dc,29,41),(0x1399aca9ecaf156d5ce,29,49),(0x1ceaea619e1ddb9e58,30,49),(0x1334fd68d4e1776d3e,30,50),(0xb2245d22b4bcc9b3d8,32,34),(0x3655f71f0c91b450e70,32,36),(0xf8bb8742aee00ae4c,32,39),(0xf3b435e092c7a2dc4,32,40),(0xbda4a00b64a73ff94,32,42),(0xdc22fdaf4466a81e0,32,46),(0x1a5d46437bed7c5c1ac,32,51),(0x2e503457101e3112a5c,34,43),(0x808e5dba74e8298b8a,34,50),(0x4ad5dcae51f3a317ea0,35,35),(0x6104ce63d1039499b0,35,40),(0x55b895a83c6e7ec06,35,45),(0x39a74ada8a05a1b0b1c,35,50),(0x74a3183b315547198,36,44),(0x9dddf7f3d8d540331c,36,51),(0x11a4e251e9c63c156e,38,46),(0x81749e5a7b217bbc,39,43),(0x315aab8073e5ed2b3,40,45),(0x177c6711af17c15f66,40,50),(0x18f785c4195747da9a,41,50),(0x472eb54b91dda3418,42,44),(0x141d2585313d2e6ea,42,45),(0xb7cbbbdcc458cadee,42,51),(0x23c49f0d02c033cd764,43,46),(0x52cbb009ddc162637e8,43,49),(0x1846d06df716fa7ac1,44,45),(0x3bfc0ebeebc8c794332,44,51),(0x1846d06df716fa7ac1,45,45),(0x3429ec66ff3418c1e9c,45,51),(0x7b27b63e5c99f07b42,47,47),(0xd060079aab7b2c345a,47,49),(0x1681c3a50c8b1734337,47,50),(0x1350eed8f6ebd362250,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1670

namespace W113Vega13.C00.N1671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6829dde6e3528258e1f98,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012e06]⟩,⟨2,0x10bb23b7f014a32477df8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201330130012e06]⟩,⟨2,0x2465b048562c098c688b8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x315b32524f52547e590a8,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x1365cab0b91defe1eba40,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205321422021d02180415020e0f0d]⟩,⟨2,0xf0da14b6e15e83b077c8,0x1011010002111,[.raw 2 0x1d77fd5 8 0x132020904013102]⟩,⟨2,0xb7bb348b4e77b565730,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012e06012c02]⟩,⟨2,0xc1e3400fc5d0cdd560e8,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1671.length) := [(0x21cd1456b69707478efc60,2,34),(0x518add1e9beecf8a87cdc0,2,36),(0x596613da67bb9e4343a0,2,40),(0x24c2b513176afc02253f20,6,36),(0x1816d7e65201d54d64bf0,6,45),(0xe591a8574e026be938aa0,7,29),(0x4105f3423747b46780860,7,47),(0xd0289953957276fbe5d8e,7,49),(0x8575d555d7dd01f83fcc0,9,36),(0xf577c218cb6c5f8855a83,9,46),(0x43bce2076d8beef50d940,9,51),(0x17d736aa3a7341cab980,13,22),(0x5720933c10175ea7f9a0,13,23),(0x2c3f7eaac6e6a21292d0,13,25),(0xb1cf429cdc8c7d3a0240,13,29),(0x9a5db75695bc6d8fc251f,13,46),(0x671910c061d11d468f1f0,13,47),(0x11534f0758c327ad774b82,13,49),(0xa95c43bd1f758e2fb12f2,13,50),(0x2195690ebb2259caffcf0,14,45),(0x6b28cf55312afb2c1121a,14,46),(0x78a2282d966fc1fdbdc0,15,25),(0x65c669f9cd2ebd55f1d80,20,24),(0x10a7a0388aa92ca615710,20,29),(0x8f3130457b0a2b9e911d8,20,43),(0x15f6f945e206e7c4ae160,21,45),(0x2184f8fe1939e035fef28,22,43),(0x19f636e36a00e1d4e2fb8,22,50),(0xd810a9ee8ba495af93c0,24,29),(0xad6802eccfc6f5217b680,24,34),(0xb68a419c5563d2b810320,24,36),(0x12c75da316f8d84f6f631b,24,46),(0x213f435e410c848b8c7d0,24,47),(0x11d52944e49a188ee95f00,24,49),(0x1999860d2309d79167350,25,29),(0x32cc8fb66161a887d45c0,25,34),(0x4a3d967914eafece08c0,25,40),(0x6b4b8b5476d6a52c7bdd0,25,44),(0x271362dfe49c2bc98d250,25,49),(0x1f978dd2d17c65caee5d0,25,51),(0xb46c1604f5c35dda5127,26,46),(0x43da9dafc1986c0cc496c,26,50),(0x1e03aaf90ad6046ca3888,27,49),(0x21e2a7fd9276fdf9e0416,27,50),(0x140a882338c6cf90a510,29,40),(0x4d83687a4954e3dd9a28,29,41),(0x471dab2d2487bc5902293,29,46),(0x613c991ff3d8afa79f658,29,47),(0x34e866b33a20f8b3fae5e,29,49),(0x2683848039b0bcb2b3da,29,50),(0x4acf4a9269615ceb8c1e0,29,51),(0x38776053d0c5ab5552274,30,50),(0x4976c6f4da14a91619512,31,49),(0x98e090d4840d3c5b61c0,32,40),(0x7a0082faec4474985a90,32,42),(0x139586a4e5d1e5cbedb6f,32,46),(0x105fecdad1015ac27a32e,32,49),(0x70aea76fde5164fcd2862,34,50),(0x3f55cf3fe81cb11edd040,35,35),(0xec8cff8cc28475fcec80,35,40),(0xb8c9cd3255e13a872820,35,42),(0x6824f1c94e5e9d2c14a50,35,45),(0x370f3cfd2787c219451072,35,46),(0x89beea0a5e345b0e82f80,35,48),(0x26591eda1fea08be6470,39,43),(0x7f23c452a6f8889c9b13,39,50),(0x4b996fc39b90c48927dc,40,43),(0xc736085af0109c5411ba,40,50),(0x5e9c1729e508765e5d22,41,50),(0x2613d33eb3854da025d010,43,49),(0xb5bdf863f22c13cc2e134,43,50),(0x5f4fa4a452a4490572848,44,45),(0x456c7bc9a8633b2a8ff08,45,46),(0x4b8c56f023da033f609af,45,50),(0x2ee9f06ca5b122cc2bf64,45,51),(0x79657528c73c788e13ec,46,48),(0x29612f1d4fcdb99aaf74fc,47,51),(0x2cc077dd357a362f66240,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x16a2ac5131237ad01df50,![4,-4,-2,-1,3,0,-3,3,1,2,0,-2,0]),(0x887a704eee2ebab0e020,![1,-3,-4,0,3,1,-1,3,-3,3,3,-1,2]),(0x4119ebccd677c5740a0,![3,-2,4,24,-1,-16,16,-14,22,-40,-17,12,-4]),(0x33f15564acc84119ab0,![1,-13,6,-18,-6,8,40,18,3,-16,22,-18,-7]),(0x1dc813bdea5b0c81390,![7,-5,-28,-14,-1,6,0,31,-31,40,7,3,19])]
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
theorem conclusion : AffineWireTree.Solves t1671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1671

namespace W113Vega13.C00.N1675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2100600b73d8f4cb7a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x151497347fccc83692,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x126746f07946431d8e,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x15b7b32bd5325fd4e,0x2110101010001,[.raw 2 0x35dddfd 12 0x1350130012e020a08012f02]⟩,⟨2,0x683bfc95abd1bb2ac,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205350a22021b04160215020d0f0d]⟩,⟨2,0x97c3ee4bfe3a3aeac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1675.length) := [(0x1bde7924a354323a824,2,36),(0x714963eea6063f16,2,39),(0x3e71dc8f176c5ce4ba,2,49),(0x62d66e70f17aa039d8,3,45),(0x1bde7924a354323a824,4,36),(0x6868b1848ee49208e,4,39),(0x18ee981bb3d0a4f30,4,40),(0xdb636aaa1e0cafc610,4,46),(0xab221df76445bec670,4,49),(0x50d18bfbe53a74d866,4,52),(0x93f2a494e2f6d4e6d2,7,52),(0x40b90c105f41f34c4,10,31),(0x25ca43edb748c7238,13,13),(0x22affb78e1ba17c54,13,14),(0xb9a16b6012df8def0,13,22),(0x12d4d7a8f3139eba24,13,25),(0x189a4fe1a527634baa,13,45),(0x26e875921055d1ae4e,13,46),(0x2b18e5a93e3213cab6,13,47),(0x126fa43b0d05dcfa64,13,51),(0x8f4ad9d42105c1ad0,13,52),(0x58558ec4b2896be58,14,31),(0x4220f28fd9d7ac646c,14,35),(0x562923d9b40543266,14,48),(0x4a68eb3c6c5cef76,15,52),(0x5c1f9d8f73a349826,16,47),(0x11a302d2f1ddc543d4,20,24),(0x2febb262770b721818,21,35),(0xc9689f5b3f95d0a8c,21,45),(0x156743d72b268d0eda,21,48),(0x3ac629214ee3de4b8,21,51),(0x60a2829c7cc5a7eae,22,45),(0x283b91e7ce76abce04,22,53),(0x203cfbaedefb2c36c,24,25),(0x7850270e38a9fa160,24,29),(0x1e91cf61249f4f94cc,24,34),(0x228e040911d265ebf8,24,36),(0x2139cd9677a9daf39c,24,49),(0x12c05565e7ee7afb34,25,29),(0x5f8cc34fed1e42ddc,25,32),(0x1c1431cbec663112,25,38),(0x94f7c09a715d586f4,25,45),(0x245dbc157ff02a21a,25,51),(0xefd1efe900c96f274,25,52),(0x3cf3159d4d872670c,25,53),(0x30b082b5fe2b83ae8,28,35),(0x193d4845b536324158,29,32),(0x30d39dfde635f5a51c,29,47),(0xd7deea763b8a9b7c,29,51),(0x22300fa24f11bed48,31,32),(0xee1c8a5af45c97e,31,38),(0xd9fe771c4b46a5c50,31,45),(0x2dfa6a4fda0165d52,31,52),(0x5205e6a66db8b81504,32,35),(0x813d7187e9f1b381a0,32,36),(0xc3a199733df147a6,32,39),(0xf3b3d1282ead918e,32,40),(0x1e9cb57a35300e31f2,32,46),(0x199f4b4e6154877550,32,51),(0x137c10c2cda252062,32,52),(0x5ac247a410a2a7de4,33,36),(0x269190eba142ecbe,33,39),(0xa0e051853201e6680c,34,47),(0x1a8d20ecc4b7d5b02,35,38),(0x27e5988f1261bd5f8,35,40),(0x99d8bd51f982c0f92e,35,45),(0xb9feec85750cd81f56,35,48),(0x8261fc9167554120a6,35,52),(0x17138ba60b3e8b8d0,41,51),(0xae4f7cf09281b66ff,44,45),(0x1bca9d6b5c655acb1,44,52),(0x5e20a9d52a6fb648e1,45,48),(0x8b9b1a474e84d4a6a6,47,47),(0x228213985341e9dffb,48,48),(0x25231fbe8e83341f24,48,51),(0x3606bbea13eb011c97,51,51),(0x29340867816b546dac,51,52),(0x66b09a0dabbd8807c0,51,53),(0x86e47ac3c52dd63a7,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3abecb6b5f2b5395c,![0,0,3,-1,-2,2,0,-4,-1,-2,-1,1,-2]),(0x596cc0fbf3d18f604,![4,0,-4,-1,3,-2,1,-2,-1,0,4,1,0]),(0x5e4bbf75f0c566504,![2,-4,1,-3,-1,2,4,0,1,0,1,-2,0]),(0x325e0797ae91e4114,![0,2,-1,-2,4,2,-2,4,3,-3,0,-3,-3])]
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
theorem conclusion : AffineWireTree.Solves t1675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1675

namespace W113Vega13.C00.N1677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x3037fa43c7ac,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x18323edb237a,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x1805bb68a432,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x7c6dfc41f54,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xb95505d0510,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1677.length) := [(0x126a15ead74c,1,24),(0x12a82389ad54,2,16),(0x2d1fe2ba0b9d4,2,36),(0x2c1769ce804,2,39),(0x3f9b9f5418dc,2,49),(0x117f127ea3e8c,4,36),(0xed73f032f3c8,4,46),(0x539c03158b8,4,49),(0x157294f36f44a,4,54),(0x4e04854592,7,52),(0x4048909721ec,10,31),(0xdb0a01cd2bc,10,51),(0xf48e61fde50,13,13),(0x92b9964bbe8,13,14),(0xc541575dbd4,13,22),(0x10e12ba178cc,13,25),(0xf2a66f7a4dc,13,47),(0x3f2018205eaa,13,51),(0x1f4d098aca4e,13,52),(0x81031b8058a,13,53),(0x35ea7a1206c,14,14),(0x2992f59a9d0,14,21),(0xd1069bdf820,14,22),(0x25d9ddcd948,14,31),(0x354541c1eae2,14,47),(0xdcd885a3904,14,53),(0x247564c7d564,15,35),(0x1e169c54610,21,21),(0x9bff8b5e138,21,25),(0x1e501f274f44,21,32),(0x21653e3da210,21,35),(0x120db72b13cc,21,51),(0x12e942acfccc,22,35),(0xafd6144505c,22,44),(0x1af5a007fdd0,24,29),(0x8c54a6eb9344,24,36),(0x625286524852,24,47),(0xb08f931da32,24,49),(0x2fa58c6c5258,24,54),(0xbae31c9cf4,25,25),(0x26b8604248c8,25,29),(0x10d11816c976,25,44),(0x34a5927bddd0,25,45),(0xccc2b53ea54,25,48),(0x2617e9dbe6c0,25,51),(0x19036cece590,25,52),(0x607e084e79ec,26,35),(0x458abbf21b34,26,36),(0xbebe2a0dd0c,28,35),(0x292c6b888318,29,32),(0x5373fbc81ee2,29,47),(0xfa89fb39690,31,45),(0x19d48b96bab2,31,52),(0xfdc42b10570,32,35),(0x8008db9adb84,32,36),(0x8cc6e18bce2,32,45),(0x103d38a4f8,32,50),(0x68d4c9989610,32,51),(0xba2da3a4b7e,32,52),(0xcdaeccebafc,32,54),(0x6b91b62ed70,33,34),(0x133ef3d90c0c,33,36),(0x55159cab2c8,33,43),(0xfd0290a240,33,45),(0x142ed1c9410e,33,50),(0x4f85f49dc910,34,47),(0xda4b1283908,35,38),(0x696e9daa40e,35,40),(0x2ec6b4d892,35,42),(0xe4c27a12530,43,47),(0x950e2421175,44,45),(0x63b263cdbb02,44,48),(0x11c5a5d0c7ae,44,51),(0x20f3d8fb80cd,44,52),(0x7fae5febaa9,44,53),(0x9c8156e8de19,45,48),(0x84c1d72eefa0,47,47),(0x169a5b53df89,48,51),(0xe90fe395cdb,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33bef1e0068,![4,1,1,1,1,-2,-2,-3,-2,-2,-3,3,-1]),(0x6dd7528f560,![1,2,-3,-3,1,-1,1,3,-1,4,-3,-3,3]),(0x15d233b3f4dc,![3,-4,0,-1,-1,0,1,-1,0,1,0,0,0]),(0x4f10cd32b40,![3,3,2,-2,-2,-3,3,0,-3,-1,1,4,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1677

namespace W113Vega13.C00.N1678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x58a4992ea7351e61924,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2ac6383200473c56b40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x2e08b70899778351944,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0xd5eaee143d7639f0dc,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012f020a04]⟩,⟨2,0x190a42949a2e2291af8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x72dd1f524009f84bbc,0x1001000111002,[.raw 2 0x1f7f57f 19 0x134020536052d1424021e041b0219020e140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1678.length) := [(0xdd0f00bb13ecc7ce82c,4,49),(0x2c759dea7dfa927bac,10,39),(0x2094e57743d34d1caa4,13,13),(0x146ed1b54b1c66a1318,13,25),(0x155723fcf3529d8f654,13,52),(0x5a798b6ae0aa0a50820,13,53),(0x646cc7ff2d7823d09c,14,14),(0x31942a580b6b20ad654,14,45),(0xe2d2d540216732a0c4,14,52),(0xc3490836154591870c8,15,36),(0x103558d488aa2397e64,15,52),(0x605aa65ea45140ec8d8,15,53),(0x8d0ce1ca7551757f314,16,47),(0x487a0c3ba59f0e1da80,20,24),(0x1b5e44f577551700288,20,29),(0x15cf5fa226367cd5b24,21,21),(0xdad8404e4cce549590,21,32),(0x50254d8a1ba71d54a74,21,45),(0x110606a929d9478f44c,21,50),(0x4f2323e4aa44bf8b370,21,51),(0x94cd930612a69ce104,22,50),(0x617411ad2d2eddaec4,22,52),(0x615b7b4e51a674f5f80,24,34),(0xe31492a84d7ff2089b0,24,36),(0x22e4a4a2003c834e18,24,41),(0x1f04f486936e41af140,24,46),(0xc3ae4375d562bb33c74,24,49),(0x1e75f88eb7c4ed3dca4,24,50),(0x621954f7b549808fe4,25,25),(0x162abdc00ff41eda738,25,29),(0x66f0faa17f01446f168,25,36),(0x1754d1c37557ae9d8,25,40),(0x7b26af5d1af59b337c,25,49),(0x347f9e2075641895218,25,51),(0x3f1cae7c967dbcbec10,26,34),(0x38d1d6f08746624ccdc,26,49),(0x2bbaf6b1fd44b35894c,26,52),(0x17dd2451c8ea04cedc,27,50),(0x26b8e557a69f17a644,28,52),(0x214e974340f92f6ce88,29,30),(0x142ad862731c4b0ac18,29,34),(0xb9695cfe50ab4b5b34,29,43),(0x24abd3afda592de14b0,29,44),(0x2280edb17f2f047c9bc,29,47),(0x653831eb634db7e603c,29,49),(0x1640eabb0f7dc3e4ff0,30,49),(0xa85c104dc2dff488aa0,32,35),(0x1031fafd6bf76a452718,32,36),(0x6054446840e2252ee4,32,42),(0x243d47ee1da28c2ea98,32,45),(0x2a857d0c01307c52a80,32,48),(0x1bf8d5fcafbac187c68,32,51),(0xc62e2fc7f81337b700,32,53),(0x26ffd5c6c9a8e0418c8,33,36),(0x189d28b456da053b240,33,49),(0x33768de626f90dc7a60,34,43),(0x2733deb8b2b93069c10,34,47),(0x12d087aed56576ab534,35,40),(0x97a87e47e542cf4ee0,35,52),(0xa974b267b55d1cb2f68,36,44),(0x61c644c5edc92a36948,36,51),(0x2afaa86036125ca2371c,36,54),(0x3ce6b6196527d648a,38,39),(0x6779a100af85e075c4,38,46),(0x6040e68cf289ea2c0a,38,52),(0x1a6b6dd11186b01d16,38,53),(0x7e9cb9233dc2349316,39,44),(0x2a18111305cccc8242,39,47),(0xd7db92e6e264a5bc56,39,54),(0xca4beef94b38f7528e,40,44),(0x26097b8391f06b2ac,40,48),(0x55f3aba2bc2666a0fe,40,51),(0xa08f815b37dce30e6,41,44),(0x26ef095bc1bc5fc698,41,52),(0x2178859f8a675d102e,42,51),(0x2beaa5e711e16a70fc,42,54),(0x1779ea1a0e110365d8,45,50),(0x7c4ea7f427126bfd262,45,51),(0xeecf4f49fd3946338e0,46,54),(0x7f0f532d42d3f9209a8,47,47),(0x72616f29a5b307e33fb,48,48),(0x56b445bc077f66b86ce,48,49),(0x7f56f3a616608e0dc3f,51,51),(0x15554905e8432b98a2aa,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1678

namespace W113Vega13.C00.N1680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1596e3c53d9f175b6,0x101001010021,[.raw 2 0x377ddfd 10 0x13502012f0224020a06]⟩,⟨2,0xbf6c1c8164f3b97e,0x111001010021,[.raw 2 0x357ddfd 10 0x135020a04012f022404]⟩,⟨2,0x2d8348880cf83e40a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x1b284d94a85da2348,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x13ec9d3f281bda35c,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012f020a04]⟩,⟨2,0xd1b50ecadedaba8a,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x26ff5ee89c161a3fe,0x110101010021,[.raw 2 0x35dddfd 10 0x1350224020a06012f02]⟩,⟨2,0xc4b6e44c0e0a3df8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x82e11f59794ac3f0,0x1000110101120,[.raw 2 0x1fd775f 10 0x12f0224040135020a04]⟩,⟨2,0x23432f154ad17aa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1680.length) := [(0x4aa8b01c8bd62efa,3,42),(0x1f639f8693d0ec92,7,42),(0x1fd0b325ebf65c318,10,39),(0xd8473abf19a2861c,10,40),(0xcc597c070db79182,10,41),(0x1452a2a7ff91cabd8,13,13),(0xa0bd9c39edafe6ce,13,44),(0x4ed687ba42cfc7cda,13,46),(0x1208f32eeddab6788,14,14),(0x178a9974ece734894,14,22),(0xaf2c8b812d495028,14,31),(0x2019c5e112cb84936,14,51),(0x387f4c0468bf6ba78,15,35),(0x2a9c20a812d0f9de,15,45),(0x5ea7695b41ba7e92a,15,51),(0x11b83e4ec87a4a8dc,16,35),(0x114363679d8e105ea,16,47),(0xd4b097ef260f6364,19,44),(0x19cc34f943b1c444c,20,24),(0xd1d0120132a76b78,21,21),(0x7016e25f288efc4c,21,45),(0x20c882d02fea28cac,21,51),(0xd9c5ad52369d45a,22,38),(0x2ed223ac791a7da,22,40),(0x347e4b4bdf04eed22,23,53),(0x62768da829007e30,24,25),(0x12a8ece3abb4afa8c,24,29),(0x102ed4f8421fb834,24,39),(0x1f5d278d6e93ce68,24,41),(0x1d52fc4afd48af6ca,24,49),(0x157801505fe71f40c,24,50),(0x6104c4cc1297d728,25,27),(0x101999f158f9bef8,25,28),(0xd1459d63d9d3943c,25,29),(0x1877a89f3027cd8c,25,38),(0x3eadeffe4a1874a8,25,40),(0x1c70d6b4be8e48a3e,25,45),(0x3eecdef27b13e9170,25,50),(0x68a26602ed8e22bc4,25,51),(0xfb85bd4c7d99d5528,26,35),(0x6c8c122d8f471f108,26,36),(0xd4b097ef260f6364,26,44),(0x19609779a3880225e,26,46),(0x1120bdd13f80c5c62,26,51),(0xe9882e2599d62e78,28,32),(0x1d8519eae174c68c,29,32),(0x1efedbe1198b23710,29,52),(0x29a023558abf0a096,30,44),(0x1c5519d6985e13d32,30,45),(0x1603fb9c104b3b738,31,35),(0x1867e9215846038,31,38),(0x768cd9188564de8,31,42),(0x139c27b97a73ce95e,31,43),(0x1aa0bca6095459990,32,36),(0x20b1a9c1893a7acc,32,41),(0x455fd73c9743c5ee,32,42),(0x1107f50a36e6cc90e,32,49),(0x230dd8ecce727c790,32,51),(0x3a292961b70b5c3e,33,49),(0xc1d34e16a84f3f2a4,33,51),(0x82f6e1641d2abb6,35,40),(0x8296d0fc00425b1c,35,42),(0x4b70da8c4a6bdba0,38,44),(0x2b2ca84fefd2a78c,38,45),(0x106030af416df8c9c,38,51),(0x3f470f59ff62bf58,39,44),(0x14e3b41d8d09ee47,39,45),(0xcc601ff68c6b05dd,39,47),(0x742c472fbe24011e,39,52),(0x868bc5e9e49a0415,40,44),(0x6f31807421f315d1,40,45),(0x1e895f4696da0e42,40,52),(0x82ac712cbe3c6780,41,44),(0x7978018b4e835168,41,48),(0x9282fa5a6a611208,41,52),(0x9ed817bc1114f32d,41,53),(0xba27f957885c2739,42,44),(0x2db17ecee3933842,42,48),(0xb56c858e1081574,42,51),(0x681ea18f6e6e6db2,42,52)]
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
theorem conclusion : AffineWireTree.Solves t1680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1680

namespace W113Vega13.C00.N1682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x49814ad3db05344e8,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x2e75d9f5c24166738,0x1010210101100,[.raw 2 0x1df775f 21 0x135020533052f052e052c052b061d021b02190f11]⟩,⟨2,0x546b251e3b2569c5c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x46a7ff1134e5345f8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x4303a1acc66368e74,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x14e74450f1a5f04b4,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012f020a04]⟩,⟨2,0x1f86b449bf424789e,0x101201010011,[.raw 2 0x377ddf5 21 0x533052f052e052c052b061d021b02190f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1682.length) := [(0x33c7ea93c9b5c77bc,13,13),(0x3e90c58f42abbc0fc,13,22),(0x120477d8a27e9c8b0,13,46),(0x11f37c69b51517f42,13,47),(0x2eaa6bc713f2d642c,13,48),(0x473131cd97a693ac0,13,51),(0x54d36355d7ee56fc0,13,53),(0x51b25aa3d86fa0f0,14,14),(0x5db38aa54f446048,14,21),(0xc670b8df2947a0e0,14,22),(0xa25000b828386828,14,31),(0x76a18b42e5b09be5c,14,46),(0x5fc3d221511320eec,14,51),(0xc4404cb9dea1377d6,15,51),(0x82c106316f97ec022,16,47),(0xd910333590945df8,16,52),(0x57bcece46794d6f60,16,54),(0x3f36ca7e852b651a2,19,44),(0x9b903d45874a64f8,20,24),(0x1b4effba1a72378dc,20,29),(0x5af39743a28ace13e,20,52),(0x2471359cd96610f84,20,54),(0x22b4305fcae3022f4,21,21),(0x523da92ee89ba8964,21,29),(0x39f5cf1dcfa5b6ab0,21,32),(0x5843a8635db794176,21,45),(0x184405aa249c7fcca,21,51),(0x416fcc97cbe6724,22,38),(0xfa17bb83fe895c88,22,43),(0x2edcf78d16b26fe10,22,50),(0x383f76f546f377150,22,52),(0x5e953a73cf5efa166,23,44),(0x1974a2ab62a6e71aa,23,45),(0x102ee44d00f5a6e60,24,25),(0xbde389be35770a5f0,24,34),(0x163035a9e89065998,24,53),(0x113c65d8c5e206b54,25,25),(0xc5fbda71c1e15d0,25,40),(0x1064ceb01b3efeebe,25,45),(0x2e9c98ef46253a502,25,50),(0x16de410c686064dfe2,25,51),(0xe16a47f9b1c261d26,25,54),(0xe1c29e5a79f366c8c,26,34),(0x8d99e17e96d9c4980,26,35),(0x3eb01b8945111478c,26,51),(0x288f7f7b3ab801cc0,29,29),(0x6d767eec3cc8ad24,29,30),(0x1a4db601019544de,29,39),(0x1b10cc2d367f47cdc4,29,47),(0xa25241ead194cb278,29,49),(0x10e5e4f44c3b8205da,29,50),(0x938323dc6cd4d14d6,29,51),(0x6713bda977bdfc76c,30,44),(0x156f97b4cfd37262c,31,45),(0x60dda69375b40e66c,32,34),(0xbd96752da533dabb8,32,35),(0x18e7af1c8276b41ad0,32,36),(0x14c79fa392093446,32,42),(0x80703dc63e06ccbd0,32,45),(0x1c86a461e6877ae506,32,51),(0x8579580e0718691b6,33,46),(0x737b2be51faaa271e,33,51),(0x127ad584daa930afc,35,38),(0xb8a09c288b0cb07a,35,40),(0x386262a561ee85e5a,35,42),(0x108a37eddabf94e67,38,53),(0xc09aa396d7d6061b,39,44),(0x1152a5b7d913c3ad9,39,52),(0x23431963391447646,39,54),(0x1af21a4fc8ae472,40,45),(0xb8721833f7052167,40,51),(0x76aca91b4a78e824,40,54),(0x125d9b72803650b86,41,52),(0x3d8ff4fc0d45db4c,41,54),(0x114dba1da2cea5458,42,44),(0x15df281adaea90df0,42,51),(0x92c7e6e3941e176e,42,52),(0x117847e8cea08deeeb,43,47),(0x2d684f2bbaa3a2ba2,44,44),(0xa9157b9c3a39b69,45,45),(0x5510c9bf4db36b018,45,48),(0xa5f09e4302c19b3e3,45,51),(0x15a7c3775194d316a6,47,47),(0x2be9eb9ff62b10ad7,48,48),(0x146172394c2f40a83e,49,54)]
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
theorem conclusion : AffineWireTree.Solves t1682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1682

namespace W113Vega13.C00.N1683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xb4a47363fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x13acdd17a8c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x3cc4ee5db2,0x110101010021,[.raw 2 0x35dddfd 8 0x136020404012f02]⟩,⟨2,0x4d65cbfe82,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x15caa48d48,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0xa2eb2d9dc4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020136020404]⟩,⟨2,0xea37802b8c,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x99a4cae034,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1683.length) := [(0x6750c5f47e,2,39),(0x7fd9b89204c,2,54),(0x6627695d6,3,38),(0x1115d2a7aa0,4,16),(0x1d13bb3926,4,39),(0x16b96301242,4,54),(0x1eedacbe664,6,22),(0x10c2006ae0,10,40),(0x146539b9138,13,13),(0x6e91fec298,13,22),(0x1b561dd910,13,29),(0x29271fc2262,13,47),(0x1a62175d960,13,51),(0x837f4ea914,13,54),(0x3991215618,14,14),(0x99a4cae034,14,21),(0x8bd520afec,14,22),(0x177d4c682,14,46),(0x27eac49c71c,14,51),(0x6fd6378a70,14,53),(0x2e100c808,15,47),(0x1115d2a7aa0,21,35),(0x9c2ac4452,21,51),(0x2a34cd4a98,22,32),(0xd9131c4368,22,35),(0xc3a039a0d0,22,47),(0x6fd6378a70,22,53),(0x62f88f2e14,23,32),(0x77f265d884,24,24),(0xd051069254,24,25),(0x988448f220,24,29),(0x120547cd88,24,38),(0x77e312f7d6,24,49),(0x730037f4d8,24,52),(0x1a8c9a34918,24,53),(0x20884cb0906,24,54),(0x1334995c068,25,29),(0x88ae953d50,25,48),(0xedaab9aee0,25,51),(0x5aae20495c4,26,35),(0x730037f4d8,26,44),(0x199e9464806,26,47),(0x7a75d56b38,26,49),(0x3f71932ec90,26,51),(0x248e073cd84,26,53),(0x5abd8b8dec,26,54),(0x5dee1f1480,28,32),(0xe6006fe9b0,31,35),(0x9c2ac4452,31,51),(0x1e766fb48,32,40),(0x892b5fb7a,32,42),(0x730037f4d8,32,44),(0x1c65fba5172,32,49),(0x1507824774,32,50),(0xb85984f1a4,32,53),(0xff96485832,32,54),(0x101208d1f04,33,35),(0x846d2dfe5a,33,43),(0x730037f4d8,33,45),(0xf5a8cc7ba,33,49),(0x2b7eecebc8,33,53),(0x42038822808,33,54),(0x3b4f4c998,35,39),(0x312a2b588a,35,42),(0x1a4c1808d3,38,47),(0x32460140a0,38,51),(0x24015122ad,39,47),(0x1866aeaacd,44,51),(0x26b82fa740,47,47),(0x12d0462c938,48,48),(0xff30dc2f4b,51,53)]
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
theorem conclusion : AffineWireTree.Solves t1683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1683

namespace W113Vega13.C00.N1686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x46e1c177c848117d4,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x8d0fa1fad0d29ea2a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012e06]⟩,⟨2,0xdfd1408bb63cf1c0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201330130012e06]⟩,⟨2,0x15499db25ac2428f8,0x120101011001,[.raw 2 0x37ddd7d 6 0x13002013302]⟩,⟨2,0x53d1cba8ba18c474a,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x3144a45c6f1407e,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013002]⟩,⟨2,0x22390d0a0076b3ef0,0x100101211000,[.raw 2 0x37ddd7f 28 0x131021e341e331e2d01293c220c1d0a1a0219181616150c0e019117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1686.length) := [(0x1bc5d0d37ca1fa084,7,23),(0x113b6c50c9ae0c3ad8,7,29),(0xf4cd0a4d0c5d807e,7,46),(0x13e0267ef2c54c530,13,22),(0x31f749775cd72a4a4,13,25),(0x2352cfad1f893b60,13,29),(0xcceb7ca0b926277d0,13,34),(0x1cb24221b2868580,13,40),(0x101598c6d3288425d0,13,46),(0x1f284a1171b6888cb6,13,47),(0x1597e1fdf7b4149432,13,48),(0x142589bf579d2edd4,14,35),(0x3fb838712d33f6048,14,45),(0xa844102c3d0dd61a,16,45),(0x5413a87a88341e108,16,47),(0x100603cc06f607a98,18,45),(0xd7f461b806f5a2de,18,52),(0x11a1c7835432c8382,19,49),(0x67358f59d1bf9cd44,20,24),(0x4180e49fa6f254008,20,29),(0x9af31b32230062d5a,20,47),(0x1e3dc1524c5cd3c08,21,21),(0x46efad7e55f5c8c0,21,31),(0x6974b5e99075e14dc,21,35),(0x283a114b6f2826dee,21,52),(0xdf173aaadf08d7168,22,45),(0x2bc828940a75bfdf8,22,52),(0x2156b7527380b63c6,22,53),(0x36a4aad96e692b354,23,52),(0x8a5dc71d52f89084,24,29),(0xa59b3255ef0984f8c,24,34),(0xf727542327d4c3b30,24,36),(0x5ed4e1ac9555d794,24,47),(0x13be74c45d3ec08e82,24,49),(0x1c247b1dd609e60b0,25,25),(0x1f381565a6462fcd8,25,29),(0x7532d5b2a03c3b198,25,36),(0x5dd23370bcc81988,25,40),(0x9c79d81b19d1adde6,25,45),(0x1604a61d94f3fd672,25,46),(0x10f98469e51dc7fa6,25,48),(0x23b60ee74d8febda0,25,52),(0x3b2a1928fd1af9ea2,26,46),(0xaa2476d55d8f10772,26,49),(0x1ce7fcedda4c7358,27,36),(0x23081bb8f4b59f40,27,39),(0x6a22afd7a4ac77de8,27,49),(0x178bacc70828d4ac,29,36),(0x31f93f00cfbede816,29,47),(0x885af345b3f774aa,30,46),(0x86e1cc068a372b0,31,39),(0x901982b5c8d6d2c40,31,45),(0x2f8dc1c02d3ebe7b2,31,49),(0x8f366252e963cf888,31,52),(0x6b014f5f8f565694,32,39),(0xfb0d7565b9e73ff4,32,45),(0x6f5a77f491908f7ca,32,46),(0x1375953d8cef172816,32,48),(0xf727542327d4c3b30,33,36),(0x3cfecfc0a01fa1c26,33,52),(0x1b6a3b4b8884924d0c,34,44),(0x22f8052edffb9d98a4,34,47),(0x973a32817c2f57ae,35,39),(0x179f4932b8876b734,35,40),(0x1d0452043c69a2ba8,35,42),(0x38688482c49db4c08,35,45),(0x4a0f55fd8b1f0f6822,35,48),(0x4071083e6e71fc24c,36,43),(0x5ea7e8c75bed37a92e,36,53),(0x38201a4b5cc20253,39,51),(0xe8f1cec1d356c572,40,45),(0xfdfc70e92f1b1523,40,48),(0xf9ad44af40e359fa,40,52),(0xdc08f4bcfee033ab,40,53),(0x703a1d2c7aa7e973,41,49),(0x25aa2e888294e42d,42,49),(0x79fe546692f221e4,42,52),(0x8330ee0e448a0a3,42,53),(0x2918b95be480baa9d,43,46),(0x9999fe967187ee824,43,49),(0x419094221b129a05,44,52),(0x248d7c4e79fb39cf19,46,53),(0x192631706ad607f78e,47,47),(0x3fe7521ce7dd96135,47,51),(0x79e3e3affdb27a5c,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1686

namespace W113Vega13.C00.N1687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8070f97fe,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012e06]⟩,⟨2,0x1e00c68d8,0x110101011002,[.raw 2 0x35ddd7f 8 0x130020135020204]⟩,⟨2,0x1eefb669c,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x22adc0d44,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0xc963c22e,0x110101011102,[.raw 2 0x35ddd5f 8 0x130020204013502]⟩,⟨2,0xccd900e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0xd2d1de4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x1369adb34,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13502020401330131013006]⟩,⟨2,0x8f9ba3f4,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012e06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1687.length) := [(0x81affe5f34,2,36),(0x2f86d20e,2,39),(0x3724f0284,2,49),(0x6e49e0508,2,52),(0x3724f0284,3,43),(0x686be4998,4,29),(0x259a857ef0,4,36),(0x2e59d3c2,4,39),(0x11ec5ef1a2,4,46),(0x54300255ba,4,49),(0x47d974e926,4,53),(0x3724f0284,6,51),(0x4a358212a,7,24),(0x247b757fc,10,31),(0x285ee5c78,13,13),(0x5d976488,13,26),(0x1974c2dc,13,29),(0x163e1d9ca6,13,47),(0x4b98165f6,13,48),(0x2b0a177ac,14,14),(0x1cb1d87b74,14,35),(0xb07633b4,14,45),(0x86685b826,15,48),(0x22e5ee180,20,24),(0x1006ad1a4,20,32),(0x6d056e88,21,32),(0x51ccc993c,21,35),(0xb07633b4,22,45),(0xf62a3996,24,24),(0x184a7e6a,24,25),(0x2383b58e6,24,29),(0xa99e0ee32,24,36),(0x2b690eab,24,39),(0x1da93c72,24,40),(0x54d4407f8,24,49),(0x1b221cfe2,24,53),(0x11f3747e8,25,29),(0xed306fbd,26,45),(0x26a92bc8,26,46),(0x776afa212,26,48),(0x28e664c9e,26,52),(0x10ee4bf4c,27,32),(0x1e9fc270,28,48),(0xf5597f4,29,32),(0x32e985b8,29,33),(0xa85fd988e,29,47),(0xf9b85412,31,51),(0x91461ae0,32,39),(0x2ae3437c5,32,45),(0x7ee6ce95e,32,48),(0x3b841cc36,32,50),(0x6442fbf30,32,52),(0xa44a12a04,32,53),(0x3bd8780a,33,39),(0x2914ff7bb,33,45),(0x846479386,33,48),(0x1f6ead448,33,49),(0x3fa3e726,33,52),(0x20551d32e,35,40),(0x8260d5065,35,45),(0xc06b1a42e,35,46),(0xc648ed2e2,35,53),(0xe2b80138,38,48),(0x2f287117,40,48),(0x1d6a0ee494,43,47),(0x13eafa3dd8,44,47),(0x1231d2bc96,45,47),(0xb72550eb,45,48),(0x20b2f9bcee,47,47),(0x1f233665d6,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N1687

namespace W113Vega13.C00.N1689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4f22910a2,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012e06]⟩,⟨2,0x2c345fc94,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x237beb9ec,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,0x34254190,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1330130012e06012b02]⟩,⟨2,0x54c6a4a4,0x2111011000011,[.raw 2 0x3575ff5 10 0x1330130012e06012c02]⟩,⟨2,0x14fc78e4,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12e0201330130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1689.length) := [(0x16c086980,0,32),(0x739ae07b4,1,24),(0x62b13b6f0,2,25),(0x5396b9d914,2,36),(0x358aafdd8,2,49),(0x1c56e0dd6,2,50),(0x51e190bae,2,51),(0x7a02f54ac,2,53),(0x457a7767c,4,25),(0xe681e110,4,29),(0x15b645506c,4,34),(0x1a47261130,4,36),(0x1dce922d2c,4,46),(0x1d46549328,4,49),(0x3c099e27e,4,50),(0x13e535ad42,4,53),(0xb883d61f0,6,48),(0x2daae9494,7,22),(0x1b0501949a,7,48),(0x78e5bc24,13,13),(0x116022304,13,26),(0x2a7071f44,13,35),(0x271a1068a,13,47),(0x1a94f8a30,13,52),(0x22daab014,14,14),(0xff905eebc,14,35),(0x1bee62c5a,14,44),(0x4d9612ca8,14,47),(0x9908c0732,14,48),(0x5c262b20,18,35),(0x15c80c330,21,32),(0x1927f4264,23,35),(0x1481ffa90,24,29),(0x9b905072c,24,36),(0x4bdb368e,24,49),(0x1dc820fe,24,51),(0x8072ea39c,24,53),(0x13bd0be30,25,29),(0x21a0c0b18,25,35),(0x2c4a3d56,25,44),(0x338765da0,25,48),(0x1929bef04,26,44),(0x2e131590,26,51),(0x301a0e724,29,32),(0x2c4a3d56,29,44),(0x31589db78,29,47),(0x990df934,31,32),(0x167ae1434,31,48),(0x13f4434ba,31,51),(0x1ebf5b364,32,36),(0x32c83c68,32,42),(0x57cd764d8,32,44),(0x36741e7f8,32,45),(0x3392ed268,32,49),(0x2e0ce1c78,32,53),(0x16d574a4a,33,43),(0x1a832912e,33,45),(0x12353d92c,33,53),(0x167c26236,35,40),(0x16eb739e,35,41),(0x8ba7eddc2,35,44),(0x92f5c41b6,35,45),(0x1df102422a,35,48),(0x16251eab,38,52),(0x1ad312308e,43,47),(0x6eb99957,44,45),(0x16c4140999,44,48),(0x61b6df65c,45,48),(0x81e6f26b2,47,47),(0x1ad312308e,47,51),(0x472f09da,47,52),(0x91439449c,48,48),(0x2f5dcbcf,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfd6f3620,![3,-4,2,-2,-1,2,0,0,-1,0,0,0,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1689

namespace W113Vega13.C00.N1690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x75b46,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201330130012e06]⟩,⟨2,88289,0x120101011001,[.raw 2 0x37ddd7d 6 0x13002013302]⟩,⟨2,0x34f7b,0x110101012001,[.raw 2 0x35dddfd 6 0x13002012f02]⟩,⟨2,0x30c4b,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013002]⟩,⟨2,12884,0x1011010200111,[.raw 2 0x1d77fd5 23 0x533052d052c0a22021d021902160215020e0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1690.length) := [(4771,0,0),(8125,0,1),(7968,0,2),(7279,0,3),(9583,0,4),(8904,0,5),(8817,0,6),(10256,0,7),(10232,0,8),(9226,0,9),(7863,0,10),(7458,0,11),(8586,0,12),(5064,1,1),(9794,1,2),(9471,1,3),(8087,1,4),(8772,1,5),(8650,1,6),(7530,1,7),(7900,1,8),(8394,1,9),(9338,1,10),(9401,1,11),(8598,1,12),(4791,2,2),(9627,2,3),(7951,2,4),(8813,2,5),(8849,2,6),(7698,2,7),(8171,2,8),(8552,2,9),(9486,2,10),(9529,2,11),(8664,2,12),(4654,3,3),(7716,3,4),(8738,3,5),(9046,3,6),(8407,3,7),(9206,3,8),(9031,3,9),(9465,3,10),(9190,3,11),(8455,3,12),(4727,4,4),(8922,4,5),(8839,4,6),(9982,4,7),(9782,4,8),(9177,4,9),(8081,4,10),(7911,4,11),(8826,4,12),(0xcd298,4,46),(4423,5,5),(8782,5,6),(8773,5,7),(8790,5,8),(8743,5,9),(8786,5,10),(8817,5,11),(8803,5,12),(4433,6,6),(8676,6,7),(8584,6,8),(8745,6,9),(8980,6,10),(9097,6,11),(8922,6,12),(81926,6,29),(0xb5d77,6,34),(0xffbe9,6,36),(4916,7,7),(8844,7,8),(8896,7,9),(8060,7,10),(8314,7,11),(9310,7,12),(0x4d326,7,29),(0x1ced42,7,46),(3791,8,8),(8484,8,9),(8583,8,10),(9202,8,11),(9598,8,12),(4363,9,9),(8721,9,10),(8935,9,11),(9058,9,12),(4762,10,10),(9481,10,11),(8636,10,12),(4611,11,11),(8418,11,12),(4304,12,12),(0x3a36d,13,22),(26434,13,23),(3685,13,40),(0x73b74,13,46),(14632,13,47),(0x1e5fa,13,49),(43123,13,52),(0x1da59,14,49),(0x1bf4d,15,46),(35051,16,47),(0x37b47,20,24),(0x28d99,21,45),(0x322ee,21,51),(8829,22,38),(0x23840,22,43),(0x7420d,22,45),(0x3b54f,22,53),(0x27559,23,51),(32466,24,29),(0xaac7d,24,34),(0xd0a1f,24,36),(0x35cc9,24,44),(0x40bf3,24,46),(0x1a84c7,24,49),(49866,25,29),(27001,25,36),(4725,25,40),(0x2a4a8,25,44),(0x45ac0,25,48),(0x325bc,26,49),(15358,29,36),(0x25827,29,44),(0x2f0a3,29,47),(0x8d2ed,29,49),(39182,31,45),(99820,31,49),(0x1e9408,32,36),(14896,32,42),(0x2c88d,32,46),(0x27255,33,36),(61477,33,49),(0xe36fa,34,44),(0x5a226,34,47),(0x329630,35,35),(0xfbab7,35,37),(7014,35,42),(0x176ee5,35,46),(0x534350,35,48),(0xcbdcd,35,50),(0x23eb46,36,44),(0x9e652,36,48),(0x8d3ec,36,52),(0x1db979,36,53),(137,38,40),(80959,38,48),(28079,39,43),(10372,39,51),(16480,40,44),(36448,40,53),(0x49cd1,43,47),(0x3d7a8,44,46),(0xda43f,44,47),(0xa354c,44,52),(0x21877,45,45),(65362,45,48),(0x80183,45,49),(0x13407c,46,47),(0xc22c3,46,49),(12126,46,51),(0x12a2af,46,53),(0x32634b,47,51),(0x89ad6,48,49),(0x991a5,49,52),(0x61f50,49,53),(0xc9d38,50,51),(0xa3ba3,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77821,![2,-4,3,-3,-3,2,4,-2,-1,-1,1,0,1]),(689,![40,-31,-33,-27,31,2,-3,35,15,6,-26,-25,8]),(503,![26,-9,-5,19,15,-2,-7,-13,-40,-12,1,17,17]),(406,![17,36,5,-40,16,19,-11,-31,-5,-19,-5,-10,-17])]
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
theorem conclusion : AffineWireTree.Solves t1690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1690

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1690 : AffineWireTree.Solves t1690 goal := N1690.conclusion
theorem solve1689 : AffineWireTree.Solves t1689 goal := N1689.conclusion
theorem solve1688 : AffineWireTree.Solves t1688 goal := AffineWireTree.combine t1688 l1688 goal solve1689 solve1690
theorem solve1687 : AffineWireTree.Solves t1687 goal := N1687.conclusion
theorem solve1686 : AffineWireTree.Solves t1686 goal := N1686.conclusion
theorem solve1685 : AffineWireTree.Solves t1685 goal := AffineWireTree.combine t1685 l1685 goal solve1686 solve1687
theorem solve1684 : AffineWireTree.Solves t1684 goal := AffineWireTree.combine t1684 l1684 goal solve1685 solve1688
theorem solve1683 : AffineWireTree.Solves t1683 goal := N1683.conclusion
theorem solve1682 : AffineWireTree.Solves t1682 goal := N1682.conclusion
theorem solve1681 : AffineWireTree.Solves t1681 goal := AffineWireTree.combine t1681 l1681 goal solve1682 solve1683
theorem solve1680 : AffineWireTree.Solves t1680 goal := N1680.conclusion
theorem solve1679 : AffineWireTree.Solves t1679 goal := AffineWireTree.combine t1679 l1679 goal solve1680 solve1681
theorem solve1678 : AffineWireTree.Solves t1678 goal := N1678.conclusion
theorem solve1677 : AffineWireTree.Solves t1677 goal := N1677.conclusion
theorem solve1676 : AffineWireTree.Solves t1676 goal := AffineWireTree.combine t1676 l1676 goal solve1677 solve1678
theorem solve1675 : AffineWireTree.Solves t1675 goal := N1675.conclusion
theorem solve1674 : AffineWireTree.Solves t1674 goal := AffineWireTree.combine t1674 l1674 goal solve1675 solve1676
theorem solve1673 : AffineWireTree.Solves t1673 goal := AffineWireTree.combine t1673 l1673 goal solve1674 solve1679
theorem solve1672 : AffineWireTree.Solves t1672 goal := AffineWireTree.combine t1672 l1672 goal solve1673 solve1684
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
theorem solve1660 : AffineWireTree.Solves t1660 goal := AffineWireTree.combine t1660 l1660 goal solve1661 solve1668
theorem solve1659 : AffineWireTree.Solves t1659 goal := N1659.conclusion
theorem solve1658 : AffineWireTree.Solves t1658 goal := N1658.conclusion
theorem solve1657 : AffineWireTree.Solves t1657 goal := AffineWireTree.combine t1657 l1657 goal solve1658 solve1659
theorem solve1656 : AffineWireTree.Solves t1656 goal := N1656.conclusion
theorem solve1655 : AffineWireTree.Solves t1655 goal := N1655.conclusion
theorem solve1654 : AffineWireTree.Solves t1654 goal := N1654.conclusion
theorem solve1653 : AffineWireTree.Solves t1653 goal := AffineWireTree.combine t1653 l1653 goal solve1654 solve1655
theorem solve1652 : AffineWireTree.Solves t1652 goal := AffineWireTree.combine t1652 l1652 goal solve1653 solve1656
theorem solve1651 : AffineWireTree.Solves t1651 goal := AffineWireTree.combine t1651 l1651 goal solve1652 solve1657
theorem solve1650 : AffineWireTree.Solves t1650 goal := N1650.conclusion
theorem solve1649 : AffineWireTree.Solves t1649 goal := N1649.conclusion
theorem solve1648 : AffineWireTree.Solves t1648 goal := AffineWireTree.combine t1648 l1648 goal solve1649 solve1650
theorem solve1647 : AffineWireTree.Solves t1647 goal := AffineWireTree.combine t1647 l1647 goal solve1648 solve1651
theorem solve1646 : AffineWireTree.Solves t1646 goal := N1646.conclusion
theorem solve1645 : AffineWireTree.Solves t1645 goal := N1645.conclusion
theorem solve1644 : AffineWireTree.Solves t1644 goal := N1644.conclusion
theorem solve1643 : AffineWireTree.Solves t1643 goal := AffineWireTree.combine t1643 l1643 goal solve1644 solve1645
theorem solve1642 : AffineWireTree.Solves t1642 goal := AffineWireTree.combine t1642 l1642 goal solve1643 solve1646
theorem solve1641 : AffineWireTree.Solves t1641 goal := N1641.conclusion
theorem solve1640 : AffineWireTree.Solves t1640 goal := N1640.conclusion
theorem solve1639 : AffineWireTree.Solves t1639 goal := N1639.conclusion
theorem solve1638 : AffineWireTree.Solves t1638 goal := AffineWireTree.combine t1638 l1638 goal solve1639 solve1640
theorem solve1637 : AffineWireTree.Solves t1637 goal := AffineWireTree.combine t1637 l1637 goal solve1638 solve1641
theorem solve1636 : AffineWireTree.Solves t1636 goal := AffineWireTree.combine t1636 l1636 goal solve1637 solve1642
theorem solve1635 : AffineWireTree.Solves t1635 goal := AffineWireTree.combine t1635 l1635 goal solve1636 solve1647
theorem solve1634 : AffineWireTree.Solves t1634 goal := N1634.conclusion
theorem solve1633 : AffineWireTree.Solves t1633 goal := N1633.conclusion
theorem solve1632 : AffineWireTree.Solves t1632 goal := N1632.conclusion
theorem solve1631 : AffineWireTree.Solves t1631 goal := N1631.conclusion
theorem solve1630 : AffineWireTree.Solves t1630 goal := N1630.conclusion
theorem solve1629 : AffineWireTree.Solves t1629 goal := AffineWireTree.combine t1629 l1629 goal solve1630 solve1631
theorem solve1628 : AffineWireTree.Solves t1628 goal := N1628.conclusion
theorem solve1627 : AffineWireTree.Solves t1627 goal := AffineWireTree.combine t1627 l1627 goal solve1628 solve1629
theorem solve1626 : AffineWireTree.Solves t1626 goal := AffineWireTree.combine t1626 l1626 goal solve1627 solve1632
theorem solve1625 : AffineWireTree.Solves t1625 goal := AffineWireTree.combine t1625 l1625 goal solve1626 solve1633
theorem solve1624 : AffineWireTree.Solves t1624 goal := AffineWireTree.combine t1624 l1624 goal solve1625 solve1634
theorem solve1623 : AffineWireTree.Solves t1623 goal := N1623.conclusion
theorem solve1622 : AffineWireTree.Solves t1622 goal := N1622.conclusion
theorem solve1621 : AffineWireTree.Solves t1621 goal := N1621.conclusion
theorem solve1620 : AffineWireTree.Solves t1620 goal := N1620.conclusion
theorem solve1619 : AffineWireTree.Solves t1619 goal := N1619.conclusion
theorem solve1618 : AffineWireTree.Solves t1618 goal := N1618.conclusion
theorem solve1617 : AffineWireTree.Solves t1617 goal := AffineWireTree.combine t1617 l1617 goal solve1618 solve1619
theorem solve1616 : AffineWireTree.Solves t1616 goal := AffineWireTree.combine t1616 l1616 goal solve1617 solve1620
theorem solve1615 : AffineWireTree.Solves t1615 goal := N1615.conclusion
theorem solve1614 : AffineWireTree.Solves t1614 goal := N1614.conclusion
theorem solve1613 : AffineWireTree.Solves t1613 goal := AffineWireTree.combine t1613 l1613 goal solve1614 solve1615
theorem solve1612 : AffineWireTree.Solves t1612 goal := N1612.conclusion
theorem solve1611 : AffineWireTree.Solves t1611 goal := N1611.conclusion
theorem solve1610 : AffineWireTree.Solves t1610 goal := N1610.conclusion
theorem solve1609 : AffineWireTree.Solves t1609 goal := AffineWireTree.combine t1609 l1609 goal solve1610 solve1611
theorem solve1608 : AffineWireTree.Solves t1608 goal := N1608.conclusion
theorem solve1607 : AffineWireTree.Solves t1607 goal := AffineWireTree.combine t1607 l1607 goal solve1608 solve1609
theorem solve1606 : AffineWireTree.Solves t1606 goal := AffineWireTree.combine t1606 l1606 goal solve1607 solve1612
theorem solve1605 : AffineWireTree.Solves t1605 goal := AffineWireTree.combine t1605 l1605 goal solve1606 solve1613
theorem solve1604 : AffineWireTree.Solves t1604 goal := N1604.conclusion
theorem solve1603 : AffineWireTree.Solves t1603 goal := N1603.conclusion
theorem solve1602 : AffineWireTree.Solves t1602 goal := N1602.conclusion
theorem solve1601 : AffineWireTree.Solves t1601 goal := N1601.conclusion
theorem solve1600 : AffineWireTree.Solves t1600 goal := N1600.conclusion
theorem solve1599 : AffineWireTree.Solves t1599 goal := AffineWireTree.combine t1599 l1599 goal solve1600 solve1601
theorem solve1598 : AffineWireTree.Solves t1598 goal := AffineWireTree.combine t1598 l1598 goal solve1599 solve1602
theorem solve1597 : AffineWireTree.Solves t1597 goal := N1597.conclusion
theorem solve1596 : AffineWireTree.Solves t1596 goal := N1596.conclusion
theorem solve1595 : AffineWireTree.Solves t1595 goal := AffineWireTree.combine t1595 l1595 goal solve1596 solve1597
theorem solve1594 : AffineWireTree.Solves t1594 goal := AffineWireTree.combine t1594 l1594 goal solve1595 solve1598
theorem solve1593 : AffineWireTree.Solves t1593 goal := AffineWireTree.combine t1593 l1593 goal solve1594 solve1603
theorem solve1592 : AffineWireTree.Solves t1592 goal := AffineWireTree.combine t1592 l1592 goal solve1593 solve1604
theorem solve1591 : AffineWireTree.Solves t1591 goal := AffineWireTree.combine t1591 l1591 goal solve1592 solve1605
theorem solve1590 : AffineWireTree.Solves t1590 goal := AffineWireTree.combine t1590 l1590 goal solve1591 solve1616
theorem solve1589 : AffineWireTree.Solves t1589 goal := AffineWireTree.combine t1589 l1589 goal solve1590 solve1621
theorem solve1588 : AffineWireTree.Solves t1588 goal := AffineWireTree.combine t1588 l1588 goal solve1589 solve1622
theorem solve1587 : AffineWireTree.Solves t1587 goal := AffineWireTree.combine t1587 l1587 goal solve1588 solve1623
theorem solve1586 : AffineWireTree.Solves t1586 goal := AffineWireTree.combine t1586 l1586 goal solve1587 solve1624
theorem solve1585 : AffineWireTree.Solves t1585 goal := AffineWireTree.combine t1585 l1585 goal solve1586 solve1635
theorem solve1584 : AffineWireTree.Solves t1584 goal := AffineWireTree.combine t1584 l1584 goal solve1585 solve1660
end W113Vega13.C00

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C00 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 0 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 0 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 2364 := eval_mask w 2364 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 2364 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4412 := eval_mask w 4412 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v1583 : Valid t1583 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 1340 (by decide))
    have e1583 : evalLinear l1583 x = signedMass w 4782 := eval_mask w 4782 l1583 (by decide +kernel)
    have v1584 : Valid t1584 x := by
      refine push_valid 38 t1583 ⟨l1583, false⟩ x v1583 ?_
      change 0 ≤ evalLinear l1583 x
      rw [e1583]
      exact hpos 4782 (by decide)
    exact solve1584 x (fun j => hw.nonneg _) (weights_mass w hw) v1584
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
