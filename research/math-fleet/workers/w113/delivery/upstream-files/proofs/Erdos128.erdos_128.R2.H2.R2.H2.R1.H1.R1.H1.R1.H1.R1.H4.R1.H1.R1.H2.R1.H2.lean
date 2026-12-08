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
def t1691 := AffineClosure.negative t1583 l1583
def l1691 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1692 := AffineClosure.positive t1691 l1691
def l1692 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1693 := AffineClosure.positive t1692 l1692
def l1693 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1694 := AffineClosure.positive t1693 l1693
def l1694 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1695 := AffineClosure.positive t1694 l1694
def t1696 := AffineClosure.negative t1694 l1694
def t1697 := AffineClosure.negative t1693 l1693
def l1697 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1698 := AffineClosure.positive t1697 l1697
def l1698 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1699 := AffineClosure.positive t1698 l1698
def t1700 := AffineClosure.negative t1698 l1698
def l1700 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1701 := AffineClosure.positive t1700 l1700
def l1701 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t1702 := AffineClosure.positive t1701 l1701
def t1703 := AffineClosure.negative t1701 l1701
def l1703 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1704 := AffineClosure.positive t1703 l1703
def t1705 := AffineClosure.negative t1703 l1703
def t1706 := AffineClosure.negative t1700 l1700
def l1706 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1707 := AffineClosure.positive t1706 l1706
def t1708 := AffineClosure.negative t1706 l1706
def t1709 := AffineClosure.negative t1697 l1697
def l1709 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1710 := AffineClosure.positive t1709 l1709
def t1711 := AffineClosure.negative t1709 l1709
def t1712 := AffineClosure.negative t1692 l1692
def l1712 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1713 := AffineClosure.positive t1712 l1712
def l1713 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1714 := AffineClosure.positive t1713 l1713
def t1715 := AffineClosure.negative t1713 l1713
def t1716 := AffineClosure.negative t1712 l1712
def t1717 := AffineClosure.negative t1691 l1691
def l1717 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t1718 := AffineClosure.positive t1717 l1717
def l1718 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1719 := AffineClosure.positive t1718 l1718
def l1719 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1720 := AffineClosure.positive t1719 l1719
def l1720 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1721 := AffineClosure.positive t1720 l1720
def l1721 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1722 := AffineClosure.positive t1721 l1721
def t1723 := AffineClosure.negative t1721 l1721
def t1724 := AffineClosure.negative t1720 l1720
def l1724 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t1725 := AffineClosure.positive t1724 l1724
def l1725 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1726 := AffineClosure.positive t1725 l1725
def l1726 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1727 := AffineClosure.positive t1726 l1726
def t1728 := AffineClosure.negative t1726 l1726
def t1729 := AffineClosure.negative t1725 l1725
def t1730 := AffineClosure.negative t1724 l1724
def l1730 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1731 := AffineClosure.positive t1730 l1730
def t1732 := AffineClosure.negative t1730 l1730
def l1732 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1733 := AffineClosure.positive t1732 l1732
def l1733 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1734 := AffineClosure.positive t1733 l1733
def t1735 := AffineClosure.negative t1733 l1733
def t1736 := AffineClosure.negative t1732 l1732
def l1736 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1737 := AffineClosure.positive t1736 l1736
def t1738 := AffineClosure.negative t1736 l1736
def t1739 := AffineClosure.negative t1719 l1719
def t1740 := AffineClosure.negative t1718 l1718
def l1740 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1741 := AffineClosure.positive t1740 l1740
def t1742 := AffineClosure.negative t1740 l1740
def l1742 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1743 := AffineClosure.positive t1742 l1742
def t1744 := AffineClosure.negative t1742 l1742
def t1745 := AffineClosure.negative t1717 l1717
end W113Vega13.C00

namespace W113Vega13.C00.N1695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xd921cb7e3554e,0x1001001020011,[.raw 2 0x1f7dff5 10 0x13202012b020a020706]⟩,⟨2,0x4ad718f7d22b2a,0x1001001010012,[.raw 2 0x1f7ddf7 29 0x132021931322f01af2d642b032a022832220a201e1e1e19281601e117]⟩,⟨2,0x6de1f7d34075c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x2a9625cfa4cc56,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x492b6ec38d33c,0x100100121100,[.raw 2 0x37df75f 10 0x12b020132020a020706]⟩,⟨2,0x76b4cc442db0e,0x110100121100,[.raw 2 0x35df75f 10 0x12b020a040132020704]⟩,⟨2,0x2bae0d7370010c,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x11cdf0b3592378,0x1001000110012,[.raw 2 0x1f7f5f7 10 0x132022204012d020604]⟩,⟨2,0x56793a130092a,0x110111001102,[.raw 2 0x35d5f5f 10 0x12d0206040132022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1695.length) := [(0x314090aabad0d6,1,39),(0x2e556398cf8e11c,1,49),(0x17681fe2091a42,4,39),(0x98397411aa00b2,4,46),(0x1ef5fe364004180,4,47),(0x23d42f4635fe5f4,4,49),(0x6d9c8212c294,7,40),(0x910353c5fe684,13,13),(0x2596cca79da456,13,46),(0x235974443f270,14,34),(0xa539d2b9ec8252,14,45),(0x62ecf13362b21c,15,45),(0x297190daa4a4a6,15,47),(0x7489619cdef48,16,16),(0x27697521b9cfe,17,45),(0x5c4669ceb4da0e,19,45),(0xadab9a5749a48,20,21),(0x175ef81f4468c0,20,27),(0x419cf1cfa9026,20,39),(0x3b1196fa71e2e6,20,45),(0x34d44a64c87226,20,47),(0x4b38493be4202a,20,49),(0x255d9fa4b15780,21,24),(0x42aef94e475e44,21,29),(0x179d08989761c0,21,30),(0x9d839e379b04c8,21,35),(0x1b22d01da381b4,21,43),(0x232294367a4b2a,21,45),(0x2b802d835acec0,22,27),(0xc769b937555ce,22,50),(0xa370ab7f60d51c,23,35),(0x4a6e9fd0b89b0,23,45),(0x660435a8f2a7f4,24,24),(0x1258aef804d794,24,25),(0x3073710aff69f4,24,27),(0x38d181595a6c0,24,39),(0x16029d9c3f894,24,42),(0xa85a3fe13eab60,24,47),(0x1275ad22fde3990,24,48),(0xf885890050d4,25,29),(0x68cf54669697c,25,47),(0x864277c30d062,25,48),(0x3ac3e433beb0e8,25,49),(0xdb9831e6ad5e,26,39),(0xa88ccfbf769b6,26,45),(0x30dc9834699720,26,47),(0x4cdc42d65e97e0,26,49),(0x8d6b5b9dd943b4,27,30),(0x102cf63e9ceb236,27,50),(0xb4c7a2b6a603bc,29,47),(0x75ea57ef913b40,29,48),(0x59bfae6dcd458,30,32),(0x3d2ce1becdc076,30,48),(0x56702da417a9ec,31,35),(0x7c942d96eb7290,31,48),(0x537b6b58af3312,32,48),(0x2572af3f7bb624,33,35),(0x23dc559554e742,33,45),(0x78cb9b6b50ab9a,33,49),(0x9c27f46b8679e,34,39),(0x44a04f5a61d58,34,42),(0x1e5d38ad4964596,34,44),(0x120f1b557b34d20,34,46),(0xeb24d9076b4e5a,34,50),(0x1e3976357cbda4,35,38),(0x100848e871aa68,35,41),(0x322b2fd7c49b4,35,42),(0x14efb05cdb2750,36,49),(0x5b0b54428e2f04,36,51),(0x2df01d9a026b8,38,45),(0xc50e581ba6157,39,44),(0x6f3d182e4fd92,39,50),(0xc0396666e7fb5,39,51),(0x27de7fc530688,40,45),(0xb7b83f2609aad,42,43),(0x54c4d8a452459,42,44),(0x444eae59c44ab,42,45),(0xca34df0c59e85,42,50),(0x7f4d4d320d538,43,50),(0x611429841f92d,44,46),(0xacee7635c9c349,46,50)]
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
theorem conclusion : AffineWireTree.Solves t1695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1695

namespace W113Vega13.C00.N1696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2f80f9c9e7f3537470,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x1d45f50284adb1dd48,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x133d4e949012310562,0x2000110101100,[.raw 2 0x3fd775f 19 0x13302053205310220021d0210020e020d0a0f]⟩,⟨2,0x398ec349af15d2223a,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a330f32053105300f2e142b041e041b021a0219021810142819]⟩,⟨2,0x1b2124bb7e91cc32b6,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040133020904]⟩,⟨2,0x22549702df2192f318,0x2001001010011,[.raw 2 0x3f7ddf5 37 0x1320202933302933101962f02932d082a05281127019623322001a01001dc0f500e09c919]⟩,⟨2,0x20bc4ff00dd266ff74,0x1001010101112,[.raw 2 0x1f77757 23 0x53305320531052e052b021e021b021a04160f13012f02]⟩,⟨2,0xad8a364c4d808d7ec,0x101201010011,[.raw 2 0x377ddf5 23 0x5320530052e0a2b041d021b021902140f110133020a04]⟩,⟨2,0x3d5d69ac4a63065aa,0x2100110101100,[.raw 2 0x37d775f 37 0x3f4333231322f02c52e322d03c22b012a0528042732234610280f3c0e06871b0132020a04]⟩,⟨2,0x597052e059fbde63c,0x1010210101100,[.raw 2 0x1df775f 23 0x133020a0405320530052e0a2b041d021b021902140f11]⟩,⟨2,0x9f95ec59229316cfc,0x1001000110012,[.raw 2 0x1f7f5f7 10 0x132022204012d020604]⟩,⟨2,0xc784de09647e2ffb4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xec05d106e1d47ca76,0x110111001102,[.raw 2 0x35d5f5f 10 0x12d0206040132022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1696.length) := [(0x170eedd0468e45d36,1,38),(0x1187e198aba210197a,1,39),(0x1d2049f3bd7f716da,3,38),(0x141e5dcd48eb1485c,3,42),(0x23a245fc8537f9992,7,38),(0x10fd97416d1289f77c,10,40),(0x698f228a0b33e2124,13,16),(0xf8e2556bf9016ed6be,13,46),(0x534fb27608925ffef4,13,49),(0x3165f035321091b212,13,51),(0x50dde0d01178ecb8,14,14),(0x566933773d908a7a54,14,22),(0x1fcdea915aaa18b3c0,14,31),(0x3216105ac651dd6f6,14,39),(0x45f4e94780a944b6ba,14,50),(0x1a520e5a7e6ba3958,15,22),(0x79a2648526398a6974,15,45),(0x11017012ac271642a8,16,20),(0x257053ec5c01d060,16,22),(0x4531bf8f0cad465256,16,43),(0x1026a5bb42d92b653e,17,43),(0x39cea111a095bfd588,18,32),(0x5de1931a68070d0,19,32),(0x3603d2d2f097f289c,20,39),(0x10df63f8eec38a8528,20,51),(0x135d1510828b5d608,22,22),(0x2a4b6cf506cf7385a4,22,30),(0x233496d5eb1786f08,22,31),(0x1cb326d0863e2de084,22,32),(0x307d302987fedb0528,23,35),(0x167c8a9b416d900c10,24,24),(0x3ec17f9fbab626af44,24,25),(0x8ce23561498aec668,24,39),(0x3982011f45173b260,24,40),(0xd0fb5d0dc5e8d0102,24,46),(0x681517326ab6ad920,24,51),(0x184b675dff8e3c6d18,25,29),(0x275d7af1afd600e174,25,32),(0xd96924bd04808dfdc,26,26),(0xbca0bd22bde0792e04,26,35),(0x9ff24d33b87783c58c,26,48),(0x3c87e967cb4b7a33da,26,49),(0x232edd8d90be9a400,27,27),(0x18f7f3bff07c971180,27,29),(0x103a3eb156a98a8f9c,27,30),(0x5b46f8ccb670cc6d0,28,29),(0x22d0a6484134cfdf8,28,32),(0x30f4d457c72a8daac,29,30),(0xafaee62fd2afbfa8,29,40),(0x250cbfaa8267bee79c,29,47),(0x29ff5b416e5e403750,29,48),(0x11518bced29484e3a0,30,32),(0x78955bce27f0e2b4,30,38),(0x12288dbbf88efb7e8,30,39),(0x9198502977244240c,31,31),(0x177c98671e21dc2800,31,32),(0x9155276e7427eae6,31,38),(0x44d0bbdff1e34cdb24,31,50),(0x447f7a916351de4c8c,32,46),(0x91181de28173341d6,32,48),(0x24276b7e3b3388e34,33,45),(0x48714ac0a3075ce65c,33,46),(0x375c10537d613508c4,33,48),(0x174e04018e5d21ba64,33,51),(0x2f6ab9bbb0c67a22,35,40),(0x15f5a6208efd6acc88,35,41),(0x368c8348225342b72,35,42),(0x4705a8b2f98dc56fa,38,43),(0x5939cb97a60cae26,38,45),(0x7e300b2726b619484,39,43),(0x9007d9edb11a824c6,39,50),(0x47c25bd824206426c,40,45),(0x697bd8aa8d2f47787,40,50),(0x7bad512e752230765,41,45),(0xdfa8f4a50ffc76cb7,41,50),(0xd1b813d18dadda2d7,42,43),(0x83834e97f5ade9279,42,50),(0x5bab8748dbb8ad66ad,43,44)]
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
theorem conclusion : AffineWireTree.Solves t1696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1696

namespace W113Vega13.C00.N1699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xce8d64e13b5023f76128,0x201001010011,[.raw 2 0x3f7ddf5 8 0x134020132020c04]⟩,⟨2,0x72994440f8b746b74148,0x101001020011,[.raw 2 0x377dff5 10 0x13402012c020a020706]⟩,⟨2,0x5501d5f25493638f6294,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0xabf8677e0c6529a7d8dc,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x3d7c1f5ec37569385ea8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x134020c04013202]⟩,⟨2,0x8087bbdf048cd19fc60c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0xb8febc5091e15e15e906,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2fbd8cda4550cd227966,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x1878663bd84f39cd3b54,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x3fe7eebcc0786e5aa79c,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1699.length) := [(0x89341426a7db5667d014,1,39),(0xf5933fc500ef651bdb20,4,21),(0xb7baf4785f1696f0f5456,4,48),(0x13c367a18dc5e6ad65a082,4,49),(0xc7b3c65b0221b549b80,10,39),(0x2ce9e7e6ba7f50be9668,10,40),(0x5b7ae32caae455c4f408,14,22),(0x51d5f27edf7a7738669c,14,45),(0x12ed17869adca6fced630,14,51),(0x11a34fae24ae37256c48,15,45),(0xd357da04f59932690156,15,47),(0x35bed8a04e543782acac,16,22),(0x2f7d0cd53ca7d1e427ce4,16,45),(0x83b2f471e1d55fedefb4,20,21),(0xc7fda819034fb1483718,20,24),(0x6a1188597506f9b5bb70,20,25),(0x8380cbe5a83411d61958,20,29),(0x83a9b91762f504d165b4,20,32),(0x5fc15217a34d530b2772,20,44),(0x5cb1d84c4b610aeb1cfe,20,48),(0x91dd2e7e7749af847f74,20,49),(0x6975ba7545042629c11e,20,52),(0x1730c223abbee1c8e2e4,21,24),(0xc6e781dd681e034e3774,21,26),(0x195223f5907dbba6128,21,29),(0xfbe7b86957cfde5ea9b4,21,33),(0x207f2ec9c19ff45143e6,21,43),(0x14f97d14781d97e8b553a,21,50),(0x2e075dc43d7ba236c2810,21,52),(0x13e57845cb4f5897bf6e,22,39),(0x6c801f551ef49e51ea2,22,42),(0x8fc892e04efc2d6a4e8,23,32),(0xd1de3f7d0d61fdea37a4,23,50),(0x737c1b95957c4446566c,23,52),(0x2eb9839daac973a1e294,24,25),(0x570c315dd16cdaef05f0,24,32),(0xa207d8b9db29b1f6abce,24,44),(0x40ad90420f809c524d00,25,25),(0x83644c7c2f1b0fd7a00,25,29),(0x14782923a9a85534ecfe,25,51),(0x2408eaf7f1f6b2a578848,26,36),(0x31e9f6ec470a6b5fb994,26,47),(0x2f6d5aaa685c5e7c536e2,26,48),(0x11d52c492c966182425b0,26,49),(0x90c186d5cf8dfb7128a4,27,29),(0x575a02f899d2a0afe434,27,31),(0x6d472ca61accf8757b8e,27,44),(0x385cf93ff0e50c63acf8,28,44),(0xf3035d74bfee43a0630,29,29),(0x38edb5fafdb5bc295b5c,29,31),(0x16dd8a6b4e57699ecd87e,29,48),(0x1c947aa37f1c02389a02a,29,51),(0x1273d865e053d9535c218,29,52),(0x1b28ef99ee77e52533bc4,30,36),(0x8da69d312703e2ad434,30,48),(0x827d326d1ed57d474c4,31,42),(0xe014106421587d366270,32,36),(0x302bd990d478e84d70a,32,42),(0x4583d8fdd4da678bca52,32,45),(0x26831c229418cb787b07e,32,47),(0x6ec712586d02b8569af0,32,48),(0x21ad2cae54d63e984e16,33,39),(0x1415ae712e1dc214eaa,33,42),(0x231dc8f42866cdc79494,33,46),(0x14aacc1796d27868c57d2,33,48),(0x2ade8c32a875d57771542,33,49),(0x5e0235ae2df75267712a,35,39),(0x133f68c6cdc2a15768dc,35,40),(0x30fb0f82a0d1034fb2de,35,42),(0x22d38b7572fa28d73ac5,39,44),(0xdfeb809b4877ce4a071,39,51),(0x40d13c31797eb9b14974,39,52),(0x4d241ce0f08a87f0f980,40,51),(0x634f45e6c6524a167e65,42,44),(0x29aebbe7b8b3a477ba58c,43,48),(0x1eeabe8d37b14259a1a57,46,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28d229681b1b8036818c,![2,2,-1,-1,-2,3,-4,-2,2,-2,-1,1,-1]),(0x4cc35d1fd352a26e0a50,![2,-2,1,1,-2,3,3,0,3,4,-1,-4,-4]),(0x4f5b110935ad6f4251dc,![2,-3,-1,-1,1,1,-2,-1,-1,1,4,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t1699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1699

namespace W113Vega13.C00.N1702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13a6bffe7b57d304,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x7e7151418af6efde,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x6762738a00cf7f52,0x110101010002,[.raw 2 0x35dddff 19 0x12f0205360531052e021e041a021602140f0f]⟩,⟨2,0x1622f1af635ea082,0x101201010011,[.raw 2 0x377ddf5 25 0x53605330530052e0a2b061d021902140a090a011415013402]⟩,⟨2,0x1919a772fe3cd408,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x3638ecc83682efe2,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x16a9a3c2b843077c,0x1001010111002,[.raw 2 0x1f7757f 14 0x13301320131060136020a020106]⟩,⟨2,0xc136e769a566000,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x3b09861f8d93cad4,0x1001010101112,[.raw 2 0x1f77757 19 0x5360531052e021e041a021602140f0f012f02]⟩,⟨2,0x11544261221b9f6a,0x1010210101100,[.raw 2 0x1df775f 25 0x13402053605330530052e0a2b061d021902140a090a011415]⟩,⟨2,0x108177cd154b88d6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x13dfdeefd77d142,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x230cccf17280907a,0x110101001102,[.raw 2 0x35ddf5f 12 0x136020a0203060133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1702.length) := [(0xafe860c5edba37e8,1,14),(0x162f581e2c2b2f04,2,39),(0x157c7ab3e0cd564,3,13),(0x2491023d88afdaf84,3,26),(0x6fc524f5cf4b8f60,3,30),(0x4642d2bb9b159e58,3,31),(0x1aab45bf4b4be54,3,40),(0xb9cab01854d9110,3,41),(0x3d7e8bd9792154e0,9,30),(0x4608fc9863751574,10,16),(0x1ec7e730aec2635a,10,40),(0x147ea548ba953f7c,13,13),(0x33d6241e139fe19c,13,16),(0x10ebd922056fa7b4,13,45),(0x77ff5738d153e624,13,46),(0xc114afbae316620e,13,48),(0xe5b316c02c617fdc,13,49),(0x29fddecd871c9250,14,14),(0x3d8fce615d84c6b4,14,22),(0x2467fe56aee03c58,14,30),(0x21d1c6b4b53042c,14,39),(0x96fed0a49a2542c,16,33),(0x23047e4c31ba8aba,16,43),(0x5a74ec4058a34428,20,24),(0x92431faf22734238,20,32),(0x1177076700f0e58c,22,30),(0x27d19ed6c536568,22,31),(0x9fb385babd0f6fd0,22,35),(0x1236ce30d175f8e,22,39),(0x1ba1370a451a0fc0,23,24),(0xb3515d9c06d70f0,24,25),(0xd0e4d122971ec30,24,29),(0x608af07601a8a9dc,24,36),(0x3bc7e4db9bce4e4,24,41),(0xc1e4bfc9e1eb4530,24,48),(0xdedf6450f6c9f6c,24,52),(0x511c851e1121a2c4,24,53),(0x59672e995a60a0d0,25,29),(0x66224957bed1e150,25,32),(0xec355cd09a43f294,25,35),(0xec18219cded424b0,25,51),(0x1f0709349f457d454,26,35),(0x3d25e9b26a45a08,26,39),(0xbf43b00b34028238,26,46),(0xd44c51bfe38b9b36,26,49),(0x9c3fcfa7c58e97de,26,54),(0x514d794ec13f3d10,27,35),(0x1207613fa675ee90,28,35),(0x5b3aea7fbcc7f738,29,29),(0x63aae1a9cbcf52f0,29,32),(0x3ca47a721109e78,29,39),(0x1ebf45ecbc90aa70,29,44),(0x6180938aef07f5e,29,48),(0xd4023236cb8c77aa,29,51),(0x77683c06483fa4ca,29,54),(0x1afc2a075d797688,31,33),(0x73ac95e73fd993c,32,39),(0x98b42c4c0ccbf26a,32,46),(0x1590d869c799e4ae0,32,48),(0xe15f8a24a7a0348e,32,49),(0x3ef58bb7d53f54ba,32,50),(0xb0da18412210728a,32,54),(0x3bf8d817678f5ba,33,39),(0x75d3a843be40a0a8,33,44),(0xc9cd6e652aa36e8,33,48),(0x1da77b0fda9d8fa8,33,54),(0x1b67dfe9354a84fa,35,38),(0x1a51cf849ccb03ac,35,39),(0x7dfa53a27468816,39,51),(0x82da186f66a8967,40,43),(0xe3758c24395b967,42,43),(0x139c0ad1d69f85a64,43,44)]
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
theorem conclusion : AffineWireTree.Solves t1702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1702

namespace W113Vega13.C00.N1704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xb8baf4207402c1d2f22644,0x1001010121100,[.raw 2 0x1f7775f 8 0x13702012f020104]⟩,⟨2,0x15a5a3e1b752883ddd8550,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x1452211a69ad0bde27cc62c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xae47019648e6634ed93ee2,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020137020104]⟩,⟨2,0xcd8e2e449c0206da58e53c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x394e512997eb24d6744f7a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x20b2490ecfbbaf86470266,0x1001010121110,[.raw 2 0x1f77757 8 0x137020104012f02]⟩,⟨2,0xb0a3ac2731a1ae8b961768,0x1001000111002,[.raw 2 0x1f7f57f 19 0x1310205350532052f041f021b0219020e0f0f]⟩,⟨2,0xc3b8938f7525407b10108,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x442683ee5b1b3cb3b10e34,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1704.length) := [(0x3e6f8cfdec6d9f42d16838,13,13),(0x3f472c67333f5bbaf6174,13,29),(0x14ffc53cd18a0f23e2a8534,13,49),(0xfa44643ad0b2d7f073c3a8,13,54),(0x8510de8d87ce9f50938d50,14,14),(0xd9e740380e52ee0ddd273c,14,16),(0x59566a3165ce22d09c47f4,14,31),(0x503358f1754811fc78bd94,14,46),(0x50b123faeb56070db813fe,14,47),(0xd72188b92db578ddbc1ac8,15,49),(0xa590e6f65eaf66492e280,16,16),(0xf28ed50016738f69f57a56,16,44),(0xffb154466ca881b14aba98,16,45),(0xa284fcb099d004fb70a1e0,16,49),(0x93d9e9c8e0642185e2373e,16,54),(0x5e50b8fcf8a55783803bac,18,35),(0x2a08601564d7167a0a98de,19,53),(0xd86a598f63c99f348e008,20,24),(0x13b6e08986f124a8a641ee0,20,50),(0x20aeb3ff1f3c4719a1f79b0,20,53),(0x68c3e0ed97c2224c711fec,21,21),(0x5f71909b5f101f00a51e88,21,29),(0x25e7e0e5f108de57b155f4,21,32),(0x3c8b7242a7543f6def497e,21,48),(0x31c919e6fab56133cc4b84,22,22),(0x353ddde2b8725536bb9d8,22,35),(0x3e344e7c57148a27225556,22,49),(0xb797f4b57481dfe1fd7f08,24,24),(0x27059c10076e8a615bad94,24,25),(0xa8a6923761bba64368f5a4,24,34),(0x28fe30bcef9464d02b541c,24,53),(0x49e8f3ec76124c5f4146b8,25,26),(0xeabf8684c3f42002b172c8,25,29),(0xb27a3e1d9baacd1a4248b4,25,33),(0x17790e4a0c804b57e20930,25,39),(0x127f171454f375cfe321038,25,49),(0x189807afcb89cf71da18848,25,51),(0x17d6df2843d2d962a227f70,25,55),(0x166bd32710d87110fee6ba,26,39),(0x5f44f2acd08616524e7a8e,26,46),(0x897c23410decf6e646b8c8,26,48),(0x1e70d7e0900fd1e6d5bbe20,26,49),(0x6edd398fafe6365d9dc03a,26,53),(0x43c00ca1d7b4da186e2f4,27,35),(0x21d848d5fcbdcfa783dd4,29,29),(0x3298c6edab9ed380120ea4,29,39),(0x55789afa587aa3621d4616e,29,47),(0x111b7447804bc9fd7914b28,29,53),(0xfeb42d4890d74379d7010,30,39),(0x84d521c0d16b023450ca1c,30,44),(0x18f8e8448aea661112c83b0,30,51),(0xbad3d5de3628cf9df71c8,32,39),(0x102098e970146794109fd92,32,48),(0x2d33bed61d186552712398e,32,49),(0x19427e04041201169e515d2,32,52),(0xf1244edc03c43a5452285c,33,35),(0x13f84f78735e8356e4ca4c,33,39),(0xab67dbb18ba8ed2fe704f4,33,44),(0x202704eac46ee270f9f3f0,33,46),(0x2a343e0ad46fa21af0dd41c,33,48),(0x2499e01670a18ea65b082da,33,49),(0x5dd2dfff4ab833bbdda606,33,53),(0x1e788435d3ad5a6af52f94,34,39),(0xbe8ca3205a7db2ad697d4,35,42),(0xd157556d516a375e96ee,39,41),(0xfe654d95610d928e6c251,39,43),(0x5cb5d6ba8d4d33cfde5c7,39,50),(0x9aabb84df94a11e845f49,39,53),(0x9c79b7dd5738113f431e4,39,54),(0x150b93e5b7121a7a1a2fe6,40,49),(0xa2b993d6b0ea4e44a9a61,40,54),(0x41431fe59261955611f413,41,49),(0x30e2238aa130277b4b2979,42,43),(0x448de57480eed33f1e418d,42,55),(0xb542a59e8a2c4a34ec8b2a,45,45),(0x2dbd3e8e0545831cc2eff1,45,50),(0x32ed0bf13077ff3d18218ee,46,55),(0xb26fc617f8176791fd8feb,47,54),(0x3cf5230528426f5dae1bd56,48,53),(0x32e948209f118574ea9a7c1,48,54),(0x450c61bf99b48e33add339e,48,55),(0xfd431ea9474ad8a2ad763e,49,54)]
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
theorem conclusion : AffineWireTree.Solves t1704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1704

namespace W113Vega13.C00.N1705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10eb28e4252ea3ee2ac,0x1001010111102,[.raw 2 0x1f7755f 19 0x531052d0220021a02190218020e0a0f013702]⟩,⟨2,0x862ec61fa3ab360091a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x9b007bf22abb07f8cc,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013701340133022302090a]⟩,⟨2,0x121ff32a9f4b3a11958e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2bdcc5aefbc3a5a80c6,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013701330132020908]⟩,⟨2,0x4a7cc4d19625cc89e0a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x341e00ba78c17d3359a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x7b56202c61cd1e5313c,0x1001010111002,[.raw 2 0x1f7757f 12 0x13301320131060137020204]⟩,⟨2,0x4026f076e54662551f0,0x100201010011,[.raw 2 0x37fddf5 12 0x1370133012b060134020904]⟩,⟨2,0xb74e7fcee61a2e28b5e,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2d0a99fcd51de1bb95a,0x1001000111002,[.raw 2 0x1f7f57f 19 0x1310205350532052f041f021b0219020e0f0f]⟩,⟨2,0x95576a8f9911da7fc2,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13701340133022302090a012b02]⟩,⟨2,0x14fda6f1f455a94258c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x287a2a38587aec6bdda,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1705.length) := [(0xaa4f6f2ad9e3ee78c04,2,39),(0xe3e327b256f399e45b8,3,15),(0x159b0d73a5d362b43b08,3,30),(0x6222702d534fd75a18,13,13),(0x21a5d3e910c697a1d54,13,14),(0x172f675c574d2c6e9ecc,13,48),(0x116dc614d494f25d9f66,13,49),(0x221d45e3c022ac2afbe6,13,54),(0xd2457820edba9fbbf8c,14,14),(0xbd5054731c731bd0afe,14,45),(0x1f7a6688e1d3707e8ac,14,54),(0x2083729efe09e9a7bf6,14,55),(0x3b59116df2cdb47aa98,15,44),(0x5a908446ff396c00ea,15,45),(0x973f3d9eec7d48b76b4,15,49),(0x21c7ce95ca5ccafa6fc,16,33),(0x7c7c63143dbb328e030,16,54),(0x2dde6fbd3b396ec980,17,29),(0x6a47dc92744087938d4,20,32),(0x15b3a1863586e8beee0,21,24),(0x52c7449bcdf06c8e518,21,29),(0x3609f4217b0bedba4c4,22,22),(0x7de1547556714cd6f18,22,25),(0x3936311135f9e2f91fc,22,30),(0x6978341ac46a07351b8,22,52),(0x9cb2e63ff9da8e3db74,23,32),(0xca63e7815e22f38daac,23,35),(0x140532f676761c255cc4,24,24),(0x49d55e8bef0ef723a8c,24,28),(0xac24b468f1467f8030,24,39),(0x7d3c5aefe2d7b55e7c6,24,52),(0x24ebae4970e671d705a2,24,55),(0x6e01399e763f335aa18,25,29),(0x86c21c5f2b90eba7636,25,49),(0x1a6608f3c35bc206baae,25,51),(0x26191b3836035eb4d21c,26,35),(0x1a0d102d1f5c84ab8a,26,39),(0x179662021d11b0b436d8,26,48),(0x2987cba6d9b7d59d2580,26,49),(0x1f3b43a4829da7c3a5dc,26,55),(0x248c979f8173f5bd084,27,27),(0x8d882658fc33396e5ec,28,32),(0xcb17de268fc33755efc,28,51),(0x1b6fb9927b5aa6fb998,29,29),(0x4f5901533251d48abbc,29,32),(0x561f10fb4c824e6649c,29,47),(0xb613ef72ade2e6cd7aa,29,55),(0xc20f7bc59dd1d296ac,30,31),(0x3edf9ee979239698fc4,31,35),(0x1f60dc41fa6812a82,31,39),(0xead60e227170d2de052,31,51),(0x1594cb4cdc33f8945aa,32,44),(0x35283a0ff9793a71242,32,49),(0x49a020f7ca7875cd75c,32,53),(0x114de3c3b8ac37b8e348,33,35),(0xf078131d0cb3c505716,33,44),(0x1149c2c355eb0b82f000,33,46),(0x825d34f2abb63ac8426,33,48),(0x1155f3d60cdc89ae0ec2,33,49),(0x239e32fa0151dc92cbba,33,55),(0x4ebe385f1f0a7bcfe38,35,39),(0x3ab4d4f0632322d13a,38,45),(0x31638cb0a2501395ce0,38,49),(0xb3e7295c13bf47bf,38,55),(0x22633da8ef68b65f1e5,39,43),(0x7297856b4af1ff7102,39,45),(0x40a43e979cc65ccaa0b,39,51),(0x1c04320b2c30ebf004d,39,54),(0x199bbb9df54f677e8c3,40,43),(0xddb3b13247e85344e8,40,54),(0x76c3fcc398ba6f7dce,41,49),(0x20191ae27af12b723d8,42,43),(0x567796dccf9ae254eaa,43,44),(0x62c44d8f979943bc570,45,45),(0x176acb20df1559802d82,48,54),(0x9146997d98b99cd7f4f,49,53),(0x40fb5777c32ff678cc2,49,54),(0xb06a60f263a091fe5c,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1705

namespace W113Vega13.C00.N1707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x15c72c4879a6ae2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x2271f3bb35ab34a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x3c411be30a04ca,0x110201010001,[.raw 2 0x35fddfd 10 0x12f0201360202020106]⟩,⟨2,0x2d67e2002b92f22,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040136020204]⟩,⟨2,0x25cb804de9fefe,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x179110445dbc6b0,0x1001210101100,[.raw 2 0x1f7775f 10 0x136020204012f020104]⟩,⟨2,0x3479577625a2da,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0xe104ebdba48c2c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x3e624faf6a3284,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1707.length) := [(0xa10539e77363d18,1,33),(0xa5bc1716a43202,1,39),(0x2f4ad7c481fba4,3,39),(0xd43913e50432112,4,46),(0x2e58a8cae771e2ec,4,48),(0x11f95706e6e75b40,4,54),(0x11ef24f7d140b2,10,42),(0x6995b4f55118402,10,48),(0xd2f156349bd21c,13,14),(0x34642d6b2b341a0,13,44),(0x67a4c9990ec80a,13,46),(0x1efb8e135a2a7d6,13,49),(0x357c9eb8fdf6b7e,13,53),(0xcb41bc6a15298c,14,14),(0x91e229f5c2bf0c,14,16),(0x3fbd159ca7ec44,14,20),(0x208772efef20580,14,24),(0x1deb037a637b32,14,39),(0xf470e3083376d2,14,44),(0x27ffe1109b5a064,14,53),(0xf27325389f5d1c,15,43),(0x105978aa2855570,16,22),(0x863cdacb748268,16,43),(0xb91bf4a6000b70,16,53),(0x77d63450b989f8,19,35),(0x46e45768988e4,21,22),(0x5a21943d04a5a0,21,24),(0x13197db328d710,21,29),(0x24e15afb6146250,21,32),(0x1077ae2e5d182e4,21,33),(0x1a0165a53ffe9ba,21,51),(0xe7983fb530235c,22,22),(0x28ed9fdbc0a2dc,22,25),(0x477b7f2778e644,22,31),(0x30abf810c9f1e4,22,33),(0x137b9da8f228308,22,36),(0x297a343ac0569b4,22,47),(0x2a73d20e24bd7d4,23,35),(0x1b1c2440ac575fc,24,24),(0x69a876202c9968,24,25),(0xa5c1849d94d372,24,53),(0x8ac549145c9acea,24,54),(0xd56423126b058,25,26),(0x13027adc186594c,25,29),(0x14c5240f222f39e,25,51),(0xd89a90e5e9ef80c,26,35),(0x250ee5116d509dc,26,44),(0x3e6d01d3b4484b0,26,46),(0x4508d1164e79b0c,26,47),(0x21a701d360a6858,27,32),(0xb0f9d0b1529420,29,29),(0x7c3c5317857d84,29,31),(0x2feb762886d3744,29,35),(0x1852e4f15cf1f66,29,44),(0x1c0cf68a7017c7c,29,47),(0x83d9ba0080b886,30,49),(0x25b195e803ad93c,32,43),(0x2301b702ed4b4a8,32,44),(0x1939f3365f44d46,32,48),(0x1bf22e544779fe0,32,49),(0x713f54a4700695e,32,54),(0xc4c9d3cfc3fd188,33,35),(0x848b8c130db7644,33,36),(0xf369388ed60fa,33,42),(0x16a865f2bfb12c,33,44),(0x5adfaa4e0f5d60a,33,48),(0x12cf628369e84dc,33,49),(0x7772c702e27bca,35,38),(0x4a99d915be6890,35,39),(0xc1848dd067c42c,35,41),(0x65a717426a6c74,38,44),(0x127c63721ea2d7,38,53),(0x1dd348a4332e18,39,43),(0x466501cc11fca,39,51),(0x223ab1ef99e244,39,53),(0xf94d58778ce8d,42,43),(0x1bc93801fb70dbd,43,44),(0x72e8272a0bc852f,43,47),(0x2767b18a6bfb28f,43,52),(0x6f8a76c5bb3574,46,53),(0x2a21f28c41f8280,51,53),(0x149a0510141cd4f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1707

namespace W113Vega13.C00.N1708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x534b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x217eb,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c0205350532052e0a24041d021b021902140f11]⟩,⟨2,39291,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x3622f,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013202]⟩,⟨2,0x3216a,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13102053605321424021f041b0219020e140f]⟩,⟨2,55441,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1708.length) := [(6688,0,0),(13567,0,1),(13335,0,2),(14700,0,3),(14200,0,4),(13976,0,5),(13862,0,6),(14707,0,7),(14745,0,8),(14561,0,9),(13740,0,10),(14920,0,11),(13918,0,12),(0x403277,1,1),(13585,1,2),(0xbceb8,1,3),(14000,1,4),(14020,1,5),(14131,1,6),(14459,1,7),(14750,1,8),(14770,1,9),(13549,1,10),(14763,1,11),(13784,1,12),(0x187c00,1,35),(0x28dc5,1,39),(0x38ca57,1,47),(0x83aea,1,48),(0x70a5f,1,51),(6429,2,2),(14949,2,3),(14634,2,4),(13864,2,5),(13762,2,6),(15066,2,7),(14650,2,8),(14232,2,9),(14152,2,10),(14936,2,11),(13929,2,12),(6779,3,3),(13958,3,4),(14236,3,5),(14178,3,6),(13647,3,7),(13621,3,8),(13939,3,9),(14337,3,10),(13696,3,11),(14540,3,12),(0x3bcf7,3,35),(50269,3,39),(0x23b3dc,3,44),(6772,4,4),(14269,4,5),(14503,4,6),(13701,4,7),(14455,4,8),(14819,4,9),(13420,4,10),(14084,4,11),(13832,4,12),(13725,4,39),(6989,5,5),(13858,5,6),(14373,5,7),(14136,5,8),(14148,5,9),(14156,5,10),(14488,5,11),(14282,5,12),(6752,6,6),(14550,6,7),(13920,6,8),(13754,6,9),(14570,6,10),(14716,6,11),(14663,6,12),(6714,7,7),(13930,7,8),(14271,7,9),(13970,7,10),(13564,7,11),(14117,7,12),(6677,8,8),(13328,8,9),(14941,8,10),(13713,8,11),(14739,8,12),(6482,9,9),(15294,9,10),(13683,9,11),(14798,9,12),(0x1029b3,9,22),(6512,10,10),(14600,10,11),(13503,10,12),(0x4c13a,10,13),(0x3823a7,10,35),(0x3e8b6,10,51),(6562,11,11),(14105,11,12),(6739,12,12),(0x212b7,13,35),(0x93b85,13,49),(0x37508,13,53),(13539,14,22),(65027,15,49),(0xc1b19,16,49),(0x2b301,20,24),(0x10f2fd,20,36),(25294,20,43),(0x18a4e,20,44),(0x833f2,20,46),(0x1fc2b,20,47),(0x1b961,20,48),(21092,21,43),(92961,21,54),(0x1c9b3,22,22),(93879,22,29),(0x24403,24,25),(6162,24,27),(0x3c350,24,29),(0xc5efe,24,36),(26533,24,39),(10055,24,42),(20853,24,46),(0x3317c,24,48),(0x576e3,25,29),(0x236bd,25,43),(0xad932,25,49),(0x818b2,26,49),(0x31e34,29,29),(0x3ea94,29,32),(0x9ed9d,29,44),(518,29,51),(0xa0bef,29,53),(0x2fb04,29,54),(0x43f99,32,44),(0xf8aff,32,49),(0x2c857,35,39),(0xe115d,35,49),(0x411348,35,51),(0x167ff8,35,53),(73672,35,54),(0x2735bc,36,43),(0x2b75af,36,54),(1141,39,43),(46337,39,51),(241,39,53),(69016,39,54),(34232,42,43),(0x2b024,43,46),(0xa911b,43,49),(0x1e3ad,43,53),(0x194425,44,49),(0xeb3d8,44,51),(0x719dd,44,53),(0x1a04f,46,49),(0x4e1e9,46,53),(0x1dfaf3,46,54),(0x10db9d,47,51),(0x80c58,47,54),(0xc6c84,48,49),(0xe362a,48,51),(0x880a1,48,53),(0x49758,49,51),(0x1c7314,51,51),(0x1e54f,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(571,![17,-1,40,-15,-38,14,36,-37,13,36,-38,-22,-24]),(510,![4,5,-22,28,16,18,35,11,13,-13,17,-40,-35]),(13676,![4,-3,1,-2,0,0,-4,2,2,0,1,-1,-3]),(263,![38,36,38,-30,9,8,0,-22,-40,-40,37,-38,25])]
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
theorem conclusion : AffineWireTree.Solves t1708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1708

namespace W113Vega13.C00.N1710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xcfdf49455f23b168a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x1031fd2336adc431a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x1dbdeaa59510e7b78,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x6efa3900eaa8560d2,0x210101010001,[.raw 2 0x3ddddfd 12 0x12f0201340133012e020108]⟩,⟨2,0x5125ae77a64b29fd4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,0x1f06fbcc30ff48734,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013402]⟩,⟨2,0x9cbcb97ee717e6ab8,0x1201011010011,[.raw 2 0x1f75df5 17 0xa2e052b022102190218040d0f0d013302]⟩,⟨2,0x80cc6e0579af9d7a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x180769ec509ed129c,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,0x4ec0c5c201981d842,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1710.length) := [(0x8a0c1f51641f422f6,1,39),(0x2e3bb879e25b172d2,1,42),(0x116b37ac42058f500,2,39),(0x6099e7602d5514db0,3,21),(0xca9d4ab00103288e,3,41),(0x4e67403758c53338e,4,39),(0x6857d3f46e7047254,6,21),(0x400b3048edc4f7e70,13,13),(0x6348cfceab0fd5c0,13,45),(0x12d7d3e9689a7806d6,13,46),(0x1b92319da0e7d36cec,13,49),(0x14c6b8e3171fb960c,14,14),(0x1d92a222bc54a7b78,14,22),(0x74e426126ed03fd74,14,31),(0x1aef925f0eb8b8b74,14,35),(0xf4d5e538cfc659d6,15,48),(0xf828ea03819522a4e,15,49),(0x190ce66c98d35750c,16,16),(0x2d98c9f593d8792a6,16,45),(0xa477b00a8843bdde2,16,52),(0x563c2a65bea7ac34a,19,44),(0x36e70ec9700da586c,20,24),(0x20a2bbaf35c3987f2,20,44),(0x1259ec9779df8ed48,20,48),(0x3337f1d214bc0dab0,21,32),(0x1c483ed8dec49f4d80,21,35),(0x4036128dc6e2cd48,21,39),(0x3a3da87a324c5046,21,48),(0x8cbe93fa534ee56c,22,22),(0x44425b893fd4ce6e4,22,26),(0x4a87a0de4273e8c98,22,31),(0x8535f844a41abbfb0,22,35),(0x5c0f678dafc225b66,22,52),(0xaf08383dd92403c8e,23,52),(0x70581169c77230ff4,24,24),(0x8814315ca5d26df38,24,25),(0x254dbb9a4d53884d8,24,30),(0x3d9a13777defae40a,24,44),(0x122c4e6640289f590,25,26),(0x691a1358e13c0309c,25,27),(0x9c2202f6fc2c787d4,25,29),(0x295d17c5f349ee234,25,33),(0xbc5220f8827336ee,25,39),(0x3fd56dc6210fc42ba,25,48),(0x1ce9d26b19e009fcfc,25,49),(0x9229f0da658e9e23e,25,52),(0x25f76b26b7dfb7fe4,26,31),(0xc477bbf24970a6230,26,35),(0xe250c96b716f021ea,26,44),(0x1278c76ea96851d092,26,46),(0x11f00315c00233ff54,26,48),(0xb96d84a9c865ffc8,27,39),(0x563c2a65bea7ac34a,27,44),(0xca5060948a791c8c,29,29),(0x54dab4d28142843a,29,39),(0x800a4c0f50b9a8b2,29,44),(0x182220dec0d46ffa8a,29,47),(0x44e6cd0a15e07952e,29,48),(0x6c5350e73a0962bac,29,49),(0x2b429ba82d211432,30,43),(0xcdfe34c85660f3658,30,48),(0xdcff22558d1ca5ac0,31,35),(0x1f3a225f55d2d504a,31,46),(0x1a1fb682d76f20a0,32,32),(0x11e493069c32d98a,32,39),(0x1b7c51a3355a9530f0,32,48),(0xe0adc635025128ed2,32,49),(0x165ce369691da08b06,32,51),(0x16215c7fb9b0ae9778,33,36),(0x5b1e27ff0c98c978,33,39),(0x3f9bf881841902b96,33,44),(0x13dfacbd5354be2422,33,49),(0x43f2c76ebc2c4e8,35,40),(0x21592507e8c3a59c0,35,42),(0x1034071ed7137171,39,44),(0x27a28c7fb39e0d2de,39,47),(0x38738677c73c1c89,40,52),(0x162bb1ad7d079b61a,42,52),(0x5f376f0b18599f100,45,52),(0x447217f8dee6be3b88,46,52),(0x2fffb8526f9eb91e08,47,49)]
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
theorem conclusion : AffineWireTree.Solves t1710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1710

namespace W113Vega13.C00.N1711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6ccbc9d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x2eec584b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x199bcb70,0x1201011010011,[.raw 2 0x1f75df5 17 0xa2e052b022102190218040d0f0d013302]⟩,⟨2,0x14a4cd38,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x3838ff8,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310207040134020204]⟩,⟨2,0x162bfe38,0x1001010111102,[.raw 2 0x1f7755f 19 0x531052d0220021a02190218020e0a0f013402]⟩,⟨2,0x12f5073c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1340202040131020704]⟩,⟨2,0x163ab90,0x210100101100,[.raw 2 0x3ddf75f 17 0x133020a2e052b022102190218040d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1711.length) := [(0x27a00bc8,1,13),(0x4f838ac,1,14),(0x2b812e5c,2,14),(0x234f9854,2,31),(0x14f7f0c6,2,39),(0x16b54c588,2,52),(0x2920f1e98,3,3),(0xb3a66ae0,3,13),(0xbd924858,3,25),(0x19155810,3,30),(0x2d5ddff4,3,31),(0xd12da9de,3,35),(0x770db8e,3,38),(0x2ce389fc,3,44),(0x2432d4fc,4,39),(0x2af5853c,4,44),(0x1d95eb282,4,47),(0x3a5f7b20c,4,49),(0x81b6d632,4,52),(0x5bb5cdf8,6,24),(0x1904eb60,6,26),(0x4283aa08,9,25),(0x1e0b9028,13,13),(0x22d6ce42,13,49),(0x67b6b2c,14,14),(0xc015c00,14,26),(0x36fcd38,14,27),(0x112f0218,16,35),(0x452e710c,22,35),(0x2be084b0,24,24),(0x2a2a9070,24,32),(0x244b7ac,24,38),(0x7023a634,24,52),(0x25ea0e78,25,29),(0x6ce4d010,25,35),(0xa3e604ee,26,35),(0x8536c0,26,38),(0x154ccfc,26,39),(0x6edbf718,26,44),(0x3a5d5cac,26,45),(0x11d681c8,29,32),(0x347e9a6c,31,35),(0xa351f60,32,32),(0x1b69425c,32,44),(0x19155810,32,49),(0x2ddae6fc,32,51),(0x74d63d18,32,52),(0x30ee3d30,33,51),(0x30f46cc8,33,52),(0xc78218c0,35,35),(0x109b66a2,35,38),(0x4fa2a31,35,39),(0x4445d2c1,35,46),(0x68ae47dd,35,48)]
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
theorem conclusion : AffineWireTree.Solves t1711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1711

namespace W113Vega13.C00.N1714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x81bc6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x27668,0x210101011100,[.raw 2 0x3dddd5f 8 0x13202012e022204]⟩,⟨2,25579,0x200100111000,[.raw 2 0x3fdf57f 22 0x13302022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x44c27,0x100100211000,[.raw 2 0x37dfd7f 22 0x13302012a01290128012701261421141a461501af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1714.length) := [(6047,0,0),(12661,0,1),(12033,0,2),(13250,0,3),(13061,0,4),(12064,0,5),(12502,0,6),(12996,0,7),(11604,0,8),(13179,0,9),(12933,0,10),(13646,0,11),(13075,0,12),(6288,1,1),(12906,1,2),(12661,1,3),(12374,1,4),(12803,1,5),(12793,1,6),(12661,1,7),(12835,1,8),(12470,1,9),(12654,1,10),(12651,1,11),(12506,1,12),(5894,2,2),(13271,2,3),(13251,2,4),(11783,2,5),(12481,2,6),(13016,2,7),(11350,2,8),(13297,2,9),(13153,2,10),(13907,2,11),(13174,2,12),(6005,3,3),(12247,3,4),(13456,3,5),(12897,3,6),(12441,3,7),(13731,3,8),(12211,3,9),(12266,3,10),(11561,3,11),(12331,3,12),(0x4be25,3,36),(0x1cbe21,3,46),(0x34039b,3,47),(6083,4,4),(13426,4,5),(12969,4,6),(12624,4,7),(13278,4,8),(12215,4,9),(12185,4,10),(11988,4,11),(12298,4,12),(5843,5,5),(12266,5,6),(12878,5,7),(11445,5,8),(13326,5,9),(13214,5,10),(13809,5,11),(13203,5,12),(6239,6,6),(12598,6,7),(12516,6,8),(12891,6,9),(12904,6,10),(12887,6,11),(12826,6,12),(6218,7,7),(13290,7,8),(12440,7,9),(12541,7,10),(12046,7,11),(12509,7,12),(0x2839e,7,46),(5219,8,8),(13585,8,9),(13382,8,10),(14830,8,11),(13381,8,12),(6075,9,9),(12310,9,10),(11819,9,11),(12227,9,12),(6237,10,10),(12067,10,11),(12381,10,12),(0x1f64f1,10,22),(0x1ce21d,10,25),(0x68792,10,31),(0xd28bd,10,48),(5369,11,11),(11967,11,12),(6189,12,12),(86599,13,22),(0x22c8b,13,25),(8158,13,36),(19747,13,48),(0xac942,13,51),(73714,15,22),(22179,15,25),(0x6ce26,15,51),(76788,17,22),(0x5849f,19,51),(54362,20,21),(0x6308c,20,24),(88985,20,25),(0x9f0a0,20,26),(0x3582f,20,29),(0x8a8ca,20,32),(65394,20,33),(0x8c34e,20,44),(0x4d2a9,20,47),(0x7e255,20,49),(0x64df2,20,50),(0x2e882,21,24),(37909,21,29),(0x39a74,21,44),(32296,22,22),(0x24bab,22,26),(86309,22,27),(0x254ca,22,33),(21453,22,39),(0x1b87f,22,50),(17705,23,29),(5212,23,51),(63319,24,36),(21534,24,46),(24545,24,47),(0x95e7b,24,48),(0x108f5b,24,51),(0x41186,25,25),(14799,25,29),(6011,25,30),(0x27634,25,33),(20745,25,36),(11844,25,40),(9262,25,41),(0x6133a,25,50),(8215,26,39),(0x86eae,26,46),(0x46130,26,47),(0x190f4f,26,48),(35131,28,51),(0x1b46a,29,35),(0x19a4f,29,36),(1854,29,39),(0x192a8,29,47),(0x6f08a,29,48),(0x4aa47,29,51),(0x42180,30,51),(0xc5120,32,48),(0x2477a,32,51),(10321,33,39),(0xad67e,33,51),(0x24b1c2,34,48),(2644,39,44),(52362,39,50),(722,40,49),(96123,44,45),(0x2c4ad,44,47),(0x12cf75,44,48),(97485,46,49),(0x263d88,46,50),(0x62ecf,47,48),(0x424107,47,50),(0x110582,48,49),(97711,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1320,![2,1,2,-2,-2,2,-1,-1,3,2,-2,-2,-4]),(115,![22,6,21,-24,-17,16,-6,-12,34,19,-19,-19,-40]),(740,![22,-10,32,-25,-31,39,17,-6,40,-27,-21,-38,-22]),(971,![16,5,17,-16,2,9,-7,-15,40,-7,-5,-37,-6]),(1607,![1,0,2,-2,-2,-1,-3,0,-1,-3,-4,2,3])]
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
theorem conclusion : AffineWireTree.Solves t1714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1714

namespace W113Vega13.C00.N1715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x70afb,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x57f83,0x100101011002,[.raw 2 0x37ddd7f 8 0x130020133022204]⟩,⟨2,0x25f92,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013302]⟩,⟨2,11898,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,10677,0x210101011100,[.raw 2 0x3dddd5f 8 0x13202012e022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1715.length) := [(11054,0,0),(21814,0,1),(22317,0,2),(21301,0,3),(21351,0,4),(21630,0,5),(22107,0,6),(21340,0,7),(21963,0,8),(22292,0,9),(21675,0,10),(21668,0,11),(22030,0,12),(10905,1,1),(21391,1,2),(22241,1,3),(22435,1,4),(22276,1,5),(21713,1,6),(22034,1,7),(21969,1,8),(21442,1,9),(21925,1,10),(21926,1,11),(21206,1,12),(0x27d599,1,47),(0x20e93d,1,48),(11413,2,2),(21462,2,3),(20978,2,4),(21703,2,5),(22218,2,6),(20880,2,7),(21608,2,8),(22271,2,9),(21515,2,10),(22038,2,11),(22062,2,12),(10797,3,3),(22392,3,4),(22339,3,5),(21814,3,6),(22111,3,7),(22535,3,8),(21613,3,9),(22231,3,10),(21408,3,11),(21465,3,12),(0x285c7,3,13),(0x1c40f,3,44),(0x8f2e5,3,46),(0x967a6,3,47),(11060,4,4),(21942,4,5),(21615,4,6),(22922,4,7),(22130,4,8),(21513,4,9),(22031,4,10),(21794,4,11),(21756,4,12),(0x325e88,4,48),(11104,5,5),(21439,5,6),(22360,5,7),(22536,5,8),(22250,5,9),(21570,5,10),(21326,5,11),(21398,5,12),(10838,6,6),(21862,6,7),(21663,6,8),(22288,6,9),(21566,6,10),(21705,6,11),(22278,6,12),(11059,7,7),(21972,7,8),(21048,7,9),(22516,7,10),(22072,7,11),(21364,7,12),(0x12fc8f,7,44),(11049,8,8),(21534,8,9),(21591,8,10),(21823,8,11),(20894,8,12),(10703,9,9),(21653,9,10),(22218,9,11),(21478,9,12),(0xc7282,9,46),(0xec477,9,49),(10964,10,10),(21974,10,11),(22266,10,12),(10780,11,11),(22646,11,12),(11260,12,12),(55219,13,13),(0x57d2b,13,48),(0x87fd6,14,35),(0x35269,16,25),(0x243e3,20,25),(0x1aa678,20,43),(0x22de5,20,44),(0x3ffb4,20,50),(73561,21,29),(82879,21,49),(64833,22,46),(0x2f0cb,24,25),(0x2ec0a,24,29),(0x788df,24,34),(0x3b0a1,24,35),(0x2452c,24,36),(6333,24,39),(0x358f9,24,44),(28440,24,46),(0x1cd76,24,47),(0x143683,24,48),(29237,25,25),(0x26352,25,29),(0xb2e9f,25,34),(0x9f680,25,35),(10038,25,39),(0x3a092,25,44),(0x1ed61,25,47),(0x1ccc5,25,49),(81,26,34),(0x11d18e,26,35),(29083,26,39),(5889,26,40),(41612,26,47),(0x18900,27,49),(0xb632a,29,35),(0x3091d,29,44),(8113,29,45),(0xf456c,29,48),(95238,29,49),(0x1c3f7,30,44),(0x748ee,34,35),(0x463df,34,43),(0x61f0f1,34,50),(94683,35,43),(0x145b96,35,44),(0x16c245,35,45),(0x47db56,35,46),(0x45fcb2,35,47),(0x15af0d,36,43),(0x4c64c,36,50),(764,39,49),(0x238b8,39,50),(4208,39,51),(39586,43,47),(0x16f258,43,48),(0x181b66,44,48),(0x96fd2,46,49),(0xc528e,46,50),(0x2decf,46,51),(0x19f880,47,50),(0x21f1bd,48,48),(0x113680,48,49),(0x5046b,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21482,![2,-1,4,-2,-4,0,1,-3,0,1,-2,0,0]),(225,![23,-12,40,-21,-36,1,13,-35,0,14,-23,-5,-2]),(0x1e43e,![2,3,0,2,-1,-2,-4,0,-2,1,-1,3,1]),(46839,![2,-3,4,-3,-3,-1,1,1,-2,-1,-2,0,1]),(577,![21,-33,40,-33,-29,-14,7,6,-15,-7,-20,0,7]),(23284,![2,-1,0,-1,-1,3,-1,2,2,-1,0,-3,-4]),(166,![2,13,2,40,-30,-11,-20,37,1,16,-27,-3,12]),(780,![5,12,23,-34,-40,19,23,-26,17,-22,-16,-13,-4]),(261,![4,-19,13,-22,-10,-30,11,-10,-32,1,13,19,40]),(6852,![2,-2,-1,2,1,2,1,-2,-3,-4,0,4,-3]),(554,![21,-21,-7,22,5,20,13,-20,-30,-40,-4,36,-29]),(2079,![5,13,-11,-29,16,40,-5,-2,-38,21,-3,-9,3])]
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
theorem conclusion : AffineWireTree.Solves t1715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1715

namespace W113Vega13.C00.N1716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe30758448,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x348847eb3,0x110101011002,[.raw 2 0x35ddd7f 10 0x130020a040132020204]⟩,⟨2,0x87b91a499,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201320203020206]⟩,⟨2,0x3f7f71878,0x1001010101112,[.raw 2 0x1f77757 10 0x1320203020206012f02]⟩,⟨2,0x1d4add758,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013202]⟩,⟨2,0x63016dd4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x21e234c00,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13202012a012901280127012614214620141a01af11]⟩,⟨2,0x77da8c50,0x1201011000011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x2cd4fccc4,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1716.length) := [(0x96422c780,1,13),(0x2be3c34ba,2,39),(0x2e397aa816,3,13),(0x18ef897d0,3,15),(0x2e1ce4ae18,3,22),(0x13f098fd6,3,26),(0x58e1ebb74,3,38),(0x4193d2ed97,3,43),(0x15649d2938,4,16),(0x16f395c108,4,29),(0x541a791db,4,39),(0x62dc7df6,4,40),(0xc9ac6f2635,4,48),(0x3912518b5a,4,49),(0x58551d5cf6,4,50),(0x16a59d2d7e,10,47),(0x16a59d2d7e,10,49),(0x4a570eea8,13,13),(0x1a28dcc30,13,25),(0xad2b7d676,13,48),(0xd52665cd8,13,50),(0x53f06a25e,14,14),(0x102370978,14,21),(0x127edbb06,14,22),(0x2b23422ea0,14,35),(0x36c43efe,14,39),(0xc77c4be8,14,44),(0xc77c4be8,14,49),(0x3c6d4c538,20,32),(0x490d352d4,22,31),(0x9b163be96,22,35),(0x537a5b888,24,24),(0x7caea8e44,24,25),(0x537a5b888,24,29),(0x497325da4,24,30),(0x13fdc71d00,24,36),(0x643723762,24,43),(0x3d3b70abc,24,44),(0xb723e20ec,24,47),(0x7bfc92e,24,48),(0x750578dd0,25,29),(0xd37d82c48,25,35),(0x35c7715dfc,26,35),(0x1310572e70,26,44),(0x3319be3f8,29,32),(0xf4c8dbebc,31,35),(0x20eac58ea,32,39),(0x8c38205d4,32,44),(0x300489ff6a,32,47),(0xdf899c2f2,32,48),(0x11d3b2676,32,49),(0x20cdfa2498,32,50),(0x5f612f34,33,39),(0x51102b640,33,43),(0xc77c4be8,33,44),(0x927b5812,33,47),(0x112bc56f48,33,48),(0x86dc32b46,33,49),(0x68e1e30a4,33,50),(0x4468e428d2,35,35),(0x35abfcc84,35,38),(0x1ca4a7c720,35,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1716

namespace W113Vega13.C00.N1722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12c367ed,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020130020304]⟩,⟨2,0xe8cfe5,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013102]⟩,⟨2,0x1722b9f,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201320130012f06]⟩,⟨2,0x20a934,0x120101011001,[.raw 2 0x37ddd7d 8 0x12f020304013002]⟩,⟨2,0xd18650e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x2379e31,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102012f020304]⟩,⟨2,0x5993ce2,0x1001010120110,[.raw 2 0x1f777d7 12 0x1330130012b06012f020304]⟩,⟨2,0x2d63713,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x2ebe76d,0x1021010100110,[.raw 2 0x1f777d7 8 0x13002012f020304]⟩,⟨2,0x40127d2,0x1021010101110,[.raw 2 0x1f77757 8 0x130020304012f02]⟩,⟨2,0x5613483,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0xfc137d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x151eee8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1722.length) := [(0xa7ae2,0,0),(0x14f51a,0,1),(0x14f88d,0,2),(0x14f692,0,3),(0x14f505,0,4),(0x14fbd0,0,5),(0x14f8fd,0,6),(0x14f426,0,7),(0x14f134,0,8),(0x14f267,0,9),(0x14fa59,0,10),(0x14f2b0,0,11),(0x14f8d7,0,12),(0x6e48032a,0,35),(0xa7b52,1,1),(0x14f519,1,2),(0x14f63b,1,3),(0x14f899,1,4),(0x14f453,1,5),(0x14f545,1,6),(0x14f58e,1,7),(0x14fa71,1,8),(0x14f7b5,1,9),(0x14f30e,1,10),(0x14f907,1,11),(0x14f3d3,1,12),(0x57d6377,1,45),(0x325aa06a,1,52),(0xa7b5a,2,2),(0x14f643,2,3),(0x14f698,2,4),(0x14f47a,2,5),(0x14f53e,2,6),(0x14f224,2,7),(0x14f5cc,2,8),(0x14f42a,2,9),(0x14f4a9,2,10),(0x14fc0e,2,11),(0x14f704,2,12),(0x97c0fabf,2,36),(0xa7b16,3,3),(0x14f650,3,4),(0x14f631,3,5),(0x14f654,3,6),(0x14f63c,3,7),(0x14f65b,3,8),(0x14f62f,3,9),(0x14f62c,3,10),(0x14f653,3,11),(0x14f618,3,12),(0xf21170d,3,32),(0x11f443de,3,33),(0x435a6bc,3,38),(0x14d29e94,3,44),(0x42dcab5f,3,45),(0x330deb9,3,53),(0xa7b55,4,4),(0x14f665,4,5),(0x14f594,4,6),(0x14fa9b,4,7),(0x14f862,4,8),(0x14f811,4,9),(0x14f5c6,4,10),(0x14f16f,4,11),(0x14f3d0,4,12),(0xa7ac9,5,5),(0x14f4a7,5,6),(0x14f316,5,7),(0x14f171,5,8),(0x14f4c1,5,9),(0x14f6d7,5,10),(0x14fbe9,5,11),(0x14f674,5,12),(0xa78c9,6,6),(0x14f71b,6,7),(0x14f61f,6,8),(0x14f730,6,9),(0x14f74e,6,10),(0x14f8eb,6,11),(0x14f562,6,12),(0xbd99da3c,6,35),(0xa7ad3,7,7),(0x14fc88,7,8),(0x14f93c,7,9),(0x14f33c,7,10),(0x14f86f,7,11),(0x14f362,7,12),(0x156eeea7,7,29),(0xa8084,8,8),(0x14fb50,8,9),(0x14f159,8,10),(0x14f223,8,11),(0x14f1ff,8,12),(0xa7d5c,9,9),(0x14f382,9,10),(0x14f4a1,9,11),(0x14f3cb,9,12),(0x1a4316dec,9,35),(0xa7d4d,10,10),(0x14f79f,10,11),(0x14f92d,10,12),(0xa7883,11,11),(0x14f856,11,12),(0xa7d6a,12,12),(0x1a53f4b5,13,46),(0xa52cd1d,14,35),(0x15a1563d,14,36),(0x3727fc8,16,23),(0xb37c17,16,28),(0xa3d970,16,52),(0x3037592,18,53),(0xb9e392,20,39),(0x2aa0156,20,52),(0x23bdfe97,21,35),(0x30dfd86,22,35),(0x16ac2a8,22,39),(0x300f5b,22,52),(0x4d3f543,23,43),(0x163185f,23,51),(0x641894a,23,53),(0x892c72,27,39),(0xd823587,28,51),(0x568221c,28,53),(0x20a30d5f,29,36),(0xcb51cc,30,46),(0x1558590d,30,52),(0x1236fe1,31,39),(0xcfe6322,31,46),(0xc0ba998,33,36),(0x3d819bb,33,44),(0x14999465,33,46),(0x3a5fca7,34,51),(0x6c9ed3d4,34,53),(0x1a2e8385,35,44),(0xd260d5d4,35,45),(0x3bd53e2f,35,46),(0xf672598,35,50),(0x1c7f73fc,36,47),(0x9ae7102,36,51),(0x1004fefc4,36,53),(0x2572592,39,43),(0xdc6b41,39,45),(0x2c0910f,39,49),(0xb8d684,39,52),(0x52f742,40,43),(0x664c28f,43,44),(0x66f06a7c,43,46),(0x4b2e027c,43,47),(0x7d4f075,43,50),(0x2c584e5f,43,52),(0x2ed5b2c,44,44),(0x9955bd6c,46,48),(0x6223372f,46,50),(0x4a17793,46,51),(0xffffe0a,46,53),(0x795a07d,47,47),(0x3dfd5bd,48,49),(0x76f39cb,48,52),(0x17921179,49,51),(0x191ebc52,49,52),(0x4c4246ad,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1960e,![35,-6,31,0,-29,-13,-12,-17,-33,-40,16,16,36]),(23801,![5,-40,-37,0,14,2,-25,-25,2,15,16,40,6]),(0x1a75a3,![17,25,40,0,-22,5,-13,6,-21,-25,-3,-9,0]),(0xf61a3,![5,-13,-6,0,5,33,14,-25,-40,-8,-1,26,-6]),(0x1d4002,![40,-3,-12,0,21,-21,4,0,-1,-21,10,-5,-21]),(0x8e108,![16,-31,-16,0,-9,21,-6,-21,-38,-7,40,9,26]),(0x130212,![31,19,32,0,-30,-16,-40,24,-13,-14,8,-9,4]),(0x8cd17,![40,-6,-20,0,18,-39,-3,-14,3,-8,-11,35,-9])]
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
theorem conclusion : AffineWireTree.Solves t1722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1722

namespace W113Vega13.C00.N1723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x423108def260c78a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012e020a04]⟩,⟨2,0x7331108e6ac67a8ae,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0xa4c8e024bc3a440fc,0x110101010002,[.raw 2 0x35dddff 8 0x12f020131020304]⟩,⟨2,0x212191132f41dbf22,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013102]⟩,⟨2,0x11ab5ffaf4f2e9b3e,0x1001010120110,[.raw 2 0x1f777d7 12 0x1330130012b06012f020304]⟩,⟨2,0x1787c141f3c4dc9ba,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x9b3e2f318d5b0f46,0x111201000011,[.raw 2 0x357dff5 10 0x135020904012c020704]⟩,⟨2,0x161dc94b32b3d908e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x2223615c64795a38,0x1001210110100,[.raw 2 0x1f775df 32 0x3c3419312d302d2f0a2e232b01290126181b0e1942180a0d01be190135020304]⟩,⟨2,0xa309f5a420ac53ca,0x111211000011,[.raw 2 0x3575ff5 10 0x1350209020706012c02]⟩,⟨2,0x38562b13a529ac274,0x1021010101110,[.raw 2 0x1f77757 8 0x130020304012f02]⟩,⟨2,0xf0fe1738badde60a,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xaf390ced8593d0d8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x323ff734ceaae2a6a,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1330201350130012b020308]⟩,⟨2,0x4ae907d9befd826a,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201320130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1723.length) := [(0xeb0a71315187214dc,2,31),(0x30d40d41c77c0f05e,2,39),(0x4cc938ce306d13334,3,13),(0x12c95ec2829066a1c4,3,15),(0x7e9fdad763021dd7c,3,26),(0x5a0fe9c6f63a70788,3,33),(0x36d33f99eaede5df6,3,38),(0x31709940c27845658,3,40),(0xc1be11c2edb83efbc,9,32),(0x1ea141548b3a8279c,13,24),(0x471bf41fa6fed86a,13,40),(0x16c5060f86777a6f9a,13,46),(0x13f643b92c90e17f26,13,53),(0x3ba404140c8d1278c,14,22),(0x1eb29639f2314684c,14,31),(0x2c4711fa9496766de4,14,35),(0x25297b74e5afea0a,14,39),(0x82280869e68aab3aa,14,44),(0x433d07caf1957d3b4,14,46),(0x53ba90919de95ea8,14,52),(0xf892c7a3b1013f8,14,53),(0x356b490b51354757e,15,43),(0x514990f0377ef0bb4,16,44),(0x5684e8428beb3304,16,45),(0x14a219f69f022d3e4,17,43),(0x754a73c445dc21b28,18,35),(0xfa553807df1581b08,21,35),(0x3898a99f4ca49fc8,22,31),(0x46b8edd8584c40384,22,35),(0x2a708465616ca597c,22,45),(0x598218d2b22d5e17c,23,32),(0x645d286dbd8d314a0,24,25),(0x5905667784da511f8,24,29),(0x150427a746a83648,24,30),(0x1e7c18064848ddc2c,24,32),(0x3920b5ae8d5578ae,24,38),(0x6bdd9ccc139ddcd2,24,39),(0x995b3f3ff38bc422,24,41),(0x10a3a4ea193f980148,24,47),(0x5e8e22dbe33af35a8,24,52),(0x237c69b022763364c,25,29),(0xa9f78616a7c685b18,25,43),(0x212a7ba24c0703994c,26,35),(0x4adec70190871658,26,44),(0x73fd1664984a9fa0a,26,46),(0x66d3eee04b63c866e,26,50),(0x32f4663a9b9e9e1e0,28,32),(0x74690b1b5032401b0,28,35),(0x2e5df1a6cfa04ca2,29,39),(0x46a92b01d4b3316,29,40),(0x578b031eebf14b5d2,29,46),(0x46aab89c70b234580,29,50),(0xac19809a5bd640e94,29,51),(0x19995ee7705af1633c,29,53),(0x28b2e2498aab5400,32,39),(0x808daad7f6d3a4172,32,49),(0x378008787f63c893ba,32,53),(0x92292561debf22c,33,39),(0xc1667b04b783ce31e,33,44),(0x11eef9ef04214cb418,33,46),(0x19d72ba56ff4271de,38,43),(0x20ef2bc5d783f08a,39,45),(0x1a191bac0e6d06975,39,48),(0x1c46eb02be898b09,39,50),(0x2b1dba26de85ee83,39,51),(0x1a917a8e001f1e36,40,48),(0x13a873bae91eca3a4f,43,43),(0x554f513102d60a0d2,43,44),(0x907137f0eff0abb39,43,50),(0x6bc3d094509263f61,45,45),(0x8aba9cbaf57352d68,45,48),(0x19d47b1a7c442e10a,45,52),(0x1bd05a1f18f30722a1,45,53),(0x16e1c7c971f7214c09,46,48),(0x27263683cf1709e78,48,53),(0x2d70726e65386b906,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1723

namespace W113Vega13.C00.N1727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xe4168171d0b211db56,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201340130012c06]⟩,⟨2,0x13cda1bae24af229dda,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201340131012c06]⟩,⟨2,0x3d78520bb371db0118,0x110101011002,[.raw 2 0x35ddd7f 10 0x134012f012c06013102]⟩,⟨2,0x36c5545087dd31c0e4,0x101201011001,[.raw 2 0x377dd7d 8 0x137020130022404]⟩,⟨2,0xfe354085b245479216,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201340130012f012e020c020b]⟩,⟨2,0xfb4930891cb320804,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201320130012f06]⟩,⟨2,0x4678e205d21c7976c0,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020134012f012c06]⟩,⟨2,0x5d3b0d80aa1b8ff4bc,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013102]⟩,⟨2,0x201fc2587b7903e86,0x1001010120110,[.raw 2 0x1f777d7 14 0x13501320130060134012f012c06]⟩,⟨2,0x2d996a6c8e1bc70b5e,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0xebdadbdceb35c909b4,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020136022204]⟩,⟨2,0x198b95839ef72a6940,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013602]⟩,⟨2,0xb72f37d01524bbf62,0x1021010100110,[.raw 2 0x1f777d7 10 0x130020134012f012c06]⟩,⟨2,0x9c60f3fd5802284b98,0x1021010101110,[.raw 2 0x1f77757 10 0x1340130012c06012f02]⟩,⟨2,0xd5a5e8c749b0b20cc,0x111011020011,[.raw 2 0x3575ff5 17 0x135023401330130012f0204020d012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1727.length) := [(0x63a7144e342eff6048,1,31),(0x26111a6ce4e77ad6060,13,36),(0x26bf73ca5541c6fdf6c,13,46),(0x2a60f6b8fb83068fb46,13,55),(0x47742f1312989c6c58,14,22),(0x712c6dea6550703c020,14,35),(0x30e62f8ac4a0dabb786,15,44),(0x2b7c3b23dbedbe1b74,15,46),(0xa585d96b0c3f9bb700,16,45),(0x23bf92c8c92502cdb66,16,46),(0x96e7efbb4f1bac1054,17,35),(0xe329f7b53371066c88,18,35),(0xb478098f069662883a,18,53),(0x3f5fe269854b6e8186,18,54),(0x84855afa269955478,20,24),(0xf5f17d2b6cb50a9ea4,20,44),(0x12810ac024cd0e9c6e,21,39),(0x481c1625fabb151610,22,22),(0x78c04362b8d27ed77c4,22,35),(0x8f83cb8b0fa899d65e,22,45),(0xf2a5010515a770d568,23,52),(0xf0c5441b1f12adc202,23,53),(0x1210acfd75b368284fc,24,25),(0x3347b43ed932787b74,24,29),(0x26f02c39348b9e65d6c,24,34),(0x14534120c10a578032,24,39),(0x1215d007364287f30,24,40),(0x2e6f24ac8d705fd086,24,52),(0x87024ff5169c22bcf4,25,25),(0x48b6876e8a3039d794,25,29),(0x10a30e6d1f4332c6de,25,51),(0x116e96ba1c4f677943e,25,53),(0x25faf608130c82fea9a,26,44),(0x6e1dd81fb3c9db4b19a,26,46),(0x5d3c844615d0ae5610,26,52),(0x1d2f75fb04eb08d899a,28,44),(0x22e32e67e55d75fe7a,29,39),(0x109572669ed6d9de94a,29,47),(0x23f55b63f33fcc8bfec,29,51),(0x4cc08ecb6815efdb04,30,46),(0x1791db27172bd0be51e,30,51),(0xedd190f634bc0212c2,30,53),(0x2b551e763e07586bc8,31,31),(0xd1f99ec9ba8c3f5ef0,31,35),(0x1358f51d420719a574,31,46),(0xb65bc635b871d3e5fe,31,48),(0x19e5f63a8c58da02c02,31,54),(0x3eaf1c5e8f8fc175c08,32,35),(0x622de8965e4b6f542e,32,44),(0x248fc4c732907b9d4d0,32,55),(0x1f6502b9c76ecd818,33,44),(0x2e2bf025a6b9e2f8c2,33,46),(0x55648ef4b96352b214,34,38),(0x3a07ed5ca7b3e2fe64,35,42),(0x26a0cdd9454cf795b8,36,38),(0x4ac36f1789458bd23ae,36,51),(0x10d70b629ca995b0ec4a,36,54),(0x214a1ff121d6b0ba48,38,44),(0x12104e96eaf77a1315,38,55),(0x2c088e1be039b1dc6,39,39),(0x23c32044636432a4f7,39,44),(0x3c4005ac3af02cfd04,39,47),(0x51524573f729a14e79,39,48),(0x1c82d4a99a55323a4,39,53),(0x1d1afdb665ae20a30a,39,54),(0x665738e745d950ad,40,40),(0x5768213cf24c221e72,40,52),(0x64976fa69eee4e247,42,53),(0x67ea6087521bdd87ac,44,52),(0x323299bf29833e74aec,45,48),(0x55d31d75ac4e6bd9b3a,46,48),(0x11d89f768fce6a245cc,46,52),(0x49edfefd6e58335b189,46,54),(0x2feb6d9b6cae280ca1e,47,53),(0x2c10e0c913c4204b567,49,54),(0x1d7563507d55d837cc5,53,55),(0x2f7e71430023236810c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1727

namespace W113Vega13.C00.N1728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x563b7be9368471bbe61c,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201340130012c06]⟩,⟨2,0x1282c07ea15d6878a718,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201320130012b06]⟩,⟨2,0x24f2d50ff3e5edcea0d6,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020134012f012c06]⟩,⟨2,0x410774c568e512864952,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201340130012f012e020c020b]⟩,⟨2,0x1f974f4f66d2cd31d290,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201340131012c06]⟩,⟨2,0x144d6dab6244c4397c96,0x110101011002,[.raw 2 0x35ddd7f 10 0x134012f012c06013102]⟩,⟨2,0x1e86f0a7992ac3d56492,0x1001010120110,[.raw 2 0x1f777d7 14 0x13501320130060134012f012c06]⟩,⟨2,0x18bbb31693f8820116dc,0x110101021100,[.raw 2 0x35ddf5f 8 0x136020133022204]⟩,⟨2,0xfbf689e539cf42d80c4,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013102]⟩,⟨2,0x3d7c3603512335212a72,0x1021010101110,[.raw 2 0x1f77757 10 0x1340130012c06012f02]⟩,⟨2,0x1355679bc14b647e6dbe,0x1001010100211,[.raw 2 0x1f777f5 6 0x13102013602]⟩,⟨2,0x14cf4e682879e56e5e70,0x1021010100110,[.raw 2 0x1f777d7 10 0x130020134012f012c06]⟩,⟨2,0x52f6a98c759b689f26,0x111011020011,[.raw 2 0x3575ff5 29 0x53705360a351434053305300a2f021d021a02190218020d1419012c02]⟩,⟨2,0x292cec54be75e46301c8,0x2111011000011,[.raw 2 0x3575ff5 15 0x1340130012f012e020c020b012c02]⟩,⟨2,0x1eacca57018de3012ad4,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1728.length) := [(0x2c4e5d3096c70181498c,3,22),(0xe82c4f4a9fa80eab39c,3,38),(0x52a24825375b47cdb6d0,9,39),(0x10434f3381d5cba20230,13,43),(0x1d81f3d8b7a33fb6389c,13,44),(0x83aa5677626582a39efe,13,46),(0x373f08ac457a39bb93f0,14,31),(0x1701ace959f9e62205f68,14,35),(0xf74f0ed746e878fdf46,14,43),(0x175a508c606e0feabc54,14,46),(0x3e6b9469ef6aa9b4e4ec,15,44),(0x3ecab169ee922f022ab8,16,46),(0x255569656ccb0c7e148,18,24),(0xe893a76f6e3ec0b57628,18,35),(0x33cb2d7ba2959e722742,18,53),(0x4f167edfa4ee0ccbbc0,18,54),(0x280fd06e3d572a11429a,18,55),(0x19a499a63b8982d29f2a,19,46),(0x135cc96bc8fd19ad7f8,20,39),(0x1fa582d5833bd8f04bb90,21,35),(0x2453c61e2ee580ef72c,21,39),(0xa95820692a23807357e,21,46),(0x14c17c2bb1a711296426,21,52),(0x8de05600a0adff2cdaf4,22,35),(0x789880e826fef8bc425e,22,44),(0x7229c02dd8825c5e5600,22,45),(0x2e4da7501099eb550790,22,55),(0x18ab143700bb174697cc,23,24),(0xa97749498dc7278b0724,24,25),(0x18ab143700bb174697cc,24,29),(0x214c74ce78851554a9a0c,24,34),(0x13f943106cfe728eb5334,24,36),(0x6abb4b0419630fc0a02,24,39),(0x547ea372e7cd1d2a4688,24,49),(0x7d4ad7dc55430a58e700,25,53),(0x1075880ba6da6cfdd589a,26,44),(0x3c9855b0aa7deace624a,26,45),(0x2250d42c1561bdb0a9094,26,46),(0xa5ed5318eb36d13e4c,27,31),(0x176815a0a649903e4c2e,27,55),(0x17d8d8b9eeb96f267984,29,30),(0x4e06fd92924232ed317c,29,36),(0x11ead8620a3f6238370d0,29,51),(0x957c1c432751234eaae,29,53),(0x681af0ee99d766c24d56,31,48),(0x7f309b172e93ca17c5ac,31,51),(0x17a76a06eba16188921c,31,54),(0x8458ddf04a774a62bd82,31,55),(0x5f7b1f053d72d85abaae,32,46),(0x58965841acf79aad9e46,32,52),(0x8bba2d0655e57417e962,32,53),(0xdcc72d1341464444f88,33,43),(0x98d28f632ea908a0bab6,33,46),(0x2563928bf68baf84c0e6,33,52),(0xc1838ff5a2a9ea53028,35,40),(0x89733f50b2063b06a506,35,45),(0x1dec06de391621faaa32,36,51),(0x94d30efc0fe0b5a2dbf22,36,54),(0xc1974d601ca44efcd4e,38,44),(0x3baa6f968a847d5eaf,39,39),(0x4b4346263dcaea591e,39,42),(0x1978ffad8c34e379e544,39,44),(0x5c30bc54fc5fe398d77,39,45),(0x1406b3db137eb1d9a1b0,39,46),(0xa3b12fcab5876bb3d51,39,47),(0x10af08f2ed874d8a3ee1,39,48),(0xa5c7351bd75392fbe66,40,47),(0x1ca01e2910913c3df496,40,52),(0x112ede51c77060fa83ce,41,46),(0xae020b3c2c5ead3247b,42,55),(0x10ff63da58a2642f5efa6,43,45),(0xa08c7fa8029a1279b2f7,43,54),(0xfdd65bc2a09658d4210,45,55),(0x92e380d6fca0751429d2,46,48),(0x4d1da3231b400c177ec2,46,55),(0x12371fbe70d61d15158f6,49,55),(0x2944de014b0156e851da,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1728

namespace W113Vega13.C00.N1729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24fdd82963bb8d9d6e,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201340130012f012e020c020b]⟩,⟨2,0x15d823baca0231cca,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c0202ac3602933504a6341930322f092901276e200a19641504a615]⟩,⟨2,0x2d98fcfbe022e79a84,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201340131012c06]⟩,⟨2,0x345e4ac74a26cdae,0x110101011002,[.raw 2 0x35ddd7f 10 0x134012f012c06013102]⟩,⟨2,0x473d5f88ff947436e,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201340130012c06]⟩,⟨2,0x3ce9a3f514a86c21a,0x1211011000011,[.raw 2 0x1d75ff5 15 0x1340130012f012e020c020b012b02]⟩,⟨2,0x58e45562e791e8fee,0x1001010120110,[.raw 2 0x1f777d7 14 0x13501320130060134012f012c06]⟩,⟨2,0x11899a5578cae6334,0x1020100110100,[.raw 2 0x1fdf5df 10 0x130012f012c06013402]⟩,⟨2,0x2a2a6b82f07128178,0x1001010101112,[.raw 2 0x1f77757 10 0x1340131012c06012f02]⟩,⟨2,0x488bf9cc2e1286b2a,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x5ab50680639fcb900,0x1021010101110,[.raw 2 0x1f77757 10 0x1340130012c06012f02]⟩,⟨2,0x1ba9d44f953ca721e,0x110101210100,[.raw 2 0x35ddddf 35 0x2933501af3301af3001af2f072a04290426282101fa20281505d51501360134012c06]⟩,⟨2,0x79ad02d116dc5e900,0x1021010100110,[.raw 2 0x1f777d7 10 0x130020134012f012c06]⟩,⟨2,0x4f5ffc05a1c6e7860,0x111211000011,[.raw 2 0x3575ff5 32 0x1af367d34323301af2f322d032907271e1f141e461d321b321803a919012c02]⟩,⟨2,0x401c2f5437b0ae0e8,0x2111011000011,[.raw 2 0x3575ff5 15 0x1340130012f012e020c020b012c02]⟩,⟨2,0xbde44508eb19833f2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x1133a2d2ff0f3d928a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1729.length) := [(0x1c38c919f5780fa28,2,39),(0xace59107434d02768,3,38),(0x2f36a62ef55dabdc8,13,44),(0x6f2e3305752c64bb18,13,46),(0x1286339635742656fe,13,52),(0x482ec10686d96df68e,13,54),(0xbc2d15a2416fd9114,14,22),(0xec4896fd638be80f4,14,31),(0xb1ef6e72c04002ec60,14,35),(0x39aed7fcd94d6c7f8,14,39),(0x2694d115165f7df50c,14,44),(0x99ef36284b2c3d1da,14,54),(0x3fe6397c7f4f85c096,15,44),(0x8e3a8dadd1cb19cfc,15,45),(0x53748b1baa486200a,15,47),(0x529fbf720225c6bc4,16,24),(0xaaece2f3afbadc90,16,45),(0xe6cac6a9fb335239a,17,44),(0x699da77a628e84778,18,32),(0x46530e958c411d3430,18,35),(0x7e9ae8b0321b4e7a0,18,53),(0x9a2394e9af03e7dd0,20,24),(0x218511f721fd3c2da4,20,51),(0x74904ed3df3926d0,21,22),(0x1cc0005867f2bb9e0c,21,35),(0x28485ff75d498b0ec,22,22),(0xa39c7e20afd30c10b8,22,35),(0x68d276cb586d6c67c,22,45),(0x2655dbbd0c7ffe060,23,29),(0x104be6a66b44a7dc38,23,32),(0x134d08b92b1d06ff8,24,24),(0x1f0adb39c0a0d345b0,24,25),(0x8b5d761a43308ddb4,24,29),(0x181193599e1429f90,24,36),(0x2678d593a0b6df6ac,24,39),(0x11835ec764045ed34,24,41),(0x3cfad44594101095be,24,54),(0x1d404f12fcaca4befc,25,52),(0x27838d0787be6679ea,25,53),(0x601ad22428512d5128,26,46),(0x2b37046853e29d666a,26,50),(0x57b4498adf02efd8c,27,32),(0xeb382e3add108528,28,32),(0xdee293e37c8509fc,29,30),(0x2e7b63bbe15ef60dc0,29,36),(0x33e3a8a99b75c2b8a,29,39),(0xa5f88a216527a6fd2,29,44),(0x482f41c4690f91385e,29,47),(0x379c22af6eacd2df28,29,51),(0xe6cac6a9fb335239a,29,53),(0x1a3931e5fe2f773ba0,30,51),(0x442307645d0cc821c,31,33),(0x3e04516e814a77b6e,32,39),(0xff650c90ad3909a68,32,53),(0x399f204e369e1d7682,32,54),(0x2530b735544603dafe,33,46),(0x483df3e77648b42d8,38,43),(0x18a2dd55eabaa407c,38,44),(0x7bed0513d99b1ddde,38,47),(0x6958b1a227e56cd7c,39,48),(0x220dfa5dcdbb0b9a8,39,52),(0x11e46820f289559b,39,53),(0x60fd238096654049,40,43),(0x70a83e7ab25ca169,40,47),(0x41d16144ba9c22dd4,40,52),(0x7132cf83ab270176,40,53),(0x25af4e99b99ed3e1b2,43,43),(0x1746358af7d657805f,43,46),(0x271b2ce0dc3c6c080,43,50),(0x27a6ce6c9d81e3dfb9,45,45),(0x5776c3ffcd239f4a02,45,48),(0x635283e985ed4f2978,46,48),(0x46eb70caf9068127c1,48,54),(0x15925de5ab3c17fd18,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1729

namespace W113Vega13.C00.N1731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x683106311aa94affc3850,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020135012f012b06]⟩,⟨2,0x2d0667e748830c63d7fe2,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013402]⟩,⟨2,0x45d174509a1496ecff768,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a360a350530282f282e01270a23041d0a160410060e080d5019]⟩,⟨2,0x68f79d240549881bf349e,0x2000100111100,[.raw 2 0x3fdf55f 29 0x12c020a360a350530282f282e01270a23041d0a160410060e080d5019]⟩,⟨2,0x13cd6ef2d1841f29b0d70,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013401330130012f012b0a]⟩,⟨2,0x11b7f75f94641f56aaf56c,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350130012b06]⟩,⟨2,0x1e6d72e72ecef6f4f8394,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350131012b06]⟩,⟨2,0x247c3072bcf8b10c0f5b2,0x100100112100,[.raw 2 0x37df5df 6 0x12b02013502]⟩,⟨2,0x3c3b32e5619a3953c5a0e,0x1001010120110,[.raw 2 0x1f777d7 14 0x1330130012b060135012f012b06]⟩,⟨2,0x18c149fe79dbdfb5c6afe,0x110101011002,[.raw 2 0x35ddd7f 10 0x135012f012b06013102]⟩,⟨2,0x8e6ae8e2c2d0c92da14c4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136020530052f052b0a24041f021b0219020e0f11]⟩,⟨2,0x2a54a8512379652e541a2,0x1001010121000,[.raw 2 0x1f7777f 25 0x136020a300a2f052c0a2b0a240821021d021b0419040e1915]⟩,⟨2,0x72a58ce39cf3b4025e306,0x1001010101112,[.raw 2 0x1f77757 10 0x1350131012b06012f02]⟩,⟨2,0x481b6f159fd294aef6750,0x110121000111,[.raw 2 0x35ddfd5 21 0x530052f052b0a24041f021b0219020e0f11013602]⟩,⟨2,0x3d084d8933604121477e0,0x1011011020011,[.raw 2 0x1d75ff5 23 0x5360a350a330f300f2f042102190218020d1913012b02]⟩,⟨2,0x179875109a7f748e31d88,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa360a350530282f282e01270a23041d0a160410060e080d5019012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1731.length) := [(0x28b5ccaa1c7c2fbaeef20,2,39),(0x5cd32f4cf1aacc8b16670,13,18),(0x16c9b011ecc8eb8eee8172,13,46),(0x1297271886f6bfaf1a0d94,13,53),(0x167120b31deaaeae3df70,14,18),(0x3141e539221b0c4cfb898,14,22),(0x46571b835d6f1f79d18b10,14,34),(0x3ff8812a13bd4739af0c,14,39),(0x1093740e115a32fa57af58,14,46),(0xdffd432196e24ee0bd8e,15,46),(0xfbf33c894ef5f518e0d0,16,33),(0x3b00d1d1975ecc300c90,16,45),(0x764ed50e96c6e094ba9ac,16,52),(0xafdd6231d8c6690ef9ab4,16,53),(0x22eadfa95e76de9d0e33b8,17,35),(0x143bb1bff7eb08841dba4c,17,36),(0x1d872b4e76d1509f1454,17,46),(0xc2334fd411fe995232d3c,18,32),(0x281917bc7bece188a10d0,18,35),(0x221a9dbdf678fcfc0e5c8,18,51),(0x8323bbe45a23b4507b4e8,19,43),(0x1a81ecd9f22590a3d76f0,21,21),(0x10fc9c22bfcd5a0c5f7d2c,21,35),(0x4c28e903520cb41ff186,21,39),(0x2c741850858851065e7f4,22,30),(0xc1ac5bb82f8a7f43c4884,22,31),(0x41d05631dfb7a85febd0c8,22,35),(0xd1f860978f84801145368,23,35),(0x19a3495dddedd9daf491e,23,48),(0xaf346e0cd8cb37f360fd0,23,54),(0x50af08c07d8ddeea5772c,24,25),(0x3cc8bedf1abaf22fe14fc,24,29),(0x2ccd330a53fef467bdc1a4,24,34),(0x840c8314856157dd7b298,25,27),(0x2e8ba11d17d47c1a41adc,25,29),(0x25db605f80b5fda2b3488,25,49),(0xff297f440fe864c0c91d0,26,35),(0x78e6c0cfa5887aa8e75f4,26,36),(0x2dc00dc28d8d420ba62072,26,44),(0x2687c3b4a4cc1897dd2d76,26,46),(0x370afd42cb9a56f0f7a34,27,39),(0x150dd72b937a232a4e1c,27,42),(0x1778ae602b8d969a794cc,28,47),(0x14474499f8b6f6a3c25424,28,54),(0x3f4566c10f2756259203c,29,29),(0x9b93014848e820c29f88,29,39),(0xa444eedcd9a50040f8c0,29,41),(0x27deabd40f1b76c9326ea,29,44),(0x208c5021bae603b387c1c2,29,47),(0x10b239ca8526f5762ba136,29,51),(0xdb2bbb2d36b66ac444c8,30,49),(0x2a6e4f72881a47b65b0a4,31,32),(0xcecc0737fd2821c2d8b10,31,35),(0x4d466644603ac965b48f4,32,52),(0x362cd7b41334101df4f2,32,53),(0x25e878096f70b6777e6808,33,36),(0xabc89dc1a243831e72140,33,44),(0x26f31fd07848ab18f07a88,33,46),(0x1063f4a601a3c89e31af0e,33,47),(0x246f8938508505e207ee6,34,38),(0x24f264749161274849c4e,35,42),(0x8e21a0a6b540a8074b504,36,38),(0x24440befb25b95d10257f,38,46),(0x13a60ec1e6a575ac7024,39,39),(0x77b0f652443ad1394e381,39,44),(0x9656d945a71cec89b58b,39,51),(0x78513007266648e5886b,40,53),(0x305ebfb988d47349a939,40,54),(0xcb1aa0fb4b71c83dd82d,41,43),(0x522ac885fd8774c083d3,41,44),(0x27be07bff6aeb366ad3c9,41,54),(0x1c68f84a11d3f2dc699c,42,48),(0x13f8a47440783cca6d3eb,42,49),(0x321e2456a4d77bcc269,42,51),(0x108c54c61b4de6ebdebbfe,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1731

namespace W113Vega13.C00.N1734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xab3fb09082006acd744,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201350130012f012e020b020b]⟩,⟨2,0x988b3ddad5df171b2a2,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350130012b06]⟩,⟨2,0x7cc481f30035894f2c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020a04]⟩,⟨2,0x6fc3fa698744798977e,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350131012b06]⟩,⟨2,0x49cf0bfba1084d7823c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802013602]⟩,⟨2,0x35117beeb72bf5c5e0c,0x101201011001,[.raw 2 0x377dd7d 8 0x137020130022404]⟩,⟨2,0x27a313aa260fdf5a3fa,0x1001010101112,[.raw 2 0x1f77757 10 0x1350131012b06012f02]⟩,⟨2,0x8fd49699e778df0896,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104012f02]⟩,⟨2,0x898e3217d0ee94262b8,0x1021010101110,[.raw 2 0x1f77757 10 0x1350130012b06012f02]⟩,⟨2,0x861430c87cfcfb8a1fc,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x4a8f6d0169d3fa8568,0x120101011001,[.raw 2 0x37ddd7d 10 0x135012f012b06013002]⟩,⟨2,0x1306dfa73c661ce4f70,0x110101000211,[.raw 2 0x35ddff5 6 0x13602013802]⟩,⟨2,0x244a4a126329d9052f4,0x2111011000011,[.raw 2 0x3575ff5 15 0x1350130012f012e020b020b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1734.length) := [(0x2e2046e8ce931cb9c20,9,39),(0x11781e555f7e3ac83ec0,13,34),(0xdfe42e980b95c782570,13,36),(0x17e1344340aba5101948,13,46),(0xd444c5fcf71b1a3d8e8,13,53),(0x11938080d2cb2396688,14,31),(0x31f31004647b8873e7f8,14,35),(0xccb74e32a971d532370,14,44),(0x4b7c860cb5d9c87a7f8,14,45),(0x48debc0be94b1b44770,14,46),(0x50288359fa16196354,14,53),(0x881df18016a06d0a4b0,15,44),(0x53d293194e3d3a54c0c,15,53),(0xfa1e3542d86ffab08f0,16,44),(0x454c006ba1a7957ad88,16,45),(0x111abbb3d5a4aa19e44c,16,46),(0x17beb86f91a18eac7190,18,35),(0x325fcb75da755bfb9e,20,39),(0x18df6f95b76d42725880,21,35),(0x55370fcb53d92a900d80,22,35),(0x305b25aa7bba5bba6e,22,39),(0x419496144d6e7f4afa4,23,43),(0x45775f61fe11a4c1e94,23,56),(0xf95fc9bad649c3dab8,24,24),(0x669066aaea3ad2ed2b0,24,25),(0x2d20a21440a274723e8,24,29),(0xed8d665cf738e1ce58,24,39),(0x990f915a7cf02bcb930,25,29),(0x78a38180563a943228,25,39),(0x12d86263f3b5c8ed876c,25,51),(0x14925d3ff3338771a0d8,26,44),(0x153469e3fa3d8343db52,26,46),(0x2f5c725b903dda05d64,28,44),(0x11e96e0ad119a85aede,29,39),(0x1ed2e762f83590294cb8,29,47),(0x4c85342e60f3ddade88,31,31),(0x24478b473be166812ad8,31,35),(0x7a832280273d768aeb4,31,44),(0x4be68c9ffd28d2fc60,31,45),(0x4dd760211c3f05cb9c4,31,48),(0xb40326084cc831ae73c,31,54),(0x30ddd67c4512afc63f50,32,35),(0xc892b84118b41b48bb0,32,36),(0xa6fbd741f2b92eb6e4,32,39),(0x10e59632c4e3cdc6af04,32,44),(0x4a8a9e7baa11ec4f21c,32,45),(0x6881858d4a335b79704,32,55),(0x13762aebe63961188f8c,33,44),(0x1f4ce64f9a138b2d1efc,33,46),(0xbe96ae5d6c5eac159e,34,38),(0x1001d7c08deacfdc9479a,34,56),(0x768950e56ccdcb93c6,35,39),(0x576f6d4e1c665cd674bc,35,46),(0x141644edde18c6a153dc,35,53),(0x503c22a62dc3015ab1e8,35,55),(0x1320d23a78f26ef3e2a,36,38),(0x20b9e9cd081a9ec2effa,36,56),(0x14068816069f1c91490,38,53),(0x13418c1c7d78f2324a,39,39),(0x30c960744b44f673c3,39,43),(0xcdc10a6db1f7f61728,39,44),(0x23368e2ce5733e63d5c,39,49),(0x2efa4935985a501145,39,56),(0x1b3a77872e3d5e26214,40,43),(0x26d564282ddfec2616,42,43),(0xa1daf5fba9538f1a662,43,44),(0x275706d24a8902506cca,43,46),(0x6c89e3df0561032f3343,43,47),(0xb7d4b5da7b68e21b100,44,52),(0x2dda511ed2f0f0c7b920,45,53),(0x3dc1564c34df71fe855e,46,48),(0x27c79da55c7751152302,46,52),(0x209052bf7c8c972ccb90,46,56),(0x46eadc05ab7712ea8231,47,52),(0xb28b5f6a99b4f926e9e,48,53),(0x2e935583187275923bba,51,55),(0xb41998340bb201ba9f6,53,53),(0xaf81bbc9d166b63cfa,54,54),(0x36c8bdaff4558ac0a33c,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1734

namespace W113Vega13.C00.N1735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x232c44dd4caed165de,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201350130012f012e020b020b]⟩,⟨2,0x64661f8ca96f4d4ba,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201350130012f012e020b020b]⟩,⟨2,0x295b03f83dfcecc24,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0202de387d3501e13001290e280527322001be196416641506d215]⟩,⟨2,0x2ef8887e442827c488,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350131012b06]⟩,⟨2,0x6b83606800bb1fd38,0x110101011002,[.raw 2 0x35ddd7f 10 0x135012f012b06013102]⟩,⟨2,0x761565a3b21f79f2,0x111211000011,[.raw 2 0x3575ff5 31 0x413832340530052e052d01290a250a22081d121b041916181e07731b012c02]⟩,⟨2,0x9d6770dc14aaa7a74,0x2111011000011,[.raw 2 0x3575ff5 15 0x1350130012f012e020b020b012c02]⟩,⟨2,0x431b4ff74a0d14440,0x111011200011,[.raw 2 0x3575ff5 27 0xa380f340530052f052b05251e230a22041b041902181917012c02]⟩,⟨2,0x582de909f787ecf2a,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x4a11fbbfbd5f5a594,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350130012b06]⟩,⟨2,0x42e649a0c22fa4d62,0x1200100110100,[.raw 2 0x1fdf5df 14 0x130012f012e012c012b0a013402]⟩,⟨2,0xf672264a2b3ae5da,0x101201011001,[.raw 2 0x377dd7d 8 0x137020130022404]⟩,⟨2,0x4c7e3470becf366e8,0x1001210110100,[.raw 2 0x1f775df 23 0x5360a300a2f052e052b021908180f0f01380135012b06]⟩,⟨2,0x4d4dc618963e8fe00,0x110100101120,[.raw 2 0x35df75f 12 0x13801350130022b08013302]⟩,⟨2,0xeb703dd786ba0fef8,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x7d45077a51908d560,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x53dd78cf78477f88,0x111201000011,[.raw 2 0x357dff5 12 0x1380137013006012c020704]⟩,⟨2,0xa6c52aeddb0be545a,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13302013801350130022b08]⟩,⟨2,0x103e336ca56abd72e,0x1021010100110,[.raw 2 0x1f777d7 10 0x130020135012f012b06]⟩,⟨2,0xe066f215e7dc93db4,0x1021010101110,[.raw 2 0x1f77757 10 0x1350130012b06012f02]⟩,⟨2,0x3d5e69080f878a3d8,0x1011010200110,[.raw 2 0x1d77fd7 27 0x1300214380537053505320a2f052e052c1e2b2823021f08172317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1735.length) := [(0x2dbfd9f50095945f64,2,31),(0xb0f05604ec3e5e3e,13,40),(0x32a65859ec43e17f5c,13,43),(0x57866a5718ca24342a,13,46),(0xdfd0fdb3f28828202,13,52),(0x18dbacbc90f535cde6,13,53),(0x120678bfd29f7c8720,13,56),(0x18b9cbe8fe5666e80c,14,22),(0x5e3a5514f4160f6a4c,14,35),(0x27f54dd0c77397ea2,14,39),(0x20bd3b327c9d41edfc,14,46),(0x24da7ea52dd58a978,14,52),(0x7d700cb65d40ae6c,14,53),(0x2bc94302a179c20704,14,56),(0x392946e59a3ac01b98,15,44),(0x86f2fbe53791a4e6,15,53),(0x826ee0f45551b7eae,16,45),(0xb6799ff692e4d17c,16,53),(0x42fc53f3aeb5ee376c,17,35),(0x24969a1158dd4a46be,17,43),(0x1133723445551bf03c,17,44),(0x2a41a39ccda4a4088,21,32),(0x5f3572916d4142bd68,21,35),(0x14f9fd8a90e0a9fc10,22,32),(0x332c2f46bb38e87ccc,22,35),(0x14ffc28d98db85bba4,22,45),(0x179dfd39b57daa748a,22,53),(0x11fa057cc9397342dc,23,32),(0xe2ccc4b4d3704189e,23,48),(0x18f111e45e37b04808,24,24),(0x1b4ac32e39bbc7cbfc,24,25),(0x18c445632ac49f01f4,24,29),(0x1baf4da9ce2da95e2,24,39),(0xac77b26df5a31078,24,40),(0x98d1bbbb1d19cff8,24,41),(0x3493d14d375eb32b86,24,56),(0x146d7af4c3c4f35c04,25,29),(0xa0450c70cdba815f98,26,35),(0x31dc72753882c18c7e,26,44),(0x7d25caf843a2fa9d8e,26,46),(0x1ad89b93c05532d9d4,26,53),(0xf6c9f7bddefe8f058,29,36),(0x1b6cbcd70c5e3317c,29,39),(0x13c9070dbbe7bec3de,29,44),(0xff60598698aa579da,29,46),(0x3f2bb868c173c2845c,29,51),(0x46f524102b844021ec,29,56),(0x312c9bbabcaf3e178,30,32),(0x20bc6767ddd08bfc4,31,32),(0x74a8582532b236d38,31,33),(0x10daf93d8de0775bd8,31,48),(0x35082c97137e26f2e,32,39),(0x411d767e946ec0490e,32,49),(0x787a5b1ca167b55bc6,32,55),(0xa9b28029012acc63f8,32,56),(0x12979a237cf31eb554,33,43),(0x279e16ce1dcab2bcc6,33,46),(0x170463d8a6e0c8f558,33,56),(0x911142af6f762240,38,43),(0x48a619dd9657cb9b6,38,44),(0x57b51c00404c75453,39,48),(0xbd110f3d1b39a95a,39,52),(0x74bb993c0488914d7,40,43),(0x3823730430accc62d,40,47),(0x2343f71541581ddc8,40,48),(0x6cd321f0e8a7c1795,40,52),(0xf0757796892fc6304,45,45),(0x46429d136753e6dc66,46,48),(0xb7aaaffe341cad17c,50,55),(0x3641a1dc7d30fad3b0,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1735

namespace W113Vega13.C00.N1737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x12bf7218d07d1c70,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x416d105ebaa6248,0x1001010101112,[.raw 2 0x1f77757 10 0x1350131012b06012f02]⟩,⟨2,0x67261b2c0eb82ee,0x1021010101110,[.raw 2 0x1f77757 10 0x1350130012b06012f02]⟩,⟨2,0x15b0e83201c696a2,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350131012b06]⟩,⟨2,0xc7c95d74f7dcd60,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201320130012b06]⟩,⟨2,0x15497b0b54498aa2,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350130012b06]⟩,⟨2,0x483a8364c053b12,0x1020010101110,[.raw 2 0x1ff7757 12 0x1370135012b06012f020904]⟩,⟨2,0xb5b99e408eb0cc,0x1020010100110,[.raw 2 0x1ff77d7 12 0x137020135012f012b020908]⟩,⟨2,0x27eb2fa3ca8bdb74,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201350130012f012e020b020b]⟩,⟨2,0xde0726dd5663944,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b0201350130012f012e020b020b]⟩,⟨2,0x189e2b02275af90,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053705350a33052f0220021d02180216020d0f13]⟩,⟨2,0x19e37c7e006bcafe,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020133022204]⟩,⟨2,0x9fd8aab9a584e90,0x110100101120,[.raw 2 0x35df75f 8 0x138022204013302]⟩,⟨2,0x7c7154c65eee856,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013802]⟩,⟨2,0x88b621e263f32ea,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13302012b020a04]⟩,⟨2,0x9d37c5ef2fa5c26,0x2111011000011,[.raw 2 0x3575ff5 15 0x1350130012f012e020b020b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1737.length) := [(0x33a09d91e0b57dfc,3,33),(0x63910eac5bd84d6,9,39),(0x1144a433a22522c,13,34),(0x341442231d118f30,13,36),(0x798610aeb046df2e,13,46),(0x5cbbd04f7c25a80,13,53),(0x8c38cfd3db24088,14,22),(0xf615c14a7e035ed0,14,34),(0x364a0c78b3f04764,14,36),(0x909b4446d3f908a,14,44),(0xb285e4ad79f45ee,14,45),(0x51fd5b148de1c110,14,46),(0x39e7ddf2b7c5d7ae,14,53),(0x47fb847a7b7b1d7c,15,43),(0x2560a315e1396a96,15,44),(0x32898822b54b3b1c,15,53),(0x5e87ff7320c9d8c,15,56),(0x17965217a2d90ea4,18,32),(0x199c5c4313105ec4,21,35),(0xbcbdbfae264ba938,22,35),(0x13d52a8b8dd0b24,22,38),(0x321b9b9a4d5375fc,22,44),(0x5b6cdf77733e30c2,22,45),(0x16ec2d64223abc3e,22,53),(0x1d68ce4c0ca42d0e,22,56),(0x1632cb8490be41f4,23,24),(0x3504d536097ac80,23,32),(0x1e23017887fb1bce,23,43),(0x13b39bf9ce504bac,24,25),(0xaffe8fc4ebcf9d8,24,29),(0xdbc6b7363af7c360,24,34),(0x6ced51f3477e6e7c,24,36),(0x628f71d3539286e,24,39),(0x38a46767cbe4f2e,24,42),(0x17784e50d340fd6,24,46),(0x7b5a3707a562d2c,25,29),(0x3822c2bb39d9ec90,25,35),(0x3dee56f8f997f07a,25,48),(0x8c9d772675f5144,25,52),(0x1df6b35a689d1144,26,35),(0x31c333f0148346c2,26,43),(0x8f36b63a41a53870,26,46),(0x9230fe8b7f619dc,27,55),(0x7ea734d7d310f94,29,29),(0x1723abbfc8d9aea,29,38),(0x401fadfe565f0ba6,29,47),(0x64aaee35c7cc40c,29,51),(0x14d97544ee2a81a4,29,55),(0x737f31d7e7baf034,32,34),(0x5ec7de4c201ab064,32,36),(0x575cddbe548d8a2,32,45),(0x59ad587e635e29a0,32,46),(0xb94d8e3bdfc7ae6,32,52),(0x436986bc6483294,33,43),(0x17d17f8faebe1940,33,44),(0x1093adee3b51312a,33,56),(0xe839eb9b4d13848,35,40),(0x12fbdb0946e30fa6,35,42),(0x3fb0c721a8c292b,38,45),(0x294c42d2e321b29,38,53),(0x747c13156e0816,38,56),(0x5f792f3e1dd66ce,39,47),(0xb3187debf4765b9,39,56),(0x9e73552561751c8,40,47),(0x1b80ee545bad095,40,52),(0x14e50e684502165,40,56),(0xc68715a78d69d0,42,55),(0xdc39996a5dbf717,42,56),(0x2a6548804f7a2bd,44,52),(0x34f3ecbcd7893ba,44,53),(0x2a6548804f7a2bd,45,45),(0x71e47bc8f2a95de3,45,56),(0x4c62a9c435174371,46,48),(0x287b254df3f539da,49,55),(0x13143849df846cd6,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1737

namespace W113Vega13.C00.N1738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5666c7ba292946f38e2e,0x1001010101112,[.raw 2 0x1f77757 10 0x1350131012b06012f02]⟩,⟨2,0xbf490fdf644ca49cd892,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020135012f012b06]⟩,⟨2,0xc0e26803515bc2d0b000,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201350131012b06]⟩,⟨2,0x58fa7f9c86a833667ec0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350130012b06]⟩,⟨2,0x53d99e5a73870567b1c,0x1021010101110,[.raw 2 0x1f77757 10 0x1350130012b06012f02]⟩,⟨2,0x1d05b24bf0261ee5c19c0,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12c0201350130012f012e020b020b]⟩,⟨2,0x62372f6569645749de4,0x1021010100110,[.raw 2 0x1f777d7 10 0x130020135012f012b06]⟩,⟨2,0x2899b77b29577438e938,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201380135012b06]⟩,⟨2,0x9d20b9ede998539f2148,0x110101001112,[.raw 2 0x35ddf57 10 0x1360135012b06013802]⟩,⟨2,0x20436f3d5afb225e25c0,0x1020010100110,[.raw 2 0x1ff77d7 12 0x137020135012f012b020908]⟩,⟨2,0x336fcebd654c0f279300,0x2111011000011,[.raw 2 0x3575ff5 15 0x1350130012f012e020b020b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1738.length) := [(0xf19d596ea06b92dbc2c0,2,39),(0xd509d2b1573e1cd2c200,9,36),(0x1721200de0915169acc0,9,39),(0x21cd7e2c735f099e23c80,9,55),(0x75cbde734c21f2651a96,13,43),(0x2abe1541c4dbff039b2c0,13,46),(0x9773dd7a12abbf518d40,13,52),(0x52c3d4f120edb3606700,14,25),(0x153a65fd1a42688203580,14,34),(0x657287efc725a65988900,14,35),(0x5950e2072768ae3d9da80,14,36),(0x53545810027e78f3140,14,39),(0xc5f0cb7c4be4dad2a7c6,14,43),(0x2588f37e92ea258503b40,14,52),(0x176f961f17f3c7b596842,14,53),(0xf5cf1eb1f09d0287fc0,15,52),(0x81a9d566e4a1394d98f2,15,53),(0x95ba712f4872a49e4774,16,53),(0x63b3de156eba0025a600,17,35),(0x14b51ed0520fd659c7e26,20,43),(0x1144a8f99253c53fab1c,20,52),(0x77eecf04eaff0d58200,22,46),(0xfebb84d7beb1001f43c0,22,52),(0x2022e5555177f67e5de6,22,53),(0x109ea1520fe2736eca140,22,55),(0x46409b95c2b3118907da,23,43),(0xcc8458296ce23a1e300,24,25),(0x4aad70e903aa480e49600,24,34),(0x1f6b37c7deaa617eac600,24,35),(0x65f9a8a905d4c935b7680,24,36),(0xf3605fae22e7f37b680,24,39),(0x5ffdc319b5aa42c9bf44,24,43),(0x15c058b20b689753b95c0,24,46),(0x1a68aac108164530a780,25,32),(0x15bb04aa142f152329464,26,44),(0x1402b84718003a43c78c0,26,46),(0x6718dc2c5992fceb6042,26,53),(0x349afff5929f70c2c3c6,27,43),(0x5a259e42885d52219280,29,32),(0x7c4bda70f51dc5e3740,29,38),(0x154bcd87f949ed55fcbac,29,43),(0x43e6d4c67228f0dc7c0,29,45),(0x18738b1d1961f07fc0200,29,46),(0xe17627511d2686b98080,29,47),(0x1705880c1cde75be65100,29,51),(0xa355fb9bad8380d90e80,29,55),(0x25eeb6f291c3b5fecc552,31,43),(0x8ccb64f002f31c79fb200,32,34),(0x89c41857a2eadfbc1ff80,32,36),(0x1cfa9679b924167ed040,32,39),(0x248ffd1caae98aae6aa4,32,44),(0x2980d816d35a25f5ed300,32,46),(0x1c029823506a3b6ede628,32,53),(0x15f0dd76a42cae3a57756,33,43),(0x6ce69c706e270698f91c,33,52),(0x111092c3c455b1c4212c0,34,51),(0x10435582bb4127b1cf40,35,38),(0x5c2c12a59d6c3f771880,35,39),(0x29c24e697a229d8fc7200,35,46),(0xd77fed123a1bd890f2f6,35,53),(0xe755bb7b528f8d8444a80,35,56),(0x87867274f8da8bfc1e900,36,51),(0x23a4b871d631c34b8120,38,44),(0x54e0ccb25629212dd20,39,56),(0x4fca78b2187b7f00a4f,40,43),(0xf7dbc3f249b2a130476,40,52),(0x744996c58c8c8d94eae,42,43),(0x63c45c85ada1e75005a5,43,47),(0x170187868d6a013456b5a,44,46),(0x15c4c1c98ca301c194680,44,52),(0x132a4e808780b124f520,45,52),(0x3419a08b9f152bbb5c8e0,46,48),(0x45a6e66750c2254f6b280,49,55),(0x339b151f7a0a8a14898fc,52,53),(0x3d51b96256060208f5f80,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1370c90f0160596bfc80,![2,-1,-1,0,0,3,-2,1,-4,1,-3,1,1]),(0xfbdadabace736ba29800,![1,1,4,0,-3,0,-1,-1,0,1,-1,0,0]),(0x300e6f033991f026180,![9,3,-6,0,11,32,-10,8,-40,10,-24,3,3]),(0x37187b8ed4c4d89f1480,![2,1,-4,0,3,0,-3,0,-2,-2,0,2,2]),(0xc04cf87d77d0b59db580,![1,2,4,0,-3,-1,-1,0,-2,-3,0,2,2])]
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
theorem conclusion : AffineWireTree.Solves t1738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1738

namespace W113Vega13.C00.N1739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe8bedef34256,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x87303648e350,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201330132013106]⟩,⟨2,0x3ae0102ffbec,0x110101011002,[.raw 2 0x35ddd7f 10 0x1330132012f06013102]⟩,⟨2,0x587bd0bb840,0x1001010121110,[.raw 2 0x1f77757 10 0x1320130012b06012f02]⟩,⟨2,0x34ae376998b4,0x1001010101112,[.raw 2 0x1f77757 10 0x1330132013106012f02]⟩,⟨2,0x474f875e42a,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330132013006]⟩,⟨2,0x16c782e8d9a4,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201320130012b06]⟩,⟨2,0x2c55de4973f0,0x1021010101110,[.raw 2 0x1f77757 10 0x1330132013006012f02]⟩,⟨2,0x1f4f99a6f292,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x3deed43cf9ca,0x1201011010011,[.raw 2 0x1f75df5 17 0xa2e052b022102190218040d0f0d013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1739.length) := [(0x31ce461f59aa,2,39),(0x2a3d1dc1fb892,2,46),(0xd05a8660523c,3,14),(0x53b2a1081e0,4,25),(0x604fb9d5693e,4,46),(0x22b469219d88,13,23),(0x32999a7445b4,13,25),(0x4f230c72f4ec,13,44),(0x1cff2e72ac474,13,46),(0x206023715b1c,13,50),(0x26bd4c3f982c8,13,51),(0xa4fbbd28694,14,22),(0x264b6203a56c,14,25),(0x124ddb68dc80,14,31),(0xaa4db2899d88,14,35),(0x17918d5f7b58,14,51),(0x58aacc17bc70,15,50),(0x2ae827919530,18,50),(0x155598e0cec0,20,44),(0x92a4c4ddf92c,21,48),(0x1c526294d6e0,22,31),(0x2249751df5b0,22,32),(0x49cd5047ae458,22,35),(0xc36c9f972140,22,44),(0x199796ec3c94,22,48),(0x14917f94f1f8,23,32),(0x994291b48fb2,23,43),(0x53bceaf9bf78,23,48),(0x335753932350,24,24),(0x10a7b838aa5b0,24,25),(0x4b20faf1d534,24,29),(0x1edd5174ad66c,24,36),(0x6b0ad87ea94,24,39),(0x295a76dd236f4,24,51),(0x54b9c17da768,25,29),(0x194cb09300ed4,25,32),(0x91437a821e74,25,43),(0x4b268e31e8fe,25,47),(0x190ff012f8f4,26,44),(0xf9af302f3b8e,26,46),(0x102b5c6c4d8b0,26,50),(0x2171f8c1854,29,29),(0x3b4cd69b4bf8,29,30),(0x5334594ca518,29,32),(0x1dfd5e74480,29,39),(0x5b5c69f89d3e,29,43),(0x928f905c99c,29,44),(0xc26ac8f23834,29,47),(0x267ef3c41c68,30,44),(0x1ddeeb36fa00,31,33),(0x5cb7203f0dfc,31,45),(0x323022ca475a,31,51),(0x192143ecdf588,32,36),(0x2b5b5811524,32,44),(0x153069b252b82,32,46),(0xc21e7fec9d6a,32,50),(0x69e51778e4226,32,51),(0x4fe789092a48,33,36),(0x64d4e8b3eec,33,39),(0x790724354900,33,44),(0x9431f17e02fe,33,46),(0x3ab6f28d48a0,33,50),(0x2d79bc7e26048,35,45),(0xa7ab747302928,35,46),(0x245ea203e4a8e,35,49),(0x1e866492ba0f,38,50),(0x16fab19e8c1f,40,50),(0x9f4586c843c,41,50),(0x761c5168a126,43,43),(0x3a4f41c03785d,43,44),(0x144f4e80957f4,43,46),(0x10f2840179bb6,44,45),(0x8efbb3245750,44,48),(0x7dc5e7815fcb,45,45),(0xe06f068eff2,45,46),(0x1720311f28a82,45,51),(0x3737e084e5f73,46,48),(0x8edd359e9e08,47,47),(0xb166534065a8,47,50),(0x19f9c220caf21,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2757a58b7fe4,![1,0,4,0,-2,0,4,-1,-1,-1,-1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t1739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1739

namespace W113Vega13.C00.N1741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe528e1d52bff0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x1292e29c60f30,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012f020104]⟩,⟨2,0xbd6d5ea7f48e,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013102]⟩,⟨2,0xa05f6aa513460,0x110101010002,[.raw 2 0x35dddff 8 0x12f020131020304]⟩,⟨2,0x272096def7384,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020130020304]⟩,⟨2,0x36b917f9a040,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020133020104]⟩,⟨2,0x123211c2be86c,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304012f02]⟩,⟨2,0x33c897436aa96,0x1001010121110,[.raw 2 0x1f77757 8 0x133020104012f02]⟩,⟨2,0x2fc3a3e069c5e,0x1021010101110,[.raw 2 0x1f77757 8 0x130020304012f02]⟩,⟨2,0x12447944fca12,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013302]⟩,⟨2,0x119b14286578c,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110132020304]⟩,⟨2,0xd44cd4a229d4,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0x2f6b9b14f50ec,0x1201011010011,[.raw 2 0x1f75df5 19 0xa2e052b022102190218040d0f0d0132020304]⟩,⟨2,0x3163ca10554be,0x210100101100,[.raw 2 0x3ddf75f 19 0x1320203040a2e052b022102190218040d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1741.length) := [(0x1c62fd11471c,1,39),(0x1356fe741a6ed6,1,46),(0x12b169cee00ed8,3,13),(0x2d11db32fa3628,3,15),(0x25b5a9a1ccb23c,3,25),(0x873d4976827d8,3,26),(0x4ef2f92b728628,3,32),(0x30db47480f7e04,3,33),(0x5724fc419b6f4,3,38),(0xbd6d5ea7f48e,3,40),(0x14e2c1fc178b2,3,43),(0x235210057ac800,3,51),(0x605e64d9279f0,6,31),(0xd3943bc3ea80,13,23),(0xdaaef21a4b78,13,24),(0x20ff540bc5f54c,13,46),(0xba4369213fcfe,13,50),(0x3c2ebc29740e0,14,22),(0x1009480d4f3eb8,14,44),(0x429acb9cdeafe,14,46),(0x24f7f96e8a00,16,24),(0x2e9f2b8a3c1e4,16,44),(0x883e963785f4,17,25),(0xb65fe32fc304,18,44),(0x81ce2bac1dc54,19,44),(0xda6168388c384,20,51),(0x5c4b05bc9f948,21,31),(0x21141537869b20,21,35),(0x6a743497df9e4,21,44),(0x34413f39004fa4,22,35),(0x7bbb07e3661d0,22,51),(0x388b9516bcb14,23,32),(0x38bf0aff1393c,23,35),(0x1934c135264dc,23,43),(0xc6e1a7492ce4a,23,51),(0xb08f0a5c2fde0,24,25),(0x19c0b3a0bc09c,24,29),(0x2765f05db08e7c,24,36),(0x193b02fdc7f2,24,39),(0xf2d317c6def5e,24,43),(0xdd9c6d9659424,25,29),(0xe30dced7b3bb8,25,32),(0xc59d113d492,25,38),(0x129a8b9f8e06,25,40),(0x43f8a4fd8f96a,25,44),(0xb3f9c35070172,25,46),(0x102c5a5eeb8152,25,51),(0x1060a66062a76,27,39),(0x2ed5f67ebad28,29,30),(0x5d3e5714783c8,29,36),(0xce71bdf91610,29,39),(0x22bff5473a574,29,43),(0x1cbc1620109f8c,29,47),(0x130ea3da629220,30,44),(0x847e05a371826,30,46),(0x80f4029826420,30,50),(0x417c07e939450,31,31),(0x1898c2155767f4,31,35),(0x42a57b88aab5e,31,46),(0xdf48a81c7c0,31,50),(0x678120b2d82f0,32,44),(0x26ca195639be02,32,50),(0x5027299e9a080,33,44),(0x1be5127e8b0664,33,46),(0x58f92b14ba86,33,50),(0x79e50dd9da20a,35,45),(0xcc8e0e928ef9c6,35,46),(0x4eb9b8c8548b,39,44),(0xd3fcd5d24f37,39,48),(0xbc1665c06286,40,47),(0x4f87d518c827,40,51),(0xe469d632a26,42,44),(0x11b165efdd427c,43,43),(0x14c09d4dec2aa1,43,47),(0x11b165efdd427c,46,48),(0x645121c28142cf,46,51),(0x347e06ef6ef985,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1741

namespace W113Vega13.C00.N1743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4015417b2708,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x313a569dccac,0x110101010002,[.raw 2 0x35dddff 8 0x12f020131020304]⟩,⟨2,0x13a0a70e55b2,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013102]⟩,⟨2,0x17f7512fc7de,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x2642f499878,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x1494f5363b18,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0xd3eb0a645a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x114da8fe6ea4,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x134012e012c0601320207020306]⟩,⟨2,0x19a1adcc2202,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304012f02]⟩,⟨2,0x16a9e201d36e,0x210100101100,[.raw 2 0x3ddf75f 19 0x1320203040a2e052b022102190218040d0f0d]⟩,⟨2,0x1a306dbf9c4,0x110100201100,[.raw 2 0x35dff5f 24 0x132020304012a01290128012701261421141a461901af11]⟩,⟨2,0x7db9aafad2,0x1201001011011,[.raw 2 0x1f7dd75 14 0x134012e012c0203080132020704]⟩,⟨2,0x3b5007a150c,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110132020304]⟩,⟨2,0x3c26a1eca74,0x1201011010011,[.raw 2 0x1f75df5 19 0xa2e052b022102190218040d0f0d0132020304]⟩,⟨2,0x90d7e3c42ce,0x111011200011,[.raw 2 0x3575ff5 12 0x13302230209020708012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1743.length) := [(0x11cb62a96976,2,39),(0x17fe697bd37d4,3,13),(0x5829ccfd5b30,3,15),(0x30360ee9bb18,3,22),(0xe58655d7548,3,25),(0x124cd276c5d30,3,26),(0x12812c19e9b0,3,30),(0x232cbd6c6dc6c,3,32),(0x152c4cb96a3c,3,38),(0x23140fe4b22,3,40),(0xa708302bd10,4,40),(0x12d42ccaba328,4,51),(0x8407d544df5c,6,21),(0xd92281cf1fc,6,25),(0x9379c181ba4,6,26),(0x775890c336,6,39),(0x5712f060bee,6,48),(0x908a50451a8,7,40),(0x7af25938394,7,43),(0x116efd9384d4e,7,50),(0xe55d617942a4,9,25),(0x7cd63b6daa04,9,32),(0xd88ffa66cd4,13,44),(0x73509c8d605c,13,46),(0x272f77ad9abc,13,47),(0x13e1489ed85c,14,14),(0x16aefc045079c,14,35),(0x2f2689e6b930,14,44),(0xd5ec14e3a5e,14,46),(0x2579c8c317ea,14,48),(0x13f7a857757a,18,44),(0x192a79908e18,22,31),(0x9ba9f9dcf610,22,35),(0x13ad4cff311c,23,52),(0x4975579ad84,24,24),(0x30a3f266f9f0,24,25),(0x97f1f1db7ec,24,30),(0x6725097d0b40,24,32),(0x266477d313c,24,38),(0xd60982a07c8,24,43),(0x17bdcdca4bce,24,47),(0x868ae406910,25,25),(0x15e258868a8,25,28),(0x1b5132577894,25,29),(0x2a93bcf881bc,25,32),(0x431a8da3a544,25,43),(0x217da43eb8e8,26,35),(0x56a7fdb3af0a,26,44),(0x65f004635894,26,46),(0x247606bb490,28,32),(0x2396c552d2ec,31,31),(0xb5b80010f4f0,31,35),(0x1709d6c9fa26,31,50),(0x1752b05464,32,39),(0x6555e7e6f652,32,43),(0x43b4aa200786,32,46),(0x4ba15bfef8ec,32,50),(0x19665ac2ad628,32,51),(0x4c4ac8136b04,33,46),(0x315b98bf7f78,33,51),(0x44422b677b9bc,35,35),(0x5789621a2a,35,39),(0x5728f2788bc,39,52),(0x85fda3de22,40,44),(0x96fcf384341f,43,44),(0x31eb24daa5b1,44,45),(0x1014a5ba959f,44,46),(0xbb186f017d93,46,52),(0xaa0679fc6a6e,47,52),(0x813d4fabd8ae,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1743

namespace W113Vega13.C00.N1744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x37deda,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02012e020a04]⟩,⟨2,0x176c77,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304012f02]⟩,⟨2,0x1f267e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020131020304]⟩,⟨2,0x12d59f,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013102]⟩,⟨2,56500,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x153fe7,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020a04012c02]⟩,⟨2,0xaf4e7,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1000d1,0x1001210101100,[.raw 2 0x1f7775f 10 0x134020904012f020104]⟩,⟨2,0xdff1b,0x1201011010011,[.raw 2 0x1f75df5 19 0xa2e052b022102190218040d0f0d0132020304]⟩,⟨2,0x107282,0x210100101100,[.raw 2 0x3ddf75f 19 0x1320203040a2e052b022102190218040d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1744.length) := [(0x63b50,2,39),(0x7e126a,2,52),(0x14978ba,3,13),(0x326dc4,3,15),(0x40a0ec,3,22),(0xbf8e48,3,26),(0xf47ea,3,30),(0x11ab4a8,3,32),(0x128f90,3,38),(0x79928f,3,45),(0x37b9a,3,48),(0xdf378e,4,43),(0x59496c,6,14),(0x5e30e4,6,33),(0x9fc658,7,47),(0xade33c,9,25),(0x14ce6a8,9,32),(0x45920,13,24),(0x420590,13,46),(0x36014b,13,47),(0x9f45c,14,14),(0xde87c6,14,35),(0x24f8bf,14,46),(0x45fb87,14,48),(0x3f4bc,20,32),(0x4e3450,21,35),(0x1db79e,22,31),(0x12dd7e,22,35),(0x27fb50,24,24),(0x23b6f8,24,25),(0x26950,24,38),(83768,24,39),(0x792ad9,24,51),(0x23b6f8,25,29),(0x27c194,25,32),(0xb151c,25,35),(0xbafeb4,26,35),(0x4a4b0b,26,44),(0x420590,26,46),(0x65efff,26,52),(0x3f4bc,28,32),(0x5aa8c,29,32),(0x1ff478,31,48),(0x4be966,32,43),(0x177a8c,32,50),(0xf0fe88,32,51),(0xbe8188,32,52),(0x6683c,33,33),(0x2f1872,33,43),(0x3b2711,33,46),(0x540547,33,51),(0x1a27adc,35,35),(43315,35,38),(0x7ca33,35,39),(0x49827,35,40),(0x4d9e9b,35,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1744

namespace W113Vega13.C00.N1745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x8fc0c81133eee8d22,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020130020304]⟩,⟨2,0x65abad61fc04c0294,0x110101021000,[.raw 2 0x35ddf7f 21 0x131020a300a2f052e052c052b021b061a02190f11]⟩,⟨2,0xa0756a1f7d1405696,0x2000100111100,[.raw 2 0x3fdf55f 19 0x12c021e310530052f232e01290c160a0e3c0f]⟩,⟨2,0x19786553ac2f8e550,0x1001010120111,[.raw 2 0x1f777d5 21 0xa300a2f052e052c052b021b061a02190f11013102]⟩,⟨2,0x80a2c8f58e9beef0a,0x1021010100111,[.raw 2 0x1f777d5 21 0x530052f052c0a22021b02190416020e0f11013102]⟩,⟨2,0x1942b208b616cab38,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e310530052f232e01290c160a0e3c0f]⟩,⟨2,0x11d5a3ea4510593d8,0x1021010101110,[.raw 2 0x1f77757 8 0x130020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1745.length) := [(0x108341c65a49196420,3,13),(0xa83430f69297ccb4,3,40),(0xfdba3ec5756663400,9,20),(0x19248179751db794c,13,31),(0x136d5e7f66da41542,13,43),(0x1256e4ded80129beb2,13,46),(0xf2d357720f642db0,14,31),(0x218dcb40a0127ed8b8,14,36),(0x82a6f332a3c1a46,14,46),(0xce37c0dd479cf806,15,43),(0xc743c32816bc91be4,17,34),(0x87580c52e3d25998,17,44),(0x2f8c9776966ee6e3c,18,26),(0x6cb7d20ed9c4236d8,18,48),(0x298a476451fe24c20,19,46),(0x5cd0f214ef6eaac70,20,43),(0x49b4679cb7c9bb2e,21,39),(0x24d08b068c6dfc6c,21,42),(0x3787155e0775e1f74,21,46),(0x8ff337ec6a2a434f4,22,22),(0x74954e3adaaafc72,22,45),(0x905a79b18abf1cdc6,22,46),(0x7781e0190b04c1c44,22,49),(0x43a5b996fa40daefc,23,24),(0x2647b48a7957a1cac,23,25),(0x2c114b15de1cda53c,23,26),(0x75234f5a11953b5e0,23,43),(0xb4b433851636c792a,23,48),(0x6517e117cba9da29c,24,25),(0x25c2632e5496d4698,24,28),(0x570f6d5262c8b9838,24,29),(0x7ac808f1f3ee8ff0,24,31),(0x1345ba177786da398c,24,34),(0x4bf544f909b3f21db8,24,36),(0x648ec23fa66a29b4,24,39),(0x63a92c26a4b9651c,24,42),(0x75517d05c04f80a62,24,43),(0xb9a2ef685777fc70,25,25),(0x178602155afbdcf4,25,27),(0x4241e825e082fa254,25,29),(0x1cb9e33b24bf898a4,25,31),(0x28cf163221f32a954,25,33),(0x1474e5763fea680ec,25,43),(0x139183138c497ab6fe,25,47),(0x3f9eddaee0d609430,25,49),(0x9697b97c8a27df30c,26,34),(0x1d0b46377f86711f0,26,36),(0xa87661b76a5600f98,26,43),(0x261436431524c9a134,26,46),(0x19516ad77ee9dc130,26,49),(0x1239d5b3b5cfb2eea,27,39),(0x10b73ce34025a9ba,27,42),(0x308841548553ac716,27,44),(0x589b01e3dc6a33494,28,45),(0x94361c35bd6a26b9e,28,46),(0xce34017482b730842,28,49),(0x1369b3bb6887de93c,29,29),(0xbb345db7ff1cd034c,29,34),(0x1117b99c3319577d38,29,49),(0x870cc96be65df4670,31,43),(0x2812c08f571686d7e,31,45),(0xba7b7e6d923c1db1e,31,48),(0x12c7c7a7a430b0a86a,31,49),(0x1105611adb810ae544,32,36),(0x40c3e7c69236117bc,32,44),(0x2d6aa4281ad4342184,33,36),(0x3a09201a4b0877ce2,33,43),(0x5177cbcf81eeb980,33,44),(0xd95fb8160693c122c,33,46),(0xe4c06c89748c0ec8,33,47),(0x486b5da64704e6da4,35,38),(0xcadfa28f292760ae,35,40),(0x540031d560a431122,35,42),(0x66f59783621df4af,38,44),(0x19ae49f9633c3603f,38,46),(0x168e7b9ba574cf5,39,39),(0x3163ff9ac32825907,39,44),(0x62f40f6ec683338c,39,46),(0x11e0fcb29b9943b9e,39,48),(0x1425fb6346b7bce,40,46),(0x76fc0b58adf8974f,40,49),(0x7e2c0802e2a7722b,41,43),(0x19d52b25ada41249d,42,46),(0x2261206160016a0787,45,49),(0x1b4551d01f31715a7a,47,49)]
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
theorem conclusion : AffineWireTree.Solves t1745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1745

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1745 : AffineWireTree.Solves t1745 goal := N1745.conclusion
theorem solve1744 : AffineWireTree.Solves t1744 goal := N1744.conclusion
theorem solve1743 : AffineWireTree.Solves t1743 goal := N1743.conclusion
theorem solve1742 : AffineWireTree.Solves t1742 goal := AffineWireTree.combine t1742 l1742 goal solve1743 solve1744
theorem solve1741 : AffineWireTree.Solves t1741 goal := N1741.conclusion
theorem solve1740 : AffineWireTree.Solves t1740 goal := AffineWireTree.combine t1740 l1740 goal solve1741 solve1742
theorem solve1739 : AffineWireTree.Solves t1739 goal := N1739.conclusion
theorem solve1738 : AffineWireTree.Solves t1738 goal := N1738.conclusion
theorem solve1737 : AffineWireTree.Solves t1737 goal := N1737.conclusion
theorem solve1736 : AffineWireTree.Solves t1736 goal := AffineWireTree.combine t1736 l1736 goal solve1737 solve1738
theorem solve1735 : AffineWireTree.Solves t1735 goal := N1735.conclusion
theorem solve1734 : AffineWireTree.Solves t1734 goal := N1734.conclusion
theorem solve1733 : AffineWireTree.Solves t1733 goal := AffineWireTree.combine t1733 l1733 goal solve1734 solve1735
theorem solve1732 : AffineWireTree.Solves t1732 goal := AffineWireTree.combine t1732 l1732 goal solve1733 solve1736
theorem solve1731 : AffineWireTree.Solves t1731 goal := N1731.conclusion
theorem solve1730 : AffineWireTree.Solves t1730 goal := AffineWireTree.combine t1730 l1730 goal solve1731 solve1732
theorem solve1729 : AffineWireTree.Solves t1729 goal := N1729.conclusion
theorem solve1728 : AffineWireTree.Solves t1728 goal := N1728.conclusion
theorem solve1727 : AffineWireTree.Solves t1727 goal := N1727.conclusion
theorem solve1726 : AffineWireTree.Solves t1726 goal := AffineWireTree.combine t1726 l1726 goal solve1727 solve1728
theorem solve1725 : AffineWireTree.Solves t1725 goal := AffineWireTree.combine t1725 l1725 goal solve1726 solve1729
theorem solve1724 : AffineWireTree.Solves t1724 goal := AffineWireTree.combine t1724 l1724 goal solve1725 solve1730
theorem solve1723 : AffineWireTree.Solves t1723 goal := N1723.conclusion
theorem solve1722 : AffineWireTree.Solves t1722 goal := N1722.conclusion
theorem solve1721 : AffineWireTree.Solves t1721 goal := AffineWireTree.combine t1721 l1721 goal solve1722 solve1723
theorem solve1720 : AffineWireTree.Solves t1720 goal := AffineWireTree.combine t1720 l1720 goal solve1721 solve1724
theorem solve1719 : AffineWireTree.Solves t1719 goal := AffineWireTree.combine t1719 l1719 goal solve1720 solve1739
theorem solve1718 : AffineWireTree.Solves t1718 goal := AffineWireTree.combine t1718 l1718 goal solve1719 solve1740
theorem solve1717 : AffineWireTree.Solves t1717 goal := AffineWireTree.combine t1717 l1717 goal solve1718 solve1745
theorem solve1716 : AffineWireTree.Solves t1716 goal := N1716.conclusion
theorem solve1715 : AffineWireTree.Solves t1715 goal := N1715.conclusion
theorem solve1714 : AffineWireTree.Solves t1714 goal := N1714.conclusion
theorem solve1713 : AffineWireTree.Solves t1713 goal := AffineWireTree.combine t1713 l1713 goal solve1714 solve1715
theorem solve1712 : AffineWireTree.Solves t1712 goal := AffineWireTree.combine t1712 l1712 goal solve1713 solve1716
theorem solve1711 : AffineWireTree.Solves t1711 goal := N1711.conclusion
theorem solve1710 : AffineWireTree.Solves t1710 goal := N1710.conclusion
theorem solve1709 : AffineWireTree.Solves t1709 goal := AffineWireTree.combine t1709 l1709 goal solve1710 solve1711
theorem solve1708 : AffineWireTree.Solves t1708 goal := N1708.conclusion
theorem solve1707 : AffineWireTree.Solves t1707 goal := N1707.conclusion
theorem solve1706 : AffineWireTree.Solves t1706 goal := AffineWireTree.combine t1706 l1706 goal solve1707 solve1708
theorem solve1705 : AffineWireTree.Solves t1705 goal := N1705.conclusion
theorem solve1704 : AffineWireTree.Solves t1704 goal := N1704.conclusion
theorem solve1703 : AffineWireTree.Solves t1703 goal := AffineWireTree.combine t1703 l1703 goal solve1704 solve1705
theorem solve1702 : AffineWireTree.Solves t1702 goal := N1702.conclusion
theorem solve1701 : AffineWireTree.Solves t1701 goal := AffineWireTree.combine t1701 l1701 goal solve1702 solve1703
theorem solve1700 : AffineWireTree.Solves t1700 goal := AffineWireTree.combine t1700 l1700 goal solve1701 solve1706
theorem solve1699 : AffineWireTree.Solves t1699 goal := N1699.conclusion
theorem solve1698 : AffineWireTree.Solves t1698 goal := AffineWireTree.combine t1698 l1698 goal solve1699 solve1700
theorem solve1697 : AffineWireTree.Solves t1697 goal := AffineWireTree.combine t1697 l1697 goal solve1698 solve1709
theorem solve1696 : AffineWireTree.Solves t1696 goal := N1696.conclusion
theorem solve1695 : AffineWireTree.Solves t1695 goal := N1695.conclusion
theorem solve1694 : AffineWireTree.Solves t1694 goal := AffineWireTree.combine t1694 l1694 goal solve1695 solve1696
theorem solve1693 : AffineWireTree.Solves t1693 goal := AffineWireTree.combine t1693 l1693 goal solve1694 solve1697
theorem solve1692 : AffineWireTree.Solves t1692 goal := AffineWireTree.combine t1692 l1692 goal solve1693 solve1712
theorem solve1691 : AffineWireTree.Solves t1691 goal := AffineWireTree.combine t1691 l1691 goal solve1692 solve1717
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
    have v1691 : Valid t1691 x := by
      refine push_valid 38 t1583 ⟨negLinear l1583, true⟩ x v1583 ?_
      change 0 < evalLinear (negLinear l1583) x
      rw [evalLinear_neg, e1583]
      exact neg_pos.mpr (hneg 4782 (by decide))
    exact solve1691 x (fun j => hw.nonneg _) (weights_mass w hw) v1691
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
