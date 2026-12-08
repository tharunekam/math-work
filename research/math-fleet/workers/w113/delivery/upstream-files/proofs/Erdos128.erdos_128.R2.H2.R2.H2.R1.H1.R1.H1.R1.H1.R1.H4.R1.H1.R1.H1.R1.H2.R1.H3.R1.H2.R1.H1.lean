import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t185 := AffineClosure.negative t5 l5
def l185 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t483 := AffineClosure.negative t185 l185
def l483 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t484 := AffineClosure.positive t483 l483
def l484 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t485 := AffineClosure.positive t484 l484
def l485 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t505 := AffineClosure.negative t485 l485
def l505 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t506 := AffineClosure.positive t505 l505
def l506 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,1]
def t507 := AffineClosure.positive t506 l506
def l507 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t508 := AffineClosure.positive t507 l507
def l508 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t509 := AffineClosure.positive t508 l508
def l509 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t510 := AffineClosure.positive t509 l509
def l510 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t511 := AffineClosure.positive t510 l510
def t512 := AffineClosure.negative t510 l510
def l512 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t513 := AffineClosure.positive t512 l512
def l513 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t514 := AffineClosure.positive t513 l513
def t515 := AffineClosure.negative t513 l513
def t516 := AffineClosure.negative t512 l512
def l516 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t517 := AffineClosure.positive t516 l516
def t518 := AffineClosure.negative t516 l516
def l518 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t519 := AffineClosure.positive t518 l518
def t520 := AffineClosure.negative t518 l518
def l520 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t521 := AffineClosure.positive t520 l520
def t522 := AffineClosure.negative t520 l520
def t523 := AffineClosure.negative t509 l509
def l523 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t524 := AffineClosure.positive t523 l523
def l524 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t525 := AffineClosure.positive t524 l524
def t526 := AffineClosure.negative t524 l524
def t527 := AffineClosure.negative t523 l523
def l527 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t528 := AffineClosure.positive t527 l527
def t529 := AffineClosure.negative t527 l527
def l529 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t530 := AffineClosure.positive t529 l529
def l530 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t531 := AffineClosure.positive t530 l530
def t532 := AffineClosure.negative t530 l530
def l532 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t533 := AffineClosure.positive t532 l532
def l533 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t534 := AffineClosure.positive t533 l533
def l534 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t535 := AffineClosure.positive t534 l534
def t536 := AffineClosure.negative t534 l534
def t537 := AffineClosure.negative t533 l533
def t538 := AffineClosure.negative t532 l532
def l538 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t539 := AffineClosure.positive t538 l538
def t540 := AffineClosure.negative t538 l538
def l540 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t541 := AffineClosure.positive t540 l540
def t542 := AffineClosure.negative t540 l540
def t543 := AffineClosure.negative t529 l529
def t544 := AffineClosure.negative t508 l508
def l544 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t545 := AffineClosure.positive t544 l544
def l545 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t546 := AffineClosure.positive t545 l545
def l546 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t547 := AffineClosure.positive t546 l546
def t548 := AffineClosure.negative t546 l546
def l548 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t549 := AffineClosure.positive t548 l548
def t550 := AffineClosure.negative t548 l548
def t551 := AffineClosure.negative t545 l545
def t552 := AffineClosure.negative t544 l544
def l552 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t553 := AffineClosure.positive t552 l552
def l553 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t554 := AffineClosure.positive t553 l553
def t555 := AffineClosure.negative t553 l553
def l555 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t556 := AffineClosure.positive t555 l555
def t557 := AffineClosure.negative t555 l555
def t558 := AffineClosure.negative t552 l552
def l558 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t559 := AffineClosure.positive t558 l558
def t560 := AffineClosure.negative t558 l558
def l560 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t561 := AffineClosure.positive t560 l560
def t562 := AffineClosure.negative t560 l560
def l562 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t563 := AffineClosure.positive t562 l562
def t564 := AffineClosure.negative t562 l562
def t565 := AffineClosure.negative t507 l507
def l565 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t566 := AffineClosure.positive t565 l565
def l566 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t567 := AffineClosure.positive t566 l566
def t568 := AffineClosure.negative t566 l566
def t569 := AffineClosure.negative t565 l565
end W113Vega13.C00

namespace W113Vega13.C00.N511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3dc592e04005ad0,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x57f458feb7c8798,0x1001010101210,[.raw 2 0x1f77777 23 0x1390219371e360535192f1e2d052b012a08210e1d3713]⟩,⟨2,0x11026bf7dad1f28,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xb5ae41c755e728,0x100100121100,[.raw 2 0x37df75f 30 0x12b02053a4b3819371e353233322e01280a1f021d0a1914141e0d01b419]⟩,⟨2,0x174aee0ebd60f38,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a053705340a23021f041d021a020d0f11]⟩,⟨2,0x4f8c21dfba81668,0x1001020111001,[.raw 2 0x1f7f57d 15 0x13a01380132012d0223020b013402]⟩,⟨2,0x1d58efe43563ab8,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x3eb15ea6881cc0,0x100110121100,[.raw 2 0x37d775f 21 0x53a05340a2d142b021e04190218020d1411013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t511.length) := [(0x4646c5f5889fc1a0,3,11),(0x619f6ced71b59290,11,11),(0x2ca08782eb63c28,11,43),(0x2bd8f0066dd0c740,11,45),(0x646e4e26b3268e50,11,51),(0x2a1cadd3beb98288,12,43),(0x10a217493b9d960,12,45),(0xc6d46b3a2482888,12,51),(0x1ab6b698212c5b28,12,54),(0x328a82015f076a58,12,56),(0x7c2872e53908d0,13,36),(0x2cb8e9e2515c898,13,50),(0x2bfa2789c73f400,14,34),(0xdce44ddf9924da0,14,50),(0x28597358285b3e0,14,57),(0xf51134e7609758,16,45),(0xc50b2aa58b64e0c,16,58),(0x7f0a5031773a840,18,45),(0x73bac5f0d6df5c8,18,54),(0x9d959dd17a97b68,18,58),(0x2420dbdd9103298,22,47),(0x76ff396feee9fe4,22,58),(0x122e01f86ac5dcb8,24,35),(0x4c6c70d7a663040,25,29),(0x6393e06c2329d8,25,39),(0x17069c9cc6b2260,25,47),(0xa42a33759470f6a,25,58),(0x6abff908309f220,26,47),(0x9278ab3bfc87890,28,47),(0x1036c75c8a02a86a,28,58),(0x38e9cdb19d65f178,29,35),(0x26a73164ed675ba0,29,36),(0xc1a5cdac8ea20,29,39),(0x5af8fc56edce20,29,42),(0x2d663526897a2b0,29,46),(0x1df0fba6a56d7f8,29,47),(0x4cffc95fcf4d928,29,48),(0x10dc418114926d00,29,50),(0x93263ebcac0e932,30,58),(0x47cbbe05e470b78,31,47),(0xec805ab64dda7c,31,58),(0x151d7b4a9171500,32,36),(0x1eb4fdefb3ab97c0,33,36),(0x5c2d18979d573e2,33,58),(0x13f664085fb4084,35,38),(0x20921340433dc40,35,39),(0x5717f2b1b390f7d8,35,45),(0x1e879f401a0eb74,35,46),(0x12de170af53ee6b4,35,51),(0x6ef6a2627a9ca9d4,35,54),(0x6c87d5619560c0,36,38),(0x25272d8cc5a3810,36,39),(0x20da7374a421138,36,40),(0xba92d172ed244d0,36,43),(0x69b234b27a088db0,36,45),(0x64fc5a1d122a5ec8,36,54),(0x83c324356c567,39,39),(0x45bab9956b7fa,39,42),(0xdf392406ad2454,39,46),(0x63008bc479d494,40,46),(0x18325008050df0,40,50),(0xb92ad64e249894,40,57),(0x1ffb6ca8d1533c,40,58),(0xa4b82e994eddf,42,42),(0x8bb938c3c9a5f04,43,47),(0x8573d9ce6ae6e4a,43,58),(0x86a214771ad2400,45,45),(0x46992ae8d5da520,45,50),(0x201b06e4c1a3c5cc,45,51),(0x90a5eb19b106030,45,54),(0x5904e6036da8c3c,46,47),(0x23d1591ade2b5b50,47,50),(0x225d2d87f3db4214,47,57),(0x119e4aad90286139,49,49),(0x6bfc416d709b488,49,50),(0x4008551d0329ba4,49,51),(0x40ba0f5d36830fc,49,53),(0x64c5b0a23a793f8,49,56),(0xac70b183a2b8070,49,57),(0xdc06e3d034dbf94,50,51),(0x145e3657d98d947c,50,58),(0x186a479be5cac470,51,51),(0x86a214771ad2400,51,54),(0x3e8c185fd0c77c3,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N511

namespace W113Vega13.C00.N514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xfabef36,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b0201330130012d06]⟩,⟨2,0x4f96ad2,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13b02240401330130012d06]⟩,⟨2,0x5a85bab,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0xf9e9af,0x110100121100,[.raw 2 0x35df75f 32 0x323c4b337d2e4b2d01e12b022803270196230a20141d0a16140d029319013802]⟩,⟨2,0x1f7f469,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304013102]⟩,⟨2,0x25b79fb,0x110101021110,[.raw 2 0x35ddf57 25 0x53c05390a360a34052e052b0221061d020d1e031415013102]⟩,⟨2,0xe59c75,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x1fea8e3,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x287b03b,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x97783cb,0x102101111000,[.raw 2 0x37dd57f 10 0x13002013b0133012d06]⟩,⟨2,0x1d504b6,0x100110121100,[.raw 2 0x37d775f 8 0x12b020704013302]⟩,⟨2,0x34044ed,0x112101011001,[.raw 2 0x35ddd7d 10 0x1330130012d06013b02]⟩,⟨2,0x1bb23af,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xbc4f5f,0x111011000211,[.raw 2 0x3575ff5 25 0x53b053905370536052d0a23021f041d021b020e0f15012c02]⟩,⟨2,0x58f8629,0x111011020011,[.raw 2 0x3575ff5 8 0x137020104012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t514.length) := [(0x69ae9,0,0),(0xd3d0a,0,1),(0xd3d53,0,2),(0xd36d7,0,3),(0xd35b6,0,4),(0xd38e5,0,5),(0xd34e1,0,6),(0xd3918,0,7),(0xd3785,0,8),(0xd388b,0,9),(0xd3396,0,10),(0xd3562,0,11),(0xd3916,0,12),(0x69c24,1,1),(0xd37cf,1,2),(0xd323d,1,3),(0xd3b1a,1,4),(0xd384d,1,5),(0xd3543,1,6),(0xd3bfc,1,7),(0xd362f,1,8),(0xd3643,1,9),(0xd3592,1,10),(0xd3166,1,11),(0xd3afe,1,12),(0x699a0,2,2),(0xd35aa,2,3),(0xd3de1,2,4),(0xd32d5,2,5),(0xd3a66,2,6),(0xd36fd,2,7),(0xd375f,2,8),(0xd359c,2,9),(0xd3baf,2,10),(0xd3bb3,2,11),(0xd3a43,2,12),(0x69ed6,3,3),(0xd35d1,3,4),(0xd3b43,3,5),(0xd3c30,3,6),(0xd36a7,3,7),(0xd3823,3,8),(0xd398a,3,9),(0xd3f01,3,10),(0xd3bfd,3,11),(0xd33f3,3,12),(0x3475d62,3,40),(0x458f0c1,3,43),(0xb6fc76c3,3,60),(0x699f4,4,4),(0xd3a5a,4,5),(0xd3707,4,6),(0xd3972,4,7),(0xd35f7,4,8),(0xd3772,4,9),(0xd3790,4,10),(0xd335c,4,11),(0xd3776,4,12),(0x698e7,5,5),(0xd3c2e,5,6),(0xd3584,5,7),(0xd3ab8,5,8),(0xd387f,5,9),(0xd3e47,5,10),(0xd42eb,5,11),(0xd3802,5,12),(0x69d13,6,6),(0xd368d,6,7),(0xd3938,6,8),(0xd3982,6,9),(0xd345b,6,10),(0xd35b3,6,11),(0xd376d,6,12),(0x69cfe,7,7),(0xd38de,7,8),(0xd3811,7,9),(0xd36b8,7,10),(0xd399e,7,11),(0xd39e0,7,12),(0x69b56,8,8),(0xd3979,8,9),(0xd3c33,8,10),(0xd37bb,8,11),(0xd3704,8,12),(0x69c9d,9,9),(0xd3b9b,9,10),(0xd3ac9,9,11),(0xd3675,9,12),(0x696df,10,10),(0xd35f8,10,11),(0xd3744,10,12),(0x69849,11,11),(0xd341e,11,12),(0x5f9871,11,47),(0x12cc6565,11,60),(0x69c96,12,12),(0xa0b00b0,12,55),(0x4be9328,16,45),(0x215b907,16,54),(0x1253cd87,18,47),(0x1a62a132,18,54),(0x2a27ca8,18,60),(0x1d1f85e5,24,35),(0x3c6d7f7f,24,36),(0x33baecbf,29,36),(0x714d19,29,39),(0xebc4a4,29,40),(0x3bff8f1,31,60),(0x9bf7b7bd,34,54),(0x3927c84,35,40),(0x9d6cc173,35,45),(0x2a075335,35,47),(0x34302f64,35,51),(0x5c4b24b3,35,56),(0x949ffb88,35,60),(0x734e855,36,39),(0x2780d4,36,40),(0x134ecab80,36,45),(0x512e68ce,36,47),(0x464718f8,36,48),(0x406b2306,36,51),(0x497e3789,36,54),(0x8e159632,36,55),(0xc7b0e8c,36,56),(0x2adedd69,36,60),(0x386f9,39,40),(0x31e199,39,46),(0x10e51de,39,47),(0x7d0615,39,48),(0x113831f,39,55),(0xa88836,39,56),(0x7d145f,39,60),(55035,40,40),(0xa0748f,40,48),(0x39409a1,45,46),(0x176b9113,45,47),(0xdb0627e,45,48),(0x9981111,45,51),(0x2597d9a6,45,54),(0x8ec74051,45,59),(0x2fa37d74,46,59),(0x1d387e04,47,54),(0x53638a11,47,59),(0x11b75d24,49,51),(0x7858034,49,53),(0x4c0ebe3,50,54),(0xee2f015,50,55),(0x97b773e,51,59),(0x2c4fb4b2,53,59),(0xbc47e0a,53,60),(0x24af72ad,54,59),(0x2ebfca25,55,59),(0x2fadada1,56,59),(0x6769633,56,60),(0x1ebbed13,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa2a7c,![20,36,0,-40,11,-40,40,18,-39,-28,14,-18,35]),(0x3a8ae,![22,-18,21,-27,-22,7,9,-13,-21,-12,40,-28,-5]),(0x2717ef,![40,-25,-26,18,29,-38,12,-21,32,-31,31,32,-28]),(0xa197c,![8,-8,2,-37,-22,23,19,3,-20,-12,40,-30,-17]),(0x127896,![22,-10,-35,2,-10,7,-19,40,0,31,8,4,1]),(0x20b5f,![19,1,14,28,9,-13,-12,10,-40,-17,15,-2,4]),(0x20672,![3,25,-13,-23,-1,-40,17,4,3,-5,28,33,14]),(0xcbdc0,![5,36,24,-39,-6,-10,-40,24,1,-7,-26,-26,17]),(0x70b0e,![21,-22,15,-11,-23,6,-5,28,-33,-5,40,-37,2]),(0x27a985,![4,-31,-1,40,-1,12,-16,2,8,2,6,12,-17]),(0x1f689,![13,-3,-28,7,17,-21,33,-12,-19,-6,40,30,3]),(0xa0e774b,![3,-2,-4,-2,2,1,-1,1,0,3,-1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N514

namespace W113Vega13.C00.N515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc1bf633e7c23b3c96014,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0xaa4f913f701641634c22,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b0201330130012d06]⟩,⟨2,0x1712a2a4369512b01294,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13b02240401330130012d06]⟩,⟨2,0xff310892c2b9a87a170,0x100110121100,[.raw 2 0x37d775f 8 0x12b020704013302]⟩,⟨2,0x2cba591799b28bef4f5a,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,0x1a4c5bbf90c1cc7972f0,0x110100121100,[.raw 2 0x35df75f 30 0x4b33192f7d2e642d01c82b01280427019623141d0a101e0d01fa17013802]⟩,⟨2,0x4821cfb737e32887fea4,0x112101011001,[.raw 2 0x35ddd7d 10 0x1330130012d06013b02]⟩,⟨2,0x66c6668f4391f407648e,0x110110200110,[.raw 2 0x35d7fd7 10 0x134022204013c020c04]⟩,⟨2,0x282abde6499d1ef9d2e6,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x1e16a183ba214e0d5e98,0x102101111000,[.raw 2 0x37dd57f 10 0x13002013b0133012d06]⟩,⟨2,0x33185cb46c7204106e7e,0x1001002111001,[.raw 2 0x1f7f57d 8 0x13c020c04013402]⟩,⟨2,0xc87e64dad31d82fa2e0,0x110101011201,[.raw 2 0x35ddd7d 23 0x193c0a36192f232d012801261e21041d0a0e5513013b02]⟩,⟨2,0x25af12749af98cf3bf0c,0x111011020011,[.raw 2 0x3575ff5 8 0x137020104012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t515.length) := [(0x49774d807176d5dda9004,3,16),(0xc1890a6e5552151c6bc0,3,43),(0x184959c4e909799a6dcc8,11,11),(0xdbd0c68e9f277187e286c,11,12),(0x4b8cf48286465b6d5e30,12,13),(0x72957cf7e7fcd4ca674a2,12,54),(0x1f7c8477a1b68b7bc32c,13,16),(0x244f2ea7173f572c3584,16,24),(0x3894d484044d4c929a8c,16,29),(0x22f41f0fe9b3ddd5dba6,16,43),(0x7969f99945ad6da892e8,16,44),(0x11a14dad38e75ed2e7546,16,45),(0x24b23fefb1d682fac844,16,46),(0x42808b0587e48def9f46,18,45),(0x7ce338eb90f98e72190e,18,47),(0x6027c97e939570eafe34,18,54),(0xd74f37eea82025dde952,22,47),(0x230c1e91be2964e4e71c,24,35),(0xd16711486a72e36de284,24,36),(0x80bfdbd11722c3dc2ad6,24,59),(0xd2316fe116aa407386fa,24,60),(0x1aca1e026c7837bb5c198,29,36),(0xea0cf40ee378ab76708,29,39),(0x29cdf45d88abf68e0e8,29,40),(0xb4557e4af7ec319d2d6,34,40),(0x4c6f7f7963752a23a656a,34,55),(0x39dadfbc74715a63f33a,35,39),(0x541821a36c14b0545d5e6,35,45),(0x1b2d9f654ac3927bcee5a,35,47),(0x19d814e1143dd27d18612,35,51),(0x10c5aa2fe1e1ee1a45f2a,35,55),(0x4f94e6df425324f7c880,36,38),(0x178ea377b0e293d0037ec,36,46),(0xfab1bba56d5c89893814,36,52),(0x17b34dfed5cff6f71b00c,36,54),(0x6c54653d7b46ffe835f30,36,55),(0x13fa72b29ebef45b7d074,36,59),(0x18681d7e72a68301fdc,39,39),(0x3cf176ccda058a66a4af,39,45),(0xcf990fc9ac3d5b90835,39,46),(0x2df57864601ac682bb68,39,47),(0x1ff406d6213f642a9da0,39,55),(0x3267574cb33510e3e960,39,59),(0x38aa6483646e8b7c1f6d,39,60),(0xd6b7f38fd03f2ba5d5,40,40),(0x2d36eaeaef36d8f4c1c,40,45),(0xf1b4245532ea57a290b,40,46),(0x23019b9fda99842a14a5,40,51),(0x7cd5a0315de9f18b4f4,40,55),(0x29bc1b049e14d39cf2a3,40,60),(0x5df61406e1f5d5b647e,42,45),(0x1012ff5c324325be5211,42,47),(0x36919a7157881b3df2411,43,44),(0x103c09d7c18af3b6ac773,45,45),(0x5361e6d1892b6ad8e5fdc,45,47),(0xa05ddb01191953b48b2d,45,50),(0x29d2c18dcb8ff1e104504,45,53),(0x4d6883ce35c7d533a516e,45,60),(0x15870a9277e841cfa496b,46,59),(0x1be56a1619eaebf38e9c6,47,47),(0x102f6ca44b6432a6d43cc,47,54),(0x360bd9d55f24945daaee0,47,58),(0x329333d415c54855436e3,47,59),(0x693c110a9318816a42dad,47,60),(0xbc27b361f261fd738fb1,49,49),(0x104dbd2534545c4992d2e,49,57),(0x357cfecb242cd3a3cfb1d,49,59),(0x11ecbfd7499d41055a024,50,54),(0x1d7d9af8c76a8d64806e,52,59),(0x116f57bdaf27a693d673a,53,53),(0x2ad42971a27926cbc6be,53,54),(0x43a9144ae4dd5335ad6e2,53,59),(0xf8b76b7b61abaa4b0ace,54,54),(0x3cafb5fa6d9bda1089d6a,54,59),(0x8aafe7641121c4c5dd7a,55,60),(0x2387ac932b13be42f05ad,56,60),(0x1b3e5f03968aea2d47c44,59,59),(0x1152a72c8d8b7de113222,59,60),(0x387ec087bd1041fc477fb,60,60)]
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
theorem conclusion : AffineWireTree.Solves t515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N515

namespace W113Vega13.C00.N517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc510018c2f5c4daa9bda66,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013b013a013906]⟩,⟨2,0x75d24742f7b9d8acdea9e6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0139013706]⟩,⟨2,0x74ed10fde4d4291e17a39c,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13102193c193b323a1e390f36052e052b01273c230221101e0a1d0410501b]⟩,⟨2,0x65ef0fcbbe5df325041522,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053b0a38053705350533052e02190414040d1913]⟩,⟨2,0x173d1e31b19d79afc31b8e8,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013b0139013406]⟩,⟨2,0x4d365e1f4dbaeb635ac032,0x1002100111000,[.raw 2 0x1fdf57f 10 0x13c02013a0139013706]⟩,⟨2,0xaee074aee8e6801967ba58,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13c02053a193505340531192b01290c1f0a1b3c11]⟩,⟨2,0x4562a2c2545d4b5f6ebdf6,0x1001010120110,[.raw 2 0x1f777d7 29 0x1939053805370a3405310f2f052e052b0a23041d021a040d1919013b02]⟩,⟨2,0xa000dafa6858fc7a4d5d56,0x1001010101210,[.raw 2 0x1f77777 25 0x13902053b0a3a0f370536142f052d0421021c021b020e1e15]⟩,⟨2,0x3c9232260038de871ce646,0x1002010101110,[.raw 2 0x1ff7757 10 0x13902013c013a013706]⟩,⟨2,0x220efd895f6ed843f03934,0x1001010111200,[.raw 2 0x1f7757f 29 0x53c233914370f3605330531052f052e0a2d0a2b0618040d2d19013a02]⟩,⟨2,0x3edbe03b56b9d6549c82f6,0x1001210110000,[.raw 2 0x1f775ff 14 0x13c0134013106013b013a013906]⟩,⟨2,0x272e62cc91199a74d46c30,0x1001210100110,[.raw 2 0x1f777d7 14 0x13c013a0139013401310a013b02]⟩,⟨2,0xe6cf5067c2190c96d24d02,0x110110201100,[.raw 2 0x35d7f5f 18 0x13c0134012d022308013c013a0138022308]⟩,⟨2,0x68b13d1ccae880bb42884a,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02013902]⟩,⟨2,0xaf27abdd1393fd5ebb0180,0x112101010001,[.raw 2 0x35dddfd 10 0x13c013a013706013902]⟩,⟨2,0xa5d3b57d068d4eabccd9f6,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13c023c3a1937193523342331192b012a012901f023181f0a1e0a1a019119]⟩,⟨2,0x164004e767a10474eaaa10,0x110101021110,[.raw 2 0x35ddf57 14 0x13b013901340133012b0a013102]⟩,⟨2,0x3659734a75d5733931a0fc,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0xf4f089ad5bbb3a785e6b4,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b02013a0139013106]⟩,⟨2,0x66300f4449ad6234fa2eaa,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020138020b04]⟩,⟨2,0x345c6e8fad0c158e6e0334,0x110101001112,[.raw 2 0x35ddf57 10 0x13b013a013906013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t517.length) := [(0x19fc05264223986b872ba48,13,14),(0x1692db5b1d12e591ffcc638,13,18),(0xd4ee154bbda630e2929b2c,13,22),(0x1584de72ee314c2b9348740,13,35),(0x1a6d8a28ce1da774d452618,13,43),(0x80b098ffb7b640ad32a20,13,54),(0x1a13e25f1c2e3e01a75d796,13,59),(0xb7bb64f7b947b2092f50e4,14,16),(0xede8b98e2ce472a50880ac,14,26),(0x1fd5c2fedf06d052b4a1e4,14,35),(0x4e5c3a9964cb25a679cd20,14,43),(0x3a3c0da6b5b2dfea381c30,15,45),(0x2b82fc1ccc9d9f30543b9c,16,22),(0x4d78ca71325a3608d89150,16,33),(0x19dda1c2f9e8a4adce3d45a,16,45),(0x3183604a4dc820ac0162f0,16,51),(0x197a42e96de6440cbb76f0a,16,54),(0x93d17325477a315df8faae,17,47),(0xebf6104324a64ef8531054,18,54),(0x466cd1e1d00d7eff3bcf28,18,56),(0x1fef04c557062eb08e2e952,19,43),(0x2e42939e2e5cee6c8011e0,19,54),(0x6165b734eb53a0e35b77b6,19,57),(0xd5122eaabf9ce5266c7ad6,19,60),(0x5d6cbdbed81cbf9488c90,23,25),(0x11de850435271a68d2791e6,23,54),(0x692c598e963ee02c49b4a98,24,35),(0x14f71dd4365af53a8f16078,25,25),(0xe73e4830ed3cd358d7574,25,27),(0x1a77e09f6a5f6544e58f0,25,49),(0x62f30be3f4165b8a238396,25,55),(0x48706915c699748b42cb78,26,43),(0x2ab9d4a4e77276b438930ba,26,47),(0x1b2c5090f1a58a3f67a1c2,26,49),(0x25944b85677845c5840e5c,26,54),(0x25f4f6c3d4c367d23308cde,26,57),(0x2923b713f9f70a79d7f11da,26,60),(0xa6c8ca886a9a577a5f8d60,28,47),(0x1e8ccecde4c48f2348e1fc,29,41),(0xf0db640e73c9e95157e1aa,29,47),(0x2798db05d66ef0737add6,30,39),(0x5f7eec7b1c2c3a18997150,31,31),(0xbc368c3d0f3310874bfc8,31,40),(0x7774d7a940864a7b18f48,31,54),(0x23ab13c9a11010128423196,32,45),(0x4e5adb48e0b12a357324fe,32,53),(0x15389ae4c463e113b0d936a,33,43),(0x3b23322f7364532c3b3e6a,33,45),(0x2a839a87cb4dd8dac9c1ad2,33,47),(0x1b0ea4cbcbf34024d7e1b64,33,54),(0x361be5b7880e2d42b064c8a,33,59),(0x15c5298ba69f8d7009d9170,35,38),(0x292a7e8ff02c026473abba,35,40),(0x68917886f676c4e281544e,36,38),(0x1d14ac7545811765dd1ce2,36,39),(0x1f0783fcb6effd555efac9,38,58),(0xebbbf73294075c57658c38,38,60),(0x157fe54a7ad5b62dfd02c,39,39),(0x18448c00c4fc9217ab739b,39,46),(0x4ccaef29834332002ec123,39,52),(0x49ac93cef5e25ca722e185,40,45),(0x133b731667c584708ef833,40,53),(0x1b5b0d3de549b3dfbc388c,40,59),(0xcf49aec478c9bb736a11e,41,54),(0x855def4448881dc04dea16,41,60),(0x2fd8392d199c00f82376c1,42,46),(0x74aed2166a5fee88699d83,42,52),(0x2843e68222df0a12053d02,42,54),(0x7002eb774211e7b98cd18b,42,55),(0x1bd25a878dd61f352260b8,42,57)]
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
theorem conclusion : AffineWireTree.Solves t517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N517

namespace W113Vega13.C00.N519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,66701,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053c0a3905370536052d0a23041d041b020e1413]⟩,⟨2,0x1cfcd,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053d05390a37052b021e041d0219020d0f11]⟩,⟨2,0x23ff7,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013b02]⟩,⟨2,50944,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,17011,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013a020304]⟩,⟨2,92445,0x110100121100,[.raw 2 0x35df75f 33 0x4b3d1937192f4b2e01962b02280327322332220a201e1d0a0e0a0d01af1b013802]⟩,⟨2,0x1b6a0,0x1000120101110,[.raw 2 0x1fdf757 8 0x139022404013702]⟩,⟨2,0x19ae9,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,48499,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020904012b02]⟩,⟨2,2514,0x101101112000,[.raw 2 0x375d5ff 6 0x13002013d02]⟩,⟨2,166,0x101121110000,[.raw 2 0x375d5ff 10 0x1340131013006013d02]⟩,⟨2,38849,0x110101012001,[.raw 2 0x35dddfd 6 0x13b02013902]⟩,⟨2,26569,0x1010020001111,[.raw 2 0x1dfff55 10 0x13d0201340131013006]⟩,⟨2,0x1b83b,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13d02013002]⟩,⟨2,31379,0x1010010001112,[.raw 2 0x1df7f57 10 0x13d02013a0131013006]⟩,⟨2,28563,0x111011020011,[.raw 2 0x3575ff5 21 0x53d05390a37052b021e041d0219020d0f11012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t519.length) := [(5901,0,0),(11987,0,1),(11666,0,2),(12119,0,3),(11663,0,4),(12168,0,5),(11979,0,6),(12308,0,7),(11592,0,8),(12555,0,9),(11884,0,10),(11983,0,11),(12178,0,12),(5973,1,1),(12007,1,2),(11964,1,3),(11986,1,4),(11899,1,5),(11866,1,6),(11863,1,7),(12057,1,8),(11894,1,9),(11941,1,10),(11958,1,11),(11861,1,12),(6318,2,2),(11641,2,3),(12021,2,4),(11710,2,5),(11962,2,6),(11332,2,7),(12645,2,8),(10841,2,9),(12066,2,10),(11821,2,11),(11788,2,12),(5581,3,3),(11768,3,4),(11919,3,5),(12821,3,6),(12189,3,7),(11790,3,8),(11566,3,9),(12227,3,10),(11616,3,11),(12259,3,12),(0x344848,3,49),(5889,4,4),(12072,4,5),(12181,4,6),(11915,4,7),(12035,4,8),(11724,4,9),(12019,4,10),(11904,4,11),(12113,4,12),(5978,5,5),(11940,5,6),(12080,5,7),(11770,5,8),(12106,5,9),(11930,5,10),(11927,5,11),(11952,5,12),(5541,6,6),(11926,6,7),(11830,6,8),(12709,6,9),(11667,6,10),(12262,6,11),(11634,6,12),(6244,7,7),(11325,7,8),(12879,7,9),(11844,7,10),(12009,7,11),(12060,7,12),(6320,8,8),(11013,8,9),(11998,8,10),(11923,8,11),(11723,8,12),(6448,9,9),(12083,9,10),(11818,9,11),(12369,9,12),(5923,10,10),(12017,10,11),(11768,10,12),(5930,11,11),(12035,11,12),(0x23729,11,49),(0x7776c,11,54),(0xac1fb,11,56),(0x11ebe6,11,61),(5921,12,12),(99462,13,57),(0x857d6,14,36),(0x38ae4,14,61),(69550,16,57),(0x41cd3,18,49),(65556,18,55),(0x225f4,18,61),(95593,24,34),(32174,24,35),(21755,27,39),(0x23049,27,61),(0x2bbed,29,35),(0xd5724,29,36),(40136,29,39),(0x2cab1,29,49),(0x1e71e,29,57),(0x1f404,29,61),(17692,31,39),(0x29932,31,49),(0x5e13e,31,61),(6156,32,39),(0x14bf8a,34,45),(0x28a0f,34,46),(0x27c21,34,54),(0x2c50d1,34,55),(0x2287f,35,39),(0x2d89b,35,45),(0x339d32,35,47),(0x59b88,35,51),(0x18fcb4,35,55),(0x18f0b,35,56),(0x2612ca,35,61),(0x209a1c,36,45),(0x27e660,36,47),(0xee7ee,36,55),(0xedaf2,36,57),(479,39,39),(37848,39,43),(0x18b0a,39,45),(0x189af,39,48),(79906,39,54),(0x2015b,39,57),(9353,39,60),(20097,40,54),(0x26eb5,43,46),(0x8b220,43,47),(0x9f7b1,43,54),(0x18d9e,43,61),(0x7e604,45,46),(0x3ee08,45,47),(0x1d9f86,45,59),(0x62f04,46,47),(0x2a292,46,50),(0x56947,47,50),(0x29cd7,47,54),(0x2c6343,47,57),(0x473b2,47,58),(0xbaaf4,48,49),(0x4d9e5,49,56),(0x14a274,49,57),(0x7ffd4,50,52),(0x3d003,50,54),(15226,50,55),(0x1e29ef,54,59),(35476,56,57),(0x230cac,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b940,![0,2,1,-1,1,-2,0,-1,-2,0,-2,4,3]),(2749,![0,4,-1,-2,0,-1,-1,1,3,1,-2,-2,0]),(1095,![5,2,-10,-38,-9,0,40,7,-2,-22,12,-14,14]),(845,![14,-2,-31,4,-5,7,7,28,-29,40,-1,1,9])]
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
theorem conclusion : AffineWireTree.Solves t519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N519

namespace W113Vega13.C00.N521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x118f45354f19d40704d3f7efe,0x1000210101110,[.raw 2 0x1ff7757 12 0x139022404013d0133012d06]⟩,⟨2,0x3111a928c0b81375cd22c606,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x22faf345a62632597d131682a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x1e67a1c1d28f80dc81dd020aa,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053d0a3c0a3905370536052d041d021b0216020e1415]⟩,⟨2,0x12394e5d59862d913e865e542,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053b0a38053705350533052e02190414040d1913]⟩,⟨2,0x272b44366b0d3f068ab0bf3a4,0x112101010001,[.raw 2 0x35dddfd 10 0x13d0133012d06013902]⟩,⟨2,0x55b64288b1c01cc1c0f6c8efe,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013b02]⟩,⟨2,0xab66c276f9d27fdeb4189b4e,0x1002010101110,[.raw 2 0x1ff7757 10 0x13902013d0133012d06]⟩,⟨2,0x7bade31d045ec0b34d7c57ec,0x1001010100112,[.raw 2 0x1f777d7 10 0x13a0139013106013b02]⟩,⟨2,0x191fec8de76d538e5fe1c3ff2,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b02013a0139013106]⟩,⟨2,0x42edfb11adefc20bc0ebd86f8,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013b0139013406]⟩,⟨2,0xff632b456c15fd31401ca024,0x1001010210001,[.raw 2 0x1f77dfd 33 0x13102463b4b3a553919360532192e192b04275024018c230c1e1a1d140101961b]⟩,⟨2,0x38b82e97849057c3748cfae,0x101101210000,[.raw 2 0x375ddff 12 0x13d02013b01390135022208]⟩,⟨2,0x1842e4ecd4e859c5725900f76,0x1101001020011,[.raw 2 0x177dff5 8 0x13e02012e020704]⟩,⟨2,0xc10466ff4119d4789d21ecf8,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x1636ea3a8a1c60ce02e891294,0x110101021110,[.raw 2 0x35ddf57 14 0x13e013b01390134012e0a013102]⟩,⟨2,0x2367b632f21a98f6e9f2b96f8,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013e02]⟩,⟨2,0xc73266a8ab850c337e342c98,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013c02]⟩,⟨2,0x686c7a863419c4dad93bf94c,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x146e672cc3721d5a202da7416,0x110101001112,[.raw 2 0x35ddf57 10 0x13b013a013906013102]⟩,⟨2,0x5dd554475dc0aee9f3f5cc5a,0x110101000112,[.raw 2 0x35ddfd7 10 0x13a02013b0139013106]⟩,⟨2,0x36130018988c269b5eb7ba50,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020904012b02]⟩,⟨2,0x7ebbd4b3ae823bc91a065ca8,0x111011000211,[.raw 2 0x3575ff5 25 0x53d0a3c0a3905370536052d041d021b0216020e1415012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t521.length) := [(0x135087ce2293bfc949cdbdc8,3,18),(0x6f8ab63ed47e858346eb74a22,13,50),(0x850148acc73c9894340c8830,15,45),(0x6b67459bce6aa25c341ac8a2,15,50),(0x667d38852639c6fb717f1194,15,54),(0x16c5423ef780c446966973c64,16,31),(0xcfe10346c8cfa9e2bada0fcf2,16,45),(0x15227f5f2c193d1440f103b04,16,53),(0x94ab3244dc6f503a1ed201ad0,16,54),(0x8920ea7a3ab0b6b91ed86b984,16,57),(0x11421b8c4ca1aab373dd16cb1c,16,62),(0x40be032432c20038215c73016,18,54),(0x243822b6a5f359ab9e03b4e5e,18,59),(0x1c33b42ac008e0bc5a8c771c,20,39),(0x18d382468d1b855c8955e1f00,22,51),(0xe332058ae393279118ca90f2,22,53),(0xae55d1dbcf1fb5dfe2040b320,24,35),(0x29263199568aab0a103e56dca,24,50),(0x81494658ccd8974d5db085528,24,57),(0x46ffd8ab8f54780cb0412e82,25,39),(0x349ef1ef17d65a7e78468cb6a,25,49),(0x2105489200d51935e1de50498,25,61),(0x31b10c59bef28a2c8c6ac377e,25,62),(0x204697c678046c8958f8fb0c6,26,47),(0x80ea886e5397fa75901b8c28,26,54),(0x4aa77732f5eebdaa1d7af4102,26,57),(0x2207b2253ee5edc8b1453552,28,47),(0xace1594a05e8f1deb2db96404,29,36),(0x91dabb8292a6f0d0d2672b04,29,39),(0x1c9c2d3feba0f83a11da89b04,29,47),(0x2f9870a5b49f31ab48ca52b8,30,45),(0x4ce70666f24bf502e67ada9d4,30,47),(0x463ea74be976edd44d25e06c,31,39),(0x8a14dc18cb41b0b50aa4de980,31,45),(0xa5659091b61c49ab15df3dee8,32,45),(0x99438c648b2315ece91af99d4,33,47),(0x10f733df750361638cf47f268,33,54),(0x11441e2f144e47375149fea74,33,59),(0x3d40bcd8090a7763f0d96548e,35,38),(0x50b1aa30187e4748c5a2fb3e0,35,53),(0xc9aa74c88ae54f0114c4475e0,35,56),(0x5773ac45a4b39f0257983f470,36,38),(0x1316446334139814c4b9e9d98,38,50),(0x191a74cc8a107ff0ee118e28,39,39),(0x239cdf2a14d221a05e2c86220,39,46),(0x20611236803cff0e86dbc5e8,39,52),(0x6ddec30defc6ef9bd823666b,39,53),(0x18a9e417117dd6fdb63418e82,39,55),(0x7449480e4f8969d15d5ed573,39,57),(0x32608afb102edb63408cabff,39,60),(0xa4530835c895c0a0df334ada,40,45),(0xdf0107c40f62fafbc8e87947,40,46),(0x9e6ba1ce29dd07a7c326b116,40,49),(0xceaba3a4eb9016eb05697805,40,55),(0x44d4c5da97df7eb966149cb1,40,59),(0x13ab0a945af0f000f36d5906,42,46),(0x47cc9655d86f2ab9b56de5ca,42,52),(0x555c2f135d7a36d71cfeab203,43,44),(0x6ea5e217b2f5f3b6ac72c7f3,43,54),(0x5f6e7a3cb575a9a801fc23a,43,56),(0x1bb5ef63955724fa522e3b104,43,62),(0x10bc9cb5c37016e0f77414b471,45,46),(0x4ccf493cb042a9c77a6dceb29,45,53),(0x176013bee27c797655604452fc,46,47),(0xb5b62fcf53231ce0406c1375a,53,60),(0x1a62ff4e8d7ac4a32d16cc3ed,54,54),(0x12e38a3757ffd3f877a7ffc30f,59,59),(0x908a279b7298f41d5a5c03906,61,61),(0xaf84b6361c019fa9c7ca56134,62,62)]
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
theorem conclusion : AffineWireTree.Solves t521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N521

namespace W113Vega13.C00.N522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x14096f3f502981483b82c3bc,0x1000210101110,[.raw 2 0x1ff7757 12 0x139022404013d0133012d06]⟩,⟨2,0xbbcc6f9dde0adcda029d9e8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013b02]⟩,⟨2,0x7de73203bd582437a261cb5a,0x20110101100,[.raw 2 0x3fd775f 8 0x13e020133020b04]⟩,⟨2,0x2f4e8b80821fd2c83a91c02e,0x10120101100,[.raw 2 0x3ddf75f 8 0x13e020138020b04]⟩,⟨2,0x6ba3b8a6288706e84f187d26,0x1001010101210,[.raw 2 0x1f77777 25 0x13902053b0a3a0f370536142f052d0421021c021b020e1e15]⟩,⟨2,0x439c4875272e13ab1ce4a88,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053d0a3c0a3905370536052d041d021b0216020e1415]⟩,⟨2,0x409f7b05f532968dd31aa222,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053e053c053b0a390537052b041d0219040d0f13]⟩,⟨2,0x97e6fda31742bc9008a2924,0x100100121100,[.raw 2 0x37df75f 17 0x12b02053e0a33021f02190218040d0f0d]⟩,⟨2,0xbaa5ce2fc6ab8439eda29a4,0x112101010001,[.raw 2 0x35dddfd 10 0x13d0133012d06013902]⟩,⟨2,0x1326ecf1b16309b52ee3c450,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b02013a0139013106]⟩,⟨2,0x4595c1dad713b37c91aa1de6,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013b0139013406]⟩,⟨2,0x14a5e9dc908f1d38d3ab0e80,0x1001010210001,[.raw 2 0x1f77dfd 31 0x13102193e283b323a143919360a32192b03270a245023041e0c1d5a01641b]⟩,⟨2,0x43621f895287da8b0400782,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013b013a013906]⟩,⟨2,0x143428ca6f2a41c7b57869f8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013c02]⟩,⟨2,0x380042fd56c9948c3c12a1a0,0x101101210000,[.raw 2 0x375ddff 12 0x13d02013b01390135022208]⟩,⟨2,0x1342d0e22f6cd9bf33d40a2,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390137012c06013a02]⟩,⟨2,0x1d68b09b74ee2ae20ca2116a,0x110121100,[.raw 2 0x3fd775f 12 0x13e0138012b060133020b04]⟩,⟨2,0x1acc1d7dfc821e824ee22ae0,0x102101110000,[.raw 2 0x37dd5ff 10 0x13d0201390133012d06]⟩,⟨2,0x75912423abd681f8bc5bc8c,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x83a0c84cb3ecf36c21a9bbe,0x1001010120100,[.raw 2 0x1f777df 12 0x1390137012f06013b020104]⟩,⟨2,0x39d4135b613d7e84fd51ae6,0x110101010201,[.raw 2 0x35dddfd 25 0x53b0a3a0f370536142f052d0421021c021b020e1e15013902]⟩,⟨2,0xa11a056086cf82b58843ef8,0x110101020110,[.raw 2 0x35ddfd7 14 0x1340133012b06013b0139013106]⟩,⟨2,0x29927214ad96f4127572a68c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013c02]⟩,⟨2,0x11321c89106f927c230bb2a8,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0201390137012c06]⟩,⟨2,0x95dc0913e179352cdf0d4a,0x110121000110,[.raw 2 0x35ddfd7 10 0x13402013b0139013106]⟩,⟨2,0xd6fc8071333280ce121f6ec,0x110121001110,[.raw 2 0x35ddf57 10 0x13b0139013406013102]⟩,⟨2,0x689a6fffc553474c8d9b104,0x1010210001111,[.raw 2 0x1df7f55 12 0x1390133012d022408013d02]⟩,⟨2,0x29ecfc53263e6cb73d1d323e,0x111011020011,[.raw 2 0x3575ff5 23 0x53e053c053b0a390537052b041d0219040d0f13012c02]⟩,⟨2,0xe20c9cb0b960ab5846c2168,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t522.length) := [(0x77b49998f0ec9bdc689e6570,12,33),(0x53606ebb6068050a70a5552c,13,13),(0x1f04987dbf50b42a006e5744,13,59),(0x2a6976f8d50d52ecf8b5ec34,14,16),(0xa09e1699e647b3629a8ec9c,14,51),(0x9c80055950ebd20dac9ee00,14,53),(0x618a884bf296592776a29302,14,54),(0x121a80d8e46bcbd4531e5aa4,15,54),(0x12c5fe6f7b79e9c470eed1558,16,45),(0x817f07e1df3a5f0fa25129ac,16,54),(0x15a3dfcb8fda5917194437cac,17,36),(0x1630efdf641fa242dd306252,17,47),(0xb5d6a903352250d951182520,17,54),(0x733226d563dd5827f4c144c,18,43),(0x25bdd7f8011f62b22ec8846e,18,54),(0x2641d63f33881412bdb50a78,18,59),(0x3f25de5dfdfca4d6f4f29430,19,45),(0x4e78a2347fd5814090fcd380,19,47),(0x174547821ae5ad18671419b6,20,50),(0x88f419f6c44c716378689a3e,20,57),(0x101625e36a43b17ad1ae950e,21,45),(0x21aae152c9cc899f1dfebda2,22,45),(0xe8b2e7996e1f9ed383aab662,22,56),(0xc8b47d658527949c3d30518,23,62),(0x26d0e728dd46e376d08cbf8,24,34),(0x4086a272796e89ae3a7aa00b8,24,35),(0x3171d17dc19894f70933be22,24,47),(0x12ad02ea6f72c334383949532,24,50),(0x259c12121d352c8fb48a4fe6,26,47),(0x14ac14b6a4b80bd974b2064c,29,29),(0x7b85d9c6e058d0c511aa0f78,29,36),(0x14a2b84c0b290a7c75228722,29,39),(0x64521f30deae1e8abde9ed92,29,47),(0x8b4a78b10bcafc4e814dab0,29,56),(0xa273d0aeab927aef27040b5e,29,59),(0x1b7fe95ea1e95c708f0f5166,31,60),(0x22ea92340e1f07453105c0f20,32,36),(0x33ed15e5a35b60f6b8b47bc2,33,45),(0xf86716629633df9f872542b2,33,47),(0x93bdfd58942cf7e9064ac7c0,33,59),(0x460ed38015b8f61b41651bc,35,39),(0x1ade3fe8950d7102497d3ad0,35,40),(0x6bc30dd60eca37aea178ec4,36,38),(0x1cc2fcc271c7db891a96ae1,38,50),(0x23f7a72cbb4e6746eb8ad3ea,38,57),(0x8219fe0d8a970713d66e5e,39,39),(0x5d1141432c7f8a64042db78,39,43),(0x59344434852c73c395a155,39,48),(0x961e617e906a18a19894cd,39,50),(0x1094456fba090f180eae7f75,39,54),(0x238c241b2d287914f9ff0ed,39,58),(0x4e71b59078a7ab2d3ab7583,39,61),(0x3081ca44bc982b8acddfe77,40,43),(0x25197093a09d2c41bdd444f,40,48),(0x27738b246a9e99d9902d2322,40,59),(0x1691e191c54e57660f89e4c4,41,57),(0x151623d60e18c45125553dfa,42,62),(0x1c362332725ffd1ad81510043,45,54),(0x13273605359b50b9b5272224f,46,50),(0x6da9a6474dbbf1e8cdcb8a52,51,51),(0x19fc9b76ba388019fdfb94814,61,61),(0x7a3d1559a68442beeee879e8,61,62),(0x265c4979aeed7f7a5cc197104,62,62)]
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
theorem conclusion : AffineWireTree.Solves t522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N522

namespace W113Vega13.C00.N525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,89041,0x101201010001,[.raw 2 0x377ddfd 19 0x13b020535052e0a240219041404100a03140f]⟩,⟨2,45105,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053a053805350533052e052d02190214060d1413]⟩,⟨2,84232,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053a0a350533021b02180216040e140f]⟩,⟨2,0x2d82c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x24ea0,0x101101010002,[.raw 2 0x375ddff 10 0x13b0201350222020306]⟩,⟨2,0x21e2d,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a020135020b04]⟩,⟨2,31610,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,95099,0x1010210101110,[.raw 2 0x1df7757 19 0x535052e0a240219041404100a03140f013b02]⟩,⟨2,0x1999c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,11557,0x111011020011,[.raw 2 0x3575ff5 8 0x137020104012c02]⟩,⟨2,62087,0x1001011020011,[.raw 2 0x1f75ff5 25 0x138020f390a33192e0a2d2d2b01270a230a220416080d3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t525.length) := [(4675,0,0),(11219,0,1),(11123,0,2),(10334,0,3),(10442,0,4),(10316,0,5),(11275,0,6),(10133,0,7),(9928,0,8),(9234,0,9),(9691,0,10),(10003,0,11),(10992,0,12),(4571,1,1),(9353,1,2),(10219,1,3),(10037,1,4),(10294,1,5),(9114,1,6),(10408,1,7),(10662,1,8),(11457,1,9),(11002,1,10),(10594,1,11),(9409,1,12),(0x4c977,1,13),(4732,2,2),(10218,2,3),(10143,2,4),(10261,2,5),(9308,2,6),(10372,2,7),(10590,2,8),(11250,2,9),(10846,2,10),(10506,2,11),(9567,2,12),(5028,3,3),(10300,3,4),(10242,3,5),(10239,3,6),(10262,3,7),(10277,3,8),(10317,3,9),(10284,3,10),(10276,3,11),(10227,3,12),(0x78505,3,16),(0x392ee5,3,35),(0x71436,3,36),(0x1d76b2,3,46),(0xd5167,3,47),(0x1ed9e7,3,49),(0x22462d,3,52),(0x25581f,3,57),(5139,4,4),(10284,4,5),(10075,4,6),(10251,4,7),(10351,4,8),(10429,4,9),(10369,4,10),(10287,4,11),(10092,4,12),(5115,5,5),(10293,5,6),(10282,5,7),(10226,5,8),(10239,5,9),(10229,5,10),(10305,5,11),(10297,5,12),(4552,6,6),(10394,6,7),(10691,6,8),(11461,6,9),(10964,6,10),(10572,6,11),(9425,6,12),(5144,7,7),(10225,7,8),(10170,7,9),(10242,7,10),(10252,7,11),(10367,7,12),(5071,8,8),(9852,8,9),(10013,8,10),(10181,8,11),(10558,8,12),(4531,9,9),(9567,9,10),(9949,9,11),(11165,9,12),(4948,10,10),(10114,10,11),(10761,10,12),(5101,11,11),(10493,11,12),(4823,12,12),(0x7ea84,12,56),(0x78201,13,35),(9377,13,51),(0x2e1e9,13,56),(53975,14,54),(0x2adb0,16,43),(51388,16,46),(0x6864f,16,56),(0x756fc,22,54),(67401,22,58),(0xbca26,24,35),(18333,24,36),(0x1d38e,25,58),(93631,27,58),(8356,29,29),(0x35b39,29,35),(5795,29,43),(8829,29,56),(0x48450,29,58),(0x50cc4,29,59),(8160,31,39),(0x219dd,31,58),(0x24e5d,31,59),(0x574d6,34,43),(0xb14d1,34,46),(0x9a449,34,52),(0x7a42a,34,55),(0x44ea7,34,56),(0x5993b,35,44),(78101,35,51),(0x900ce,35,58),(0x711fe,35,59),(0xf4aee,36,43),(0x1fec54,36,52),(0xa53dd,36,55),(14958,39,43),(2012,39,45),(31307,39,46),(12339,39,52),(38858,39,54),(0x1dd1c,43,44),(0x774a4,43,47),(0x18cca5,43,50),(20966,43,51),(0x11862e,43,54),(0x10550e,43,57),(0x59cbd,44,52),(18354,44,54),(0x556e5,45,47),(0x200ff,45,54),(0x12e0e1,45,59),(0x5b174,46,50),(0x6a6d3,47,54),(78388,48,56),(0x4a29f,49,56),(0xab0c4,49,58),(0x56866,50,54),(0x3d3cb,50,55),(0x11f998,50,56),(0x4438a,51,54),(0xb7edf,51,57),(57853,53,58),(0x163196,54,59),(0x4a11d,55,57),(14070,55,59),(0x1c1a3,56,59),(0xdb36f,58,58),(68654,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c67d,![1,0,4,0,-2,-1,0,-2,0,2,-1,-1,-1]),(462,![33,-39,-32,-1,-7,1,-39,4,14,40,23,10,-29]),(5851,![5,3,2,40,-4,-3,-4,6,-6,-1,3,2,5])]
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
theorem conclusion : AffineWireTree.Solves t525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N525

namespace W113Vega13.C00.N526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x48bbf,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,3670,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13a0201350222020b06]⟩,⟨2,0x33e05,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a020135020b04]⟩,⟨2,72379,0x1001010121110,[.raw 2 0x1f77757 12 0x13b0138012b020908013902]⟩,⟨2,84289,0x1020010101110,[.raw 2 0x1ff7757 8 0x13b020139020904]⟩,⟨2,5027,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,13901,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,50536,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,71974,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x2a730,0x121101010001,[.raw 2 0x375ddfd 8 0x139020904013b02]⟩,⟨2,5727,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1350222020b06013a02]⟩,⟨2,2571,0x100110121100,[.raw 2 0x37d775f 8 0x12b020704013302]⟩,⟨2,5651,0x110100121100,[.raw 2 0x35df75f 25 0xf390a33192e0a2d2d2b01270a230a220416080d3215013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t526.length) := [(5389,0,0),(10934,0,1),(10930,0,2),(10918,0,3),(10803,0,4),(10926,0,5),(10868,0,6),(10917,0,7),(10857,0,8),(10902,0,9),(10836,0,10),(10792,0,11),(10967,0,12),(5381,1,1),(10884,1,2),(10912,1,3),(10739,1,4),(11108,1,5),(10530,1,6),(11067,1,7),(10793,1,8),(11124,1,9),(10920,1,10),(10822,1,11),(10809,1,12),(5308,2,2),(11004,2,3),(10968,2,4),(10929,2,5),(10926,2,6),(10942,2,7),(10773,2,8),(10767,2,9),(11019,2,10),(11181,2,11),(10806,2,12),(5485,3,3),(10736,3,4),(10967,3,5),(10676,3,6),(11062,3,7),(10943,3,8),(10907,3,9),(10889,3,10),(10611,3,11),(10798,3,12),(0x36b5d6,3,35),(0x3813d6,3,45),(0xeb5c3,3,49),(0xba51a,3,52),(0x1ef64c,3,56),(0x3693c4,3,57),(5422,4,4),(10901,4,5),(10875,4,6),(10776,4,7),(10797,4,8),(11063,4,9),(10794,4,10),(10894,4,11),(11068,4,12),(5391,5,5),(10922,5,6),(10973,5,7),(11054,5,8),(10644,5,9),(10839,5,10),(10639,5,11),(10727,5,12),(5419,6,6),(10709,6,7),(10707,6,8),(11198,6,9),(10880,6,10),(11074,6,11),(11057,6,12),(5555,7,7),(11019,7,8),(10785,7,9),(10846,7,10),(10590,7,11),(10686,7,12),(5401,8,8),(11040,8,9),(10966,8,10),(10952,8,11),(10875,8,12),(5283,9,9),(10853,9,10),(10927,9,11),(10775,9,12),(5442,10,10),(10776,10,11),(10854,10,12),(5439,11,11),(11038,11,12),(0x1678a9,11,55),(0xa752e,11,56),(5455,12,12),(0x9c7f4,12,56),(34742,13,56),(0x27527,14,47),(0x2ec58,16,43),(76138,16,56),(0x3ae64,16,58),(91292,18,55),(0x542bd,18,59),(51603,19,59),(17634,22,43),(29012,22,47),(22905,24,25),(0x7192e,24,35),(0x20ec6,29,35),(6894,29,39),(0x589a0,29,48),(0x1de78,29,49),(5031,29,52),(47723,29,54),(7957,29,55),(16811,29,56),(0x6ddc3,29,57),(0x4f07b,29,58),(19196,31,39),(0x814b2,31,43),(0x318a8,31,44),(0x6ce57,31,47),(0x625e3,34,45),(41810,35,39),(0xac8a6,35,44),(0x4038e,35,50),(0x69979,36,45),(0x1d92e1,36,52),(0x1fddfa,36,55),(0x15f6cc,36,59),(62801,39,43),(5605,39,45),(26180,39,52),(7777,39,53),(49604,39,54),(52386,39,59),(0x32836,43,43),(0x3a891,43,44),(0x3920d,43,45),(0x105a62,43,47),(0x2259cf,43,50),(0xbe543,43,54),(0x424e7,43,59),(0x2fc18,45,57),(0xa09b5,45,58),(0x6bb23,47,54),(0x27e74,48,55),(0x4c437,48,56),(0xf656b,48,58),(0x7117a,49,49),(0x144a87,49,58),(0x5aa52,50,52),(0x1229ee,50,54),(11148,50,55),(0x2f5b7,50,56),(0x7bdde,50,59),(0x3f23c,52,58),(0x1db45,56,56),(0x84575,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18510,![0,1,-2,-2,-1,4,-4,2,0,3,1,0,-4]),(1577,![2,-25,-6,32,-12,19,-5,1,-3,3,7,-40,7]),(92522,![1,0,-4,2,1,1,1,1,-1,-1,1,3,-1]),(272,![7,3,-40,16,14,8,5,10,-13,-13,14,32,-8]),(447,![5,-36,-3,-8,-9,26,-34,7,-22,40,5,9,7]),(352,![0,24,-3,30,-19,23,-29,40,12,-5,4,-31,-22])]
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
theorem conclusion : AffineWireTree.Solves t526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N526

namespace W113Vega13.C00.N528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x41f1d1cd0fd58f1f48eb61e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x7ca9f222c20da3bbe4270c,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053b0538053705350533052e021f02190214040d1415]⟩,⟨2,0x290cedd32cc955c468cb718,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x9c54b158309c7f110e03aa,0x201101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0x30f1a88d1f91b19378f0214,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13b021e3a05391e2f01290a20221f021e181b0c197813]⟩,⟨2,0x3edac00512139bc06861e86,0x2001100111000,[.raw 2 0x3f5f57f 25 0x13b0201963a19397d36042a0127321f0a190a0e280d029313]⟩,⟨2,0x69fa17d81e70386a0c553c,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x13b02053a0539052b1423021f021e021b021902150f13]⟩,⟨2,0x5c9510587a0b63bc4d5e70c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2d775f6c7e55377bbfd3eee,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x514d12172a553c1c9279b8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x121f19de3c92aa3dbd3938a,0x110120101100,[.raw 2 0x35df75f 12 0x13b0134012d022308013802]⟩,⟨2,0x118cddbd701af7b399477ee,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13802013b0134012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t528.length) := [(0x15bc80e289cf96e94a074eec,3,33),(0x229dd9606765e8bda01382c,3,40),(0x1dbdc3a3941699f6392b1b8,3,41),(0x1c808dcd1e5cede9933004c,3,42),(0x658e2d3d77ffe4ee1b8c2930,3,58),(0x336e78eac4ae54aa8b45f8,13,29),(0x160de59677b230c181019068,13,35),(0x117d01de52c0f602cc3fdd0,13,57),(0x7ef6c8dd728b18f73fc5620,13,58),(0x4ac5ed9a63397a85c7093ec,14,14),(0xec68a6a381c9ec268c638,14,39),(0x754bd55c008bc1e52a15b26,14,43),(0x2556dae963d005d3a39f074,14,58),(0x4d0c2d7730ac6285160d0d8,15,43),(0x750f9ccbdd032a7fd06b8d0,15,59),(0x18f19ff453ec358278903c6,16,54),(0x2bc5e1d2d370b7f6b3b8dc,17,29),(0x2dd623e68574d3a6ff9f754,18,43),(0x7cd8c57d06cd59a0c4f43fa,18,56),(0x244caaba82ed818b0470402,19,43),(0x7d9d565981ed76caa3f0324,19,46),(0x11d597b57822813ed982830,19,55),(0xaecf32a6918c1767eca031c,20,35),(0x619349325c29959efa7cb8,22,29),(0x2644f2f5670eb62429c11c,22,39),(0x3d527f73283092d069685d6,22,51),(0x5aaac0d0c95ae3c95f352c4,22,54),(0x7606859e795e9d439d60cc4,24,34),(0x11eb7eeb8408b0d18ff95550,24,35),(0x459f5f431cd55adc064f00e,24,45),(0x1fcbfd55338711a3f02fc1c,25,25),(0x2c3b3869010b912509a29fc,25,35),(0x33b51fe90e98cf6c0d5cae4,26,29),(0x451ba2fb4fb7ded3ed5de20,26,43),(0xe64776c54d4fcf9db1390a,26,47),(0x6f602d0023e1a5d16cfd92c,26,59),(0x155ad120ce2ffcf62b2070,27,39),(0x3af018adb0e66214e0cbc84,27,59),(0x3ccf003d84c0c813b4f7ac,28,29),(0x13b2bfba37dafdc52dd533e,28,52),(0x1b4016e767fc601070bf5b0,28,56),(0x2558fd4debfc663a081e668,29,29),(0x2ff3ce687ba6008b5cacc10,29,32),(0x20a61cd16d662256f5850,29,38),(0x50aa663794f1deb955b97a,29,39),(0x35bc00ba5a90771026884c,29,41),(0x5c0786c045365663834cca8,30,31),(0x3dd927fbd2bfd29e599519a,30,46),(0x9c8cb84a4890abcd6e142c,30,54),(0x3202151e930e3dcb676260,31,31),(0x92dbcf220d9cc92cde6d658,31,46),(0xd8509a133174c1967a64e2,31,52),(0x9aea5bab2677e7ace7d0254,33,35),(0x26ec6ee77bbff5fdc65d994,33,43),(0x73066efc62936e55a112b16,33,54),(0x85447dd693223ac45ce86f0,33,58),(0xd337cc8ca7936f94efc9c1e,33,59),(0x230d3a06cbff5a81767c40a,35,38),(0x174c516d86830ac7139b13e,35,39),(0xf04e479335360e5ebbedb68,36,55),(0x364d8a258866c52ca6b98b,38,43),(0x25792716758eb1c74bf4b6a,38,59),(0x2f295f303af066b55945f,39,39),(0x83535e50f0234fb731a33f,39,53),(0x1591d6f3010ff78362136,40,43),(0xdfa6aedf341650a776f997,40,56),(0x40c29b24b377edaf5cf3bf,40,59),(0x2cab651552794846603e5f,41,59),(0x98fa6f969c4e458dfdc85f,42,46),(0x12367d765b1d8e16d02b398,42,52),(0x7622ac2ceae875e7c95f2f,42,59),(0x399e2f4458a24fb21b06127,43,47),(0x77a5f2e9f22b61da4691ee3,43,51),(0xd56814cc2db605f9760ce72,45,45),(0x1726241c0903256262eb771,45,58),(0x4b0a07973d8dc6cecebe3cf,46,46),(0x6642e69a2a93e076f62dcef,46,50),(0xdbb96a942eb716d8f7e86f,47,55),(0x80fa9d477b2ef08e76aba09,49,56),(0x12106f1ecc931bf3d9b6d859,55,57)]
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
theorem conclusion : AffineWireTree.Solves t528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N528

namespace W113Vega13.C00.N531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x30a1b51783927f0149e0a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x6ea0cdd48ddb95158c6c,0x201101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0x364b0de5286a1d53124c2,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,0x38c4170eae6761e425e8,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x30d9fb33994f6d17504,0x100100121100,[.raw 2 0x37df75f 28 0x12b02053d46381937193532332d2e0128081f0a1912141a0d01a517]⟩,⟨2,0x4f87ce6524a64a40fcf66,0x110101020001,[.raw 2 0x35ddffd 14 0x13902013d01380136022202090a]⟩,⟨2,0xcf2b75ad2df227352cf2,0x110101021110,[.raw 2 0x35ddf57 30 0x1a53d01a5360327322114204c1d0a1a0a1914180a10140d028917013102]⟩,⟨2,0xd2df275e1060aa7a8a52,0x1000110121100,[.raw 2 0x1fd775f 23 0x53d05360531052c0a24021f02190418020f1413013c02]⟩,⟨2,0x5e5ee6903acc8497667e,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x86dacd2caad3ff6925c4,0x110121001110,[.raw 2 0x35ddf57 32 0x6e3d0a3937380a3737360a340a300a2e03270126281f0e1e0e1d01d21b013102]⟩,⟨2,0xeb6692784a0e0a6e7818,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013b02]⟩,⟨2,0x59913bcf7e237c30ed96,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x39a7382855dd11e229654,0x1001020110001,[.raw 2 0x1f7f5fd 32 0x131026e3d0a3937380a3737360a340a300a2e03270126281f0e1e0e1d01d21b]⟩,⟨2,0x29140522c9962a2132a18,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x3c56168a12a874e1d72dc,0x110120001110,[.raw 2 0x35dff57 8 0x13d020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t531.length) := [(0x2882fb16a4676ba94447d2,1,49),(0x18b97f5d5132c4510365e,3,40),(0x3309c8cc35d48fd3653fa8,3,58),(0x640241a46ef26f244a916,13,50),(0x7ce38b31ff325f41ee45e,13,54),(0x3dcda384f754ba127a4a8,15,50),(0x65c53dba6eb3e5b70b1c,16,54),(0x110bbc8b04465a4249156,16,58),(0x39ae9f3fa230db7078db2,16,61),(0x6a843a352e61416f0c2b2,18,43),(0x6310d2c4a5f60ccade62e,18,54),(0x54470b81dc805c3868488,18,61),(0x1b569972827678c48fb02,19,43),(0x1a48149b06b2160df68f4,19,47),(0xacfb81ae71dafbc086880,19,54),(0x102087a66f05486238f6d0,19,60),(0x10ae9db42519a4c95c80b0,19,61),(0x27fc0a3309995c766e63c,20,35),(0xec99e581cca76757c96,22,40),(0x5748a9a462bd3a722cbe0,22,49),(0x7b752a26bdda407f1dc10,22,57),(0x82dfec006f81ac47fecc,23,35),(0x4e4f2424c77d33d11d90e,24,47),(0xa32cc268571a4b2cc1f0,24,54),(0x77b3ae8c5a9dc03cfd59c,25,47),(0x81645a3e87e7110b3e800,25,49),(0xac8cca2595d3242e309a,26,47),(0x5805f858cf46e552aa2ba,26,54),(0x7a5bedcf5a19073f8820,27,39),(0xe597434abc47f6296ac,29,29),(0x8ff584a7ce44130009768,29,35),(0x2abee53261816e7d79b6,29,39),(0xe32ce2b3777ce68fddf2,29,43),(0x5545202aa6df0530d9d28,29,48),(0x24465ce131cb5a036178,31,35),(0xa5ebe18f8755385fadda,31,39),(0x6818240a3e3c704b78c,31,40),(0x22e5931097be626b2cbb2,31,46),(0x32e4e2500ed241c0d3d4c,31,49),(0x146a6008a833e8e868030,31,51),(0x174bc1ef88612c127c1c8,31,54),(0x7a712ff68012ca52023f2,31,61),(0x51d7243d24881d06aa4ce,32,61),(0x263d43e877b18ca9167ee,35,39),(0x3300aa3fda60af25c12,35,40),(0x8a98615b4713e461fde50,35,50),(0x5bd2b0bfea12886aab3,39,39),(0x13df6db68e3bc9fcb74,39,42),(0x1a74e7664f574148b32d8,39,47),(0x10de336232c4a345900ce,39,48),(0x302526db4f5cf18d2567,39,54),(0x11e90e656a6a150e6465c,39,57),(0x56554e3dae4f920dfbf2,39,59),(0x228358cba93e61b6f4a5,40,54),(0x115522f8dec9b24992da3,42,51),(0x7e33c7d1987e0d9bfc61,42,61),(0x166a44db1378d999e28827,43,44),(0x801b3bbb5564d2c6ce8b1,43,48),(0x235896fa693c00c3a31c6,43,56),(0x90121a66389fb3602f508,43,61),(0x8166a32ed1f6264da2e31,44,58),(0x27d88501e29b88d57ee1,45,46),(0x1044512d561ef0ec0ce25a,46,46),(0x1005373ad9a1b75a26d4,46,57),(0x259a8ef7f8854040076e4,49,50),(0x1eedc69494e72ef6ea87c,50,55),(0x55692882b2627f9e60837,50,60),(0xca19c070f3879f7033ef,51,58),(0x4d67c75b1a26fb5715f2a,54,56),(0x17fc4df4e23a86d67eb7d,54,58),(0x21bea2200ad83cdecca7e,54,61),(0x86feff1051ae57b652401,56,58),(0x2da5ea5571c6bbd689186c,57,57),(0x16e31936cf0c0f649d902,57,61),(0xa939050d5235a1acb9210,58,58),(0x1b14a41407c95106efc35f,58,61)]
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
theorem conclusion : AffineWireTree.Solves t531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N531

namespace W113Vega13.C00.N535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6e09c715ebf0,0x101201010001,[.raw 2 0x377ddfd 19 0x140020535052e0a240219041404100a03140f]⟩,⟨2,0x2ad685c129a0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0x292b2e941cf8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0xd27ad040290,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205390a38053705350533052e02190414040d0a031915]⟩,⟨2,0x2d7c47d28a98,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xd55a75b2df8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013b02]⟩,⟨2,0x5d3c97ab03a8,0x101101010002,[.raw 2 0x375ddff 21 0x140020a3a0535052e1e241423021908161e031e11]⟩,⟨2,0x21efb9620b90,0x110101021110,[.raw 2 0x35ddf57 12 0x13c0134012c020308013102]⟩,⟨2,0x2317e99424c0,0x1101001020011,[.raw 2 0x177dff5 8 0x13f02012e020704]⟩,⟨2,0x1f2746ca9200,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x66d59e3e04d8,0x1000110121100,[.raw 2 0x1fd775f 25 0xa380a360531052e052d052b1424061804100a071e15013c02]⟩,⟨2,0x32facffed938,0x111001020011,[.raw 2 0x357dff5 25 0x13c020a380a360531052e052d052b1424061804100a071e15]⟩,⟨2,0x3d0794f1d178,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x280bdb8b7110,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x52525b105000,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13d020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t535.length) := [(0x2ddda8b27d80,3,3),(0x549face790690,3,13),(0x91288c465e0,3,16),(0x2373e3b398590,3,26),(0x520c35477970,3,30),(0x4a6fcb590510,3,31),(0x2995ab59aac30,3,35),(0x25573c1f66be8,3,43),(0x488f7f734fb80,3,46),(0x28ce784091fc8,3,56),(0x16eed4593ec0,3,59),(0x737f7ab0c080,9,22),(0x4c497a2e45d60,13,35),(0x3e202c2501220,13,36),(0x3eb116cfb768,13,57),(0x7ec7f3a5fbb0,16,35),(0x328bdfd0cbc0,16,43),(0x4ce03368e592,16,54),(0x98c55c69239a,18,54),(0xf621b3d46b8,22,46),(0x82d010498aa,22,54),(0x131454167c60,22,62),(0xdebd8ca863c0,22,64),(0xc974647937c0,24,45),(0xf224cadc0168,24,47),(0x963f32c570a8,24,49),(0x957a5c57d23c,24,54),(0x59a4a945fe78,24,64),(0xaec8a97ac7a6,26,54),(0x77b8c7067370,29,60),(0x2b65b6e4600,31,31),(0x564d67716550,31,59),(0x2e9571c038068,34,43),(0x3c3b64bedf0a8,35,46),(0x109bc2791c970,35,62),(0xbd9ca7853f480,36,43),(0x26854f78347b0,36,52),(0xd3e481989d8,39,45),(0x1f8f18709164,39,46),(0x227a111c7fc,39,47),(0x9b0712310cd,39,54),(0x15213bbbde58,39,56),(0x3020b3c5a874,39,59),(0x29de7fd2f424,39,62),(0x176702256091,42,54),(0xa5f82c6d874,43,44),(0x20e16f16a2990,43,54),(0x5a42238b6ec8,43,58),(0x129987c2571c,43,63),(0x2c48b199cad4,44,54),(0x13add2f7d54a4,44,55),(0xd4f294d7aa1c,44,60),(0x274d346b750e4,45,45),(0x20198a7b87ef3,45,54),(0x684b45ba19c4,45,62),(0x366ca5ebe8498,45,64),(0x23266143df21c,46,62),(0xa9912dd8ffd7,47,54),(0x1609fcb131100,47,60),(0x1bd11f52e26f4,49,49),(0x66a136ef1963,49,54),(0x15a3a2584b344,49,56),(0x1a0bca3b10277,50,54),(0x3453f8c7dac44,50,60),(0x1d0836e53660,51,60),(0xf7dd09b9cde4,56,64),(0x190a0854af1fc,57,57),(0x1c30127e1ab80,57,60),(0x1fd7a1d891c28,58,63),(0x5c799b1e8298,59,63),(0x2b3081619c20,59,64),(0xa471a4b01980,60,62),(0x17001a3df2bc0,60,63),(0x760cb79482f4,61,62),(0x5b6d16bf7fa78,62,64),(0x4be875b19460,63,63),(0x1a7e29e17dd18,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N535

namespace W113Vega13.C00.N536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7f7b3882d2a716a66671caf2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013b02]⟩,⟨2,0x4905fb0934e0a748a95ef9c8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0x8e460eda15db078abad72454,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x82f166d84ce96465eba443c8,0x1001010121110,[.raw 2 0x1f77757 12 0x1400138012b020908013902]⟩,⟨2,0x1088bc27ecf724db7c713793e,0x120101010001,[.raw 2 0x37dddfd 8 0x139020140020904]⟩,⟨2,0x88d3b2e2e377be5f55b4eb44,0x121101010001,[.raw 2 0x375ddfd 8 0x139020904014002]⟩,⟨2,0x218b4c1c9c98bbb3e4feed24,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x2e1781ff5db5b3a7f34258e6,0x100100121100,[.raw 2 0x37df75f 30 0x12b0205404b38193719352d332d2e0128081f021d081912141a0d01a519]⟩,⟨2,0x1b626a1148c95ec5d4895a54,0x110101020110,[.raw 2 0x35ddfd7 12 0x13c0134012c060131020304]⟩,⟨2,0x2cb74d4e05815411be00ff8a,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x7db123e7e2ea685e88e5bd3c,0x1101001020011,[.raw 2 0x177dff5 8 0x13f02012e020704]⟩,⟨2,0x1a6376568fd9324e67e3cdda,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013f02]⟩,⟨2,0x392f40531ec010761d723944,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x638ae82f42eebf3a16d3fe86,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x35ff4ab05f29801b63255370,0x110112000110,[.raw 2 0x35d7fd7 8 0x13402013d020304]⟩,⟨2,0x474b7c95f61619b488eaf346,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013d02]⟩,⟨2,0x6cd682411bddeb2ba8b391d2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x12902bfac684b14e6dbe5894,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x1c60da34e24e3c2312a22d3e,0x111001020011,[.raw 2 0x357dff5 23 0x13c020540053805360531052b1424021f0618020f1913]⟩,⟨2,0x6cfbf7903fc204468e512ae,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13d020140013e0134012d0222020b020d]⟩,⟨2,0xe1865850ad3ffdda9bdab2a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩,⟨2,0x2b5126f413e3f10767601906,0x1110010000112,[.raw 2 0x15f7fd7 10 0x13a02013e013d012d06]⟩,⟨2,0x53f5e6965d171cb5822fc33c,0x110110201110,[.raw 2 0x35d7f57 17 0x140013e0134012d0222020b020d013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t536.length) := [(0x6bd22416b083501a082fac50,3,40),(0xa6a7014fc5aad99e2c8dab4,3,42),(0xb49a11952b6b9ec9b7737204,14,64),(0x8db0420b9511ac15ed4b90ce,15,43),(0x899a323782b2c2941b85695e,16,43),(0x158f5bc66f34617781373b3b6,16,54),(0xce60e059b4a4d2bf29ff15a8,16,63),(0x35d77faaf689f1b91a1620e2,18,54),(0xf7e35888f87a3cb00f258ff6,18,60),(0x1cf73dd74ff4485d303d2fbf4,18,64),(0x9c62703a99d8efb535f9f56e,19,43),(0x5a12c16ceae42b5638840174,19,54),(0x45836c0efd368964d80ec278,19,60),(0xca6600b792b654633401d2a,22,39),(0x889690a155232ee58d189096,22,64),(0xbc2a483a56abe11a37713470,23,54),(0x13e328cd3a5378b5c75435380,24,34),(0x73aa6b4ce32e1f113b5efdaa,24,43),(0x18c1a637ec8982a70ddbb6756,24,47),(0xa33a945e94e259dccdabc510,25,55),(0x8812e193fb129f3340a93540,25,56),(0x2ac827cf2c7feca4c1e42468,26,58),(0x1c066ab83ea995c8dbcca7da,27,39),(0x850de13be1d6102aeae38cfc,29,29),(0x1209dba60b9d47c3564f2f8,29,39),(0x88ce670a2f85996565e65924,29,48),(0x76f8cb4b39cd8361b4b838a6,29,57),(0x1924acb59d4a828f390e66cc,31,31),(0xf04adabae7507a0cdb3eae52,31,45),(0xe648e88cf09dc3f0d34ca8e,31,54),(0xf934845fce80eec4df5d805a,31,58),(0x1363416ec7ca95abb67d26510,31,59),(0x330816087650eb7d527351a6e,31,64),(0x14f0c4546758a4c28331ccf0c,32,57),(0x3916c92c79bd3861f99df4a58,33,43),(0xfab66cbb3bece1d394dff2d6,33,63),(0x2dce5d8d90d17b028d401ce0,34,39),(0x237a1cf4ee8a7a4cc7a7c626,36,38),(0x2c86149065d2b8714e34e9b6,36,54),(0x25b15aca54d9678c72217281a,36,55),(0x42f5ad5b150fd5d50aa3f712a,36,60),(0x3c4407a8ea151b45859ce404,38,45),(0x726854d4091e5049688e0df,38,47),(0x2cc4c3e163af4b65c5ebe680,38,62),(0x2241c1f190c2619b2e31e55,39,39),(0x25d1102256362e108545a596,39,46),(0x302b6b07af9bd4a866770d42,39,47),(0x65fd94e22d361f6d4bbc2b8e,39,59),(0x1ee6239982b9de7648563ec5,39,62),(0xfe1770658932f8ab42330ca,39,64),(0x1f6bea4db39a3278dc2528e2,40,46),(0xdb97a65ffcff6aa8ba465f7,40,55),(0xff331bf363ba84baf620684,40,57),(0x902bcc42a38845c38737e56,40,62),(0xd787336b201e833bbae9fce,41,54),(0x211067777dba6790171f660,41,62),(0xfa0fa6de15d3be2ab3555b3,42,43),(0x295f23b006a8dcb83a3d9ca0,42,60),(0x7d865d178e15d0fc48bede8,42,62),(0xe8c7c934450ce37e976d5cf,42,64),(0x1587927b459fe4b0eeaca0fee,43,47),(0x67876336d2f9025749df89e4,48,57),(0x10781b4167d26da34f990d86d,49,49),(0x1f7e3da5aa569f1af82e8865a,50,54),(0x4c52118e16380d71197c047b3,50,55),(0x14271502136323e1cf7574631,57,57),(0x1e839e79615d85f7568d9398e,58,58),(0x4dd58c95ecc123225b777b74e,58,64),(0x2f40e6eb8aecff6e0b480b3fd,63,63)]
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
theorem conclusion : AffineWireTree.Solves t536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N536

namespace W113Vega13.C00.N537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c76ef484d201fc8a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0xda5d97227abd9ff58,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0x29b938766174494830,0x1020110101100,[.raw 2 0x1fd775f 8 0x13f020c04013c02]⟩,⟨2,0x177879466a2f26ce08,0x201101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0x3356e789652f25bb0,0x1101111002,[.raw 2 0x3f5d57f 10 0x13e013d012d06013a02]⟩,⟨2,0x1d6f80e2a27a748b50,0x110101021110,[.raw 2 0x35ddf57 12 0x13c0134012c020308013102]⟩,⟨2,0x1014d18d79e9834318,0x1000110121100,[.raw 2 0x1fd775f 27 0x53f0a3805360531052c052b0a24021f04180210020f1917013c02]⟩,⟨2,0xa603a5c8313468428,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,0x8ce023bb4490aabf0,0x20110101100,[.raw 2 0x3fd775f 8 0x13f02013c020c04]⟩,⟨2,0x1f48b33b07e84829f8,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x3b523769bb3787b48,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x2067924cb0f2a3e1d8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x5feb0ff6fdb73bc28,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xfead3a71a90c8d968,0x1101001210011,[.raw 2 0x177ddf5 12 0x13e013d023a013008013f02]⟩,⟨2,0xce8bf1890e3e62490,0x1121001010011,[.raw 2 0x177ddf5 8 0x13c020c04013f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t537.length) := [(0x551affff017427df00,3,22),(0x7ecb8aa6c117839ba0,3,25),(0x15098ca0f9ac68801b0,3,26),(0x30d58de7d4217e768,3,40),(0x230d6fa383908a2ce70,3,49),(0x7f5654a87c896d3d40,3,50),(0x16574ab0a2b0619eee0,3,51),(0x2df2fb41d7a448d2c18,3,57),(0x363e50845256655c128,3,58),(0x2a407ef3d5e6487df0,9,29),(0x143ac68b1198346738,14,62),(0x409f063cfebb0b8808,16,43),(0x5a6ad85dc712f84cb8,16,54),(0x5732a5c567eedae4c2,18,43),(0x2d0e8da8c66f873d7a,20,43),(0x164fb32e32d26bd0a0,22,24),(0x40b8d6530dfd75cc70,22,29),(0xaa0f4a60d20df1f08,22,39),(0x640ff7041610c86b18,22,44),(0x1c96a3477365857340,22,45),(0x3eee4d0355c62c1e8,22,56),(0x7ca446137de4e6fa78,24,54),(0xeb38e1fab47726a70,24,60),(0x2373f3325149439f98,24,61),(0x273f806f094cdada80,26,44),(0xa0c0ba6a3b202e9d0,27,29),(0xe7fd71df4b444ac0,27,39),(0x419dbabef3eeb18b00,27,47),(0x4411563861c9196e6e,28,43),(0x439830b50f38e1c1d0,29,29),(0x3cb86ab16a70aac418,29,43),(0x77380d16dcc2a07ba8,29,45),(0xaba469bb2289053608,29,54),(0x299ac8a33f42916c28,29,61),(0x82f4da9d650a9a35f8,29,62),(0xa6bb8654309ec71d0,29,63),(0x9f25a2763d2961630,31,31),(0x10ab118aad485d3d68,31,43),(0xbd99a80650cdeeb78,31,45),(0x1c99899324ab182138,31,58),(0xb8197926b05daf49a,32,43),(0xb87c4d38bb133ab1a8,34,49),(0x16db2eafff862818f28,34,56),(0x9ff8c3cb20603de98,34,62),(0xe95367bd6be3974468,34,63),(0xbe4a456cf2e60e80f0,35,36),(0xb6c54ff4057edf40,35,40),(0xb7a237475e5c746268,35,44),(0x3bd1b46a06dfa98708,35,56),(0x684e35d8c1f0baa4b,39,43),(0x239a94de88a2dc508,39,54),(0x121a394fabc2e013d4,39,59),(0xd6f908517eb300a8,39,61),(0xc1b20e96522373b10,39,62),(0x1ab60711b2e305d8c,39,63),(0xf8d6506109bf0754,40,54),(0x47e2c9ef71c838c58,42,62),(0x1ecf3ca04272543498,43,43),(0x807ae2f58f63aa4b1b,43,44),(0x8e2017847320dc9140,43,62),(0x8191d93514d1770a8,43,63),(0x77e8ae60779a1a5fa0,44,54),(0xea12c768b28cf1dc24,44,58),(0x1ff671de9c0028d7c,45,62),(0x47fe3daa1c15ab9668,47,47),(0x65897bb2264fa5e28,47,63),(0xb6e2d06ee7be15a32c,49,49),(0x290e2f71cb5e335e8,49,62),(0x2c38245befcad3b71c,50,54),(0x1175e4b8ef40e11640,50,62),(0x79d3b631d00c897d3c,50,63),(0x1136df164c3ac3e4890,56,58),(0x16771bde139cfa9b758,56,61),(0x5ce8ee08329effac,57,57),(0x14b141fa755fa177ce0,58,58),(0x3170e131679ee55eec,58,62),(0xc899d3d8ad9f322b64,63,63)]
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
theorem conclusion : AffineWireTree.Solves t537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N537

namespace W113Vega13.C00.N539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,65435,0x110101021110,[.raw 2 0x35ddf57 29 0x3c3f1938233623341930192e3c2c022706211c1d0a0d14035519013102]⟩,⟨2,0x1b4d9,0x1000110121100,[.raw 2 0x1fd775f 17 0x53f0536142402190618020f140d013c02]⟩,⟨2,29690,0x110101020110,[.raw 2 0x35ddfd7 12 0x13c0134012c060131020304]⟩,⟨2,56325,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x24221,0x110110201110,[.raw 2 0x35d7f57 17 0x53f0a22041e021d021802100f0d013d02]⟩,⟨2,68764,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x24430,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,19911,0x1021101110000,[.raw 2 0x1f5d5ff 25 0x193d1939193819331931192f322e012804270a1d4b15013f02]⟩,⟨2,0x320e3,0x111001020011,[.raw 2 0x357dff5 17 0x13c02053f0536142402190618020f140d]⟩,⟨2,11727,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,47495,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,6468,0x110010001112,[.raw 2 0x35f7f57 25 0x13f0201963d3232642f032a02270a210a1f281d3217029313]⟩,⟨2,56971,0x110010001211,[.raw 2 0x35f7f75 38 0x13f0204bf3d07cf3609972f1f27042603fe1d02de1b2819038618501701c81501c81112ae19]⟩,⟨2,23824,0x120010001111,[.raw 2 0x37f7f55 25 0x13f02193d1939193819331931192f322e012804270a1d4b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t539.length) := [(4722,0,0),(9705,0,1),(9922,0,2),(9697,0,3),(9463,0,4),(9661,0,5),(9662,0,6),(9739,0,7),(9543,0,8),(9670,0,9),(9651,0,10),(9585,0,11),(9887,0,12),(4857,1,1),(9667,1,2),(9652,1,3),(9648,1,4),(9422,1,5),(9697,1,6),(9544,1,7),(9746,1,8),(9739,1,9),(9538,1,10),(9774,1,11),(9876,1,12),(0x37e4a,1,51),(0x37f33,1,62),(4786,2,2),(9555,2,3),(9903,2,4),(9351,2,5),(9662,2,6),(9453,2,7),(9637,2,8),(9682,2,9),(9465,2,10),(9733,2,11),(9825,2,12),(4814,3,3),(9706,3,4),(9672,3,5),(9649,3,6),(9632,3,7),(9684,3,8),(9625,3,9),(9652,3,10),(9644,3,11),(9570,3,12),(0x1d38bd,3,54),(0x313669,3,55),(0x1d6815,3,62),(4750,4,4),(9762,4,5),(9651,4,6),(9766,4,7),(9515,4,8),(9668,4,9),(9664,4,10),(9532,4,11),(9768,4,12),(5128,5,5),(9523,5,6),(9920,5,7),(9616,5,8),(9493,5,9),(9918,5,10),(9352,5,11),(8998,5,12),(4851,6,6),(9569,6,7),(9719,6,8),(9682,6,9),(9629,6,10),(9767,6,11),(9693,6,12),(4886,7,7),(9650,7,8),(9559,7,9),(9788,7,10),(9524,7,11),(9312,7,12),(4870,8,8),(9701,8,9),(9662,8,10),(9774,8,11),(9722,8,12),(4858,9,9),(9615,9,10),(9769,9,11),(9773,9,12),(0x58b41,9,44),(0x22494f,9,47),(4878,10,10),(9540,10,11),(9374,10,12),(4939,11,11),(9930,11,12),(5088,12,12),(0x20af65,12,63),(15218,13,39),(93638,13,47),(0x71973,13,61),(0x8b4f7,13,63),(0x6be16,14,47),(0x5eb1a,14,63),(0x2e474,16,29),(13331,16,39),(52811,16,51),(0xba305,16,54),(0x75aef,16,63),(1082,17,39),(0x22322,17,47),(12088,17,63),(14035,18,47),(10560,18,54),(16862,19,39),(0x23db0,19,47),(4164,20,39),(46295,20,62),(29764,21,39),(0x2cdc1,21,63),(0x5e96b,24,36),(0x4a4cd,24,50),(0x37efa,24,61),(0x1e260,26,47),(15458,28,39),(0x94cdb,29,29),(0x1371ca,29,35),(0x193e9b,29,36),(49197,29,39),(0xa6e6b,29,44),(67971,29,51),(28068,29,54),(0x94984,29,61),(0x1903fd,29,63),(4454,30,39),(1420,31,39),(0x1d2eb,32,63),(20216,33,39),(0x2ff52,33,63),(0x4bc94,34,54),(0x1a168f,34,63),(0x11660a,35,47),(0x1b363f,36,46),(0x891d0,36,54),(0x33f965,36,62),(0xda98e,36,63),(0xdd842,43,50),(76213,43,51),(0x85bb8,43,54),(30340,43,61),(0xfab53,44,48),(75198,44,54),(0x7b37b,44,60),(0x602f2,44,62),(0x1a69c,45,56),(0x21b41,46,54),(0x78467,46,61),(0x283cc,50,54),(0x9330f,50,56),(0xf0ced,50,57),(0xc801e,51,60),(0x3b787,53,56),(0x24d89a,56,61),(0x190629,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58370,![1,-3,4,0,-1,-3,2,1,2,2,-1,-4,-2]),(246,![6,14,15,-3,0,-40,6,-20,3,9,-17,19,37]),(46779,![1,1,0,1,0,1,-4,3,-3,4,-2,-3,3])]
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
theorem conclusion : AffineWireTree.Solves t539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N539

namespace W113Vega13.C00.N541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e71e,0x101201010001,[.raw 2 0x377ddfd 19 0x140020535052e0a240219041404100a03140f]⟩,⟨2,0x31675,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,13467,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,2596,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f02013b0209020306]⟩,⟨2,23221,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,96039,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013d02]⟩,⟨2,0x19323,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,10091,0x111001020011,[.raw 2 0x357dff5 25 0x13c020a380a360531052e052d052b1424061804100a071e15]⟩,⟨2,23219,0x111001021011,[.raw 2 0x357df75 31 0x13c020304053e05380536143414310f2f052e052b14240219061802102819]⟩,⟨2,42766,0x1001011020011,[.raw 2 0x1f75ff5 28 0x13802193e323c4b2e5f2b01270820081d0a1c08160a10120f01be17]⟩,⟨2,95118,0x1000110121100,[.raw 2 0x1fd775f 25 0xa380a360531052e052d052b1424061804100a071e15013c02]⟩,⟨2,10649,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13d020134020304]⟩,⟨2,24050,0x1001002111001,[.raw 2 0x1f7f57d 8 0x13d020304013402]⟩,⟨2,24214,0x1010010101112,[.raw 2 0x1df7757 21 0xa3a0535052e1e241423021908161e031e11014002]⟩,⟨2,7699,0x110110201110,[.raw 2 0x35d7f57 10 0x1340222020306013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t541.length) := [(21232,0,0),(42879,0,1),(42828,0,2),(42806,0,3),(42497,0,4),(42908,0,5),(43051,0,6),(42489,0,7),(43040,0,8),(42240,0,9),(43217,0,10),(42723,0,11),(42161,0,12),(20842,1,1),(42233,1,2),(42719,1,3),(43070,1,4),(43179,1,5),(41970,1,6),(42684,1,7),(42237,1,8),(43611,1,9),(43206,1,10),(42408,1,11),(42826,1,12),(14435,1,39),(0x79fe5,1,48),(21217,2,2),(42675,2,3),(42905,2,4),(42911,2,5),(42481,2,6),(42937,2,7),(42571,2,8),(43038,2,9),(42835,2,10),(42477,2,11),(42767,2,12),(21320,3,3),(42807,3,4),(42677,3,5),(42736,3,6),(42708,3,7),(42691,3,8),(42749,3,9),(42708,3,10),(42724,3,11),(42692,3,12),(0x6a89b,3,13),(88207,3,26),(0x11cf3f,3,33),(86187,3,43),(0x7a71d,3,49),(0x3aaef0,3,55),(0x4a71f,3,59),(0x6e66b,3,60),(0x10873e,3,62),(0x249be,3,64),(21207,4,4),(42711,4,5),(43126,4,6),(42768,4,7),(43091,4,8),(42207,4,9),(42888,4,10),(42760,4,11),(42376,4,12),(21126,5,5),(42841,5,6),(43157,5,7),(42804,5,8),(42606,5,9),(41895,5,10),(42835,5,11),(43211,5,12),(20892,6,6),(42436,6,7),(41997,6,8),(43895,6,9),(42782,6,10),(42732,6,11),(43300,6,12),(20449,7,7),(42209,7,8),(43159,7,9),(44002,7,10),(43306,7,11),(42182,7,12),(21054,8,8),(43600,8,9),(42881,8,10),(42841,8,11),(43091,8,12),(20669,9,9),(42549,9,10),(42691,9,11),(42117,9,12),(20505,10,10),(42616,10,11),(43746,10,12),(21185,11,11),(42726,11,12),(20865,12,12),(0x13dcf1,13,35),(0x1f5b3,16,54),(81856,18,54),(0x26b5a,19,54),(0x6fdd7,22,43),(0x64b09,22,54),(0xa129f,22,64),(31630,25,56),(95808,25,62),(51372,26,54),(26826,29,35),(3963,29,39),(0x82958,29,60),(2295,29,64),(18546,31,39),(0x1e868,31,43),(0x41485,31,54),(0x21e69,31,62),(0x1d081,33,62),(31786,35,39),(0x11e20a,35,43),(0x8f588,35,48),(0x581df,35,57),(0x74427,35,62),(0x15a3e7,35,64),(21424,36,39),(0x38913f,36,43),(0x12cd68,36,52),(0x69970,36,55),(0x3a762e,36,60),(0xaab26,36,62),(8580,39,43),(38035,39,46),(60619,39,54),(15189,39,59),(0xf1b7c,43,44),(0x6b34b,43,54),(98407,43,62),(0x45c6a,44,45),(0xe7286,44,55),(50156,44,59),(61915,45,64),(0x2ac9f,46,47),(0x9af4d,46,64),(0x135275,47,54),(0x5bbc1,49,56),(0xe8440,50,54),(59219,50,60),(0x29103,50,64),(14365,54,58),(0x2cd99,54,62),(0x1f4a7,56,61),(0x1da7e,56,62),(0x2f6f2,58,60),(0x8d375,58,62),(0x180c78,60,61),(0x239ad,61,64),(3967,62,62),(0x8dbaa,62,64),(0x2c4b31,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79515,![1,-1,4,0,-2,-1,0,0,1,3,-1,-3,-3]),(539,![6,37,25,0,0,-23,-3,-40,-12,6,-16,35,18]),(465,![4,-30,-9,0,11,16,-32,-32,-26,40,30,4,2]),(71,![20,-10,-6,0,12,-16,-21,33,-11,23,-40,-7,38])]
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
theorem conclusion : AffineWireTree.Solves t541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N541

namespace W113Vega13.C00.N542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xffa83c2ab058ee98881b30,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f02013b0209020306]⟩,⟨2,0x36a012bf5ab1bb2a3cc3ba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x3900aefa683e31189e0a318,0x120101010001,[.raw 2 0x37dddfd 8 0x139020140020904]⟩,⟨2,0x8df8871a640b6539d50bfc,0x1001010121110,[.raw 2 0x1f77757 12 0x1400138012b020908013902]⟩,⟨2,0x37afb372d3ec7cace5eb64,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0x1164925f82900a91f458402,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xcc8a2575fd3e285af50f22,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013b02]⟩,⟨2,0x25432a5a4a9a3c3e576272,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x5aadb6a50bc2bcb588032a,0x110101021110,[.raw 2 0x35ddf57 12 0x13c0134012c020308013102]⟩,⟨2,0x25ae024dd3be03c682e2ffc,0x1020110101100,[.raw 2 0x1fd775f 10 0x140013f012d06013c02]⟩,⟨2,0xec6c6eaeb85d97f28a728c,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x588af503ce7c06413c5be,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x60154a09b67b734987e562,0x100100121100,[.raw 2 0x37df75f 30 0x12b0205404b38193719352d332d2e0128081f021d081912141a0d01a519]⟩,⟨2,0xa30a61309c26cb349b7498,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x7e449af96516d6fc73941a,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x780882f3023ba7af915876,0x110112000110,[.raw 2 0x35d7fd7 8 0x13402013d020304]⟩,⟨2,0x2ec9f50bd22a79ab5cb37a,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013d02]⟩,⟨2,0x13c48b7c27103e10677ff72,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13d02014001340130012d02220201020d]⟩,⟨2,0x87270d264fe5f68c26667e,0x2110010001111,[.raw 2 0x35f7f55 8 0x13a020304013f02]⟩,⟨2,0x1031586f673dc525bcd3090,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x6b84cff13396c11a9c3d9c,0x111001020011,[.raw 2 0x357dff5 23 0x13c020540053805360531052b1424021f0618020f1913]⟩,⟨2,0x9cc93b9420a31c464b3d34,0x121001010011,[.raw 2 0x377ddf5 10 0x13c020140013f012d06]⟩,⟨2,0x815c3374968163ecfccf2c,0x110110200110,[.raw 2 0x35d7fd7 10 0x134022204013d020304]⟩,⟨2,0x62178e36a3b5061b8a27e,0x1001011020011,[.raw 2 0x1f75ff5 28 0x13802193e323c4b2e5f2b01270820081d0a1c08160a10120f01be17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t542.length) := [(0x330eb5c0dedb145377347a,1,39),(0xc73a3c3c41e7acbc40dce4,3,40),(0x34c16383f6484088f08b8,13,56),(0x137df8769c8e903f80be03e,13,62),(0xcd6371f973d3138133bbac,14,56),(0x553255c27f77e7649c56106,16,43),(0x24b63e3cb56cbe676a32c96,16,62),(0xcaa1c39e0464d7d1c24990,17,29),(0x35894394469106917cda82c,17,43),(0x2667e0ea163e9b58bf8b5fe,18,54),(0x3d2d6cc210130c14eabc76,18,55),(0x11b91ea7da890c961f3f2b2,18,56),(0x29ae23975e809f208fb5a34,18,60),(0x290ef87b7747286092684ae,18,62),(0x1f9daf323f1482b2f2397e6,18,64),(0x11278f747065967e978584,19,24),(0xc0fcd61274aaf2694b9868,19,43),(0x56a51a9fae974d241511ee0,19,54),(0xd220ddff045f8a6606b1c8,19,56),(0x321fc096db69fbc46c0fa9e,19,60),(0x21fb61c32ec733051f5a8ae,20,43),(0x9fca33a435b2e6870cbe24,22,24),(0x85663f99d25c5a8de7d46e,22,39),(0xa81ed438d214f82abe3de4,22,45),(0x88b17e4e6f2aac3df339a2,22,56),(0x7a3bd36572a9fd1d96609c,24,25),(0x22d9b7f822007bbba9fb734,24,34),(0xd89437c0a1da2030f9998,24,35),(0x7d081b743008b1bbfeac602,24,43),(0x8e3767e12730472c85580c0,24,61),(0x1eae66e7b43942cb6885be,25,39),(0x365f457fb08ea96dce18ae,25,49),(0x13312528cda2205c4933dac,26,56),(0x55de009d7322c69643f3248,26,58),(0x26fbeadcc427699780b03a4,27,29),(0x3259ed2ab0ca2c8b4481d4,27,39),(0x1de053795354d9dbbe55514,29,29),(0x3cf7716a5a6722d678d990c,29,43),(0x5ea025ea7eddee867d12512,29,48),(0x751c53d61cd94f58ab1b4a,31,39),(0xb2ae79efdd858d929d249a,31,46),(0x4551ec862191c3d1e14dec0,31,54),(0x197cd0ba2fd58caaf536332,31,55),(0x478af26757f181050e4b74e,31,60),(0x6fdf7b3bbe31e4b608d072,31,62),(0x550079866a93d33188ae5c,31,64),(0x4e43abb737d063addefcb10,32,36),(0x9fd46b678f9f7c6c7bd1ee,32,45),(0x37ba41288a887c0017fbe8,32,57),(0x4e956fbadd0db2b25858ea6,33,43),(0x31099dbe5ffd92f8a2ffc86,33,62),(0x1128048b312c8f84be02aa,34,39),(0x2ea4f0cabe95eb3a4dc232,35,40),(0x23ea1a58aedabe2f004824,35,41),(0x4b91cfab3ca3a0f6ae0f40,36,38),(0xd2486c4e89c53dab6eb35,39,39),(0xb1532658e15579e716abfe,39,43),(0x883c887fa2d63f95354718,39,47),(0x3989f0dc16234c0f5e90aa,39,58),(0x5549d3f62fcbb53bf16d0,39,59),(0x38612ee9e852e246b717cf,40,54),(0xc669e28178cd250f111c,40,62),(0x15b60913c267431ce4dcdb,42,52),(0x3b0b0074c9e577318af7fb,42,64),(0x53e5d23339d7a04e74e8635,47,48),(0x3f28289d274d776476a72e9,50,55),(0x1be7710aa8f11ff230e7265,54,56),(0x791277003f1f080b7004373,58,58)]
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
theorem conclusion : AffineWireTree.Solves t542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N542

namespace W113Vega13.C00.N543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4ea4018dd888a7b0650,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053c053805370a33052e021f02190214040d1413]⟩,⟨2,0x6b4291600e3f288f9de,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x12c5d9559ead46bb208,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x10238e34124b6a12dd2,0x1001210101110,[.raw 2 0x1f77757 10 0x13c0209020106013902]⟩,⟨2,0x8077d6c3b1e1715135a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x741cad36ae4a06d0e3a,0x2000110101100,[.raw 2 0x3fd775f 8 0x13c020133020b04]⟩,⟨2,0xef4ee2f2ffc25ee486,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x26fd012aa70cb0de978,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x18bc46156572dd4c4c4,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x264e5b682ef58a40b14,0x201101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0x622ed96e0b94a27ab50,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,0x4258d90ff6a9892d674,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x12226a4a103bd4d5544,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x227b909b7c09f375600,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x193141e4d6e19616e94,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0133013006013b02]⟩,⟨2,0x1a75fd420c9beb36264,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x13c2a1421c8873c497e,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13a02013c0133013006]⟩,⟨2,0x4f7827b0657d76cd962,0x110201010001,[.raw 2 0x35fddfd 10 0x13902013c0209020106]⟩,⟨2,0x222cc83f6917beb0316,0x110201010011,[.raw 2 0x35fddf5 10 0x139020104013c020904]⟩,⟨2,0x9cbf9d76fe6374a40,0x111021010011,[.raw 2 0x357ddf5 8 0x137020104013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t543.length) := [(0xb298097fb6c5587b7d4,1,16),(0x9c1037cafabc7322130,1,20),(0x70484f3dbf190e5c07c,1,26),(0x2c8e2d17f4623671b6dc,3,13),(0x30948847bdaf774f4164,3,16),(0xff7ce59337aa62ce9e8,3,18),(0x25e98e5604101705e14,3,40),(0x425206c70fb4a8f8740,3,41),(0x4803177f6e7529293152,3,58),(0x810ffddbc4e0fd63f7a,9,39),(0x1c93979ec56b8ea3eb20,13,35),(0xb061ba37873b1512f4e,13,54),(0x4aca2c4eefed9e36a4,14,39),(0xf83f26dfb4f9e97608,14,54),(0xc3bdba735f28a3c988,15,43),(0x87734624f38fa4b7f4c,16,54),(0x8142d003a5373390752,16,56),(0xd905369ee233181d2c2,17,43),(0x2134b0d1cf69bdc9bb6,17,54),(0x8e516eb6fdd01cbf6ae,18,54),(0x199938414084805dac2,18,55),(0x5cb0615f4e995d4e422,19,46),(0x85d9b591773df7c2d0,19,54),(0x16e30f4c9e23c98c842c,20,35),(0x60e196af9d8501e54be,20,43),(0x33843f4b6a0d1990da8,20,54),(0x284ca7f297c25df4a58,21,29),(0x2efae68f2b16d0af79c,22,22),(0x15a03c030581969c53a8,22,46),(0x1742d14566c17e66b590,24,35),(0x21356f6f7a9a2f1bbc4,24,43),(0x94e31910fb64c5c4ba4,24,60),(0x649fa8e40122c48c2ca,26,43),(0xcac884c8414566e9b56,26,54),(0xb22ea98609b9b355e9c,27,29),(0x41e73fa7a3f6ce2d522,27,54),(0x34b21bb31765bc46048,28,29),(0x55d9a0147f2ba4c6df8,29,29),(0xa7432f2c61f98deb10c,29,30),(0x8b9679628ed77d9608c,29,32),(0x2bc6af13deee9524f1f4,29,35),(0x15eaf78ee704c22406,29,42),(0x1a4ebd4a527f94bfadca,29,46),(0x2694a0699592c06d120,29,48),(0xa7cf170a79a1706aae4,29,54),(0x1e2fa93875300287d2c4,30,35),(0x24e675bc06b617781746,30,60),(0x2aa3969cad73c4168dc,31,31),(0xb135322c7426e6df9d2,31,57),(0x15943d57dadfde77e70,31,59),(0xa589e072b6b0fb4bd08,33,35),(0x1ec9daa776d14e82658a,33,43),(0x6c640ebca54d1dbc132,33,54),(0x327daec826f8069cfa8,35,38),(0x1809b087897a71309bd8,35,46),(0xe8a2573fa6b9e5a8ee,38,43),(0x292a5a18c0d8fccdc4c,38,60),(0x2cbeb5ddb0b26419,39,43),(0xc06ee96850bef9f05c,39,47),(0x1c41eed7add32d78460,39,52),(0xa8aba8edb1e38d6b57,39,54),(0x2e27263d72bc7d07fc0,39,59),(0x12872e63fc5a1765959,40,54),(0x68e345885000821706,41,43),(0x76c78b2a225e6790e8,42,46),(0x1251b01ebfa4ec53c67b,45,45),(0x5e8e5c4e88a0fad1e03c,46,60),(0x1dc543e08724d2b77110,49,49),(0x1639d064d69a719318ab,49,56),(0xdc6b0c5167f0654ed6e,50,55),(0x8502df09c620ffa6f7a,52,60),(0x249177011e16da4fa8e3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N543

namespace W113Vega13.C00.N547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x37c51,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053b052b021f021d0219040e0a0d]⟩,⟨2,0x1f239,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053b052b021f021d0219040d0a0d]⟩,⟨2,0x301fd,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x40773,0x20110101100,[.raw 2 0x3fd775f 10 0x13b0224040133020b04]⟩,⟨2,78196,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,54351,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,24157,0x1120101010011,[.raw 2 0x17dddf5 10 0x1330224020b06013b02]⟩,⟨2,26149,0x1121001010011,[.raw 2 0x177ddf5 10 0x133020b04013b022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t547.length) := [(5187,0,0),(12569,0,1),(11422,0,2),(11491,0,3),(10856,0,4),(11972,0,5),(12832,0,6),(12280,0,7),(11836,0,8),(11579,0,9),(12068,0,10),(12249,0,11),(10698,0,12),(5397,1,1),(11375,1,2),(11887,1,3),(12464,1,4),(11721,1,5),(11093,1,6),(11329,1,7),(11902,1,8),(11655,1,9),(11523,1,10),(10724,1,11),(0xcd55d,1,12),(0x82c16,1,18),(0x30a2a,1,23),(0x83869,1,24),(7002,1,39),(0xf1873,1,45),(0x30526,1,50),(0x12b7c6,1,51),(0x67a21,1,54),(0x28d1e,1,57),(5183,2,2),(11698,2,3),(12057,2,4),(12538,2,5),(12162,2,6),(12149,2,7),(12092,2,8),(11212,2,9),(11882,2,10),(10369,2,11),(10468,2,12),(5828,3,3),(11532,3,4),(11713,3,5),(11847,3,6),(11784,3,7),(11655,3,8),(11668,3,9),(11722,3,10),(11848,3,11),(11601,3,12),(0x271185,3,13),(0xc225b,3,14),(0x1e68ab,3,18),(0x24834,3,24),(0x5b13a,3,26),(0x111abe,3,29),(0x933e7,3,31),(0x8af3a,3,43),(0x36979d,3,44),(0x73c78,3,45),(77722,3,47),(0x313dcd,3,49),(5454,4,4),(11532,4,5),(12366,4,6),(11920,4,7),(11592,4,8),(11864,4,9),(11891,4,10),(12670,4,11),(11476,4,12),(5369,5,5),(11678,5,6),(11085,5,7),(11588,5,8),(12128,5,9),(11572,5,10),(12793,5,11),(12690,5,12),(5140,6,6),(11390,6,7),(11336,6,8),(11771,6,9),(11314,6,10),(11153,6,11),(12632,6,12),(5571,7,7),(11704,7,8),(11954,7,9),(11526,7,10),(12011,7,11),(12483,7,12),(5701,8,8),(11771,8,9),(11588,8,10),(11989,8,11),(12095,8,12),(5729,9,9),(11741,9,10),(11138,9,11),(11205,9,12),(5790,10,10),(11631,10,11),(12020,10,12),(4746,11,11),(10879,11,12),(0x27d89,11,29),(0x2372b4,11,47),(5068,12,12),(32778,12,16),(59769,13,50),(0x2a838,14,50),(0x1ef78,16,51),(0x48653,16,54),(0x2acd9,18,29),(0x33b4a,22,45),(94425,24,25),(0x31bca,24,54),(0xdbb7b,24,56),(0x82531,25,36),(0x3456a,25,43),(17573,25,45),(0x5be50,25,59),(0xc31f9,29,36),(2644,29,39),(0x24312,29,43),(0x4f1db,29,57),(0xe8071,31,36),(35066,31,39),(0x130dd2,31,56),(34739,31,59),(0x26eeef,35,36),(0x26831,35,39),(21044,35,47),(0x2c3bad,36,43),(0x13a776,36,48),(0x138e29,36,54),(0x115bb6,36,57),(0x81adc,36,59),(34043,39,43),(9484,39,54),(50756,39,57),(38552,39,59),(0xa0e59,43,44),(0x20694,43,48),(0xec532,43,50),(0x18980,43,54),(0xb6b68,43,56),(0xb0b0e,43,59),(0x7c02b,44,49),(0x44732,45,51),(0x111530,47,50),(0xf23a1,47,51),(0x2ba2f,47,54),(0x49bc6,48,56),(3204,49,49),(0x8167b,50,51),(0x7e726,50,52),(72706,50,53),(27232,50,54),(0x1f4091,50,59),(35944,52,56),(0x187a6,56,57),(0x735c8,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72212,![3,1,3,0,-3,1,1,0,2,1,-4,-2,-2]),(864,![17,1,36,1,-3,-29,-16,-19,-10,15,-7,34,40]),(1565,![3,-28,-18,6,6,-29,40,-27,30,9,6,2,1]),(623,![37,-33,-8,7,31,7,-35,-10,1,-3,-9,-40,14])]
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
theorem conclusion : AffineWireTree.Solves t547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N547

namespace W113Vega13.C00.N549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x63ea4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,22670,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x30309,0x110101001112,[.raw 2 0x35ddf57 12 0x13c01380135020308013102]⟩,⟨2,51257,0x110101000112,[.raw 2 0x35ddfd7 12 0x13c01380135060131020304]⟩,⟨2,20496,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,6861,0x110100201110,[.raw 2 0x35dff57 10 0x1380201040131020604]⟩,⟨2,62490,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,63341,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020304013c0138013506]⟩,⟨2,29542,0x120100101100,[.raw 2 0x37df75f 8 0x138020133020704]⟩,⟨2,0x1b9f8,0x101101010012,[.raw 2 0x375ddf7 12 0x13c02013801350131020308]⟩,⟨2,936,0x100110121100,[.raw 2 0x37d775f 8 0x12b020704013302]⟩,⟨2,22627,0x100110120100,[.raw 2 0x37d77df 12 0x1340131012b060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t549.length) := [(1426,0,0),(3714,0,1),(3116,0,2),(3101,0,3),(2602,0,4),(2955,0,5),(3204,0,6),(3307,0,7),(2697,0,8),(3386,0,9),(3405,0,10),(4002,0,11),(3737,0,12),(866,1,1),(4206,1,2),(3133,1,3),(4538,1,4),(4283,1,5),(1780,1,6),(1907,1,7),(2349,1,8),(2228,1,9),(1749,1,10),(1602,1,11),(4257,1,12),(89568,1,39),(0x8f065,1,45),(2748,2,2),(3164,2,3),(2504,2,4),(1511,2,5),(3286,2,6),(2333,2,7),(4387,2,8),(3674,2,9),(2029,2,10),(2562,2,11),(3059,2,12),(1584,3,3),(3098,3,4),(3144,3,5),(3158,3,6),(3149,3,7),(3179,3,8),(3127,3,9),(3166,3,10),(3194,3,11),(3132,3,12),(0x17918c,3,13),(0x4ef61,3,17),(0x57036,3,23),(0x3dfab,3,33),(0x294469,3,45),(0x95415,3,51),(0x433df,3,54),(0x33072,3,55),(0x8b7a3,3,58),(0xca1d8,3,59),(878,4,4),(1763,4,5),(4498,4,6),(4071,4,7),(4060,4,8),(4097,4,9),(4169,4,10),(4524,4,11),(2205,4,12),(1207,5,5),(4213,5,6),(4632,5,7),(2904,5,8),(3247,5,9),(4888,5,10),(5587,5,11),(2826,5,12),(1392,6,6),(2329,6,7),(3653,6,8),(3130,6,9),(1925,6,10),(1162,6,11),(2631,6,12),(1657,7,7),(1970,7,8),(2349,7,9),(3242,7,10),(2773,7,11),(3686,7,12),(2687,8,8),(4041,8,9),(1222,8,10),(739,8,11),(1765,8,12),(1622,9,9),(2283,9,10),(1376,9,11),(2332,9,12),(1879,10,10),(3107,10,11),(4180,10,12),(1252,11,11),(4731,11,12),(43423,11,51),(2106,12,12),(0x1c6e5,14,44),(47754,14,51),(79270,20,31),(0xb1236,20,54),(0x98610,24,56),(0xb4778,26,56),(96692,29,29),(18804,29,36),(2804,29,39),(0x3c906,29,45),(0x29c29,29,50),(0x56d4c,29,56),(19442,29,59),(0x37cfb,31,36),(0x6300d,31,44),(46340,31,59),(0x68643,33,56),(0x148c31,35,36),(0x247e2,35,39),(0x105356,35,50),(0xf3ea8,35,51),(0x7adb8,35,59),(0x158cfa,36,45),(0x2293a7,36,55),(0x38b702,36,57),(0x18902f,36,60),(25359,39,43),(81309,39,45),(21782,39,46),(6935,39,51),(14886,39,55),(84574,39,57),(0x7ea3f,43,50),(0x74cbf,43,51),(0x26eb4,43,56),(0x845b7,44,54),(15973,44,60),(83299,45,51),(0x296f6d,45,56),(0x2f0d1,46,50),(0x29c13,46,59),(0x80c4b,47,56),(55438,47,57),(57440,49,51),(0x835ff,50,52),(0x41837,50,54),(0x61b57,51,55),(35270,51,58),(0xc1e0c,52,56),(0x76c9e,52,59),(0x2451f0,54,56),(0x16ab25,54,59),(0xae488,55,59),(0x8e2a9,56,57),(0x77916,56,60),(0x73bbe,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9,![18,-36,9,0,35,34,-28,-19,-17,-28,-22,-40,12]),(3466,![4,11,40,0,-5,-23,-13,-12,-2,0,-8,-6,16]),(111,![16,40,-7,0,-16,36,-24,-3,-14,-12,-3,-11,1]),(282,![1,-8,-4,0,-6,0,3,-7,-40,-1,27,24,25]),(322,![26,39,-5,0,-34,-40,24,20,17,-18,29,28,-27]),(692,![12,40,25,0,-12,4,-27,-12,-20,-11,1,-4,15]),(709,![2,-13,-31,0,4,17,-14,22,-40,-15,33,25,19]),(0x1c745,![0,1,-1,0,-1,-1,0,-2,0,4,4,0,-1]),(798,![20,23,0,0,-14,19,-24,0,-40,-30,6,25,35]),(836,![4,-12,16,0,11,9,-4,12,10,-36,-40,-17,3])]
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
theorem conclusion : AffineWireTree.Solves t549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N549

namespace W113Vega13.C00.N550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1540467f2fdcb28,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x8be981e8ee9000,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x10fd085be46669c,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x807ae562d3f340,0x1001010121100,[.raw 2 0x1f7775f 17 0x13a020a3c053b052b021f061d02190a0d]⟩,⟨2,0x34d214847eb90,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x50d4a454d4af80,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x24f85d8274eef4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1f96779a109c68,0x1001010210001,[.raw 2 0x1f77dfd 21 0x131021e38053601270821021f021d0a190a011e11]⟩,⟨2,0xa61f2802ca7aac,0x110101020011,[.raw 2 0x35ddff5 17 0xa3c053b052b021f061d02190a0d013a02]⟩,⟨2,0xe195ee6b4eb22,0x101101210011,[.raw 2 0x375ddf5 23 0x53805300a2b021f041d021b0619021604131413013c02]⟩,⟨2,0x3e1ce493c3fa76,0x2101101010011,[.raw 2 0x375ddf5 8 0x13b020904013c02]⟩,⟨2,0x47feb6d108920,0x120110100100,[.raw 2 0x37d77df 12 0x13801340131060133020304]⟩,⟨2,0x3d90f7687991f8,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x50ee80a90be320,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t550.length) := [(0x29cbd330c2f8cd0,1,14),(0x1365a2425bda6c3c,1,35),(0x26f0f20224ccf8,1,51),(0x10bb493979393f10,1,56),(0x39014d2bae427b4,1,59),(0xd4fb29ec78f1568,3,13),(0x490ea8faa106d50,3,14),(0x52c9eee3a7b888,3,33),(0x84be9fd7fbac150,3,35),(0x3c9534545d7a00,3,42),(0x91a5afbf1db914a,3,43),(0x81163bdee926160,3,56),(0x512e628666c2820,3,59),(0x16a28bd7eb39cf8,13,56),(0x3f8956dc086f820,13,59),(0x5815d5519633b0,14,44),(0x208857b91cfad04,20,54),(0xa0e768e2ee9c32,23,60),(0x114e5dc3a70618,24,47),(0x46c7778def2d98,24,50),(0xe0d446c130e4f0,24,54),(0x2ea08948ad6c6a8,25,29),(0x1df6bd7ce4de4f8,25,60),(0x8f23bf9a0db328,26,56),(0xfedd031f1debc,27,39),(0x3204e5e2a5353a0,29,29),(0x21fda59bc8d8af8,29,31),(0x349b4fe21c87f0,29,35),(0x248255506eb578,29,39),(0xd2cb6e3fdf590,29,40),(0x1a7fcc50e315820,29,48),(0x1920ceb82f24988,29,55),(0x38811b752fd7b08,29,59),(0x684947b721b134c,29,60),(0x10a2724bb4c8b7a,30,60),(0x3c02ca79fd95f58,31,36),(0x1529c5483786a0,31,39),(0x198563602830ff4,31,59),(0x17bcc8390a6167c,31,60),(0x4515cd4350f0a1c,33,56),(0x2d8a6a4c77d11ec,34,60),(0x340f0178339cd2,35,39),(0x6e825f35c42717e,35,59),(0x139321d7e3587680,36,48),(0x5223d62c5df39,39,43),(0x47b86a8bcf68a4,39,52),(0x16a385fe7643c6,39,53),(0x165742a3610f9b,39,54),(0x3a9a14464bbd7c,39,55),(0x15087f5cafa188,39,56),(0x3179745f7b6578,39,57),(0x3651493efc0e30,40,60),(0x26ef5d695c86dc,41,60),(0x20196bd9bd11963,43,50),(0x21c3aa721846ca7,43,59),(0x8c6f0b07c92704c,44,45),(0x2144fc3f627c7,44,54),(0x2ff58665acddfd2,44,56),(0x4d90621b53c30ba,45,45),(0x49ab7cdd0254866,45,48),(0x1086b9cd0b40a8c,45,57),(0x1eedd0fca27dffb,47,54),(0x430bcf93b73f160,47,57),(0x908f2fd2d9bc79a,48,48),(0x1147b9eb22a08dc,48,49),(0x378e21093246745,48,60),(0x106283558d0ec71,50,54),(0x164698014781a32,50,57),(0x17b3f01cba03b50,50,60),(0x4d90621b53c30ba,51,56),(0x11128d5d10602ca,52,56),(0x3a0c64f4d930bd2,52,59),(0x8946ed03441ff13,54,59),(0x735591358490a2e,56,57),(0x1667175586d9eca,56,58),(0x1c9dbdfe00c02b2,56,59),(0x4fd23e72c17726f,56,60),(0x49685be365bb584,57,59)]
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
theorem conclusion : AffineWireTree.Solves t550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N550

namespace W113Vega13.C00.N551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2316a53cabe510394d1d4,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013a02090207020308]⟩,⟨2,0x440077875c4bd386448a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xf8e34763f73b66981180,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0xd630cb2121935e780e36,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x174ad4d27a1ac35f31e0a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0xd2213cb5886c75b20179,0x110101000012,[.raw 2 0x35ddff7 19 0x13a0205360531052d021c041a0218020e0f0f]⟩,⟨2,0x37f0aee72c081223b2fde,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x4bce9cde664a435422348,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x10a6ec09ba0b2a92fb53e,0x110201001011,[.raw 2 0x35fdf75 26 0x13a020304233923344631552f02290226141b141a301801cd13]⟩,⟨2,0x7213e8480ad8c62a7ac3,0x110101000112,[.raw 2 0x35ddfd7 23 0xf3a0536052f052b0221041b0216020e14110131020304]⟩,⟨2,0x7c6d50ab19b27b475045,0x110101001112,[.raw 2 0x35ddf57 25 0xf3a05390536052d0221021f021a021602110a031415013102]⟩,⟨2,0x16225db0d9205f4953217,0x110101001012,[.raw 2 0x35ddf77 29 0x13a0203040f370f362831192f052d0a2b0a1b081a06160211040e3c17]⟩,⟨2,0x605918d431cc594acf24,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f020904013a0207020306]⟩,⟨2,0x1253ba2df842a4ecb4586,0x110102000011,[.raw 2 0x35dfff5 29 0x13a0241375a36053305300327061f021d061b141a0619161804177819]⟩,⟨2,0x27c73c8a7eb01feeee53c,0x120100101100,[.raw 2 0x37df75f 8 0x138020133020704]⟩,⟨2,0xd9b2d5b32abb94636bbe,0x1000210110100,[.raw 2 0x1ff75df 12 0x12f020704013a0209020306]⟩,⟨2,0xd2da31628caf9b061d0,0x1001010110102,[.raw 2 0x1f775df 29 0xf370f362831192f052d0a2b0a1b081a06160211040e3c17013a020304]⟩,⟨2,0x1573c7fc41c2d4afd9456,0x1001010111102,[.raw 2 0x1f7755f 19 0x5360531052d021c041a0218020e0f0f013a02]⟩,⟨2,0x30adc141e6f70b96228c4,0x110101200100,[.raw 2 0x35ddfdf 33 0x283a0a394138193728360a341431142f01270a1b0a190218411901310203020106]⟩,⟨2,0x17b05c5b68ec87a32ad50,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x447828c7b3fbf19daf8c,0x1001010211001,[.raw 2 0x1f77d7d 35 0x131020304693a01823901822f012a0284230a210a203e1e0a1d0a150a130a1002b619]⟩,⟨2,0x9954242fc78a228190c4,0x110110200100,[.raw 2 0x35d7fdf 20 0x1380134013106013a013601310209020302010c]⟩,⟨2,0x176a736b07308af8416c,0x1001200110001,[.raw 2 0x1f7f5fd 17 0x13a013902320231012f030b0134020304]⟩,⟨2,0xa8fb673ab2646d1edac8,0x1021011010011,[.raw 2 0x1f75df5 8 0x133020704013802]⟩,⟨2,0x7360f9f8f9921934c2c4,0x111101001210,[.raw 2 0x355df77 12 0x13902030401350131012b06]⟩,⟨2,0x5af376870b2f283fc60,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t551.length) := [(0x4e035cff1d0a8c7fe479c,3,33),(0x552dde474c5bb080330,3,38),(0x68cfdc9ed4553c7346ea,3,40),(0x525e04b26ea9fad541d84,13,13),(0x184344c9fa810b25ca6b4,13,29),(0xccf59d8f25b222838184,13,33),(0x4ebba40804d889ac79df0,14,14),(0x312b8cdbe8b3dfc5e4668,14,16),(0x364bf3f667462fdb6963e,14,43),(0xa35441aeb973b972ee552,14,44),(0x15fd28a6a6015a17a4114,14,47),(0x3d1c041472440d6e2bb6c,14,56),(0x7b79646dd18dd91df6a1e,15,54),(0x6432dd5a62d4c13946964,15,56),(0x1e025fcfc2c76a6e3bca6,16,51),(0x1c6c150a337ebc93ede0,18,43),(0x835334215cb03f8306094,19,54),(0xfa7b8979e13347224af4,20,25),(0x673aa790357eea0676ec,20,30),(0x42d503a3d9cebc389b0a8,20,35),(0x36580925ab229bdcdc908,20,54),(0x131ab0d3d726e5f5dd00a,20,55),(0x6449d9253e8969b374338,21,58),(0x7a94ec43bcd266069cda2,23,55),(0xf9ffae96ba24800d2b18,24,38),(0x9223d80197b3c5f97ee0,24,39),(0x7dd2ceff693d610156202,24,49),(0x2a549c9340708da0fb83c,24,55),(0xa150f73eaa70fae36e4a2,24,56),(0xe0caf47572c38c5728e8,25,25),(0x1f093000921533ee5aac,25,39),(0x4013360cbf4a430bd0a5a,25,49),(0x51e26da14e055baf40e8,26,39),(0xa092898045082ea3562be,26,56),(0x60d9e2eccd2e9885f9258,27,58),(0x3e6c02a9554e4c19a3ca0,29,29),(0x37cecc6f3906630660ea,29,40),(0x584c17556bcb6634dcacc,29,58),(0x615264488dc276341840,30,39),(0xdacd3c3a493e93938e9cc,30,58),(0xf77a5e1faaaf9c2a6070,31,45),(0x33b4301168e97fd47114a,31,56),(0x23a56ed0760c0c36742e4,32,51),(0x10a561d5688317fa6c0f6c,33,56),(0x6ab0a37c5a4bd1c9c52c,33,58),(0x82527f07bb0014423e40,38,44),(0x7464eb0cab393080b205,38,54),(0x1338aaea01c42730aa2f5,38,56),(0x2746cba775323c5385134,38,58),(0x2ab4672b245f10c95e9,39,39),(0xb478453d9ac9fe3a5305,39,46),(0x14021d020387bb819919,39,48),(0x33a7859e99f4ea53f33b,39,54),(0x1dc1b09bb2a4c66cff9c8,39,55),(0xca871956798dfdfb6ffa,39,57),(0x1aab1041dbb0404082c7,40,43),(0x1b026663edec1c22d39,40,46),(0x939b3a98e154ce377a38,40,52),(0xc5439d7333fd9eb8f4e5,40,55),(0xe7ca63e152bf25e7192,41,54),(0x1f57571cd15e1ceb2b21,41,55),(0x65644c5ba234e22670ca,41,56),(0x61d40774ce35999e8dcf,42,54),(0x10aca9758656daf88ceab,42,56),(0x6e3b6ba0389ed376f8da,42,57),(0xa530b5ff6ed0cdf27ab58,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N551

namespace W113Vega13.C00.N554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3e80b86ecba58e39d88,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3b053a053705360530041b02190216020e1413]⟩,⟨2,0x5e4d9544e4129320a7a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b020130020c04]⟩,⟨2,0xddb8617a619f1bf012,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x48644acd6c02e229944,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x42da54f877e96f82a60,0x1000110121100,[.raw 2 0x1fd775f 23 0x53905340a2c021f02190418020f140f013b0133013006]⟩,⟨2,0x783d92434d13b8626c,0x110101021110,[.raw 2 0x35ddf57 27 0x53b053a0a360f34052e0a2c052b061d040d28030a011917013102]⟩,⟨2,0x224318e52ffe88b32ee,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x384e47c57a52479162,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04013002]⟩,⟨2,0x1909eb376d7204442e,0x201101111000,[.raw 2 0x3f5d57f 8 0x13002013b020c04]⟩,⟨2,0x18f4fe022b63120344a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2b42a29c9530da8afdc,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x2a35d811d3e2768054a,0x111001020011,[.raw 2 0x357dff5 23 0x13b0133013006053905340a2c021f02190418020f140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t554.length) := [(0x1861cddb2214507e1cd4,1,13),(0x14000686219709f4968,3,18),(0x18963cd7ae22451d104,3,41),(0x3285660031776afa6,13,39),(0xea7d4ac7f43fc1f8398,13,50),(0xdc79fec8190fdba3a3a,13,51),(0x84ff8573ab16226c8b6,13,54),(0xc30e6ed910a283f0e6a,13,56),(0xb4bae675a24f7876594,13,57),(0xd3a636e1499db455a0e,13,58),(0xd17e12f6790049c2274,13,59),(0x10c36c9fd28b114ca3c,14,39),(0x1a98fca31933d98808a,16,51),(0x1be4a617021f7f2d2b08,16,54),(0x4bf863dc341d1a93dd8,16,56),(0x137dc5b7a076c6802b72,16,59),(0x1522e8abf763abc24246,17,44),(0x7dfd5c5ec31580828ea,17,57),(0x3285d736b2829ec7a4e,18,59),(0xd0b1640c14893ba9a94,19,29),(0x1777bdfd396ba4ee10e,19,39),(0x3b45fa9ee0c113f3fbe,19,51),(0xf682544535d13366a88,19,54),(0x13a45d3ab7625a41fb68,19,57),(0xc2d1e4846512c1463fc,19,58),(0x132204190b9e988ea0e6,19,59),(0x17b59772c04d3b2e64c,20,20),(0x70a8618eb3c6cd29d0,20,24),(0x1819cef07868ef420c4,20,25),(0x2db389ca0bf1b989a8,20,27),(0xa1340429384ec7afa7c,20,56),(0x85fed2d30ffdf08a1a,20,59),(0x78c84e39530e8d3784,21,29),(0x2a3ea8d6c0a37cf94c0,21,36),(0x1325d2bf86db64cc826,21,47),(0xadfc9b1c989c530e6ec,21,57),(0x2d16e99d09bafdbde20,22,24),(0x7846aabce5c765768c,22,29),(0x697e859ac0824dca6f0,24,47),(0x8be74489e8917d4ac2a,24,50),(0xe2b549d4d865cbea13a,24,59),(0x10abce7a1102f23c388,25,25),(0x29ad84312a875d968d4,25,46),(0x26e2428e58d01f0dc2e,25,47),(0x4813bc6943016c1dc4,26,39),(0x1197fde46fb5f931754,26,47),(0x754df560bb4d369b00c,26,59),(0xeb480d327b7fe12bac,27,39),(0x7ed031c44f0163afe26,27,47),(0x97d6767ca9f4ae94ae4,28,29),(0xec5641d2de7d465600,28,39),(0x9797a5b4f6d127dc0cc,28,44),(0x845c2da204a4bd6338c,28,57),(0x3a568bd2097f21057c4,29,33),(0x10e443a092009c5e30,29,39),(0xe220c51bdc2078db02,29,42),(0xbc0e0e567668deb24b6,29,54),(0x34c3ac066a645a679d4,29,56),(0x775fc07a19b48971d4,30,39),(0x30f2109201683019e06,30,47),(0xda0b7b3bc18b3966be8,31,45),(0xf0f970588540e46f14,31,46),(0x6288d60b0dbf720b9da,31,52),(0x33567fe9f1395d7514,31,53),(0xacff7703a0df15870c,32,39),(0xff859312cfd87f71e,33,39),(0x2a84875df9a88d6d4f2,33,51),(0x109d70fdb5300a1ba736,33,56),(0xd23ab4eb023bf751c6,35,44),(0x129d48e98e63e3c358c2,36,55),(0x4654a6cd789a8db36,38,47),(0x6204a711d272ae108,39,39),(0x442977a11fd6e180,39,41),(0xa6db8168976447e632,40,57),(0x271483c07e9bacfb9a,41,57),(0x10dcf1b35d5e429a093,41,59),(0x5240d9e4eaca279f0,42,59),(0x17154eadf56df53b6885,43,50),(0x16331f86510c445c2bba,44,48),(0x6c72c25d94c34e71fa2,51,54)]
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
theorem conclusion : AffineWireTree.Solves t554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N554

namespace W113Vega13.C00.N556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x58ddc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x35de3,0x1001010121100,[.raw 2 0x1f7775f 23 0x13c02023901380136013501340224021d020b02010413]⟩,⟨2,44638,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,53890,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,0x20126,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,30747,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,44004,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,48059,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,62657,0x110101020011,[.raw 2 0x35ddff5 23 0x23901380136013501340224021d020b02010413013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t556.length) := [(20746,0,0),(41855,0,1),(41851,0,2),(41965,0,3),(41601,0,4),(41701,0,5),(42128,0,6),(41893,0,7),(42029,0,8),(41408,0,9),(41734,0,10),(42041,0,11),(41633,0,12),(20774,1,1),(42554,1,2),(41373,1,3),(41687,1,4),(41827,1,5),(41003,1,6),(42108,1,7),(41879,1,8),(42537,1,9),(41473,1,10),(41210,1,11),(41692,1,12),(0xdb0af,1,14),(74987,1,39),(0x11e643,1,51),(0xe0969,1,53),(0x1413f1,1,54),(20757,2,2),(41544,2,3),(41869,2,4),(42487,2,5),(40771,2,6),(41612,2,7),(41308,2,8),(42520,2,9),(42207,2,10),(41272,2,11),(41441,2,12),(20909,3,3),(41749,3,4),(41677,3,5),(42107,3,6),(41710,3,7),(41892,3,8),(41684,3,9),(41889,3,10),(41702,3,11),(41911,3,12),(0xfa345,3,52),(0x78060,3,56),(20655,4,4),(41983,4,5),(41727,4,6),(41809,4,7),(41994,4,8),(42025,4,9),(42077,4,10),(41556,4,11),(41655,4,12),(20833,5,5),(41307,5,6),(42011,5,7),(41692,5,8),(41894,5,9),(41211,5,10),(41878,5,11),(41828,5,12),(21641,6,6),(41379,6,7),(42035,6,8),(41008,6,9),(42234,6,10),(42135,6,11),(42235,6,12),(20604,7,7),(41072,7,8),(42022,7,9),(42177,7,10),(42178,7,11),(42335,7,12),(20569,8,8),(41431,8,9),(42093,8,10),(42590,8,11),(42500,8,12),(20979,9,9),(41248,9,10),(42069,9,11),(41676,9,12),(20509,10,10),(42105,10,11),(41815,10,12),(20265,11,11),(41032,11,12),(0x5667e,11,57),(0x195e6b,11,58),(20526,12,12),(0x2131f6,12,54),(0x176d36,12,56),(5102,13,39),(0x12353a,13,57),(0x43463,14,51),(0x1baf1,14,57),(0xacb6d,14,58),(10601,16,56),(0x2b020,17,57),(29734,18,56),(84223,19,57),(0x34ea1,19,58),(99717,20,56),(58823,22,47),(0x238e9,22,50),(26196,24,48),(969,24,49),(0x38e04,24,56),(88989,24,59),(0x30257,25,44),(7705,26,39),(0x49c26,26,56),(0x78cc2,26,57),(0x43e44,27,47),(0x69e8b,28,57),(0x13af1e,29,29),(0x29bd1,29,31),(0x17a34c,29,35),(77144,29,39),(0x1cf16,29,48),(5817,29,52),(0x9a501,29,54),(15701,29,56),(0x2185e7,29,57),(0x3b657,29,58),(39261,30,39),(0x3adb9,30,57),(0x2f783,31,43),(0x2213a,31,47),(90108,31,56),(0x8ed87,31,57),(8149,33,39),(0xcdb77,33,56),(0x3caf9,33,57),(0x25808,35,39),(0x1b7a74,35,47),(0xe5334,35,50),(0x18efff,35,57),(0x9ed63,36,43),(0x78b83,36,54),(0xbc6fa,36,56),(0x3ab5da,36,58),(15883,39,43),(2547,39,46),(0x1e884,39,55),(10721,39,58),(0x6fb88,43,54),(0x55b94,43,59),(0x45e55,44,54),(0x31296,47,58),(74414,47,60),(28351,48,52),(0xa861f,50,52),(0x3d72f,50,53),(0x73eae,50,56),(0x156e67,50,60),(0x294f6,52,58),(0x38b02,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(920,![1,-15,-1,-3,-7,2,5,23,30,9,-2,-40,-29]),(1076,![5,-20,-23,10,-4,-12,40,-5,11,-22,9,7,8]),(351,![9,8,-35,-3,-11,22,-6,-20,-11,18,40,-17,-1]),(51912,![1,-4,2,-1,-2,-1,0,-1,0,2,1,-1,3]),(150,![13,-40,20,-14,-16,-9,-5,-9,-2,21,5,-5,29])]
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
theorem conclusion : AffineWireTree.Solves t556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N556

namespace W113Vega13.C00.N557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x758b11a255ba181ec94,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013c02090207020308]⟩,⟨2,0xbd7697980951e90a52,0x110101000012,[.raw 2 0x35ddff7 19 0x13c0205360531052d021c041a0218020e0f0f]⟩,⟨2,0xd4511d564ecf8c0e53a,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2a0f8197e8b2966822,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f020904013c0207020306]⟩,⟨2,0xa3f85a1ad0191931402,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x17a98c7f47b0c3d9ad4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x6cc5b2cf95d79213f6,0x110101001012,[.raw 2 0x35ddf77 27 0x13c0203040f3637310a2f0f2e052d0a2b0a1b081a02110a0e3c15]⟩,⟨2,0x6c4fef509a709b470b6,0x110102000011,[.raw 2 0x35dfff5 32 0x13c027d3a058a370784361a270426321f321b01c81a641901d218321709fb17]⟩,⟨2,0x14ccad8bc3a8f99b6a6,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705340f33021f021902180214020d1413]⟩,⟨2,0x1ee7953053c538b23fa,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060139020904]⟩,⟨2,0x14b3e5ad007d8e05552,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x6d84472d877d7a96e2a,0x110101001112,[.raw 2 0x35ddf57 23 0xa3c053a05360532052b0221041f0216020e1413013102]⟩,⟨2,0x1a39b880ccf9d170ea2,0x1000210110100,[.raw 2 0x1ff75df 25 0x5390f340a31142f021f02190418020f1e11013c0209020306]⟩,⟨2,0x2503e83fe43945c4bc2,0x1001010110102,[.raw 2 0x1f775df 27 0xf3637310a2f0f2e052d0a2b0a1b081a02110a0e3c15013c020304]⟩,⟨2,0x9fa4a306932c479a20,0x1001010111102,[.raw 2 0x1f7755f 19 0x5360531052d021c041a0218020e0f0f013c02]⟩,⟨2,0xf60fc06206a1d1134,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0xb5f7b972c2eb4e04110,0x120100101100,[.raw 2 0x37df75f 23 0x138020539053705340f33021f021902180214020d1413]⟩,⟨2,0x6281f581737d83a6fca,0x110101200100,[.raw 2 0x35ddfdf 20 0x13c013801360134013102090c01310203020106]⟩,⟨2,0x1201b833554d2260e96,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x56b88210f2009fe00fe,0x1001010210001,[.raw 2 0x1f77dfd 25 0x131020f3c0a3819360f2b012704210e1e0a1d0a1604133c15]⟩,⟨2,0x42a384ff16bf0f484a,0x1021011010011,[.raw 2 0x1f75df5 23 0x539053705340f33021f021902180214020d1413013802]⟩,⟨2,0xf60fc06206a1d1134,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t557.length) := [(0x30367db8ca167a27cc,3,40),(0x10a50fd85cf9cdddcc48,13,13),(0x645d95b7f0c2ab35124,13,33),(0x2c774e2bb4887161780,13,43),(0x38e39f5f929da7b25dc,13,56),(0x662f1ac4226d9bc7a0c,13,58),(0xc37864030bdba6637b4,14,14),(0x5a9e52cf7a83cf92d04,14,16),(0xa4243c45bcd7f5a6d4,14,26),(0x1fd8db8824bb2a1e9a9a,14,44),(0x415d4aec905198cec8e,15,54),(0x7d9f4f8183fb8100f34,15,56),(0x13f08896f0b350c4f85c,16,54),(0x93983f0a60154b10c44,16,58),(0x94476d3cf4fecab47d2,17,54),(0x45b4a13cbceface672c,18,54),(0x1e38b054141aa62161c,19,54),(0xa23751015b3553b83c,20,25),(0x82034824014f3ac1c24,20,35),(0x79932258be26e97fb2e,20,54),(0xcb555f79d66f7cf192,20,55),(0x213fabdde98623ce824,21,47),(0x87a7cfa115dcee8436,21,54),(0xa5bd8c3f6ddc690e33e,21,60),(0x1ce552d49e1efdf6adc2,23,55),(0x2aba30455ec81c933cc,24,38),(0x2a02eac0ac138b6f16c,24,39),(0x4eaddeca507141ca064,24,49),(0x68dd940058fc341c1f6,24,55),(0xc1c5ed0c4ace68c4cb8,24,56),(0x3eff0538825d4ec89c0,25,25),(0x7b59c64507c58d981a,25,39),(0x4cfb64aab36c8d12,26,39),(0x27a4f48c97d22b204f08,26,56),(0x559314da42437b1e28e,26,57),(0xb3fbb8bd18c5dc07ee,27,39),(0x842946df540feebef16,27,56),(0x23625de12406ec5d9d6,27,60),(0x55c79ec9c92f458edb4,29,29),(0x7c5cb4428fdbeb2767e,29,55),(0x200c6a556218ca0c0126,30,60),(0x6fd00c2549abd3d4ca8,31,45),(0x1d97184dfcd2a75eace,31,58),(0x70d62ff98390a4871d0,32,51),(0x23cd423f06546839140,33,54),(0x2723eecea58f79614584,33,56),(0x1b28257a583773b78d70,33,58),(0x6fb352493f4171247e2,35,39),(0x754bdbe04be2fbeb3a,38,43),(0x30f80d6c8e085c04a52,38,44),(0x39d1dd6cb008eef231c,38,56),(0x148b10ecc8b611008ca,38,57),(0x6494fd8f498bbc432a2,38,60),(0x983340c2688ddb000,39,43),(0x18faed4bb659b29d427,39,46),(0x25d6cdc1e6f3ec12dce,39,52),(0x423efcf5781e3a4faee,39,55),(0x33fadf9fe34038abc9d,39,58),(0x2b058c945edbdc7d74,40,43),(0xf60fba8f2ba0361930,40,52),(0x1a8dc1c04ed59daf8bb,40,55),(0x194e4715ceb93ce8c55,40,58),(0x1966edbf3b634ed1d89,41,54),(0x169d0488d64b2fc3fe1,41,56),(0xb8a6935886d8730b31,41,60),(0x5bf699152aa11f9ab0,42,54),(0x28fe812e691e4bac81f,42,56),(0x172164b3d55732e787ae,44,54),(0xe804330ee0aa289eed0,51,54)]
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
theorem conclusion : AffineWireTree.Solves t557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N557

namespace W113Vega13.C00.N559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29dbbc0bcbf8dda5c2fa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x226ecef44cc01c7505c6,0x110101001112,[.raw 2 0x35ddf57 8 0x13b020604013102]⟩,⟨2,0xba1809acfc1c6ff10e8,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705340f33021f021902180214020d1413]⟩,⟨2,0x38dec86a4289087a2d8,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0xbdcfcfae18815129a26,0x1001010110002,[.raw 2 0x1f775ff 8 0x13102013b020604]⟩,⟨2,0x14231eb9db4a00088ba,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13102193b19382d3601271a1e121d0219081608135a13]⟩,⟨2,0x1fbaa5bd3c937531bd2,0x1001010211001,[.raw 2 0x1f77d7d 30 0x1310203044b3b7d384b366434322f022a032764230a1e321d321901c817]⟩,⟨2,0x6dba0dc85ba8b26d1b4,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x20ebfc391340f08bdd6,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x8817313642c999221bc,0x111011020011,[.raw 2 0x3575ff5 8 0x137020104012c02]⟩,⟨2,0x104a63455aba54fb8bc,0x111011021011,[.raw 2 0x3575f75 10 0x1370203020106012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t559.length) := [(0x9a50937c196b1845f78,1,13),(0x138c41f64d0c0fa553d50,1,35),(0x64ee5b5559bc8a85c38,3,40),(0x39cc5f82dacb9d9ac00,3,42),(0x9a7e84be2e40666bbd0,13,13),(0x2fc64dff5f44eda31ea,13,39),(0x18c286a94827766a188c,13,43),(0x33b1db4615b3130ee150,13,51),(0x277ed8c58b17df5f98a,13,57),(0x2b0968e6e6d25c77f62,13,58),(0x2a14b0127b68a867932c,13,59),(0x1226d1af7a77cacc2c04,14,43),(0xb17bf9df78884807e68,14,44),(0x3b6e30602b29661ccc04,14,59),(0x2833c601bee6dc311550,15,54),(0xd50c17f586d09072304,15,59),(0x471d1695ad0bd4cdbc50,16,35),(0x936fd54ccc5ea7a792,16,54),(0x1d1b7d8e0eb057873854,17,54),(0xf55fc67b41083b8f5cc,18,54),(0x4e90ff16529ecee2edc,19,54),(0x54b8f0e42cadc0a5686,19,56),(0x243e3e57a48d0436bae,20,46),(0x10351ac1149cf6262e2e,20,54),(0x144cf1caa648c7da1942,20,56),(0x5ca0619d25e29c06f04,21,29),(0x17ebbe0f0812ad5510c,21,39),(0x60e9e9629a213ea11a4,23,31),(0x840d3bce024fcff67e,23,46),(0x1bbbc342b296e8842362,23,56),(0xb4324fae84949dc9e00,24,27),(0x2b73c69dba82040b7874,24,48),(0x3fe2bac9d61b2d9c053e,24,56),(0x29d025a236d2bc0cfda0,25,29),(0x20beb086de71bba3b5c,25,39),(0x1475f39f8e3ac3e2be00,25,51),(0x6ac52965d0098f3d479e,25,58),(0x2ffec894fee5a6d48de,26,39),(0x766711ed521b0451d76,26,51),(0x116519d8deea5e4a5750,26,58),(0x28a8ff494e3a781fb236,26,59),(0x388309fbfa52297a774,27,29),(0x601c21012cecabbc62,27,39),(0x1f19446eaafdb8e45c9a,27,47),(0xf91e6d50234988004e0,28,29),(0x26ed6ef9642a92e5ae0,29,29),(0x11fe9629629e27bd2f20,29,30),(0x1388e81c9597cccfa4a0,29,31),(0x159882f3dae0d9afef88,29,32),(0xb931249881d42531745a,29,55),(0x2f9596ed87bdefa66fc,30,39),(0xcef934ea88bdb1fe760,30,51),(0x3961659ca5821a63ffe,30,56),(0xc0dc2e46d4fe216624a,30,58),(0x206a35822939ec4c5c5c,31,36),(0x1c9c6950facb798b2ce,31,39),(0x2bc755be6c000d3b2e16,31,45),(0x267c2d2dd119fdcd9eda,31,46),(0xd3b655a6e34bff3b96,32,39),(0x161b53af8b1cb6be8ba,33,39),(0x220d44d9817e6bceeaf6,33,56),(0x36bdd761cf3038f3c6f8,33,59),(0x3719c7fa4b0140b35232,35,51),(0xdd428ef9c2c9d1633ab0,35,58),(0x6d4fe44118e9975010f,38,59),(0x21772e256e146fb69f,39,41),(0x17487c9959e83a1961,39,42),(0x1a429ad5e6c21afce93d,39,55),(0x10fb40d5a8d0bd5f015,39,58),(0x56e492e7a8d0c04773,42,54),(0x2d2fb31a4676c84ebe2,42,56),(0x217f3e96041685d2f095,43,43),(0x3465ddf75cc7b4955617,43,51),(0x69bd495473c706e1e3a2,43,59),(0x3dddf328175489541ce0,44,56),(0xd3ce5a3a6fb2619d84f,46,46),(0x311c75822d0ec19520ad,47,54),(0x2a6a30c39a5efd8ba329,47,56),(0x34cecd463af2d30b278d,50,55),(0x18e4d6fce70296f2b8427,55,57),(0xf6dc319c82e42b10982d,55,58)]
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
theorem conclusion : AffineWireTree.Solves t559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N559

namespace W113Vega13.C00.N561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5fe68,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x2f6b5,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,8997,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x1ae5b,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x22290,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020139020904]⟩,⟨2,94796,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,59080,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t561.length) := [(9545,0,0),(19512,0,1),(19602,0,2),(19076,0,3),(18928,0,4),(18803,0,5),(19471,0,6),(19085,0,7),(19262,0,8),(19287,0,9),(19161,0,10),(19299,0,11),(19307,0,12),(9213,1,1),(18520,1,2),(19194,1,3),(19488,1,4),(19495,1,5),(18803,1,6),(19189,1,7),(18696,1,8),(19513,1,9),(19345,1,10),(19057,1,11),(19251,1,12),(0x8a03d,1,29),(9677,2,2),(19192,2,3),(19280,2,4),(19049,2,5),(18684,2,6),(18875,2,7),(19007,2,8),(19831,2,9),(19098,2,10),(19262,2,11),(19512,2,12),(9616,3,3),(19116,3,4),(19229,3,5),(19166,3,6),(19179,3,7),(19219,3,8),(19197,3,9),(19180,3,10),(0x3cb08c,3,11),(19172,3,12),(0x935bc,3,13),(97842,3,15),(0x2367e,3,16),(0x73578,3,19),(22201,3,40),(0x2596b,3,48),(0x1ad15f,3,57),(9428,4,4),(18961,4,5),(19653,4,6),(19227,4,7),(19050,4,8),(19389,4,9),(19371,4,10),(19263,4,11),(19341,4,12),(9660,5,5),(19487,5,6),(19354,5,7),(19186,5,8),(19040,5,9),(19303,5,10),(19105,5,11),(19107,5,12),(9361,6,6),(19197,6,7),(19239,6,8),(18708,6,9),(19064,6,10),(19044,6,11),(18787,6,12),(9656,7,7),(19116,7,8),(18984,7,9),(19253,7,10),(19079,7,11),(19045,7,12),(9324,8,8),(19990,8,9),(19449,8,10),(19181,8,11),(19616,8,12),(9128,9,9),(18570,9,10),(19200,9,11),(18682,9,12),(0x6a8533,9,36),(53878,9,39),(0x2148aa,9,45),(9496,10,10),(19086,10,11),(18833,10,12),(9590,11,11),(19219,11,12),(9438,12,12),(0xfedf9,12,54),(0x44e72,13,29),(5093,14,39),(0x3c9af,14,51),(39233,14,56),(0x1a717,16,54),(0x3f1f8,18,46),(83966,19,54),(0x1be06,20,56),(0x5d109,22,60),(49074,24,48),(0xa7d72,24,56),(0x35e08,26,36),(2344,26,39),(19138,26,56),(83829,26,58),(0x6ff40,26,60),(2522,27,39),(47896,27,45),(0x64040,27,56),(0x3aaab,29,29),(4673,29,30),(18765,29,39),(0x9847e,29,48),(0x56cdd,29,52),(88176,29,54),(0x3046b,29,57),(0x5c044,29,58),(0x5787c,29,59),(0x1a1c2,29,60),(0x3900b,31,45),(0xb50f0,31,51),(0x494e2,31,52),(0x1eeac,33,54),(0xfb3f6,33,56),(0xd18ab,34,54),(0x30bf2,35,39),(0x1f3b2a,35,45),(0xaeec4,35,47),(0x201fc0,35,51),(0xb06f6,35,58),(0xc37aa,35,60),(0x5218a,36,43),(0x2b09da,36,52),(18823,39,43),(49649,39,52),(31915,39,55),(97326,43,54),(0x29270,46,48),(0x3aaa8,46,56),(0xaf648,46,60),(0x2e886,47,54),(0xbfa63,48,52),(0x35be2,48,59),(0xc9f95,51,56),(0x116466,52,56),(0x125fae,52,57),(34673,52,58),(4572,52,60),(0x4d95d,53,56),(68876,54,56),(0x1a22e,54,57),(0x8f7f2,54,58),(0xcbfc1,54,60),(0x14ce77,55,57),(0x91abc,55,58),(0x16d371,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28471,![1,-2,1,0,-1,1,2,0,2,2,0,-4,-2]),(990,![9,-17,7,0,-15,6,18,5,23,17,-3,-40,-22]),(1391,![18,-10,40,0,-1,-23,-18,-21,10,22,-16,10,15]),(1153,![8,-27,-21,0,-1,4,2,0,-32,40,17,-2,20]),(1885,![26,-32,-19,0,29,15,-40,-4,6,-18,-10,-3,-19])]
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
theorem conclusion : AffineWireTree.Solves t561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N561

namespace W113Vega13.C00.N563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x52dcc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013c0209020106]⟩,⟨2,30729,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904013c020104]⟩,⟨2,21014,0x1000110121100,[.raw 2 0x1fd775f 21 0x53905340a2c021f02190418020f140f013d020104]⟩,⟨2,0x30434,0x1020110101110,[.raw 2 0x1fd7757 27 0xa390a350533052e052c14240221041e02190e1408103717013d02]⟩,⟨2,39396,0x101101211000,[.raw 2 0x375dd7f 32 0x130020f3c503a1e3837351934282f012a32230421101d2a160a105a0101a01b]⟩,⟨2,0x1b8c3,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,15706,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,51292,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x1f649,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,28833,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,34521,0x121001010001,[.raw 2 0x377ddfd 27 0x13d020a390a350533052e052c14240221041e02190e1408103717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t563.length) := [(20417,0,0),(40010,0,1),(40454,0,2),(40850,0,3),(42023,0,4),(39829,0,5),(41765,0,6),(41160,0,7),(40778,0,8),(39688,0,9),(41972,0,10),(41075,0,11),(41629,0,12),(20575,1,1),(40194,1,2),(41149,1,3),(41398,1,4),(41584,1,5),(40371,1,6),(41414,1,7),(41231,1,8),(41126,1,9),(41748,1,10),(40565,1,11),(0x6d72d9,1,12),(0xac09b,1,14),(53157,1,39),(0x70c43d,1,44),(0xf7d67,1,51),(0x26a477,1,56),(0x47b1fb,1,58),(0x25c9c,1,61),(20538,2,2),(41136,2,3),(41157,2,4),(39561,2,5),(42451,2,6),(41318,2,7),(40964,2,8),(39618,2,9),(42116,2,10),(41553,2,11),(41717,2,12),(20574,3,3),(40822,3,4),(41119,3,5),(41072,3,6),(41128,3,7),(41116,3,8),(41115,3,9),(41122,3,10),(41106,3,11),(0x439962,3,12),(0xff9ef,3,13),(0x43fc2,3,16),(0x3c9b5,3,17),(0xd35aa,3,34),(0x279ef,3,39),(0x2bd7bb,3,47),(0x1cd146,3,50),(0x736a1,3,51),(20600,4,4),(41796,4,5),(40164,4,6),(40749,4,7),(40997,4,8),(41825,4,9),(40075,4,10),(40650,4,11),(40493,4,12),(21154,5,5),(39776,5,6),(41067,5,7),(41199,5,8),(41919,5,9),(41681,5,10),(40364,5,11),(40968,5,12),(20870,6,6),(41837,6,7),(40961,6,8),(39601,6,9),(40845,6,10),(41438,6,11),(41853,6,12),(20155,7,7),(41064,7,8),(41698,7,9),(40768,7,10),(41681,7,11),(40457,7,12),(20540,8,8),(41220,8,9),(41168,8,10),(41113,8,11),(41090,8,12),(20543,9,9),(41982,9,10),(40125,9,11),(41573,9,12),(19918,10,10),(41283,10,11),(40435,10,12),(20519,11,11),(41579,11,12),(0x9232e,11,54),(20208,12,12),(0x20ab3,12,22),(0x2d1fb,12,54),(0x19caa2,12,56),(64158,14,22),(0x45362,16,54),(57647,20,43),(0x1e249,20,56),(1987,24,48),(0xab711,24,50),(0xa9296,24,56),(0x4865c,24,57),(12044,26,39),(0x27717,26,56),(0x3a6bf,26,57),(47947,26,58),(3948,29,29),(74464,29,31),(0x18e76,29,46),(0x67fb1,29,48),(0x67152,29,54),(0x86624,29,56),(0x75136,29,59),(7901,30,39),(0x253b7,31,31),(0x56d75,31,48),(88820,31,56),(43618,33,56),(0x31dd2,35,39),(0x1b9ef9,35,44),(27017,35,57),(18202,36,48),(0x3c7bff,36,56),(1083,39,39),(20526,39,43),(24866,39,52),(37788,39,54),(28504,39,57),(67131,39,59),(98300,39,60),(0x82cae,43,44),(0x3d139,43,50),(0x475f6,43,57),(0x187ac5,44,54),(0x20a8ea,44,59),(0x159dea,44,61),(0x15ca69,45,54),(0x1881e0,45,56),(0xafab5,46,50),(0x8085f,47,59),(0x41c94,48,48),(0x7a6e7,50,52),(0x10be21,50,60),(0xf8629,52,58),(0x12bafa,54,58),(0x1af1c6,57,57),(0xbc2cd,57,59),(0x232345,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47498,![0,2,1,0,1,-1,-2,-1,-2,0,0,4,3]),(243,![4,-16,-5,0,-10,5,25,13,25,1,3,-40,-29]),(14,![34,20,31,0,-25,16,2,-18,1,32,-40,11,-25]),(356,![18,-19,31,0,-16,-40,39,4,-4,-32,-2,19,10]),(1359,![15,-5,21,0,-18,7,-40,38,3,-19,-15,-22,23])]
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
theorem conclusion : AffineWireTree.Solves t563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N563

namespace W113Vega13.C00.N564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2ccc8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013c0209020106]⟩,⟨2,21072,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f020904013c0203020106]⟩,⟨2,0x226e1,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904013c020104]⟩,⟨2,27240,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020104]⟩,⟨2,0x2d35b,0x1000210101110,[.raw 2 0x1ff7757 21 0x13d02053c053b05380533052d061d021802120f11]⟩,⟨2,0x20af0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,13882,0x101101211000,[.raw 2 0x375dd7f 32 0x130020f3c503a1e3837351934282f012a32230421101d2a160a105a0101a01b]⟩,⟨2,89968,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,52225,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,75851,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,76191,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t564.length) := [(33012,0,0),(64699,0,1),(65361,0,2),(65409,0,3),(67083,0,4),(65099,0,5),(65402,0,6),(63954,0,7),(65626,0,8),(65098,0,9),(65106,0,10),(65519,0,11),(64723,0,12),(33419,1,1),(64968,1,2),(65413,1,3),(64670,1,4),(65974,1,5),(64371,1,6),(66539,1,7),(66507,1,8),(65729,1,9),(65167,1,10),(65052,1,11),(0x845f2,1,12),(0x45fca0,1,44),(0x2cf465,1,47),(0x3a01ad,1,51),(32902,2,2),(65428,2,3),(64632,2,4),(65282,2,5),(65971,2,6),(65599,2,7),(64695,2,8),(65671,2,9),(65911,2,10),(65462,2,11),(65816,2,12),(32717,3,3),(65393,3,4),(65429,3,5),(65367,3,6),(65394,3,7),(65426,3,8),(65399,3,9),(65401,3,10),(65406,3,11),(65437,3,12),(0x1bc9dd,3,15),(0xb818c,3,19),(0x54fa1,3,23),(0xab0c1,3,58),(0x267a47,3,61),(32936,4,4),(65644,4,5),(64213,4,6),(65789,4,7),(65069,4,8),(64683,4,9),(65605,4,10),(65516,4,11),(64636,4,12),(32752,5,5),(65261,5,6),(65417,5,7),(65905,5,8),(65265,5,9),(65037,5,10),(65392,5,11),(65334,5,12),(32932,6,6),(65644,6,7),(64060,6,8),(66564,6,9),(66492,6,10),(65421,6,11),(66411,6,12),(32436,7,7),(66674,7,8),(66090,7,9),(64772,7,10),(65139,7,11),(65707,7,12),(32928,8,8),(64908,8,9),(65142,8,10),(65421,8,11),(65293,8,12),(32266,9,9),(65378,9,10),(65909,9,11),(65515,9,12),(0xe7f7a,9,56),(0x8ee64,9,58),(32685,10,10),(65491,10,11),(65541,10,12),(32511,11,11),(65482,11,12),(0x23909,11,51),(32841,12,12),(59047,13,61),(14019,14,54),(0x70894,14,61),(0x57b30,24,48),(0xa6579,24,56),(49516,25,45),(0x6a7cc,27,56),(0x3b28d,29,29),(0x401bc,29,31),(3866,29,39),(0x4d8f5,29,46),(0x8ed7c,29,48),(0x1fda6,29,52),(0xb5b6a,29,54),(0x15ceb3,29,56),(0xfae75,29,59),(0x10781e,29,60),(8664,30,39),(1462,31,39),(0x444cd,31,60),(0x9a811,33,56),(0x3ffc9,35,39),(0xb08fc,35,44),(0x193d1,35,45),(0x9224d,35,57),(0xf579a,35,58),(3994,38,56),(54098,39,46),(50994,39,52),(61611,39,54),(18108,39,57),(52234,39,60),(0x17c290,43,44),(0x547d2,43,47),(0x857e0,43,51),(0x8da0f,43,57),(0xab468,44,46),(0x1da5b7,44,59),(0x132e2a,45,54),(0xde912,45,56),(0x10d945,46,50),(0x202f9,46,56),(0xb4c30,46,57),(0x11d559,46,58),(0xa1259,47,59),(0x3fe14,48,59),(0xafdf6,50,60),(0x9edee,51,54),(0x24fe0,51,56),(0xb8b76,52,56),(0x148aee,52,61),(86315,53,60),(0x11c264,54,56),(0x780ba,54,57),(0x8a845,54,58),(0x7b5ff,54,60),(0x502a0,55,58),(0x1077ec,56,60),(0xa6d21,57,59),(0x12cc9d,58,60),(0x36557,59,59),(0x19669f,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(950,![11,-19,-3,0,-16,6,25,11,26,4,-2,-40,-30]),(2445,![2,11,1,0,-1,-5,25,10,-5,-40,-10,15,-12]),(0x1915d,![0,4,-2,0,1,1,-4,2,4,-1,-2,-1,-1]),(593,![5,-40,22,0,-9,-14,39,-19,-37,10,20,6,11]),(202,![28,-10,-12,0,-32,9,-24,40,-25,-8,19,4,2]),(341,![39,-27,-13,0,40,-2,-20,-22,-6,-17,-5,0,-21])]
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
theorem conclusion : AffineWireTree.Solves t564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N564

namespace W113Vega13.C00.N567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x409669de97e0bfa5b508,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x47158f767020e71f144,0x1001200111000,[.raw 2 0x1f7f57f 21 0x13902053519341931052b012a08210c1f021d3711]⟩,⟨2,0x28959540a740efd83c24,0x2001100111000,[.raw 2 0x3f5f57f 8 0x139020135020b04]⟩,⟨2,0x6b253c0adf790f887ee4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x102cec655156dbb25574,0x1001010210001,[.raw 2 0x1f77dfd 27 0x131024b37012a04270196231e2114200a1f141e141d0a1c01c815]⟩,⟨2,0x41a1a1b63530f32c1ea4,0x1001010110002,[.raw 2 0x1f775ff 23 0x131020f370a360a2d0a23061f081d021c040e0a031913]⟩,⟨2,0x245a31edc0d5cf009ce4,0x110110201100,[.raw 2 0x35d7f5f 29 0x1390134012d0223080a370a3605310a23081d061902160212020e1913]⟩,⟨2,0x54343b9eaac27cce4a9e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x12cbfa1509c227db9030,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x3bafe1638247e10eca68,0x1000210100110,[.raw 2 0x1ff77d7 14 0x137013401310601330130012d06]⟩,⟨2,0x665db806ebc842624a36,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x13902053519341931052b012a6e2308210c1f021d3713]⟩,⟨2,0x6c85f31bc0c92345f5e,0x110101001112,[.raw 2 0x35ddf57 23 0xf370a360a2d0a23061f081d021c040e0a031913013102]⟩,⟨2,0x2f2783abf730a990f1a6,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t567.length) := [(0x306fcacd032db4b9b7440,3,16),(0x298d8d90d4a22798f684,3,33),(0x2e25290075f804e5f102,3,42),(0x90fb55291e775f498a7c,3,47),(0x96740772f40d81e8ac80,13,13),(0xc2cd3500b761f3b8268,13,35),(0x121921f129da86b8ce6,13,39),(0x18d8f6eb111b4b1526524,13,43),(0x1545d54ab08b69aeb9680,13,55),(0x15b94edf2930628e4ec0,14,14),(0x1600498b2314492fe016a,14,56),(0xb2629a940d5bcf554688,16,54),(0x4fe94f0b30827d8b60e0,17,29),(0x94ec7eb491330f6e95a,18,52),(0xcefb85afeaac5a8e1d12,18,54),(0x28d8847334c4e03fea08,18,56),(0x800a734826f0a3af1300,20,35),(0x12c877ea039f4a0891a0,22,46),(0x56415cf093a265f9c934,22,51),(0x3b979080ecc4c3a231fc,24,29),(0x3d986ba6157207d8e131c,24,35),(0xe0b1622eacdae85dc2,24,40),(0xd9ec95cafe2c6073174a,24,45),(0xb00c089ba7bdda89c1dc,24,47),(0xa802a5fe75c106f6f2fc,24,55),(0xe9755b6488b76f059c8,24,57),(0x2d7320e561ed8bab77f4,25,25),(0xd1f43dbf7fbbf04a75dc,25,46),(0xbc9bd7ba4cce467a3932,25,49),(0x7e72a87e9a174533cb6,26,54),(0x7ed9edbc95c3127770ae,26,55),(0x1526b638d41f9d883766,26,57),(0x2babb8fb1cd5dee4a78,27,29),(0x4c66077980ebad5fdc6c,27,57),(0x40202c7e08b301daeab4,29,29),(0x3fc7251af1387ffa903c,29,32),(0x5714fd27c73259890e0,29,38),(0xa76f8a6458ac18db27ca,29,43),(0x6115c534737b2a713016,29,45),(0x62fb41d69c90e2e48,29,46),(0x158afc843762a1fb6114,30,52),(0x38e9b7be33e321d4834,31,54),(0x11ce335f45a806d5c300,33,43),(0xc8e237b068b4c506a006,33,45),(0x73919a9194551d8bda84,33,54),(0xe71e9bf7704a005d4cd4,34,52),(0x1bfb9be0281849176d3d8,34,56),(0x3360f36ab3ce59235c08,35,38),(0x47d0695b3bfaade47b2,35,39),(0x3299e6c99051828e42116,35,51),(0x112dff8cf0981900b2832,35,52),(0x13bc1bc1f7ba0f8ed6310,35,56),(0x1c130e81a875bf23bfe9,38,45),(0x116187bce70d3f436f1c,38,48),(0x7fc47ffb1f8558e7064,38,57),(0x1cd0e424164e6349832d,39,49),(0x2917d8caffd9e6dc953d,39,52),(0x18da6739451be2a1c7e2,39,54),(0xf99b5ccf9afa4fadb9c,39,56),(0xdd4fffcbaa43c5290b4,40,46),(0x69e4f2168fb145b6e2d,40,49),(0xb32bb6a51aabe5fa92c,40,52),(0xbdee87274452eb4c318,40,56),(0xfd3fdaa07771fd1a831,41,46),(0x258af5ca2726853d6419,42,52),(0x41b1ba3035a9cdd1a6d,42,57),(0x393c4e003069c1cb2017b,43,43),(0x6ab4e9eaaed185fa7f4a,43,52),(0x1acd2095c68aed58a5183,43,54),(0x72c31235832df2eeaf9a,43,55),(0x50433e0bcb6feb09fc1ef,43,56),(0x815b8e4dc9dc31c57bc9,45,45),(0xcff3b7b73a2a8c87a676,46,46),(0x104c8847745bbb27a9720,46,55),(0x1257debcad9f30bd9702d,47,57),(0xfd78f723e610cabdd5a,48,52),(0x75b82b6c12855fc5da93,48,54),(0x736403065bddc71eb441,49,49),(0x2cb785c54c04257443c92,52,55)]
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
theorem conclusion : AffineWireTree.Solves t567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N567

namespace W113Vega13.C00.N568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4901c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020904]⟩,⟨2,1003,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x252d0,0x1000210100110,[.raw 2 0x1ff77d7 14 0x137013401310601330130012d06]⟩,⟨2,0x3feca,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,56503,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,33125,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x208cb,0x1001010110002,[.raw 2 0x1f775ff 23 0x1310205390a370536052d021f041d021c020e0a030f13]⟩,⟨2,25144,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13102643902de37032a112703f4230182214620641e461d461c06d215]⟩,⟨2,20882,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,16878,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t568.length) := [(26139,0,0),(51177,0,1),(50737,0,2),(52260,0,3),(53260,0,4),(52712,0,5),(51187,0,6),(52301,0,7),(50303,0,8),(51806,0,9),(50946,0,10),(51290,0,11),(53215,0,12),(25767,1,1),(52915,1,2),(51768,1,3),(50534,1,4),(50742,1,5),(52494,1,6),(51205,1,7),(52707,1,8),(52986,1,9),(52999,1,10),(52577,1,11),(51267,1,12),(25734,2,2),(51673,2,3),(51192,2,4),(52037,2,5),(52154,2,6),(52492,2,7),(52304,2,8),(51110,2,9),(53238,2,10),(51878,2,11),(51302,2,12),(25751,3,3),(51815,3,4),(52398,3,5),(52063,3,6),(51945,3,7),(51553,3,8),(51695,3,9),(50501,3,10),(51041,3,11),(51999,3,12),(0x88fce,3,13),(98273,3,40),(0x1e7634,3,47),(0x6934a,3,51),(0x67efa,3,54),(0x451d11,3,55),(26150,4,4),(52805,4,5),(52315,4,6),(52104,4,7),(51278,4,8),(52394,4,9),(50027,4,10),(50167,4,11),(51944,4,12),(25634,5,5),(50821,5,6),(51059,5,7),(51605,5,8),(52231,5,9),(51233,5,10),(52201,5,11),(52085,5,12),(25312,6,6),(51292,6,7),(51894,6,8),(51119,6,9),(52799,6,10),(53459,6,11),(51982,6,12),(25480,7,7),(51808,7,8),(52314,7,9),(51214,7,10),(52424,7,11),(52008,7,12),(20055,7,40),(25562,8,8),(51968,8,9),(52388,8,10),(52734,8,11),(52976,8,12),(25015,9,9),(51833,9,10),(51691,9,11),(51330,9,12),(0x19196,9,39),(0x5b7b59,9,45),(0x20dae3,9,48),(25462,10,10),(52454,10,11),(51784,10,12),(25490,11,11),(50620,11,12),(24963,12,12),(0x1b27b,13,13),(88797,13,54),(0x86313,13,55),(56531,16,24),(0x293c8,23,35),(47169,23,46),(0x28e46,24,34),(0xc7c20,24,35),(4188,24,39),(16407,24,40),(0x4f31c,24,43),(0x1262c4,24,55),(18570,25,39),(6399,25,40),(0x66ca0,25,49),(0x19c29,27,46),(0x1d928,27,48),(41109,29,29),(0x33847,29,43),(0x5d379,29,46),(0x59bb3,29,48),(0x42909,29,49),(0x41150,29,54),(0x6fd79,29,55),(0x1cf9e,29,56),(0xd421a,34,54),(26219,35,39),(18138,35,40),(0x980bd,35,45),(0x74c0b,35,47),(0x11dbde,35,51),(0x1037ee,35,54),(0x28502a,35,55),(0x1a2ca7,35,56),(0x4aa58,36,46),(10276,39,46),(13594,39,48),(21617,39,49),(11350,39,52),(0x18db0,39,57),(37970,40,46),(1971,40,52),(26694,40,54),(19546,40,57),(2544,42,46),(0xc3851,43,45),(0x1a1632,43,54),(0xac421,43,55),(0x3b3eb,43,56),(0x53cde,45,45),(0x1e0a3,45,48),(0x1820b8,45,57),(0x2a2e6,46,46),(0x3812c,46,47),(0x63e13,46,48),(0x8d5de,46,49),(0x59523,46,55),(0x5c644,47,52),(0x2231b,48,56),(0xdad96,49,49),(0xae86d,49,52),(0x17233b,52,55),(0x82224,54,55),(0x188d14,55,56),(0x122315,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(567,![14,1,-11,-12,-22,21,33,17,21,-5,-6,-40,-34]),(42029,![2,-3,3,0,-2,-2,1,-3,1,4,-2,0,0]),(183,![15,-30,30,-4,-18,-18,15,-25,7,40,-24,2,0]),(968,![10,22,12,-17,1,-6,-13,-12,11,-29,-40,7,-7]),(578,![24,-15,-1,18,16,-20,-21,-11,29,-9,27,8,-40]),(428,![38,-34,-25,16,40,20,-18,5,-21,3,-35,-27,13])]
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
theorem conclusion : AffineWireTree.Solves t568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N568

namespace W113Vega13.C00.N569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3067d,0x110201011001,[.raw 2 0x35fdd7d 16 0x1380133012d06013701340131020908]⟩,⟨2,0x1d56d,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x51010,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x22509,0x1001010110002,[.raw 2 0x1f775ff 21 0x13102053805370536052d021f041d0216020e0a11]⟩,⟨2,0x1bb63,0x110101001112,[.raw 2 0x35ddf57 21 0x53805370536052d021f041d0216020e0a11013102]⟩,⟨2,95707,0x1001210100110,[.raw 2 0x1f777d7 16 0x1370134013102090801380133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t569.length) := [(11282,0,0),(23386,0,1),(23383,0,2),(22915,0,3),(22757,0,4),(22890,0,5),(22906,0,6),(23071,0,7),(23021,0,8),(23053,0,9),(22848,0,10),(23479,0,11),(23242,0,12),(11280,1,1),(22649,1,2),(22951,1,3),(22731,1,4),(23584,1,5),(23500,1,6),(23089,1,7),(23157,1,8),(22977,1,9),(23618,1,10),(22117,1,11),(22622,1,12),(11635,2,2),(22384,2,3),(22813,2,4),(23371,2,5),(23672,2,6),(22908,2,7),(22888,2,8),(22341,2,9),(23233,2,10),(22480,2,11),(22664,2,12),(11647,3,3),(22646,3,4),(23349,3,5),(22872,3,6),(23520,3,7),(23465,3,8),(23814,3,9),(23491,3,10),(22642,3,11),(22872,3,12),(0x684af,3,24),(0x96d11,3,29),(76902,3,39),(0x150f3f,3,43),(0xd6b16,3,45),(0x643b9,3,46),(0x1ffb43,3,55),(11039,4,4),(23824,4,5),(23569,4,6),(23425,4,7),(23428,4,8),(23188,4,9),(23715,4,10),(22339,4,11),(22610,4,12),(11055,5,5),(22215,5,6),(22821,5,7),(22715,5,8),(23126,5,9),(22170,5,10),(24109,5,11),(23625,5,12),(11310,6,6),(22788,6,7),(22645,6,8),(22729,6,9),(22226,6,10),(24065,6,11),(23467,6,12),(11416,7,7),(22930,7,8),(23095,7,9),(22841,7,10),(23214,7,11),(23218,7,12),(11510,8,8),(23248,8,9),(22831,8,10),(23339,8,11),(23211,8,12),(11819,9,9),(23259,9,10),(22815,9,11),(23078,9,12),(0x1ddcd,9,39),(0x204dda,9,56),(11145,10,10),(24073,10,11),(23566,10,12),(10785,11,11),(22207,11,12),(0x14e2bd,11,24),(11326,12,12),(33708,13,27),(21707,13,29),(0x24da6,13,31),(0x36fd7,13,55),(0xa24c1,13,56),(8177,14,39),(0xd2e71,14,45),(0xfb8e6,14,51),(0x23a83,14,52),(0x3bcb6,14,56),(36865,17,29),(1582,20,39),(0x25996,23,47),(39640,23,49),(9166,24,29),(0x1342a8,24,34),(33491,24,39),(0x4f5db,24,43),(0x2c925,24,49),(0x1b80e,24,56),(81911,27,47),(10013,27,52),(38209,29,29),(0x7326b,29,44),(0xe29af,29,45),(0xeca61,29,51),(0x46f5b,29,52),(0x51e6f,29,54),(0x41fa6,29,55),(0xaa700,29,56),(4421,31,39),(0x21b61,31,45),(0x6435f,31,47),(7132,31,52),(0x35377,32,45),(0x3767a,35,45),(0x1630a4,35,51),(0x86160,35,52),(29264,38,55),(24083,38,56),(658,39,39),(18730,39,45),(39800,39,49),(90721,39,51),(0x1b68a,39,53),(8187,39,55),(0xd9aeb,43,51),(0x238d2,43,52),(0x15d201,45,45),(0xe8b22,45,51),(0x25050,45,52),(0x14ff61,45,54),(0x79d7e,45,55),(0xd0785,45,56),(0x99596,46,49),(0xb1a41,46,55),(0xb484c,46,56),(0xafe81,47,54),(0x2c2cc,48,51),(0x14582c,48,52),(0x90b2f,49,49),(0x2bc93e,49,51),(0x135690,49,53),(43643,49,54),(0x195591,49,56),(0xccc3f,51,55),(0x36c13,51,56),(0x1ac181,52,55),(0x4c1a4,52,56),(0x14be8a,54,55),(0x11cff3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1448,![9,-22,-15,-11,-23,31,26,8,10,-2,29,-40,-21]),(671,![10,-4,32,-39,1,-4,20,-11,-17,-40,-12,3,-5]),(20605,![1,-3,-3,0,0,0,4,4,-2,0,-2,4,0]),(1839,![19,-21,-10,40,35,2,6,-35,-10,-24,1,-13,-1])]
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
theorem conclusion : AffineWireTree.Solves t569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N569

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve569 : AffineWireTree.Solves t569 goal := N569.conclusion
theorem solve568 : AffineWireTree.Solves t568 goal := N568.conclusion
theorem solve567 : AffineWireTree.Solves t567 goal := N567.conclusion
theorem solve566 : AffineWireTree.Solves t566 goal := AffineWireTree.combine t566 l566 goal solve567 solve568
theorem solve565 : AffineWireTree.Solves t565 goal := AffineWireTree.combine t565 l565 goal solve566 solve569
theorem solve564 : AffineWireTree.Solves t564 goal := N564.conclusion
theorem solve563 : AffineWireTree.Solves t563 goal := N563.conclusion
theorem solve562 : AffineWireTree.Solves t562 goal := AffineWireTree.combine t562 l562 goal solve563 solve564
theorem solve561 : AffineWireTree.Solves t561 goal := N561.conclusion
theorem solve560 : AffineWireTree.Solves t560 goal := AffineWireTree.combine t560 l560 goal solve561 solve562
theorem solve559 : AffineWireTree.Solves t559 goal := N559.conclusion
theorem solve558 : AffineWireTree.Solves t558 goal := AffineWireTree.combine t558 l558 goal solve559 solve560
theorem solve557 : AffineWireTree.Solves t557 goal := N557.conclusion
theorem solve556 : AffineWireTree.Solves t556 goal := N556.conclusion
theorem solve555 : AffineWireTree.Solves t555 goal := AffineWireTree.combine t555 l555 goal solve556 solve557
theorem solve554 : AffineWireTree.Solves t554 goal := N554.conclusion
theorem solve553 : AffineWireTree.Solves t553 goal := AffineWireTree.combine t553 l553 goal solve554 solve555
theorem solve552 : AffineWireTree.Solves t552 goal := AffineWireTree.combine t552 l552 goal solve553 solve558
theorem solve551 : AffineWireTree.Solves t551 goal := N551.conclusion
theorem solve550 : AffineWireTree.Solves t550 goal := N550.conclusion
theorem solve549 : AffineWireTree.Solves t549 goal := N549.conclusion
theorem solve548 : AffineWireTree.Solves t548 goal := AffineWireTree.combine t548 l548 goal solve549 solve550
theorem solve547 : AffineWireTree.Solves t547 goal := N547.conclusion
theorem solve546 : AffineWireTree.Solves t546 goal := AffineWireTree.combine t546 l546 goal solve547 solve548
theorem solve545 : AffineWireTree.Solves t545 goal := AffineWireTree.combine t545 l545 goal solve546 solve551
theorem solve544 : AffineWireTree.Solves t544 goal := AffineWireTree.combine t544 l544 goal solve545 solve552
theorem solve543 : AffineWireTree.Solves t543 goal := N543.conclusion
theorem solve542 : AffineWireTree.Solves t542 goal := N542.conclusion
theorem solve541 : AffineWireTree.Solves t541 goal := N541.conclusion
theorem solve540 : AffineWireTree.Solves t540 goal := AffineWireTree.combine t540 l540 goal solve541 solve542
theorem solve539 : AffineWireTree.Solves t539 goal := N539.conclusion
theorem solve538 : AffineWireTree.Solves t538 goal := AffineWireTree.combine t538 l538 goal solve539 solve540
theorem solve537 : AffineWireTree.Solves t537 goal := N537.conclusion
theorem solve536 : AffineWireTree.Solves t536 goal := N536.conclusion
theorem solve535 : AffineWireTree.Solves t535 goal := N535.conclusion
theorem solve534 : AffineWireTree.Solves t534 goal := AffineWireTree.combine t534 l534 goal solve535 solve536
theorem solve533 : AffineWireTree.Solves t533 goal := AffineWireTree.combine t533 l533 goal solve534 solve537
theorem solve532 : AffineWireTree.Solves t532 goal := AffineWireTree.combine t532 l532 goal solve533 solve538
theorem solve531 : AffineWireTree.Solves t531 goal := N531.conclusion
theorem solve530 : AffineWireTree.Solves t530 goal := AffineWireTree.combine t530 l530 goal solve531 solve532
theorem solve529 : AffineWireTree.Solves t529 goal := AffineWireTree.combine t529 l529 goal solve530 solve543
theorem solve528 : AffineWireTree.Solves t528 goal := N528.conclusion
theorem solve527 : AffineWireTree.Solves t527 goal := AffineWireTree.combine t527 l527 goal solve528 solve529
theorem solve526 : AffineWireTree.Solves t526 goal := N526.conclusion
theorem solve525 : AffineWireTree.Solves t525 goal := N525.conclusion
theorem solve524 : AffineWireTree.Solves t524 goal := AffineWireTree.combine t524 l524 goal solve525 solve526
theorem solve523 : AffineWireTree.Solves t523 goal := AffineWireTree.combine t523 l523 goal solve524 solve527
theorem solve522 : AffineWireTree.Solves t522 goal := N522.conclusion
theorem solve521 : AffineWireTree.Solves t521 goal := N521.conclusion
theorem solve520 : AffineWireTree.Solves t520 goal := AffineWireTree.combine t520 l520 goal solve521 solve522
theorem solve519 : AffineWireTree.Solves t519 goal := N519.conclusion
theorem solve518 : AffineWireTree.Solves t518 goal := AffineWireTree.combine t518 l518 goal solve519 solve520
theorem solve517 : AffineWireTree.Solves t517 goal := N517.conclusion
theorem solve516 : AffineWireTree.Solves t516 goal := AffineWireTree.combine t516 l516 goal solve517 solve518
theorem solve515 : AffineWireTree.Solves t515 goal := N515.conclusion
theorem solve514 : AffineWireTree.Solves t514 goal := N514.conclusion
theorem solve513 : AffineWireTree.Solves t513 goal := AffineWireTree.combine t513 l513 goal solve514 solve515
theorem solve512 : AffineWireTree.Solves t512 goal := AffineWireTree.combine t512 l512 goal solve513 solve516
theorem solve511 : AffineWireTree.Solves t511 goal := N511.conclusion
theorem solve510 : AffineWireTree.Solves t510 goal := AffineWireTree.combine t510 l510 goal solve511 solve512
theorem solve509 : AffineWireTree.Solves t509 goal := AffineWireTree.combine t509 l509 goal solve510 solve523
theorem solve508 : AffineWireTree.Solves t508 goal := AffineWireTree.combine t508 l508 goal solve509 solve544
theorem solve507 : AffineWireTree.Solves t507 goal := AffineWireTree.combine t507 l507 goal solve508 solve565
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4404 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5255 := eval_mask w 5255 l5 (by decide +kernel)
    have v185 : Valid t185 x := by
      refine push_valid 38 t5 ⟨negLinear l5, true⟩ x v5 ?_
      change 0 < evalLinear (negLinear l5) x
      rw [evalLinear_neg, e5]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e185 : evalLinear l185 x = signedMass w 3406 := eval_mask w 3406 l185 (by decide +kernel)
    have v483 : Valid t483 x := by
      refine push_valid 38 t185 ⟨negLinear l185, true⟩ x v185 ?_
      change 0 < evalLinear (negLinear l185) x
      rw [evalLinear_neg, e185]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e483 : evalLinear l483 x = signedMass w 4921 := eval_mask w 4921 l483 (by decide +kernel)
    have v484 : Valid t484 x := by
      refine push_valid 38 t483 ⟨l483, false⟩ x v483 ?_
      change 0 ≤ evalLinear l483 x
      rw [e483]
      exact hpos 4921 (by decide)
    have e484 : evalLinear l484 x = signedMass w 5715 := eval_mask w 5715 l484 (by decide +kernel)
    have v485 : Valid t485 x := by
      refine push_valid 38 t484 ⟨l484, false⟩ x v484 ?_
      change 0 ≤ evalLinear l484 x
      rw [e484]
      exact hpos 5715 (by decide)
    have e485 : evalLinear l485 x = signedMass w 4665 := eval_mask w 4665 l485 (by decide +kernel)
    have v505 : Valid t505 x := by
      refine push_valid 38 t485 ⟨negLinear l485, true⟩ x v485 ?_
      change 0 < evalLinear (negLinear l485) x
      rw [evalLinear_neg, e485]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e505 : evalLinear l505 x = signedMass w 5319 := eval_mask w 5319 l505 (by decide +kernel)
    have v506 : Valid t506 x := by
      refine push_valid 38 t505 ⟨l505, false⟩ x v505 ?_
      change 0 ≤ evalLinear l505 x
      rw [e505]
      exact hpos 5319 (by decide)
    have e506 : evalLinear l506 x = signedMass w 4220 := eval_mask w 4220 l506 (by decide +kernel)
    have v507 : Valid t507 x := by
      refine push_valid 38 t506 ⟨l506, false⟩ x v506 ?_
      change 0 ≤ evalLinear l506 x
      rw [e506]
      exact hpos 4220 (by decide)
    exact solve507 x (fun j => hw.nonneg _) (weights_mass w hw) v507
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
